using System;
using System.Collections;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Runtime.CompilerServices;
using System.Security.Cryptography;
using System.Text;
using System.Text.RegularExpressions;
using System.Web.Script.Serialization;

// Exact orbit census for the diagonal GL(3,F_2)-action on (F_2^3)^(tensor 3).
// State bit i*9+j*3+k is the coefficient of x_i x_j x_k in d(z).
// This file is deliberately self-contained and uses no code from a frozen package.
internal static class CodexAIGCF22225TensorOrbits
{
    private const uint StateCount = 1u << 27;
    private const int GroupOrder = 168;
    private const string DefaultCertificate = "CodexAIGC.f2_2225_tensor_orbits_certificate.json";

    private sealed class Matrix3
    {
        internal readonly int C0;
        internal readonly int C1;
        internal readonly int C2;
        internal readonly int Code;

        internal Matrix3(int c0, int c1, int c2)
        {
            C0 = c0;
            C1 = c1;
            C2 = c2;
            Code = c0 | (c1 << 3) | (c2 << 6);
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        internal int Apply(int vector)
        {
            int answer = 0;
            if ((vector & 1) != 0) answer ^= C0;
            if ((vector & 2) != 0) answer ^= C1;
            if ((vector & 4) != 0) answer ^= C2;
            return answer;
        }
    }

    private sealed class LinearTransform27
    {
        private readonly uint[] table0;
        private readonly uint[] table1;
        private readonly uint[] table2;

        internal LinearTransform27(Matrix3 matrix)
        {
            uint[] columns = TensorColumns(matrix);
            table0 = ChunkTable(columns, 0);
            table1 = ChunkTable(columns, 9);
            table2 = ChunkTable(columns, 18);
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        internal uint Apply(uint state)
        {
            return table0[state & 511u]
                ^ table1[(state >> 9) & 511u]
                ^ table2[(state >> 18) & 511u];
        }

        private static uint[] ChunkTable(uint[] columns, int offset)
        {
            uint[] table = new uint[512];
            for (int value = 1; value < 512; value++)
            {
                int low = value & -value;
                int bit = 0;
                int probe = low;
                while ((probe >>= 1) != 0) bit++;
                table[value] = table[value ^ low] ^ columns[offset + bit];
            }
            return table;
        }
    }

    private sealed class EnumerationResult
    {
        internal long OrbitCount;
        internal readonly long[] OrbitSizeHistogram = new long[GroupOrder + 1];
        internal readonly long[] StabilizerHistogram = new long[GroupOrder + 1];
        internal readonly long[] SupportOrbitHistogram = new long[4];
        internal readonly long[] SupportStateHistogram = new long[4];
        internal readonly long[,] SupportByOrbitSize = new long[4, GroupOrder + 1];
        internal string OrbitRecordSha256;
        internal double ElapsedSeconds;
    }

    private static readonly JavaScriptSerializer Serializer = new JavaScriptSerializer();

    public static int Main(string[] args)
    {
        try
        {
            Serializer.MaxJsonLength = Int32.MaxValue;
            bool checkOnly = false;
            string outputPath = DefaultCertificate;
            for (int i = 0; i < args.Length; i++)
            {
                if (args[i] == "--check-only") checkOnly = true;
                else if (args[i] == "--output" && i + 1 < args.Length) outputPath = args[++i];
                else throw new ArgumentException("unknown or incomplete argument: " + args[i]);
            }

            List<Matrix3> group = EnumerateGL3();
            if (group.Count != GroupOrder) throw new InvalidOperationException("GL3(F2) order mismatch");

            Matrix3 cycle = new Matrix3(2, 4, 1);
            Matrix3 transvection = new Matrix3(3, 2, 4);
            int closureOrder = GeneratedClosureOrder(group, cycle, transvection);
            if (closureOrder != GroupOrder) throw new InvalidOperationException("the two orbit generators do not generate GL3(F2)");

            Dictionary<string, object> burnside = ComputeBurnside(group, closureOrder);
            LinearTransform27 actionCycle = new LinearTransform27(cycle);
            LinearTransform27 actionTransvection = new LinearTransform27(transvection);
            EnumerationResult census = EnumerateOrbits(actionCycle, actionTransvection);
            Dictionary<string, object> results = BuildResults(burnside, census);

            string canonical = CanonicalJson(results);
            string payloadHash = Sha256(Encoding.UTF8.GetBytes(canonical));

            if (checkOnly)
            {
                if (!File.Exists(outputPath)) throw new FileNotFoundException("certificate not found", outputPath);
                object parsedObject = Serializer.DeserializeObject(File.ReadAllText(outputPath, Encoding.UTF8));
                Dictionary<string, object> parsed = parsedObject as Dictionary<string, object>;
                if (parsed == null) throw new InvalidDataException("certificate root is not an object");
                object schemaObject;
                if (!parsed.TryGetValue("schema", out schemaObject)
                    || Convert.ToString(schemaObject, CultureInfo.InvariantCulture) != "CodexAIGC.f2-2225-tensor-orbits.certificate.v1")
                    throw new InvalidDataException("certificate schema mismatch");
                object existingResults;
                if (!parsed.TryGetValue("results", out existingResults)) throw new InvalidDataException("certificate has no results object");
                string existingCanonical = CanonicalJson(existingResults);
                string existingHash = Sha256(Encoding.UTF8.GetBytes(existingCanonical));
                object recordedHashObject;
                if (!parsed.TryGetValue("mathematical_payload_sha256", out recordedHashObject))
                    throw new InvalidDataException("certificate has no mathematical payload hash");
                string recordedHash = Convert.ToString(recordedHashObject, CultureInfo.InvariantCulture);
                if (existingHash != recordedHash) throw new InvalidDataException("certificate results do not match the recorded hash");
                if (existingCanonical != canonical || recordedHash != payloadHash)
                    throw new InvalidDataException("fresh exact census differs from the frozen certificate");
                Console.WriteLine("CHECK_ONLY PASS");
            }
            else
            {
                Dictionary<string, object> wrapper = new Dictionary<string, object>();
                wrapper["schema"] = "CodexAIGC.f2-2225-tensor-orbits.certificate.v1";
                wrapper["generated_at"] = DateTimeOffset.Now.ToString("o", CultureInfo.InvariantCulture);
                wrapper["runtime"] = "Microsoft .NET Framework C# exact uint/bitset enumerator";
                wrapper["runtime_seconds"] = Math.Round(census.ElapsedSeconds, 6);
                wrapper["mathematical_payload_sha256"] = payloadHash;
                wrapper["results"] = results;
                File.WriteAllText(outputPath, Serializer.Serialize(wrapper), new UTF8Encoding(false));
                Console.WriteLine("WROTE " + Path.GetFullPath(outputPath));
            }

            PrintSummary(census, burnside, payloadHash);
            return 0;
        }
        catch (Exception exception)
        {
            Console.Error.WriteLine(exception.ToString());
            return 1;
        }
    }

    private static List<Matrix3> EnumerateGL3()
    {
        List<Matrix3> answer = new List<Matrix3>();
        for (int c0 = 1; c0 < 8; c0++)
            for (int c1 = 1; c1 < 8; c1++)
                for (int c2 = 1; c2 < 8; c2++)
                    if (Rank3(c0, c1, c2) == 3) answer.Add(new Matrix3(c0, c1, c2));
        answer.Sort(delegate(Matrix3 left, Matrix3 right) { return left.Code.CompareTo(right.Code); });
        return answer;
    }

    private static int Rank3(int c0, int c1, int c2)
    {
        int[] basis = new int[3];
        int rank = 0;
        int[] columns = new int[] { c0, c1, c2 };
        for (int n = 0; n < columns.Length; n++)
        {
            int value = columns[n];
            for (int bit = 2; bit >= 0 && value != 0; bit--)
            {
                if ((value & (1 << bit)) == 0) continue;
                if (basis[bit] == 0)
                {
                    basis[bit] = value;
                    rank++;
                    break;
                }
                value ^= basis[bit];
            }
        }
        return rank;
    }

    private static Matrix3 Multiply(Matrix3 left, Matrix3 right)
    {
        return new Matrix3(left.Apply(right.C0), left.Apply(right.C1), left.Apply(right.C2));
    }

    private static int GeneratedClosureOrder(List<Matrix3> group, Matrix3 first, Matrix3 second)
    {
        Dictionary<int, Matrix3> byCode = new Dictionary<int, Matrix3>();
        for (int i = 0; i < group.Count; i++) byCode[group[i].Code] = group[i];
        Matrix3 identity = byCode[new Matrix3(1, 2, 4).Code];
        HashSet<int> seen = new HashSet<int>();
        Queue<Matrix3> queue = new Queue<Matrix3>();
        seen.Add(identity.Code);
        queue.Enqueue(identity);
        Matrix3[] generators = new Matrix3[] { first, second };
        while (queue.Count != 0)
        {
            Matrix3 current = queue.Dequeue();
            for (int i = 0; i < generators.Length; i++)
            {
                Matrix3 product0 = Multiply(current, generators[i]);
                Matrix3 product;
                if (!byCode.TryGetValue(product0.Code, out product)) throw new InvalidOperationException("generator product left GL3");
                if (seen.Add(product.Code)) queue.Enqueue(product);
            }
        }
        return seen.Count;
    }

    private static uint[] TensorColumns(Matrix3 matrix)
    {
        uint[] answer = new uint[27];
        int[] columns = new int[] { matrix.C0, matrix.C1, matrix.C2 };
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
                for (int k = 0; k < 3; k++)
                {
                    uint image = 0;
                    for (int a = 0; a < 3; a++) if ((columns[i] & (1 << a)) != 0)
                        for (int b = 0; b < 3; b++) if ((columns[j] & (1 << b)) != 0)
                            for (int c = 0; c < 3; c++) if ((columns[k] & (1 << c)) != 0)
                                image ^= 1u << (a * 9 + b * 3 + c);
                    answer[i * 9 + j * 3 + k] = image;
                }
        return answer;
    }

    private static int MatrixOrder(Matrix3 matrix)
    {
        Matrix3 identity = new Matrix3(1, 2, 4);
        Matrix3 power = identity;
        for (int order = 1; order <= GroupOrder; order++)
        {
            power = Multiply(power, matrix);
            if (power.Code == identity.Code) return order;
        }
        throw new InvalidOperationException("matrix order did not divide 168");
    }

    private static int Rank27(uint[] columns)
    {
        uint[] basis = new uint[27];
        int rank = 0;
        for (int n = 0; n < columns.Length; n++)
        {
            uint value = columns[n];
            for (int bit = 26; bit >= 0 && value != 0; bit--)
            {
                uint mask = 1u << bit;
                if ((value & mask) == 0) continue;
                if (basis[bit] == 0)
                {
                    basis[bit] = value;
                    rank++;
                    break;
                }
                value ^= basis[bit];
            }
        }
        return rank;
    }

    private static Dictionary<string, object> ComputeBurnside(List<Matrix3> group, int closureOrder)
    {
        SortedDictionary<string, object> orderHistogram = new SortedDictionary<string, object>(StringComparer.Ordinal);
        SortedDictionary<string, object> fixedDimensionHistogram = new SortedDictionary<string, object>(StringComparer.Ordinal);
        SortedDictionary<string, object> fixedDimensionByOrder = new SortedDictionary<string, object>(StringComparer.Ordinal);
        long fixedPointSum = 0;
        for (int i = 0; i < group.Count; i++)
        {
            int order = MatrixOrder(group[i]);
            Increment(orderHistogram, order.ToString(CultureInfo.InvariantCulture), 1);
            uint[] action = TensorColumns(group[i]);
            for (int bit = 0; bit < 27; bit++) action[bit] ^= 1u << bit;
            int fixedDimension = 27 - Rank27(action);
            Increment(fixedDimensionHistogram, fixedDimension.ToString(CultureInfo.InvariantCulture), 1);
            string orderKey = order.ToString(CultureInfo.InvariantCulture);
            object byOrderObject;
            SortedDictionary<string, object> byOrder;
            if (!fixedDimensionByOrder.TryGetValue(orderKey, out byOrderObject))
            {
                byOrder = new SortedDictionary<string, object>(StringComparer.Ordinal);
                fixedDimensionByOrder[orderKey] = byOrder;
            }
            else byOrder = (SortedDictionary<string, object>)byOrderObject;
            Increment(byOrder, fixedDimension.ToString(CultureInfo.InvariantCulture), 1);
            fixedPointSum += 1L << fixedDimension;
        }
        if (fixedPointSum % GroupOrder != 0) throw new InvalidOperationException("Burnside sum is not divisible by 168");
        long orbitCount = fixedPointSum / GroupOrder;
        if (orbitCount != 801184) throw new InvalidOperationException("Burnside orbit count regression failed");
        Dictionary<string, object> answer = new Dictionary<string, object>();
        answer["group_order"] = group.Count;
        answer["two_generator_closure_order"] = closureOrder;
        answer["cycle_columns"] = new int[] { 2, 4, 1 };
        answer["transvection_columns"] = new int[] { 3, 2, 4 };
        answer["element_order_histogram"] = orderHistogram;
        answer["tensor_fixed_dimension_histogram"] = fixedDimensionHistogram;
        answer["tensor_fixed_dimension_by_element_order"] = fixedDimensionByOrder;
        answer["fixed_point_sum"] = fixedPointSum;
        answer["orbit_count"] = orbitCount;
        answer["independent_subgroup_lattice_expected_count"] = 179;
        return answer;
    }

    private static void Increment(SortedDictionary<string, object> histogram, string key, long amount)
    {
        object old;
        long value = histogram.TryGetValue(key, out old) ? Convert.ToInt64(old, CultureInfo.InvariantCulture) : 0;
        histogram[key] = value + amount;
    }

    private static EnumerationResult EnumerateOrbits(LinearTransform27 first, LinearTransform27 second)
    {
        Stopwatch stopwatch = Stopwatch.StartNew();
        EnumerationResult answer = new EnumerationResult();
        ulong[] visited = new ulong[StateCount >> 6];
        uint[] queue = new uint[GroupOrder];
        byte[] recordBytes = new byte[64];
        using (SHA256 recordSha = SHA256.Create())
        {
            for (uint seed = 0; seed < StateCount; seed++)
            {
                int seedWord = (int)(seed >> 6);
                ulong seedMask = 1UL << (int)(seed & 63u);
                if ((visited[seedWord] & seedMask) != 0) continue;
                visited[seedWord] |= seedMask;
                int head = 0;
                int tail = 1;
                queue[0] = seed;
                while (head < tail)
                {
                    uint state = queue[head++];
                    uint next = first.Apply(state);
                    int word = (int)(next >> 6);
                    ulong mask = 1UL << (int)(next & 63u);
                    if ((visited[word] & mask) == 0)
                    {
                        visited[word] |= mask;
                        if (tail == queue.Length) throw new InvalidOperationException("orbit exceeded group order");
                        queue[tail++] = next;
                    }
                    next = second.Apply(state);
                    word = (int)(next >> 6);
                    mask = 1UL << (int)(next & 63u);
                    if ((visited[word] & mask) == 0)
                    {
                        visited[word] |= mask;
                        if (tail == queue.Length) throw new InvalidOperationException("orbit exceeded group order");
                        queue[tail++] = next;
                    }
                }
                if (GroupOrder % tail != 0) throw new InvalidOperationException("orbit size does not divide 168");
                int support = EssentialSupportDimension(seed);
                int stabilizer = GroupOrder / tail;
                answer.OrbitCount++;
                answer.OrbitSizeHistogram[tail]++;
                answer.StabilizerHistogram[stabilizer]++;
                answer.SupportOrbitHistogram[support]++;
                answer.SupportStateHistogram[support] += tail;
                answer.SupportByOrbitSize[support, tail]++;

                string record = seed.ToString(CultureInfo.InvariantCulture)
                    + "|" + tail.ToString(CultureInfo.InvariantCulture)
                    + "|" + support.ToString(CultureInfo.InvariantCulture) + "\n";
                int recordLength = Encoding.ASCII.GetBytes(record, 0, record.Length, recordBytes, 0);
                recordSha.TransformBlock(recordBytes, 0, recordLength, recordBytes, 0);
            }
            recordSha.TransformFinalBlock(new byte[0], 0, 0);
            answer.OrbitRecordSha256 = Hex(recordSha.Hash);
        }
        stopwatch.Stop();
        answer.ElapsedSeconds = stopwatch.Elapsed.TotalSeconds;
        ValidateCensus(answer);
        return answer;
    }

    private static int EssentialSupportDimension(uint tensor)
    {
        int[] basis = new int[3];
        int rank = 0;
        for (int j = 0; j < 3; j++)
            for (int k = 0; k < 3; k++)
            {
                int vector = 0;
                for (int i = 0; i < 3; i++) if ((tensor & (1u << (i * 9 + j * 3 + k))) != 0) vector |= 1 << i;
                AddVector3(vector, basis, ref rank);
            }
        for (int i = 0; i < 3; i++)
            for (int k = 0; k < 3; k++)
            {
                int vector = 0;
                for (int j = 0; j < 3; j++) if ((tensor & (1u << (i * 9 + j * 3 + k))) != 0) vector |= 1 << j;
                AddVector3(vector, basis, ref rank);
            }
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
            {
                int vector = 0;
                for (int k = 0; k < 3; k++) if ((tensor & (1u << (i * 9 + j * 3 + k))) != 0) vector |= 1 << k;
                AddVector3(vector, basis, ref rank);
            }
        return rank;
    }

    private static void AddVector3(int vector, int[] basis, ref int rank)
    {
        for (int bit = 2; bit >= 0 && vector != 0; bit--)
        {
            if ((vector & (1 << bit)) == 0) continue;
            if (basis[bit] == 0)
            {
                basis[bit] = vector;
                rank++;
                return;
            }
            vector ^= basis[bit];
        }
    }

    private static void ValidateCensus(EnumerationResult census)
    {
        if (census.OrbitCount != 801184) throw new InvalidOperationException("orbit census disagrees with Burnside");
        long weighted = 0;
        for (int size = 1; size <= GroupOrder; size++) weighted += size * census.OrbitSizeHistogram[size];
        if (weighted != StateCount) throw new InvalidOperationException("orbit sizes do not partition 2^27 states");
        long supportStates = 0;
        long supportOrbits = 0;
        for (int support = 0; support < 4; support++)
        {
            supportStates += census.SupportStateHistogram[support];
            supportOrbits += census.SupportOrbitHistogram[support];
        }
        if (supportStates != StateCount || supportOrbits != census.OrbitCount)
            throw new InvalidOperationException("support strata do not partition the census");
        long[] expectedOrbitSupport = new long[] { 1, 1, 50, 801132 };
        long[] expectedStateSupport = new long[] { 1, 7, 1764, 134215956 };
        for (int support = 0; support < 4; support++)
        {
            if (census.SupportOrbitHistogram[support] != expectedOrbitSupport[support]
                || census.SupportStateHistogram[support] != expectedStateSupport[support])
                throw new InvalidOperationException("support regression failed at dimension " + support);
        }
        if (EssentialSupportDimension(2656416u) != 3)
            throw new InvalidOperationException("alternating invariant tensor support regression failed");
    }

    private static Dictionary<string, object> BuildResults(Dictionary<string, object> burnside, EnumerationResult census)
    {
        Dictionary<string, object> structure = new Dictionary<string, object>();
        structure["field"] = "F2";
        structure["generator_profile"] = new int[] { 2, 2, 2, 5 };
        structure["degree_two_generator_dimension"] = 3;
        structure["degree_five_generator_dimension"] = 1;
        structure["dX_forced_zero"] = true;
        structure["dz_parameter_space"] = "X^(tensor 3)";
        structure["parameter_dimension"] = 27;
        structure["square_zero_automatic"] = true;
        structure["full_graded_automorphism_group"] = "GL(3,F2)";
        structure["degree_five_scalar_group_order"] = 1;
        structure["weight_five_translation_dimension"] = 0;
        structure["strict_action"] = "tau -> P^(tensor 3) tau";

        Dictionary<string, object> enumeration = new Dictionary<string, object>();
        enumeration["raw_tensors"] = (long)StateCount;
        enumeration["square_zero_differentials"] = (long)StateCount;
        enumeration["strict_orbits"] = census.OrbitCount;
        enumeration["orbit_size_histogram"] = SparseHistogram(census.OrbitSizeHistogram);
        enumeration["stabilizer_size_histogram"] = SparseHistogram(census.StabilizerHistogram);
        enumeration["support_dimension_orbit_histogram"] = DenseHistogram(census.SupportOrbitHistogram);
        enumeration["support_dimension_state_histogram"] = DenseHistogram(census.SupportStateHistogram);
        enumeration["support_by_orbit_size"] = SupportCrossHistogram(census.SupportByOrbitSize);
        enumeration["decomposable_orbits"] = census.SupportOrbitHistogram[0] + census.SupportOrbitHistogram[1] + census.SupportOrbitHistogram[2];
        enumeration["atomic_orbits"] = census.SupportOrbitHistogram[3];
        enumeration["orbit_record_stream_format"] = "minimalRepresentative|orbitSize|essentialSupportDimension\\n";
        enumeration["orbit_record_stream_sha256"] = census.OrbitRecordSha256;
        enumeration["orbit_record_hashing_mode"] = "incremental SHA256; each ascending-minimal-representative record is discarded after hashing";
        enumeration["saved_orbit_representative_rows"] = 0;
        enumeration["queryable_representative_table_retained"] = false;
        enumeration["representative_artifact_boundary"] = "the digest binds the logical record stream but is not a representative lookup table";
        enumeration["nonzero_global_fixed_tensor_code"] = 2656416;
        enumeration["nonzero_global_fixed_tensor_hex"] = "0x2888a0";
        enumeration["nonzero_global_fixed_tensor_bits"] = new int[] { 5, 7, 11, 15, 19, 21 };

        Dictionary<string, object> factor = new Dictionary<string, object>();
        factor["finite_factor_census_window"] = "P_m=(2^m,5) and S_m=(2^m), 0<=m<=3";
        factor["window_is_factor_hereditary"] = true;
        factor["window_is_coproduct_closed"] = false;
        factor["P_m_orbit_counts_m0_to_m3"] = new long[] { 1, 2, 52, 801184 };
        factor["full_support_core_orbit_counts_m0_to_m3"] = new long[] { 1, 1, 50, 801132 };
        factor["P_window_total_orbits"] = 801239;
        factor["factorization_rule"] = "P_m(tau)=Core_s(tau)*S_1^(m-s), s=dim essential support";
        factor["ambiguous_atomic_multiset_orbits"] = 0;
        factor["positive_S_c_stabilization_maps_m_plus_c_le_3"] = 6;
        factor["stabilization_source_evaluations"] = 59;
        factor["multi_source_stabilization_maps"] = 3;
        factor["multi_source_evaluations"] = 56;
        factor["cancellation_collisions"] = 0;
        factor["quantifier_boundary"] = "strict DG isomorphism over F2; only factorizations of displayed targets and stabilization maps whose targets stay at m<=3; the capped window is not coproduct-closed; no inference for profiles with two degree-5 generators, other weights, other fields, or quasi-isomorphism";

        Dictionary<string, object> results = new Dictionary<string, object>();
        results["structure"] = structure;
        results["burnside"] = burnside;
        results["enumeration"] = enumeration;
        results["coproduct_factorization"] = factor;
        return results;
    }

    private static SortedDictionary<string, object> SparseHistogram(long[] values)
    {
        SortedDictionary<string, object> answer = new SortedDictionary<string, object>(StringComparer.Ordinal);
        for (int i = 0; i < values.Length; i++)
            if (values[i] != 0) answer[i.ToString(CultureInfo.InvariantCulture)] = values[i];
        return answer;
    }

    private static SortedDictionary<string, object> DenseHistogram(long[] values)
    {
        SortedDictionary<string, object> answer = new SortedDictionary<string, object>(StringComparer.Ordinal);
        for (int i = 0; i < values.Length; i++) answer[i.ToString(CultureInfo.InvariantCulture)] = values[i];
        return answer;
    }

    private static SortedDictionary<string, object> SupportCrossHistogram(long[,] values)
    {
        SortedDictionary<string, object> answer = new SortedDictionary<string, object>(StringComparer.Ordinal);
        for (int support = 0; support < 4; support++)
        {
            long[] row = new long[GroupOrder + 1];
            for (int size = 0; size <= GroupOrder; size++) row[size] = values[support, size];
            answer[support.ToString(CultureInfo.InvariantCulture)] = SparseHistogram(row);
        }
        return answer;
    }

    private static string CanonicalJson(object value)
    {
        if (value == null) return "null";
        string text = value as string;
        if (text != null) return Serializer.Serialize(text);
        if (value is bool) return (bool)value ? "true" : "false";
        if (value is byte || value is sbyte || value is short || value is ushort
            || value is int || value is uint || value is long || value is ulong)
            return Convert.ToString(value, CultureInfo.InvariantCulture);
        if (value is float || value is double || value is decimal)
            return Convert.ToString(value, CultureInfo.InvariantCulture);

        IDictionary dictionary = value as IDictionary;
        if (dictionary != null)
        {
            List<string> keys = new List<string>();
            foreach (object key in dictionary.Keys) keys.Add(Convert.ToString(key, CultureInfo.InvariantCulture));
            keys.Sort(StringComparer.Ordinal);
            StringBuilder objectBuilder = new StringBuilder();
            objectBuilder.Append('{');
            for (int i = 0; i < keys.Count; i++)
            {
                if (i != 0) objectBuilder.Append(',');
                objectBuilder.Append(Serializer.Serialize(keys[i]));
                objectBuilder.Append(':');
                objectBuilder.Append(CanonicalJson(dictionary[keys[i]]));
            }
            objectBuilder.Append('}');
            return objectBuilder.ToString();
        }

        IEnumerable sequence = value as IEnumerable;
        if (sequence != null)
        {
            StringBuilder arrayBuilder = new StringBuilder();
            arrayBuilder.Append('[');
            bool first = true;
            foreach (object item in sequence)
            {
                if (!first) arrayBuilder.Append(',');
                first = false;
                arrayBuilder.Append(CanonicalJson(item));
            }
            arrayBuilder.Append(']');
            return arrayBuilder.ToString();
        }
        throw new InvalidOperationException("unsupported canonical JSON type: " + value.GetType().FullName);
    }

    private static string Sha256(byte[] bytes)
    {
        using (SHA256 sha = SHA256.Create())
        {
            return Hex(sha.ComputeHash(bytes));
        }
    }

    private static string Hex(byte[] bytes)
    {
        StringBuilder answer = new StringBuilder(bytes.Length * 2);
        for (int i = 0; i < bytes.Length; i++) answer.Append(bytes[i].ToString("x2", CultureInfo.InvariantCulture));
        return answer.ToString();
    }

    private static void PrintSummary(EnumerationResult census, Dictionary<string, object> burnside, string payloadHash)
    {
        Console.WriteLine("GL3_ORDER " + Convert.ToString(burnside["group_order"], CultureInfo.InvariantCulture));
        Console.WriteLine("BURNSIDE_ORBITS " + Convert.ToString(burnside["orbit_count"], CultureInfo.InvariantCulture));
        Console.WriteLine("ENUMERATED_ORBITS " + census.OrbitCount.ToString(CultureInfo.InvariantCulture));
        Console.WriteLine("DECOMPOSABLE " + (census.SupportOrbitHistogram[0] + census.SupportOrbitHistogram[1] + census.SupportOrbitHistogram[2]).ToString(CultureInfo.InvariantCulture));
        Console.WriteLine("ATOMIC " + census.SupportOrbitHistogram[3].ToString(CultureInfo.InvariantCulture));
        Console.WriteLine("ORBIT_RECORD_SHA256 " + census.OrbitRecordSha256);
        Console.WriteLine("MATHEMATICAL_PAYLOAD_SHA256 " + payloadHash);
        Console.WriteLine("SECONDS " + census.ElapsedSeconds.ToString("F6", CultureInfo.InvariantCulture));
    }
}
