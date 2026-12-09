"""Independent exact verifier for the F2 profile (2,2,2,5).

This checker does not import, invoke, or translate the C# enumerator.  It uses
Burnside, the complete subgroup lattice of GL(3,2), and a separate 256-state
GL(2,2) calculation.  The subgroup-lattice Moebius inversion independently
recovers the full orbit-size/stabilizer histogram without scanning 2^27 states.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import re
from collections import Counter, deque
from pathlib import Path
from typing import Iterable


HERE = Path(__file__).resolve().parent
CERTIFICATE = HERE / "CodexAIGC.f2_2225_tensor_orbits_certificate.json"
MANIFEST = HERE / "CodexAIGC.manifest.json"


def gf2_rank(vectors: Iterable[int]) -> int:
    basis: dict[int, int] = {}
    for value in vectors:
        while value:
            pivot = value.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = value
                break
            value ^= basis[pivot]
    return len(basis)


def apply_matrix(matrix: tuple[int, ...], vector: int) -> int:
    answer = 0
    for index, column in enumerate(matrix):
        if (vector >> index) & 1:
            answer ^= column
    return answer


def multiply(left: tuple[int, ...], right: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(apply_matrix(left, column) for column in right)


def gl_group(dimension: int) -> list[tuple[int, ...]]:
    if dimension == 0:
        return [()]
    matrices = [
        columns
        for columns in itertools.product(range(1, 1 << dimension), repeat=dimension)
        if gf2_rank(columns) == dimension
    ]
    return sorted(matrices)


def matrix_order(matrix: tuple[int, ...]) -> int:
    identity = tuple(1 << index for index in range(len(matrix)))
    power = identity
    for order in range(1, 169):
        power = multiply(power, matrix)
        if power == identity:
            return order
    raise AssertionError("matrix order did not divide 168")


def tensor_columns(matrix: tuple[int, ...]) -> list[int]:
    dimension = len(matrix)
    if dimension == 0:
        return []
    columns: list[int] = []
    for i, j, k in itertools.product(range(dimension), repeat=3):
        image = 0
        for a, b, c in itertools.product(range(dimension), repeat=3):
            if (
                ((matrix[i] >> a) & 1)
                and ((matrix[j] >> b) & 1)
                and ((matrix[k] >> c) & 1)
            ):
                image ^= 1 << (a * dimension * dimension + b * dimension + c)
        columns.append(image)
    return columns


def apply_linear(columns: list[int], state: int) -> int:
    answer = 0
    while state:
        low = state & -state
        answer ^= columns[low.bit_length() - 1]
        state ^= low
    return answer


def action_equation_rows(matrix: tuple[int, ...]) -> list[int]:
    columns = tensor_columns(matrix)
    size = len(columns)
    for index in range(size):
        columns[index] ^= 1 << index
    return [
        sum(((columns[column] >> row) & 1) << column for column in range(size))
        for row in range(size)
    ]


def fixed_dimension(matrix: tuple[int, ...]) -> int:
    size = len(matrix) ** 3
    return size - gf2_rank(action_equation_rows(matrix))


def burnside(dimension: int) -> dict[str, object]:
    group = gl_group(dimension)
    order_histogram: Counter[int] = Counter()
    fixed_histogram: Counter[int] = Counter()
    fixed_by_order: dict[int, Counter[int]] = {}
    fixed_sum = 0
    for matrix in group:
        order = matrix_order(matrix) if dimension else 1
        fixed = fixed_dimension(matrix) if dimension else 0
        order_histogram[order] += 1
        fixed_histogram[fixed] += 1
        fixed_by_order.setdefault(order, Counter())[fixed] += 1
        fixed_sum += 1 << fixed
    assert fixed_sum % len(group) == 0
    return {
        "group": group,
        "order_histogram": order_histogram,
        "fixed_histogram": fixed_histogram,
        "fixed_by_order": fixed_by_order,
        "fixed_sum": fixed_sum,
        "orbits": fixed_sum // len(group),
    }


def multiplication_table(
    group: list[tuple[int, ...]],
) -> tuple[list[list[int]], int]:
    index = {matrix: number for number, matrix in enumerate(group)}
    table = [
        [index[multiply(left, right)] for right in group]
        for left in group
    ]
    identity = index[tuple(1 << bit for bit in range(len(group[0])))]
    return table, identity


def closure(generators: tuple[int, ...], table: list[list[int]], identity: int) -> int:
    mask = 1 << identity
    queue = deque([identity])
    while queue:
        current = queue.popleft()
        for generator in generators:
            product = table[current][generator]
            bit = 1 << product
            if not (mask & bit):
                mask |= bit
                queue.append(product)
    return mask


def all_subgroups(table: list[list[int]], identity: int) -> dict[int, tuple[int, ...]]:
    trivial = 1 << identity
    generators_for = {trivial: ()}
    queue = deque([trivial])
    group_order = len(table)
    while queue:
        subgroup = queue.popleft()
        generators = generators_for[subgroup]
        for element in range(group_order):
            if (subgroup >> element) & 1:
                continue
            extended_generators = generators + (element,)
            extended = closure(extended_generators, table, identity)
            if extended not in generators_for:
                generators_for[extended] = extended_generators
                queue.append(extended)
    return generators_for


def independent_stabilizer_histogram(
    group: list[tuple[int, ...]],
) -> tuple[Counter[int], int, int]:
    table, identity = multiplication_table(group)
    subgroups = all_subgroups(table, identity)
    assert len(subgroups) == 179, f"GL3(2) subgroup-lattice regression: {len(subgroups)} != 179"
    equations = [action_equation_rows(matrix) for matrix in group]
    exact_stabilizer_points: dict[int, int] = {}
    fixed_dimensions: dict[int, int] = {}
    descending = sorted(subgroups, key=lambda mask: (mask.bit_count(), mask), reverse=True)
    for subgroup in descending:
        rows: list[int] = []
        bits = subgroup
        while bits:
            low = bits & -bits
            rows.extend(equations[low.bit_length() - 1])
            bits ^= low
        fixed = 27 - gf2_rank(rows)
        fixed_dimensions[subgroup] = fixed
        exact = 1 << fixed
        for supergroup, count in exact_stabilizer_points.items():
            if subgroup != supergroup and (subgroup & supergroup) == subgroup:
                exact -= count
        assert exact >= 0
        exact_stabilizer_points[subgroup] = exact

    points_by_stabilizer_order: Counter[int] = Counter()
    for subgroup, count in exact_stabilizer_points.items():
        points_by_stabilizer_order[subgroup.bit_count()] += count
    orbit_size_histogram: Counter[int] = Counter()
    for stabilizer_order, points in points_by_stabilizer_order.items():
        orbit_size = len(group) // stabilizer_order
        assert points % orbit_size == 0
        orbit_size_histogram[orbit_size] = points // orbit_size
    assert sum(size * count for size, count in orbit_size_histogram.items()) == 1 << 27
    return orbit_size_histogram, len(subgroups), len(set(fixed_dimensions.values()))


def essential_support_dimension(state: int, dimension: int) -> int:
    vectors: list[int] = []
    for j, k in itertools.product(range(dimension), repeat=2):
        vectors.append(
            sum(
                ((state >> (i * dimension * dimension + j * dimension + k)) & 1) << i
                for i in range(dimension)
            )
        )
    for i, k in itertools.product(range(dimension), repeat=2):
        vectors.append(
            sum(
                ((state >> (i * dimension * dimension + j * dimension + k)) & 1) << j
                for j in range(dimension)
            )
        )
    for i, j in itertools.product(range(dimension), repeat=2):
        vectors.append(
            sum(
                ((state >> (i * dimension * dimension + j * dimension + k)) & 1) << k
                for k in range(dimension)
            )
        )
    return gf2_rank(vectors)


def full_support_gl2_histogram() -> Counter[int]:
    group = gl_group(2)
    actions = [tensor_columns(matrix) for matrix in group]
    unseen = set(range(1 << 8))
    histogram: Counter[int] = Counter()
    while unseen:
        seed = min(unseen)
        orbit = {apply_linear(action, seed) for action in actions}
        unseen.difference_update(orbit)
        if essential_support_dimension(seed, 2) == 2:
            histogram[len(orbit)] += 1
    assert sum(histogram.values()) == 50
    assert sum(size * count for size, count in histogram.items()) == 252
    return histogram


def gaussian_binomial(n: int, r: int) -> int:
    if r < 0 or r > n:
        return 0
    numerator = 1
    denominator = 1
    for index in range(r):
        numerator *= (1 << (n - index)) - 1
        denominator *= (1 << (r - index)) - 1
    assert numerator % denominator == 0
    return numerator // denominator


def string_histogram(counter: Counter[int]) -> dict[str, int]:
    return {str(key): counter[key] for key in sorted(counter)}


def require_equal(actual: object, expected: object, label: str) -> None:
    if actual != expected:
        raise AssertionError(f"{label}: actual={actual!r}, expected={expected!r}")


def verify_manifest() -> int:
    data = json.loads(MANIFEST.read_text(encoding="utf-8"))
    require_equal(data["schema"], "CodexAIGC.f2-2225-tensor-orbits.manifest.v1", "manifest schema")
    files = data["files"]
    checked = 0
    for name, record in files.items():
        if not name.startswith("CodexAIGC."):
            raise AssertionError(f"non-prefixed manifest entry: {name}")
        path = (HERE / name).resolve()
        if path.parent != HERE:
            raise AssertionError(f"manifest path escape: {name}")
        payload = path.read_bytes()
        require_equal(len(payload), record["bytes"], f"bytes {name}")
        require_equal(hashlib.sha256(payload).hexdigest(), record["sha256"], f"sha256 {name}")
        checked += 1
    actual_files = {
        path.name
        for path in HERE.iterdir()
        if path.is_file() and path.name != MANIFEST.name
    }
    require_equal(set(files), actual_files, "manifest file inventory")
    return checked


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true", help="read-only full verification, including manifest")
    parser.add_argument("--certificate-only", action="store_true", help="development check before manifest freeze")
    arguments = parser.parse_args()
    if not arguments.check_only and not arguments.certificate_only:
        parser.error("choose --check-only or --certificate-only")

    certificate = json.loads(CERTIFICATE.read_text(encoding="utf-8"))
    require_equal(certificate["schema"], "CodexAIGC.f2-2225-tensor-orbits.certificate.v1", "certificate schema")
    results = certificate["results"]

    # Structural degree audit, independent of the numerical census.
    weights = (2, 5)
    degree_three_words = [word for length in range(1, 4) for word in itertools.product(weights, repeat=length) if sum(word) == 3]
    degree_six_words = [word for length in range(1, 4) for word in itertools.product(weights, repeat=length) if sum(word) == 6]
    weight_five_translations = [word for length in range(2, 4) for word in itertools.product(weights, repeat=length) if sum(word) == 5]
    require_equal(degree_three_words, [], "degree-three words")
    require_equal(degree_six_words, [(2, 2, 2)], "degree-six word weights")
    require_equal(weight_five_translations, [], "weight-five decomposable translations")
    require_equal(results["structure"]["full_graded_automorphism_group"], "GL(3,F2)", "full group")
    require_equal(results["structure"]["square_zero_automatic"], True, "square-zero")

    burnside_rows = [burnside(dimension) for dimension in range(4)]
    gl3 = burnside_rows[3]
    require_equal(len(gl3["group"]), 168, "GL3 order")
    require_equal(gl3["order_histogram"], Counter({1: 1, 2: 21, 3: 56, 4: 42, 7: 48}), "element orders")
    require_equal(gl3["fixed_by_order"], {1: Counter({27: 1}), 2: Counter({14: 21}), 3: Counter({9: 56}), 4: Counter({7: 42}), 7: Counter({6: 48})}, "fixed dimensions by order")
    require_equal(gl3["fixed_sum"], 134598912, "Burnside fixed sum")
    require_equal(gl3["orbits"], 801184, "Burnside orbit count")

    independent_orbit_hist, subgroup_count, subgroup_fixed_dimension_count = independent_stabilizer_histogram(gl3["group"])
    require_equal(results["burnside"]["independent_subgroup_lattice_expected_count"], subgroup_count, "subgroup-lattice count")
    expected_orbit_hist = string_histogram(independent_orbit_hist)
    require_equal(results["enumeration"]["orbit_size_histogram"], expected_orbit_hist, "orbit-size histogram")
    expected_stabilizers = Counter({168 // size: count for size, count in independent_orbit_hist.items()})
    require_equal(results["enumeration"]["stabilizer_size_histogram"], string_histogram(expected_stabilizers), "stabilizer histogram")

    total_orbits = [row["orbits"] for row in burnside_rows]
    full_support_orbits = [total_orbits[0]] + [total_orbits[index] - total_orbits[index - 1] for index in range(1, 4)]
    require_equal(full_support_orbits, [1, 1, 50, 801132], "full-support orbit counts")

    full_support_states = [1]
    for dimension in range(1, 4):
        lower = sum(gaussian_binomial(dimension, support) * full_support_states[support] for support in range(dimension))
        full_support_states.append((1 << (dimension ** 3)) - lower)
    ambient_support_states = [gaussian_binomial(3, support) * full_support_states[support] for support in range(4)]
    require_equal(ambient_support_states, [1, 7, 1764, 134215956], "support state counts")

    gl2_full = full_support_gl2_histogram()
    support_cross: dict[str, dict[str, int]] = {
        "0": {"1": 1},
        "1": {"7": 1},
        "2": {str(7 * size): count for size, count in sorted(gl2_full.items())},
    }
    used: Counter[int] = Counter()
    for row in support_cross.values():
        for size, count in row.items():
            used[int(size)] += count
    support3 = independent_orbit_hist - used
    support_cross["3"] = string_histogram(support3)
    require_equal(results["enumeration"]["support_by_orbit_size"], support_cross, "support by orbit size")
    require_equal(results["enumeration"]["support_dimension_orbit_histogram"], {str(i): full_support_orbits[i] for i in range(4)}, "support orbit histogram")
    require_equal(results["enumeration"]["support_dimension_state_histogram"], {str(i): ambient_support_states[i] for i in range(4)}, "support state histogram")
    require_equal(results["enumeration"]["decomposable_orbits"], 52, "decomposable orbits")
    require_equal(results["enumeration"]["atomic_orbits"], 801132, "atomic orbits")

    invariant = results["enumeration"]["nonzero_global_fixed_tensor_code"]
    require_equal(invariant, 2656416, "invariant tensor code")
    require_equal([bit for bit in range(27) if (invariant >> bit) & 1], [5, 7, 11, 15, 19, 21], "invariant tensor bits")
    require_equal(essential_support_dimension(invariant, 3), 3, "invariant tensor support")
    for matrix in gl3["group"]:
        require_equal(apply_linear(tensor_columns(matrix), invariant), invariant, "global fixed tensor")

    factor = results["coproduct_factorization"]
    require_equal(factor["P_m_orbit_counts_m0_to_m3"], total_orbits, "P_m counts")
    require_equal(factor["full_support_core_orbit_counts_m0_to_m3"], full_support_orbits, "core counts")
    stabilization_pairs = [(m, c) for m in range(3) for c in range(1, 4 - m)]
    evaluations = sum(total_orbits[m] for m, _ in stabilization_pairs)
    multisource_pairs = [(m, c) for m, c in stabilization_pairs if total_orbits[m] > 1]
    require_equal(factor["positive_S_c_stabilization_maps_m_plus_c_le_3"], len(stabilization_pairs), "stabilization maps")
    require_equal(factor["stabilization_source_evaluations"], evaluations, "stabilization evaluations")
    require_equal(factor["multi_source_stabilization_maps"], len(multisource_pairs), "multi-source maps")
    require_equal(factor["multi_source_evaluations"], sum(total_orbits[m] for m, _ in multisource_pairs), "multi-source evaluations")
    require_equal(factor["cancellation_collisions"], 0, "cancellation collisions")
    require_equal(factor["ambiguous_atomic_multiset_orbits"], 0, "factorization ambiguity")

    digest = results["enumeration"]["orbit_record_stream_sha256"]
    if not re.fullmatch(r"[0-9a-f]{64}", digest):
        raise AssertionError("orbit-record digest is not lowercase SHA256")
    require_equal(results["enumeration"]["saved_orbit_representative_rows"], 0, "saved representative rows")
    require_equal(results["enumeration"]["queryable_representative_table_retained"], False, "representative table boundary")
    require_equal(
        results["enumeration"]["orbit_record_hashing_mode"],
        "incremental SHA256; each ascending-minimal-representative record is discarded after hashing",
        "record hashing mode",
    )
    require_equal(
        results["enumeration"]["representative_artifact_boundary"],
        "the digest binds the logical record stream but is not a representative lookup table",
        "representative artifact boundary",
    )

    manifest_entries = verify_manifest() if arguments.check_only else 0
    print("INDEPENDENT_CHECK PASS")
    print(f"GL3_ORDER 168 SUBGROUPS {subgroup_count} SUBGROUP_FIXED_DIMENSIONS {subgroup_fixed_dimension_count}")
    print(f"BURNSIDE_ORBITS {gl3['orbits']} FIXED_SUM {gl3['fixed_sum']}")
    print(f"ORBIT_SIZE_HISTOGRAM {json.dumps(expected_orbit_hist, sort_keys=True)}")
    print(f"SUPPORT_ORBITS {full_support_orbits}")
    print(f"MANIFEST_ENTRIES {manifest_entries}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
