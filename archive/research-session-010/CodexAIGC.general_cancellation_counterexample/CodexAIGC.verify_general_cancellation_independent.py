#!/usr/bin/env python3
"""Independent literal-word verifier for the frozen cancellation census.

This verifier does not import the primary implementation.  Its polynomials
are frozensets of literal noncommutative words, and it constructs the full
triangular group directly from all invertible block matrices and all shifts,
rather than closing elementary generators first.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path


HERE = Path(__file__).resolve().parent
PRIMARY = HERE / "CodexAIGC.general_cancellation_certificate.json"
OUTPUT = HERE / "CodexAIGC.general_cancellation_independent_certificate.json"
WEIGHTS = (1, 2, 3, 4, 5)
MAX_GENERATORS = 4
MAX_PARAMETER_BITS = 16
DEGREE_ONE_MAX_GENERATORS = 3
DEGREE_ONE_MAX_PARAMETER_BITS = 20
EXCLUDED = ((2, 2, 2, 5),)
NAMES = ("a", "b", "c", "e")

Word = tuple[int, ...]
Poly = frozenset[Word]
State = tuple[Poly, ...]
Auto = tuple[Poly, ...]


def pkey(profile: tuple[int, ...]) -> str:
    return "(" + ",".join(map(str, profile)) + ")"


def json_normalize(value: object) -> object:
    """Normalize exactly as a JSON write/read round trip would."""

    return json.loads(json.dumps(value, ensure_ascii=False))


def canonical_json_bytes(value: object) -> bytes:
    """Return canonical UTF-8 JSON bytes, stable after JSON round trips."""

    normalized = json_normalize(value)
    raw = json.dumps(
        normalized,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
    ).encode("utf-8")
    assert json.loads(raw.decode("utf-8")) == normalized
    return raw


def canon_hash(value: object) -> str:
    raw = canonical_json_bytes(value)
    assert raw == canonical_json_bytes(json.loads(raw.decode("utf-8")))
    return hashlib.sha256(raw).hexdigest()


def verify_primary_hashes(primary: dict[str, object]) -> None:
    assert canon_hash(primary["comparison_payload"]) == primary["comparison_payload_sha256"]
    mathematical_payload = dict(primary)
    claimed = mathematical_payload.pop("mathematical_payload_sha256")
    assert canon_hash(mathematical_payload) == claimed


def xor(left: Poly, right: Poly) -> Poly:
    return left.symmetric_difference(right)


def rank_columns(columns: tuple[int, ...], rows: int) -> int:
    span = {0}
    for column in columns:
        span |= {x ^ column for x in tuple(span)}
    return (len(span).bit_length() - 1) if len(span) == (1 << rows) else -1


@lru_cache(maxsize=None)
def gl_matrices(rank: int) -> tuple[tuple[int, ...], ...]:
    if rank == 0:
        return ((),)
    return tuple(
        columns
        for columns in itertools.product(range(1 << rank), repeat=rank)
        if rank_columns(tuple(columns), rank) == rank
    )


def parameter_bits_only(profile: tuple[int, ...]) -> int:
    if not profile:
        return 0
    counts = Counter(profile)
    dims = [1] + [0] * (max(profile) + 1)
    for degree in range(1, len(dims)):
        dims[degree] = sum(counts[w] * dims[degree - w] for w in counts if w <= degree)
    return sum(dims[w + 1] for w in profile)


class LiteralModel:
    def __init__(self, profile: tuple[int, ...]):
        self.profile = tuple(profile)
        self.n = len(profile)
        self._words: dict[int, tuple[Word, ...]] = {0: ((),)}
        maximum = max(profile) + 2 if profile else 2
        self.bases = {d: self.words(d) for d in range(maximum + 1)}
        self.index = {d: {word: i for i, word in enumerate(words)} for d, words in self.bases.items()}
        self.image_bases = tuple(self.bases[w + 1] for w in profile)
        self.parameter_bits = sum(map(len, self.image_bases))
        self.identity: Auto = tuple(frozenset({(g,)}) for g in range(self.n))
        self.group = self.full_group()
        self.group_index = {auto: i for i, auto in enumerate(self.group)}
        # Zero-parameter profiles have one differential and a trivial action;
        # avoiding a quadratic inverse scan matters for GL_4(F2), of order 20160.
        self.inverses = self.inverse_table() if self.parameter_bits else ()
        self.elementary_count = self.count_elementary()

    def words(self, degree: int) -> tuple[Word, ...]:
        if degree < 0:
            return ()
        if degree not in self._words:
            result: list[Word] = []
            for g, weight in enumerate(self.profile):
                if weight <= degree:
                    for tail in self.words(degree - weight):
                        result.append((g,) + tail)
            self._words[degree] = tuple(result)
        return self._words[degree]

    def word_degree(self, word: Word) -> int:
        return sum(self.profile[g] for g in word)

    def add_many(self, values) -> Poly:
        out: set[Word] = set()
        for value in values:
            out.symmetric_difference_update(value)
        return frozenset(out)

    def multiply(self, left: Poly, right: Poly) -> Poly:
        out: set[Word] = set()
        for a in left:
            for b in right:
                word = a + b
                if word in out:
                    out.remove(word)
                else:
                    out.add(word)
        return frozenset(out)

    def substitute_word(self, word: Word, auto: Auto) -> Poly:
        out: Poly = frozenset({()})
        for g in word:
            out = self.multiply(out, auto[g])
        return out

    def substitute(self, polynomial: Poly, auto: Auto) -> Poly:
        return self.add_many(self.substitute_word(word, auto) for word in polynomial)

    def compose(self, outer: Auto, inner: Auto) -> Auto:
        return tuple(self.substitute(polynomial, outer) for polynomial in inner)

    def derivative_word(self, word: Word, state: State) -> Poly:
        terms: list[Poly] = []
        for position, g in enumerate(word):
            terms.append(frozenset(word[:position] + replacement + word[position + 1 :] for replacement in state[g]))
        return self.add_many(terms)

    def derivative(self, polynomial: Poly, state: State) -> Poly:
        return self.add_many(self.derivative_word(word, state) for word in polynomial)

    def square_zero(self, state: State) -> bool:
        return all(not self.derivative(image, state) for image in state)

    def decode(self, code: int) -> State:
        result = []
        offset = 0
        for basis in self.image_bases:
            result.append(frozenset(word for j, word in enumerate(basis) if (code >> (offset + j)) & 1))
            offset += len(basis)
        return tuple(result)

    def encode(self, state: State) -> int:
        code, offset = 0, 0
        for polynomial, basis in zip(state, self.image_bases):
            for j, word in enumerate(basis):
                if word in polynomial:
                    code |= 1 << (offset + j)
            assert polynomial <= set(basis)
            offset += len(basis)
        return code

    def polynomial_mask(self, polynomial: Poly, basis: tuple[Word, ...]) -> int:
        return sum(1 << j for j, word in enumerate(basis) if word in polynomial)

    def word_text(self, word: Word) -> str:
        return "".join(NAMES[g] for g in word) or "1"

    def polynomial_text(self, polynomial: Poly, basis: tuple[Word, ...]) -> str:
        if not polynomial:
            return "0"
        return " + ".join(self.word_text(word) for word in basis if word in polynomial)

    def state_record(self, code: int) -> dict[str, object]:
        state = self.decode(code)
        return {
            "state": code,
            "image_masks": [
                self.polynomial_mask(polynomial, basis)
                for polynomial, basis in zip(state, self.image_bases)
            ],
            "differential": {
                NAMES[g]: self.polynomial_text(polynomial, self.image_bases[g])
                for g, polynomial in enumerate(state)
            },
        }

    def full_group(self) -> tuple[Auto, ...]:
        if not self.profile:
            return ((),)
        blocks = []
        for weight in sorted(set(self.profile)):
            generators = tuple(i for i, w in enumerate(self.profile) if w == weight)
            decomposable = tuple(word for word in self.bases[weight] if len(word) >= 2)
            options = []
            for matrix in gl_matrices(len(generators)):
                for shift in range(1 << (len(generators) * len(decomposable))):
                    images = []
                    for column, _g in enumerate(generators):
                        words = {
                            (target,)
                            for row, target in enumerate(generators)
                            if (matrix[column] >> row) & 1
                        }
                        for j, word in enumerate(decomposable):
                            if (shift >> (column * len(decomposable) + j)) & 1:
                                words.add(word)
                        images.append(frozenset(words))
                    options.append(tuple(images))
            blocks.append((generators, tuple(options)))
        result = []
        for choices in itertools.product(*(options for _generators, options in blocks)):
            images: list[Poly] = [frozenset()] * self.n
            for (generators, _options), selected in zip(blocks, choices):
                for g, polynomial in zip(generators, selected):
                    images[g] = polynomial
            result.append(tuple(images))
        result = sorted(set(result), key=self.auto_sort_key)
        formula = 1
        counts = Counter(self.profile)
        for weight, count in counts.items():
            formula *= len(gl_matrices(count)) * (1 << (count * (len(self.bases[weight]) - count)))
        assert len(result) == formula
        return tuple(result)

    def auto_sort_key(self, auto: Auto):
        return tuple(tuple(sorted(poly)) for poly in auto)

    def inverse_table(self) -> tuple[int, ...]:
        result = []
        for auto in self.group:
            matches = [j for j, candidate in enumerate(self.group) if self.compose(auto, candidate) == self.identity]
            assert len(matches) == 1
            assert self.compose(self.group[matches[0]], auto) == self.identity
            result.append(matches[0])
        return tuple(result)

    def transform(self, state: State, group_index: int) -> State:
        auto = self.group[group_index]
        inverse = self.group[self.inverses[group_index]]
        return tuple(self.substitute(self.derivative(inverse[g], state), auto) for g in range(self.n))

    def count_elementary(self) -> int:
        result = 0
        counts = Counter(self.profile)
        for weight, count in counts.items():
            result += count * (count - 1)
            result += count * (len(self.bases[weight]) - count)
        return result


@dataclass
class Census:
    model: LiteralModel
    valid_codes: tuple[int, ...]
    reps: tuple[int, ...]
    canonical: dict[int, int]
    members: dict[int, tuple[int, ...]]
    signatures: dict[int, set[tuple[str, ...]]] | None = None
    decomposable: set[int] | None = None
    decompositions: dict[int, list[dict[str, object]]] | None = None


def compute(profile: tuple[int, ...]) -> Census:
    model = LiteralModel(profile)
    valid_codes = tuple(code for code in range(1 << model.parameter_bits) if model.square_zero(model.decode(code)))
    valid = set(valid_codes)
    unseen = set(valid_codes)
    canonical: dict[int, int] = {}
    members: dict[int, tuple[int, ...]] = {}
    while unseen:
        seed = min(unseen)
        if not model.parameter_bits:
            orbit = {seed}
        else:
            state = model.decode(seed)
            orbit = {model.encode(model.transform(state, gi)) for gi in range(len(model.group))}
        assert seed in orbit and orbit <= valid
        rep = min(orbit)
        members[rep] = tuple(sorted(orbit))
        for code in orbit:
            canonical[code] = rep
        unseen.difference_update(orbit)
    return Census(model, valid_codes, tuple(sorted(members)), canonical, members)


def selected_profiles() -> tuple[tuple[int, ...], ...]:
    result = {()}
    for size in range(1, MAX_GENERATORS + 1):
        for profile in itertools.combinations_with_replacement((2, 3, 4, 5), size):
            if parameter_bits_only(profile) <= MAX_PARAMETER_BITS:
                result.add(profile)
    for size in range(1, DEGREE_ONE_MAX_GENERATORS + 1):
        for tail in itertools.combinations_with_replacement((2, 3, 4, 5), size - 1):
            profile = (1,) + tail
            if parameter_bits_only(profile) <= DEGREE_ONE_MAX_PARAMETER_BITS:
                result.add(profile)
    return tuple(sorted(result, key=lambda p: (len(p), p)))


def splits(profile: tuple[int, ...]):
    result = set()
    for size in range(1, len(profile)):
        for chosen_tuple in itertools.combinations(range(len(profile)), size):
            chosen = set(chosen_tuple)
            left = tuple(profile[i] for i in range(len(profile)) if i in chosen)
            right = tuple(profile[i] for i in range(len(profile)) if i not in chosen)
            result.add(tuple(sorted((left, right))))
    return tuple(sorted(result))


def coordinate_map(source: tuple[int, ...], target: tuple[int, ...], used: Counter[int]) -> tuple[int, ...]:
    positions = {w: [i for i, x in enumerate(target) if x == w] for w in set(target)}
    local: Counter[int] = Counter()
    mapping = []
    for weight in source:
        mapping.append(positions[weight][used[weight] + local[weight]])
        local[weight] += 1
    used.update(local)
    return tuple(mapping)


def block(left: Census, lcode: int, right: Census, rcode: int, target: Census) -> int:
    used: Counter[int] = Counter()
    lm = coordinate_map(left.model.profile, target.model.profile, used)
    rm = coordinate_map(right.model.profile, target.model.profile, used)
    images: list[set[Word]] = [set() for _ in target.model.profile]
    for source, code, mapping in ((left, lcode, lm), (right, rcode, rm)):
        state = source.model.decode(code)
        for g, polynomial in enumerate(state):
            images[mapping[g]] = {tuple(mapping[x] for x in word) for word in polynomial}
    result = target.model.encode(tuple(frozenset(poly) for poly in images))
    assert result in target.canonical
    return result


def factorize(censuses: dict[tuple[int, ...], Census]) -> None:
    for profile in sorted(censuses, key=lambda p: (len(p), p)):
        census = censuses[profile]
        alternatives: dict[int, set[tuple[str, ...]]] = defaultdict(set)
        decomposable: set[int] = set()
        witnesses: dict[int, list[dict[str, object]]] = defaultdict(list)
        for lp, rp in splits(profile):
            left, right = censuses[lp], censuses[rp]
            for li, lc in enumerate(left.reps):
                for ri, rc in enumerate(right.reps):
                    if lp == rp and ri < li:
                        continue
                    block_code = block(left, lc, right, rc, census)
                    target_rep = census.canonical[block_code]
                    decomposable.add(target_rep)
                    witnesses[target_rep].append({
                        "split": [pkey(lp), pkey(rp)],
                        "left_representative": lc,
                        "right_representative": rc,
                        "block_state": block_code,
                    })
                    for a in left.signatures[lc]:
                        for b in right.signatures[rc]:
                            alternatives[target_rep].add(tuple(sorted(a + b)))
        signatures = {}
        for index, rep in enumerate(census.reps):
            if not profile:
                signatures[rep] = {()}
            else:
                signatures[rep] = alternatives.get(rep, {(f"Atom{pkey(profile)}[{index}]",)})
        census.signatures = signatures
        census.decomposable = decomposable
        census.decompositions = witnesses


def orbit_records(census: Census) -> list[dict[str, object]]:
    records = []
    for index, rep in enumerate(census.reps):
        record = census.model.state_record(rep)
        record.update({
            "orbit_index": index,
            "orbit_size": len(census.members[rep]),
            "stabilizer_size": len(census.model.group) // len(census.members[rep]),
            "atomic_signatures": [list(x) for x in sorted(census.signatures[rep])],
            "decomposition_witnesses": census.decompositions.get(rep, []),
        })
        records.append(record)
    return records


def cancellation(censuses: dict[tuple[int, ...], Census]) -> dict[str, object]:
    map_rows: list[dict[str, object]] = []
    maps = evaluations = collisions = 0
    for target_profile in sorted(censuses, key=lambda p: (len(p), p)):
        if len(target_profile) < 2:
            continue
        oriented = set()
        for left, right in splits(target_profile):
            oriented.add((left, right))
            oriented.add((right, left))
        target = censuses[target_profile]
        for varying_profile, common_profile in sorted(oriented):
            varying, common = censuses[varying_profile], censuses[common_profile]
            for common_rep in common.reps:
                fibers: dict[int, int] = {}
                local_collision = False
                maps += 1
                for varying_rep in varying.reps:
                    target_rep = target.canonical[block(varying, varying_rep, common, common_rep, target)]
                    evaluations += 1
                    if target_rep in fibers and fibers[target_rep] != varying_rep:
                        collisions += 1
                        local_collision = True
                    fibers[target_rep] = varying_rep
                map_rows.append({
                    "target_profile": pkey(target_profile),
                    "varying_profile": pkey(varying_profile),
                    "common_profile": pkey(common_profile),
                    "common_representative": common_rep,
                    "domain_orbits": len(varying.reps),
                    "image_orbits": len(fibers),
                    "injective": not local_collision,
                })
    return {
        "stabilization_maps": maps,
        "source_class_evaluations": evaluations,
        "counterexample_count": collisions,
        "maps": map_rows,
    }


def build_comparison() -> tuple[
    dict[str, object],
    dict[str, list[dict[str, object]]],
    list[dict[str, object]],
]:
    selected = selected_profiles()
    all_excluded = tuple(
        p
        for size in range(1, MAX_GENERATORS + 1)
        for p in itertools.combinations_with_replacement((2, 3, 4, 5), size)
        if parameter_bits_only(p) > MAX_PARAMETER_BITS
    )
    assert all_excluded == EXCLUDED
    censuses = {}
    for profile in selected:
        censuses[profile] = compute(profile)
        print("literal", pkey(profile), len(censuses[profile].valid_codes), len(censuses[profile].reps))
    factorize(censuses)
    cancel = cancellation(censuses)
    records = {}
    total_decomp = total_atoms = total_ambiguities = 0
    for profile in selected:
        census = censuses[profile]
        valid_hash = hashlib.sha256(",".join(map(str, census.valid_codes)).encode("ascii")).hexdigest()
        decomposable = len(census.decomposable)
        atomic = len(census.reps) - decomposable
        ambiguities = sum(len(census.signatures[rep]) > 1 for rep in census.reps)
        if profile:
            total_decomp += decomposable
            total_atoms += atomic
            total_ambiguities += ambiguities
        records[pkey(profile)] = {
            "parameter_bits": census.model.parameter_bits,
            "raw_derivations": 1 << census.model.parameter_bits,
            "square_zero_differentials": len(census.valid_codes),
            "square_zero_list_sha256": valid_hash,
            "elementary_automorphisms": census.model.elementary_count,
            "generated_group_order": len(census.model.group),
            "strict_orbits": len(census.reps),
            "orbit_size_histogram": dict(sorted(Counter(len(x) for x in census.members.values()).items())),
            "decomposable_orbits": decomposable,
            "atomic_orbits": atomic,
            "ambiguous_atomic_factorization_orbits": ambiguities,
        }
    totals = {
        "profiles_including_unit": len(selected),
        "nonempty_profiles": len(selected) - 1,
        "raw_derivations": sum(1 << censuses[p].model.parameter_bits for p in selected if p),
        "square_zero_differentials": sum(len(censuses[p].valid_codes) for p in selected if p),
        "strict_orbits": sum(len(censuses[p].reps) for p in selected if p),
    }
    comparison = {
        "field": "F2",
        "profile_strata": [
            {
                "name": "positive-weight frontier",
                "weights": [2, 3, 4, 5],
                "maximum_generators": MAX_GENERATORS,
                "maximum_parameter_bits": MAX_PARAMETER_BITS,
            },
            {
                "name": "one-degree-one frontier",
                "degree_one_generators": 1,
                "other_weights": [2, 3, 4, 5],
                "maximum_generators": DEGREE_ONE_MAX_GENERATORS,
                "maximum_parameter_bits": DEGREE_ONE_MAX_PARAMETER_BITS,
            },
        ],
        "excluded_profiles": [pkey(p) for p in EXCLUDED],
        "profiles": records,
        "totals": totals,
        "factorization": {
            "ambiguous_atomic_factorization_orbits": total_ambiguities,
            "decomposable_orbits": total_decomp,
            "atomic_orbits": total_atoms,
        },
        "cancellation": {
            "stabilization_maps": cancel["stabilization_maps"],
            "source_class_evaluations": cancel["source_class_evaluations"],
            "counterexample_count": cancel["counterexample_count"],
        },
    }
    full_orbit_records = {pkey(profile): orbit_records(censuses[profile]) for profile in selected}
    return comparison, full_orbit_records, cancel["maps"]


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    primary = json.loads(PRIMARY.read_text(encoding="utf-8"))
    verify_primary_hashes(primary)
    comparison, independent_orbit_records, independent_map_rows = build_comparison()
    digest = canon_hash(comparison)
    assert canonical_json_bytes(comparison) == canonical_json_bytes(primary["comparison_payload"])
    assert digest == primary["comparison_payload_sha256"]
    primary_orbit_records = {
        key: row["orbit_records"]
        for key, row in primary["profiles"].items()
    }
    assert canonical_json_bytes(independent_orbit_records) == canonical_json_bytes(primary_orbit_records)
    assert canonical_json_bytes(independent_map_rows) == canonical_json_bytes(primary["cancellation"]["maps"])
    assert primary["cancellation"]["counterexample_count"] == 0
    assert primary["cancellation"]["counterexamples"] == []
    nonempty_orbit_records = sum(
        len(records) for key, records in independent_orbit_records.items() if key != "()"
    )
    decomposition_witness_rows = sum(
        len(record["decomposition_witnesses"])
        for records in independent_orbit_records.values()
        for record in records
    )
    output = {
        "status": "PASS",
        "implementation": "literal frozenset words; direct full triangular group enumeration",
        "does_not_import_primary": True,
        "verification_scope": {
            "verified_fields": [
                "round-trip-stable comparison and primary mathematical payload hashes",
                "complete comparison_payload",
                "all profiles[*].orbit_records, including atomic signatures and decomposition witnesses",
                "all cancellation.maps rows and the empty counterexamples list",
            ],
            "not_verified_fields": [
                "manifest file hashes and Markdown rendering/path QA (external artifact QA)",
                "counterexample isomorphism paths for a nonzero-collision census (vacuous here)",
            ],
        },
        "comparison_payload_sha256": digest,
        "primary_mathematical_payload_sha256": primary["mathematical_payload_sha256"],
        "full_orbit_records_sha256": canon_hash(independent_orbit_records),
        "cancellation_map_rows_sha256": canon_hash(independent_map_rows),
        "verified_nonempty_orbit_records": nonempty_orbit_records,
        "verified_decomposition_witness_rows": decomposition_witness_rows,
        "verified_cancellation_map_rows": len(independent_map_rows),
        "totals": comparison["totals"],
        "factorization": comparison["factorization"],
        "cancellation": comparison["cancellation"],
    }
    if args.check_only:
        frozen = json.loads(OUTPUT.read_text(encoding="utf-8"))
        assert canonical_json_bytes(frozen) == canonical_json_bytes(output)
        print("INDEPENDENT_CERTIFICATE_MATCH PASS")
    else:
        normalized = json_normalize(output)
        OUTPUT.write_text(json.dumps(normalized, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(output, ensure_ascii=False, sort_keys=True))
    print("PASS")


if __name__ == "__main__":
    main()
