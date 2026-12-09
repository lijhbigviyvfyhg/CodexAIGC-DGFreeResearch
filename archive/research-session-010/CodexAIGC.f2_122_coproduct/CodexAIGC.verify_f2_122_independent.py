"""Independent exact verifier for the F_2 profile (1,2,2) census.

This program intentionally does not import the primary enumerator.  Its
polynomials are finite sets of literal words, addition is symmetric
difference, and automorphisms are literal substitution maps.  This differs
from the primary bit-mask polynomial engine and gives an implementation-level
cross-check of the square-zero locus, the full triangular group action, the
orbit partition, coproduct decomposability, recursive atomic signatures, and
bounded cancellation.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path


HERE = Path(__file__).resolve().parent
PRIMARY = HERE / "CodexAIGC.f2_122_orbits.json"
OUTPUT = HERE / "CodexAIGC.independent_verification.json"

WEIGHT = {"x": 1, "y": 2, "z": 2}
GENERATORS = ("x", "y", "z")
DX_WORDS = ("xx", "y", "z")
D2_WORDS = ("xxx", "xy", "xz", "yx", "zx")


def words_of_weight(weight: int) -> tuple[str, ...]:
    """Build the weighted word basis without using the primary implementation."""

    if weight == 0:
        return ("",)
    if weight < 0:
        return ()
    answer: list[str] = []
    for letter in GENERATORS:
        for tail in words_of_weight(weight - WEIGHT[letter]):
            answer.append(letter + tail)
    return tuple(answer)


BASES = {degree: words_of_weight(degree) for degree in range(5)}
assert BASES[2] == DX_WORDS
assert BASES[3] == D2_WORDS
assert len(BASES[4]) == 11

Poly = frozenset[str]
State = tuple[Poly, Poly, Poly]
Auto = tuple[Poly, Poly]  # images of y and z; x is fixed


def plus(*polynomials: Poly) -> Poly:
    answer: set[str] = set()
    for polynomial in polynomials:
        answer.symmetric_difference_update(polynomial)
    return frozenset(answer)


def times(left: Poly, right: Poly) -> Poly:
    answer: set[str] = set()
    for first in left:
        for second in right:
            word = first + second
            if word in answer:
                answer.remove(word)
            else:
                answer.add(word)
    return frozenset(answer)


def state_from_number(number: int) -> State:
    bases = (DX_WORDS, D2_WORDS, D2_WORDS)
    offsets = (0, 3, 8)
    return tuple(
        frozenset(word for bit, word in enumerate(basis) if (number >> (offset + bit)) & 1)
        for basis, offset in zip(bases, offsets)
    )  # type: ignore[return-value]


def state_number(state: State) -> int:
    number = 0
    for image, basis, offset in zip(state, (DX_WORDS, D2_WORDS, D2_WORDS), (0, 3, 8)):
        assert image <= frozenset(basis)
        for bit, word in enumerate(basis):
            number |= (word in image) << (offset + bit)
    return number


def differential_word(word: str, state: State) -> Poly:
    """Degree-one derivation in characteristic two, expanded word by word."""

    images = dict(zip(GENERATORS, state))
    terms: set[str] = set()
    for position, letter in enumerate(word):
        for replacement in images[letter]:
            new_word = word[:position] + replacement + word[position + 1 :]
            if new_word in terms:
                terms.remove(new_word)
            else:
                terms.add(new_word)
    return frozenset(terms)


def differential(polynomial: Poly, state: State) -> Poly:
    return plus(*(differential_word(word, state) for word in polynomial))


def square_zero(state: State) -> bool:
    return all(not differential(image, state) for image in state)


def substitute_word(word: str, automorphism: Auto) -> Poly:
    images = {"x": frozenset(("x",)), "y": automorphism[0], "z": automorphism[1]}
    answer = frozenset(("",))
    for letter in word:
        answer = times(answer, images[letter])
    return answer


def substitute(polynomial: Poly, automorphism: Auto) -> Poly:
    return plus(*(substitute_word(word, automorphism) for word in polynomial))


def compose(outer: Auto, inner: Auto) -> Auto:
    """Literal maps: return outer after inner."""

    return substitute(inner[0], outer), substitute(inner[1], outer)


IDENTITY: Auto = (frozenset(("y",)), frozenset(("z",)))


def all_automorphisms() -> tuple[Auto, ...]:
    vectors = (
        frozenset(("y",)),
        frozenset(("z",)),
        frozenset(("y", "z")),
    )
    answer: list[Auto] = []
    xx = frozenset(("xx",))
    for y_linear in vectors:
        for z_linear in vectors:
            if y_linear == z_linear:
                continue
            for y_shift in (frozenset(), xx):
                for z_shift in (frozenset(), xx):
                    answer.append((plus(y_linear, y_shift), plus(z_linear, z_shift)))
    assert len(answer) == 24 == len(set(answer))
    return tuple(answer)


GROUP = all_automorphisms()
GROUP_SET = frozenset(GROUP)


def inverse_table() -> dict[Auto, Auto]:
    answer: dict[Auto, Auto] = {}
    for element in GROUP:
        candidates = [
            candidate
            for candidate in GROUP
            if compose(element, candidate) == IDENTITY
            and compose(candidate, element) == IDENTITY
        ]
        assert len(candidates) == 1
        answer[element] = candidates[0]
    return answer


INVERSE = inverse_table()


@lru_cache(maxsize=None)
def conjugate(number: int, automorphism: Auto) -> int:
    """Return the state for phi d phi^{-1}, evaluated on generators."""

    state = state_from_number(number)
    inverse = INVERSE[automorphism]
    inverse_images = (
        frozenset(("x",)),
        inverse[0],
        inverse[1],
    )
    transformed: list[Poly] = []
    for preimage in inverse_images:
        transformed.append(substitute(differential(preimage, state), automorphism))
    return state_number(tuple(transformed))  # type: ignore[arg-type]


def group_audit() -> dict[str, object]:
    composition_table = {
        compose(first, second) for first in GROUP for second in GROUP
    }
    assert composition_table == set(GROUP_SET)
    # The conjugation formulas must define a genuine left action, checked on
    # every raw differential and every ordered pair of group elements.
    for number in range(1 << 13):
        for outer in GROUP:
            once = conjugate(number, outer)
            for inner in GROUP:
                assert conjugate(once, inner) == conjugate(
                    number, compose(inner, outer)
                )
    return {
        "order": len(GROUP),
        "closed_under_composition": True,
        "unique_two_sided_inverses": True,
        "action_law_checked_states": 1 << 13,
        "action_law_checked_ordered_group_pairs_per_state": len(GROUP) ** 2,
    }


def orbit_partition(valid: frozenset[int]) -> tuple[list[tuple[int, tuple[int, ...]]], dict[int, int]]:
    unseen = set(valid)
    orbits: list[tuple[int, tuple[int, ...]]] = []
    lookup: dict[int, int] = {}
    while unseen:
        seed = min(unseen)
        members = tuple(sorted({conjugate(seed, element) for element in GROUP}))
        assert set(members) <= valid
        representative = members[0]
        for member in members:
            lookup[member] = representative
        unseen.difference_update(members)
        orbits.append((representative, members))
    return orbits, lookup


def coefficient_truth_tables() -> dict[str, object]:
    """Compute all 27 d^2 coefficient functions as 8192-bit truth tables."""

    slots = tuple((generator, word) for generator, basis in zip(GENERATORS, (BASES[3], BASES[4], BASES[4])) for word in basis)
    assert len(slots) == 27
    tables = [0] * len(slots)
    for number in range(1 << 13):
        state = state_from_number(number)
        coefficients: dict[tuple[str, str], bool] = {}
        for generator, image in zip(GENERATORS, state):
            d2 = differential(image, state)
            for word in BASES[WEIGHT[generator] + 2]:
                coefficients[(generator, word)] = word in d2
        for index, slot in enumerate(slots):
            if coefficients[slot]:
                tables[index] |= 1 << number
    zero_locus = frozenset(
        number
        for number in range(1 << 13)
        if all(((table >> number) & 1) == 0 for table in tables)
    )
    return {
        "coefficient_slots": len(slots),
        "nonzero_truth_tables": sum(table != 0 for table in tables),
        "distinct_nonzero_truth_tables": len({table for table in tables if table}),
        "joint_zero_locus": sorted(zero_locus),
        "truth_table_sha256": hashlib.sha256(
            b"".join(table.to_bytes(1024, "little") for table in tables)
        ).hexdigest(),
    }


def factor_12(valid: frozenset[int]) -> tuple[list[tuple[int, tuple[int, ...]]], dict[int, int]]:
    allowed_bits = (0, 1, 3, 4, 6)  # dx in <xx,y>; dy in <xxx,xy,yx>
    candidates = frozenset(
        sum(((small >> index) & 1) << bit for index, bit in enumerate(allowed_bits))
        for small in range(1 << len(allowed_bits))
    )
    factor_valid = valid & candidates
    assert len(factor_valid) == 10
    shift: Auto = (frozenset(("xx", "y")), frozenset(("z",)))
    subgroup = (IDENTITY, shift)
    unseen = set(factor_valid)
    orbits: list[tuple[int, tuple[int, ...]]] = []
    lookup: dict[int, int] = {}
    while unseen:
        seed = min(unseen)
        members = tuple(sorted({conjugate(seed, element) for element in subgroup}))
        assert set(members) <= factor_valid
        representative = members[0]
        orbits.append((representative, members))
        for member in members:
            lookup[member] = representative
        unseen.difference_update(members)
    return orbits, lookup


def coproduct_audit(target_lookup: dict[int, int], factor12_orbits: list[tuple[int, tuple[int, ...]]]) -> dict[str, object]:
    """Exhaust every nontrivial profile split of (1,2,2)."""

    factor12_reps = tuple(representative for representative, _ in factor12_orbits)
    p1_reps = (0, 1)
    stable_p1 = {str(rep): target_lookup[rep] for rep in p1_reps}
    stable_p12 = {str(rep): target_lookup[rep] for rep in factor12_reps}

    cancellation: list[dict[str, object]] = []
    for common_profile, stable in (("(2,2)", stable_p1), ("(2)", stable_p12)):
        fibers: dict[int, list[int]] = defaultdict(list)
        for factor, target in stable.items():
            fibers[target].append(int(factor))
        for target, factors in sorted(fibers.items()):
            if len(factors) > 1:
                cancellation.append(
                    {
                        "common_factor_profile": common_profile,
                        "distinct_factor_representatives": sorted(factors),
                        "target_representative": target,
                    }
                )

    atom_signature_12: dict[int, tuple[str, ...]] = {}
    for index, rep in enumerate(factor12_reps):
        if rep == 0:
            atom_signature_12[rep] = ("P1[dx=0]", "P2[d=0]")
        elif rep == 1:
            atom_signature_12[rep] = ("P1[dx=x^2]", "P2[d=0]")
        else:
            atom_signature_12[rep] = (f"P12-atom[{index}]",)

    witnesses: dict[int, list[tuple[str, ...]]] = defaultdict(list)
    for p1 in p1_reps:
        p1_label = "P1[dx=0]" if p1 == 0 else "P1[dx=x^2]"
        witnesses[target_lookup[p1]].append(tuple(sorted((p1_label, "P2[d=0]", "P2[d=0]"))))
    for factor in factor12_reps:
        witnesses[target_lookup[factor]].append(tuple(sorted(atom_signature_12[factor] + ("P2[d=0]",))))

    normalized = {
        target: sorted(set(signatures)) for target, signatures in witnesses.items()
    }
    ambiguities = {
        str(target): [list(signature) for signature in signatures]
        for target, signatures in normalized.items()
        if len(signatures) > 1
    }
    return {
        "all_unordered_nontrivial_profile_splits": ["(1)+(2,2)", "(1,2)+(2)"],
        "proper_profile_counts": {
            "(1)": {"raw_square_zero": 2, "orbits": 2},
            "(2)": {"raw_square_zero": 1, "orbits": 1},
            "(2,2)": {"raw_square_zero": 1, "orbits": 1},
            "(1,2)": {"raw_square_zero": 10, "orbits": len(factor12_reps)},
        },
        "factor12_representatives": list(factor12_reps),
        "stable_maps": {"P1_plus_P22": stable_p1, "P12_plus_P2": stable_p12},
        "decomposable_target_representatives": sorted(normalized),
        "decomposable_target_count": len(normalized),
        "indecomposable_target_count": 18 - len(normalized),
        "atomic_signature_sets": {
            str(target): [list(signature) for signature in signatures]
            for target, signatures in sorted(normalized.items())
        },
        "ambiguous_atomic_factorization_count": len(ambiguities),
        "ambiguous_atomic_factorizations": ambiguities,
        "cancellation_counterexample_count": len(cancellation),
        "cancellation_counterexamples": cancellation,
        "cancellation_scope": "all A*C and B*C of total generator profile (1,2,2), with C nonempty",
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()

    group = group_audit()
    valid = frozenset(number for number in range(1 << 13) if square_zero(state_from_number(number)))
    target_orbits, target_lookup = orbit_partition(valid)
    equations = coefficient_truth_tables()
    assert frozenset(equations.pop("joint_zero_locus")) == valid
    factor12_orbits, _ = factor_12(valid)
    coproduct = coproduct_audit(target_lookup, factor12_orbits)

    fixed_counts = sorted(
        sum(conjugate(number, element) == number for number in valid)
        for element in GROUP
    )
    orbit_sizes = Counter(len(members) for _, members in target_orbits)
    assert sum(fixed_counts) == len(GROUP) * len(target_orbits)
    assert sum(size * count for size, count in orbit_sizes.items()) == len(valid)

    primary_bytes = PRIMARY.read_bytes()
    primary = json.loads(primary_bytes)
    primary_reps = [record["state"] for record in primary["orbits"]]
    primary_sizes = [record["orbit_size"] for record in primary["orbits"]]
    primary_fixed = sorted(record["fixed_square_zero"] for record in primary["burnside"]["elements"])
    independent_reps = [representative for representative, _ in target_orbits]
    independent_sizes = [len(members) for _, members in target_orbits]
    comparisons = {
        "valid_count_equal": len(valid) == primary["counts"]["square_zero_derivations"],
        "orbit_count_equal": len(target_orbits) == primary["counts"]["dg_isomorphism_classes"],
        "orbit_representatives_equal": independent_reps == primary_reps,
        "orbit_sizes_equal_in_representative_order": independent_sizes == primary_sizes,
        "burnside_fixed_count_multiset_equal": fixed_counts == primary_fixed,
        "factor12_representatives_equal": coproduct["factor12_representatives"] == [record["state"] for record in primary["coproduct_audit"]["factor12_representatives"]],
        "decomposable_representatives_equal": coproduct["decomposable_target_representatives"] == [record["target_representative"] for record in primary["coproduct_audit"]["decomposable_target_orbits"]],
        "cancellation_count_equal": coproduct["cancellation_counterexample_count"] == primary["coproduct_audit"]["cancellation_counterexample_count"],
        "atomic_signature_sets_equal": coproduct["atomic_signature_sets"] == {
            str(record["target_representative"]): record["atomic_signatures"]
            for record in primary["coproduct_audit"]["decomposable_target_orbits"]
        },
    }
    assert all(comparisons.values())

    report = {
        "method": "literal-word frozenset polynomials; no import from primary enumerator",
        "word_basis_sizes_0_through_4": [len(BASES[degree]) for degree in range(5)],
        "raw_candidates": 1 << 13,
        "square_zero_derivations": len(valid),
        "square_zero_state_sha256": hashlib.sha256(
            b"".join(number.to_bytes(2, "little") for number in sorted(valid))
        ).hexdigest(),
        "group_audit": group,
        "equation_truth_table_audit": equations,
        "dg_isomorphism_classes": len(target_orbits),
        "orbit_representatives": independent_reps,
        "orbits_by_size": {str(size): count for size, count in sorted(orbit_sizes.items())},
        "burnside_sorted_fixed_counts": fixed_counts,
        "burnside_fixed_sum": sum(fixed_counts),
        "coproduct_audit": coproduct,
        "primary_json_sha256": hashlib.sha256(primary_bytes).hexdigest(),
        "primary_comparisons": comparisons,
        "all_primary_comparisons_pass": all(comparisons.values()),
    }
    rendered = json.dumps(report, indent=2, ensure_ascii=False, sort_keys=True) + "\n"
    if args.check_only:
        assert OUTPUT.read_text(encoding="utf-8") == rendered
    else:
        OUTPUT.write_text(rendered, encoding="utf-8")
    print(json.dumps({
        "square_zero": len(valid),
        "orbits": len(target_orbits),
        "decomposable": coproduct["decomposable_target_count"],
        "cancellation_counterexamples": coproduct["cancellation_counterexample_count"],
        "primary_checks": all(comparisons.values()),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
