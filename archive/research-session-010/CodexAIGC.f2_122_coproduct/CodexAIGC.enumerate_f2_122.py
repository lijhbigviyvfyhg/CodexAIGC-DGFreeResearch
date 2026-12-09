"""Exact DG-isomorphism and coproduct census for F_2<x,y,z>, |x,y,z|=(1,2,2).

The implementation uses only the Python standard library.  It constructs the
weighted word bases, all degree +1 derivations, the full 24-element triangular
graded-automorphism group, the d^2 coefficient equations, exact orbits, all
proper-profile coproducts, recursive atomic signatures, and bounded
cancellation witnesses.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from typing import Iterable, Iterator


HERE = Path(__file__).resolve().parent
OUTPUT_JSON = HERE / "CodexAIGC.f2_122_orbits.json"
OUTPUT_EQUATIONS = HERE / "CodexAIGC.f2_122_equations.json"
OUTPUT_SUMMARY = HERE / "CodexAIGC.f2_122_summary.zh-CN.md"

GENERATOR_NAMES = ("x", "y", "z")
GENERATOR_DEGREES = (1, 2, 2)
X, Y, Z = range(3)


@lru_cache(maxsize=None)
def words_of_degree(degree: int) -> tuple[tuple[int, ...], ...]:
    if degree < 0:
        return ()
    if degree == 0:
        return ((),)
    answer: list[tuple[int, ...]] = []
    for generator, generator_degree in enumerate(GENERATOR_DEGREES):
        if generator_degree <= degree:
            for tail in words_of_degree(degree - generator_degree):
                answer.append((generator,) + tail)
    return tuple(answer)


BASES = {degree: words_of_degree(degree) for degree in range(5)}
INDICES = {
    degree: {word: index for index, word in enumerate(words)}
    for degree, words in BASES.items()
}
WIDTH2 = len(BASES[2])
WIDTH3 = len(BASES[3])
assert WIDTH2 == 3
assert WIDTH3 == 5
assert len(BASES[4]) == 11


def set_bits(mask: int) -> Iterator[int]:
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def word_degree(word: tuple[int, ...]) -> int:
    return sum(GENERATOR_DEGREES[g] for g in word)


def multiply_polynomials(
    left_mask: int,
    left_degree: int,
    right_mask: int,
    right_degree: int,
) -> int:
    answer = 0
    target = INDICES[left_degree + right_degree]
    for left_index in set_bits(left_mask):
        left_word = BASES[left_degree][left_index]
        for right_index in set_bits(right_mask):
            answer ^= 1 << target[left_word + BASES[right_degree][right_index]]
    return answer


def encode_state(dx: int, dy: int, dz: int) -> int:
    return dx | (dy << WIDTH2) | (dz << (WIDTH2 + WIDTH3))


def decode_state(state: int) -> tuple[int, int, int]:
    dx = state & ((1 << WIDTH2) - 1)
    dy = (state >> WIDTH2) & ((1 << WIDTH3) - 1)
    dz = (state >> (WIDTH2 + WIDTH3)) & ((1 << WIDTH3) - 1)
    return dx, dy, dz


def generator_differential(generator: int, state: int) -> tuple[int, int]:
    dx, dy, dz = decode_state(state)
    if generator == X:
        return dx, 2
    if generator == Y:
        return dy, 3
    return dz, 3


def derivation_on_word(word: tuple[int, ...], state: int) -> int:
    source_degree = word_degree(word)
    target_index = INDICES[source_degree + 1]
    answer = 0
    prefix_degree = 0
    for position, generator in enumerate(word):
        image_mask, image_degree = generator_differential(generator, state)
        # The formal sign is (-1)^prefix_degree.  Over F_2 it is always +1.
        _sign_parity = prefix_degree & 1
        for image_index in set_bits(image_mask):
            replacement = BASES[image_degree][image_index]
            new_word = word[:position] + replacement + word[position + 1 :]
            answer ^= 1 << target_index[new_word]
        prefix_degree += GENERATOR_DEGREES[generator]
    return answer


def derivation_on_polynomial(mask: int, degree: int, state: int) -> int:
    answer = 0
    for index in set_bits(mask):
        answer ^= derivation_on_word(BASES[degree][index], state)
    return answer


def is_square_zero(state: int) -> bool:
    dx, dy, dz = decode_state(state)
    return (
        derivation_on_polynomial(dx, 2, state) == 0
        and derivation_on_polynomial(dy, 3, state) == 0
        and derivation_on_polynomial(dz, 3, state) == 0
    )


@dataclass(frozen=True, order=True)
class GradedAutomorphism:
    """Images of y,z in A^2; x is fixed over F_2."""

    y_image: int
    z_image: int


XX_BIT = 1 << INDICES[2][(X, X)]
Y_BIT = 1 << INDICES[2][(Y,)]
Z_BIT = 1 << INDICES[2][(Z,)]


def automorphisms() -> tuple[GradedAutomorphism, ...]:
    answer: list[GradedAutomorphism] = []
    nonzero_linear = (Y_BIT, Z_BIT, Y_BIT ^ Z_BIT)
    for y_linear in nonzero_linear:
        for z_linear in nonzero_linear:
            if y_linear == z_linear:
                continue
            for y_translation in (0, XX_BIT):
                for z_translation in (0, XX_BIT):
                    answer.append(
                        GradedAutomorphism(
                            y_linear ^ y_translation,
                            z_linear ^ z_translation,
                        )
                    )
    assert len(answer) == 24
    return tuple(answer)


GROUP = automorphisms()
IDENTITY = GradedAutomorphism(Y_BIT, Z_BIT)


@lru_cache(maxsize=None)
def substitute_word(word: tuple[int, ...], automorphism: GradedAutomorphism) -> int:
    answer = 1
    answer_degree = 0
    for generator in word:
        if generator == X:
            image_mask, image_degree = 1, 1
        elif generator == Y:
            image_mask, image_degree = automorphism.y_image, 2
        else:
            image_mask, image_degree = automorphism.z_image, 2
        answer = multiply_polynomials(
            answer, answer_degree, image_mask, image_degree
        )
        answer_degree += image_degree
    return answer


def substitute_polynomial(
    mask: int, degree: int, automorphism: GradedAutomorphism
) -> int:
    answer = 0
    for index in set_bits(mask):
        answer ^= substitute_word(BASES[degree][index], automorphism)
    return answer


def compose(
    outer: GradedAutomorphism, inner: GradedAutomorphism
) -> GradedAutomorphism:
    """Return outer after inner."""

    return GradedAutomorphism(
        substitute_polynomial(inner.y_image, 2, outer),
        substitute_polynomial(inner.z_image, 2, outer),
    )


GROUP_SET = set(GROUP)
INVERSES: dict[GradedAutomorphism, GradedAutomorphism] = {}
for element in GROUP:
    for candidate in GROUP:
        if (
            compose(element, candidate) == IDENTITY
            and compose(candidate, element) == IDENTITY
        ):
            INVERSES[element] = candidate
            break
    assert element in INVERSES


def transform_state(state: int, automorphism: GradedAutomorphism) -> int:
    """Conjugate d by phi: d maps to phi d phi^{-1}."""

    dx, _dy, _dz = decode_state(state)
    inverse = INVERSES[automorphism]
    pre_y = derivation_on_polynomial(inverse.y_image, 2, state)
    pre_z = derivation_on_polynomial(inverse.z_image, 2, state)
    new_dx = substitute_polynomial(dx, 2, automorphism)
    new_dy = substitute_polynomial(pre_y, 3, automorphism)
    new_dz = substitute_polynomial(pre_z, 3, automorphism)
    return encode_state(new_dx, new_dy, new_dz)


def verify_group() -> None:
    assert GROUP_SET == {
        compose(left, right) for left in GROUP for right in GROUP
    }
    for state in range(1 << 13):
        if state % 257 == 0:
            assert transform_state(state, IDENTITY) == state
    for first in range(0, 1 << 13, 353):
        for outer in GROUP:
            for inner in GROUP:
                assert transform_state(
                    transform_state(first, inner), outer
                ) == transform_state(first, compose(outer, inner))


def canonical(state: int, group: Iterable[GradedAutomorphism] = GROUP) -> int:
    return min(transform_state(state, element) for element in group)


def canonical_with_witness(
    state: int, group: Iterable[GradedAutomorphism] = GROUP
) -> tuple[int, GradedAutomorphism]:
    images = [(transform_state(state, element), element) for element in group]
    return min(images, key=lambda pair: (pair[0], pair[1]))


def polynomial_string(mask: int, degree: int) -> str:
    if mask == 0:
        return "0"
    terms = []
    for index in set_bits(mask):
        terms.append("".join(GENERATOR_NAMES[g] for g in BASES[degree][index]))
    return " + ".join(terms)


def state_record(state: int) -> dict[str, object]:
    dx, dy, dz = decode_state(state)
    linear_mask = dx & (Y_BIT | Z_BIT)
    return {
        "all_unordered_nontrivial_profile_splits": [
            "(1)+(2,2)",
            "(1,2)+(2)",
        ],
        "state": state,
        "dx_mask": dx,
        "dy_mask": dy,
        "dz_mask": dz,
        "dx": polynomial_string(dx, 2),
        "dy": polynomial_string(dy, 3),
        "dz": polynomial_string(dz, 3),
        "rank_dQ": int(bool(linear_mask)),
    }


def automorphism_record(element: GradedAutomorphism) -> dict[str, object]:
    return {
        "y_image_mask": element.y_image,
        "z_image_mask": element.z_image,
        "y_image": polynomial_string(element.y_image, 2),
        "z_image": polynomial_string(element.z_image, 2),
    }


# Symbolic coefficient equations.  A symbolic coefficient is an F_2 polynomial
# represented by the set of monomials having coefficient one.  A monomial is a
# sorted tuple of parameter indices; repeated indices retain formal squares.
SymPoly = frozenset[tuple[int, ...]]
PARAMETER_NAMES = (
    "a_xx",
    "a_y",
    "a_z",
    "b_xxx",
    "b_xy",
    "b_xz",
    "b_yx",
    "b_zx",
    "c_xxx",
    "c_xy",
    "c_xz",
    "c_yx",
    "c_zx",
)


def sym_add(left: SymPoly, right: SymPoly) -> SymPoly:
    return frozenset(set(left) ^ set(right))


def sym_mul(left: SymPoly, right: SymPoly) -> SymPoly:
    answer: set[tuple[int, ...]] = set()
    for first in left:
        for second in right:
            monomial = tuple(sorted(first + second))
            if monomial in answer:
                answer.remove(monomial)
            else:
                answer.add(monomial)
    return frozenset(answer)


def sym_toggle(
    polynomial: dict[tuple[int, ...], SymPoly],
    word: tuple[int, ...],
    coefficient: SymPoly,
) -> None:
    new_value = sym_add(polynomial.get(word, frozenset()), coefficient)
    if new_value:
        polynomial[word] = new_value
    elif word in polynomial:
        del polynomial[word]


def symbolic_generator_images() -> dict[int, dict[tuple[int, ...], SymPoly]]:
    answer: dict[int, dict[tuple[int, ...], SymPoly]] = {}
    offset = 0
    for generator, degree in ((X, 2), (Y, 3), (Z, 3)):
        image: dict[tuple[int, ...], SymPoly] = {}
        for local_index, word in enumerate(BASES[degree]):
            image[word] = frozenset({(offset + local_index,)})
        answer[generator] = image
        offset += len(BASES[degree])
    assert offset == 13
    return answer


SYMBOLIC_IMAGES = symbolic_generator_images()


def symbolic_derivation_on_word(
    word: tuple[int, ...],
) -> dict[tuple[int, ...], SymPoly]:
    answer: dict[tuple[int, ...], SymPoly] = {}
    for position, generator in enumerate(word):
        for replacement, coefficient in SYMBOLIC_IMAGES[generator].items():
            new_word = word[:position] + replacement + word[position + 1 :]
            sym_toggle(answer, new_word, coefficient)
    return answer


def symbolic_d2(generator: int) -> dict[tuple[int, ...], SymPoly]:
    answer: dict[tuple[int, ...], SymPoly] = {}
    for source_word, outer_coefficient in SYMBOLIC_IMAGES[generator].items():
        for target_word, inner_coefficient in symbolic_derivation_on_word(
            source_word
        ).items():
            sym_toggle(
                answer,
                target_word,
                sym_mul(outer_coefficient, inner_coefficient),
            )
    return answer


def monomial_string(monomial: tuple[int, ...]) -> str:
    if not monomial:
        return "1"
    counts = Counter(monomial)
    factors = []
    for index in sorted(counts):
        power = counts[index]
        name = PARAMETER_NAMES[index]
        factors.append(name if power == 1 else f"{name}^{power}")
    return "*".join(factors)


def sym_string(polynomial: SymPoly) -> str:
    if not polynomial:
        return "0"
    return " + ".join(
        monomial_string(monomial)
        for monomial in sorted(polynomial, key=lambda term: (len(term), term))
    )


def evaluate_sym(polynomial: SymPoly, state: int) -> int:
    answer = 0
    for monomial in polynomial:
        value = 1
        for parameter_index in monomial:
            value &= (state >> parameter_index) & 1
        answer ^= value
    return answer


def coefficient_equations() -> list[dict[str, object]]:
    answer: list[dict[str, object]] = []
    for generator in (X, Y, Z):
        target_degree = GENERATOR_DEGREES[generator] + 2
        d2 = symbolic_d2(generator)
        for word in BASES[target_degree]:
            polynomial = d2.get(word, frozenset())
            answer.append(
                {
                    "generator": GENERATOR_NAMES[generator],
                    "word": "".join(GENERATOR_NAMES[g] for g in word),
                    "polynomial": sym_string(polynomial),
                    "monomials": [list(term) for term in sorted(polynomial)],
                    "identically_zero": not bool(polynomial),
                }
            )
    assert len(answer) == 5 + 11 + 11
    return answer


def verify_equations(equations: list[dict[str, object]]) -> None:
    for state in range(1 << 13):
        equations_hold = all(
            evaluate_sym(
                frozenset(tuple(term) for term in equation["monomials"]),
                state,
            )
            == 0
            for equation in equations
        )
        assert equations_hold == is_square_zero(state)


def enumerate_valid() -> list[int]:
    return [state for state in range(1 << 13) if is_square_zero(state)]


def compute_orbits(valid: list[int]) -> tuple[list[dict[str, object]], dict[int, int]]:
    valid_set = set(valid)
    unseen = set(valid)
    records: list[dict[str, object]] = []
    canonical_map: dict[int, int] = {}
    while unseen:
        seed = min(unseen)
        orbit = {transform_state(seed, element) for element in GROUP}
        assert orbit <= valid_set
        representative = min(orbit)
        for state in orbit:
            canonical_map[state] = representative
        unseen -= orbit
        record = state_record(representative)
        record.update(
            {
                "orbit_size": len(orbit),
                "stabilizer_size": len(GROUP) // len(orbit),
            }
        )
        records.append(record)
    records.sort(key=lambda item: int(item["state"]))
    return records, canonical_map


def burnside(valid: list[int]) -> list[dict[str, object]]:
    answer = []
    for element in GROUP:
        fixed = sum(transform_state(state, element) == state for state in valid)
        answer.append({**automorphism_record(element), "fixed_square_zero": fixed})
    return answer


def sorted_signature(parts: Iterable[str]) -> tuple[str, ...]:
    return tuple(sorted(parts))


def factor_and_coproduct_audit(
    canonical_target: dict[int, int],
) -> dict[str, object]:
    # Profile (1,2), embedded on x,y with z absent.
    xxx_bit = 1 << INDICES[3][(X, X, X)]
    xy_bit = 1 << INDICES[3][(X, Y)]
    yx_bit = 1 << INDICES[3][(Y, X)]
    group12 = (
        GradedAutomorphism(Y_BIT, Z_BIT),
        GradedAutomorphism(Y_BIT ^ XX_BIT, Z_BIT),
    )
    valid12: list[int] = []
    for dx_choice in range(4):
        dx = (XX_BIT if dx_choice & 1 else 0) ^ (
            Y_BIT if dx_choice & 2 else 0
        )
        for dy_choice in range(8):
            dy = (xxx_bit if dy_choice & 1 else 0)
            dy ^= xy_bit if dy_choice & 2 else 0
            dy ^= yx_bit if dy_choice & 4 else 0
            state = encode_state(dx, dy, 0)
            if is_square_zero(state):
                valid12.append(state)
    canonical12 = {
        state: canonical(state, group12) for state in valid12
    }
    representatives12 = sorted(set(canonical12.values()))
    assert len(valid12) == 10
    assert len(representatives12) == 7

    p1_signatures = {
        0: ("P1[dx=0]",),
        1: ("P1[dx=x^2]",),
    }
    p2_signature = ("P2[d=0]",)
    p22_signature = ("P2[d=0]", "P2[d=0]")

    decompositions12: dict[int, set[tuple[str, ...]]] = defaultdict(set)
    for p1_type in (0, 1):
        state = encode_state(p1_type * XX_BIT, 0, 0)
        representative = canonical12[state]
        decompositions12[representative].add(
            sorted_signature(p1_signatures[p1_type] + p2_signature)
        )
    signatures12: dict[int, set[tuple[str, ...]]] = {}
    for index, representative in enumerate(representatives12):
        signatures12[representative] = (
            decompositions12[representative]
            if representative in decompositions12
            else {(f"P12-atom[{index}]",)}
        )
    assert all(len(signatures) == 1 for signatures in signatures12.values())
    assert len(
        {
            next(iter(signatures))
            for signatures in signatures12.values()
        }
    ) == len(representatives12)

    overall_signatures: dict[int, set[tuple[str, ...]]] = defaultdict(set)
    witnesses: dict[int, list[dict[str, object]]] = defaultdict(list)

    # Split (1)+(2,2).
    stable_p1: dict[int, int] = {}
    for p1_type in (0, 1):
        block_state = encode_state(p1_type * XX_BIT, 0, 0)
        target = canonical_target[block_state]
        stable_p1[p1_type] = target
        signature = sorted_signature(p1_signatures[p1_type] + p22_signature)
        overall_signatures[target].add(signature)
        witnesses[target].append(
            {
                "split": "(1)+(2,2)",
                "p1_type": p1_type,
                "block_state": block_state,
                "atomic_signature": list(signature),
            }
        )

    # Split (1,2)+(2).
    stable_p12: dict[int, int] = {}
    for factor12 in representatives12:
        block_state = factor12
        target = canonical_target[block_state]
        stable_p12[factor12] = target
        for factor_signature in signatures12[factor12]:
            signature = sorted_signature(factor_signature + p2_signature)
            overall_signatures[target].add(signature)
            witnesses[target].append(
                {
                    "split": "(1,2)+(2)",
                    "factor12_state": factor12,
                    "block_state": block_state,
                    "atomic_signature": list(signature),
                }
            )

    decomposable_targets = sorted(overall_signatures)
    ambiguous_targets = {
        target: sorted(signatures)
        for target, signatures in overall_signatures.items()
        if len(signatures) > 1
    }

    cancellation_examples: list[dict[str, object]] = []

    def direct_conjugator(left_state: int, right_state: int):
        for element in GROUP:
            if transform_state(left_state, element) == right_state:
                return element
        return None

    target_to_p12: dict[int, list[int]] = defaultdict(list)
    for factor, target in stable_p12.items():
        target_to_p12[target].append(factor)
    for target, factors in target_to_p12.items():
        factors.sort()
        for left_index in range(len(factors)):
            for right_index in range(left_index + 1, len(factors)):
                left = factors[left_index]
                right = factors[right_index]
                conjugator = direct_conjugator(left, right)
                assert conjugator is not None
                cancellation_examples.append(
                    {
                        "common_factor": "P2[d=0]",
                        "left_factor_profile": "(1,2)",
                        "right_factor_profile": "(1,2)",
                        "left_factor": state_record(left),
                        "right_factor": state_record(right),
                        "common_target_representative": target,
                        "conjugating_automorphism_left_block_to_right_block": (
                            automorphism_record(conjugator)
                        ),
                    }
                )

    target_to_p1: dict[int, list[int]] = defaultdict(list)
    for factor, target in stable_p1.items():
        target_to_p1[target].append(factor)
    for target, factors in target_to_p1.items():
        if len(factors) > 1:
            left, right = sorted(factors)[:2]
            left_state = encode_state(left * XX_BIT, 0, 0)
            right_state = encode_state(right * XX_BIT, 0, 0)
            conjugator = direct_conjugator(left_state, right_state)
            assert conjugator is not None
            cancellation_examples.append(
                {
                    "common_factor": "P22[d=0]",
                    "left_factor_profile": "(1)",
                    "right_factor_profile": "(1)",
                    "left_factor_type": left,
                    "right_factor_type": right,
                    "common_target_representative": target,
                    "conjugating_automorphism_left_block_to_right_block": (
                        automorphism_record(conjugator)
                    ),
                }
            )

    factor_records = []
    for representative in representatives12:
        factor_records.append(
            {
                **state_record(representative),
                "atomic_signatures": [
                    list(signature)
                    for signature in sorted(signatures12[representative])
                ],
                "stabilized_target_representative": stable_p12[representative],
            }
        )

    target_records = []
    for target in decomposable_targets:
        target_records.append(
            {
                "target_representative": target,
                "target_differential": state_record(target),
                "atomic_signatures": [
                    list(signature)
                    for signature in sorted(overall_signatures[target])
                ],
                "witnesses": witnesses[target],
            }
        )

    return {
        "proper_profiles": {
            "(1)": {"raw_square_zero": 2, "orbits": 2},
            "(2)": {"raw_square_zero": 1, "orbits": 1},
            "(2,2)": {
                "raw_square_zero": 1,
                "orbits": 1,
                "decomposable_orbits": 1,
            },
            "(1,2)": {
                "raw_square_zero": len(valid12),
                "orbits": len(representatives12),
                "decomposable_orbits": len(decompositions12),
            },
        },
        "factor12_representatives": factor_records,
        "stable_maps": {
            "P1_plus_P22": {
                str(factor): target for factor, target in stable_p1.items()
            },
            "P12_plus_P2": {
                str(factor): target for factor, target in stable_p12.items()
            },
        },
        "decomposable_target_orbits": target_records,
        "decomposable_target_count": len(decomposable_targets),
        "ambiguous_atomic_factorization_count": len(ambiguous_targets),
        "ambiguous_atomic_factorizations": {
            str(target): [list(signature) for signature in signatures]
            for target, signatures in ambiguous_targets.items()
        },
        "cancellation_counterexample_count": len(cancellation_examples),
        "cancellation_counterexamples": cancellation_examples,
        "cancellation_search_scope": (
            "all A*C and B*C whose total generator profile is (1,2,2), "
            "with C nonempty; profiles with only one possible A-class are "
            "vacuous, and the two potentially noninjective stabilization "
            "maps are recorded above"
        ),
        "block_witness_count": sum(len(items) for items in witnesses.values()),
    }


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()

    verify_group()
    equations = coefficient_equations()
    verify_equations(equations)
    valid = enumerate_valid()
    orbit_records, canonical_map = compute_orbits(valid)
    burnside_records = burnside(valid)
    factor_audit = factor_and_coproduct_audit(canonical_map)

    raw_rank_histogram = Counter(state_record(state)["rank_dQ"] for state in valid)
    orbit_rank_histogram = Counter(
        record["rank_dQ"] for record in orbit_records
    )
    orbit_size_histogram = Counter(
        record["orbit_size"] for record in orbit_records
    )
    fixed_sum = sum(record["fixed_square_zero"] for record in burnside_records)
    assert fixed_sum == len(GROUP) * len(orbit_records)

    nonzero_equations = [
        equation for equation in equations if not equation["identically_zero"]
    ]
    distinct_nonzero_equations = {
        tuple(tuple(term) for term in equation["monomials"])
        for equation in nonzero_equations
    }

    equation_payload = {
        "field": "F2",
        "parameter_names_in_state_bit_order": list(PARAMETER_NAMES),
        "parameterization": {
            "dx_basis": [
                "".join(GENERATOR_NAMES[g] for g in word) for word in BASES[2]
            ],
            "dy_basis": [
                "".join(GENERATOR_NAMES[g] for g in word) for word in BASES[3]
            ],
            "dz_basis": [
                "".join(GENERATOR_NAMES[g] for g in word) for word in BASES[3]
            ],
            "parameter_bits": 13,
            "raw_candidates": 1 << 13,
        },
        "coefficient_slots": len(equations),
        "nonzero_coefficient_equations": len(nonzero_equations),
        "distinct_nonzero_equations": len(distinct_nonzero_equations),
        "equations": equations,
        "verified_against_all_candidates": True,
    }

    payload = {
        "conventions": {
            "field": "F2",
            "generator_degrees": [1, 2, 2],
            "differential_degree": 1,
            "connected": True,
            "unital": True,
            "isomorphism": "degree-preserving unital DG-algebra isomorphism",
            "group_action": "d maps to phi d phi^{-1}",
            "coproduct": "free product over F2 with block differential",
        },
        "word_bases": {
            str(degree): [
                "".join(GENERATOR_NAMES[g] for g in word) or "1"
                for word in BASES[degree]
            ]
            for degree in range(5)
        },
        "parameterization": equation_payload["parameterization"],
        "equation_summary": {
            key: equation_payload[key]
            for key in (
                "coefficient_slots",
                "nonzero_coefficient_equations",
                "distinct_nonzero_equations",
                "verified_against_all_candidates",
            )
        },
        "automorphism_group": {
            "description": "GL2(F2) semidirect Hom(F2^2,F2*x^2)",
            "order": len(GROUP),
            "elements": [automorphism_record(element) for element in GROUP],
        },
        "counts": {
            "raw_candidates": 1 << 13,
            "square_zero_derivations": len(valid),
            "dg_isomorphism_classes": len(orbit_records),
        },
        "raw_square_zero_by_rank_dQ": {
            str(rank): count for rank, count in sorted(raw_rank_histogram.items())
        },
        "orbits_by_rank_dQ": {
            str(rank): count for rank, count in sorted(orbit_rank_histogram.items())
        },
        "orbits_by_orbit_size": {
            str(size): count
            for size, count in sorted(orbit_size_histogram.items())
        },
        "burnside": {
            "fixed_sum": fixed_sum,
            "group_order_times_orbits": len(GROUP) * len(orbit_records),
            "elements": burnside_records,
        },
        "coproduct_audit": factor_audit,
        "orbits": orbit_records,
    }

    decomposable = factor_audit["decomposable_target_count"]
    indecomposable = len(orbit_records) - decomposable
    cancellation_count = factor_audit["cancellation_counterexample_count"]
    ambiguity_count = factor_audit["ambiguous_atomic_factorization_count"]
    summary = f"""# F₂ profile (1,2,2) 的 DG-同构与 coproduct 穷举

## 参数与完整群

- 生成元次数：|x|=1，|y|=|z|=2。
- dx 的基为 {", ".join(equation_payload["parameterization"]["dx_basis"])}；dy、dz 的基均为 {", ".join(equation_payload["parameterization"]["dy_basis"])}。
- 参数位数：13；原始候选：8192。
- d² 有 {equation_payload["coefficient_slots"]} 个自由词系数槽，其中 {equation_payload["nonzero_coefficient_equations"]} 个非零、{equation_payload["distinct_nonzero_equations"]} 个互异非零方程；已对 8192 个候选逐一核对。
- 完整分次自由代数自同构群：GL₂(F₂) ⋉ F₂²，阶 24；两个 F₂ 平移分别把 y、z 加上 x²。

## 精确计数

- 平方零微分：{len(valid)}。
- DG-同构类：{len(orbit_records)}。
- Burnside fixed-point sum：{fixed_sum}=24×{len(orbit_records)}。
- orbit-size histogram：{dict(sorted(orbit_size_histogram.items()))}。
- rank(d_Q) 原始分层：{dict(sorted(raw_rank_histogram.items()))}；轨道分层：{dict(sorted(orbit_rank_histogram.items()))}。

## Coproduct 与 cancellation

- proper profile 轨道数：(1)=2，(2)=1，(2,2)=1，(1,2)=7。
- block witnesses：{factor_audit["block_witness_count"]}。
- 可分解目标轨道：{decomposable}；不可分解目标轨道：{indecomposable}。
- 递归原子多重集歧义：{ambiguity_count}。
- 在总生成元 profile 恰为 (1,2,2)、公共因子非空的穷尽范围内，cancellation 反例数：{cancellation_count}。这不声称一般 cancellation 定理。

机器可读的全部轨道、稳定映射与任何显式反例见 CodexAIGC.f2_122_orbits.json；27 个 d² 系数槽见 CodexAIGC.f2_122_equations.json。

## 复现

python "{Path(__file__).resolve()}"
python "{Path(__file__).resolve()}" --check-only
python "{(Path(__file__).resolve().parent / 'CodexAIGC.verify_f2_122_independent.py')}"
python "{(Path(__file__).resolve().parent / 'CodexAIGC.verify_f2_122_independent.py')}" --check-only
"""

    rendered_payload = json.dumps(payload, ensure_ascii=False, indent=2) + "\n"
    rendered_equations = (
        json.dumps(equation_payload, ensure_ascii=False, indent=2) + "\n"
    )
    if args.check_only:
        assert OUTPUT_JSON.read_text(encoding="utf-8") == rendered_payload
        assert OUTPUT_EQUATIONS.read_text(encoding="utf-8") == rendered_equations
        assert OUTPUT_SUMMARY.read_text(encoding="utf-8") == summary
    else:
        OUTPUT_JSON.write_text(rendered_payload, encoding="utf-8")
        OUTPUT_EQUATIONS.write_text(rendered_equations, encoding="utf-8")
        OUTPUT_SUMMARY.write_text(summary, encoding="utf-8")

    print(json.dumps(payload["counts"], sort_keys=True))
    print(json.dumps(payload["equation_summary"], sort_keys=True))
    print(json.dumps(payload["orbits_by_orbit_size"], sort_keys=True))
    print(
        json.dumps(
            {
                "block_witnesses": factor_audit["block_witness_count"],
                "decomposable": decomposable,
                "indecomposable": indecomposable,
                "atomic_ambiguities": ambiguity_count,
                "cancellation_counterexamples": cancellation_count,
            },
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
