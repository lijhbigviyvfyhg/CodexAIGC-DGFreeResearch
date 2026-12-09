"""Exact DG-isomorphism census for F_2<x,y,z>, degrees (1,1,2).

Conventions:
  * cohomological differential d of degree +1;
  * unital tensor algebra, connected and not necessarily minimal;
  * degree-preserving unital DG-algebra isomorphisms;
  * graded Leibniz rule.  In F_2 all signs evaluate to +1.

The implementation enumerates all square-zero derivations and quotients them by
the full triangular graded-algebra automorphism group.  It intentionally uses
only the Python standard library.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import random
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from typing import Iterable, Iterator


GENERATOR_NAMES = ("x", "y", "z")
GENERATOR_DEGREES = (1, 1, 2)
X, Y, Z = range(3)


@lru_cache(maxsize=None)
def words_of_degree(degree: int) -> tuple[tuple[int, ...], ...]:
    if degree < 0:
        return ()
    if degree == 0:
        return ((),)
    words: list[tuple[int, ...]] = []
    for generator, generator_degree in enumerate(GENERATOR_DEGREES):
        if generator_degree <= degree:
            for tail in words_of_degree(degree - generator_degree):
                words.append((generator,) + tail)
    return tuple(words)


BASES = {degree: words_of_degree(degree) for degree in range(5)}
INDICES = {
    degree: {word: index for index, word in enumerate(words)}
    for degree, words in BASES.items()
}


def set_bits(mask: int) -> Iterator[int]:
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def word_degree(word: tuple[int, ...]) -> int:
    return sum(GENERATOR_DEGREES[generator] for generator in word)


def multiply_polynomials(
    left_mask: int,
    left_degree: int,
    right_mask: int,
    right_degree: int,
) -> int:
    result = 0
    target_index = INDICES[left_degree + right_degree]
    left_basis = BASES[left_degree]
    right_basis = BASES[right_degree]
    for left_index in set_bits(left_mask):
        left_word = left_basis[left_index]
        for right_index in set_bits(right_mask):
            word = left_word + right_basis[right_index]
            result ^= 1 << target_index[word]
    return result


def encode_state(dx: int, dy: int, dz: int) -> int:
    return dx | (dy << len(BASES[2])) | (dz << (2 * len(BASES[2])))


def decode_state(state: int) -> tuple[int, int, int]:
    degree_two_width = len(BASES[2])
    degree_three_width = len(BASES[3])
    dx = state & ((1 << degree_two_width) - 1)
    dy = (state >> degree_two_width) & ((1 << degree_two_width) - 1)
    dz = (state >> (2 * degree_two_width)) & ((1 << degree_three_width) - 1)
    return dx, dy, dz


def generator_differential(generator: int, state: int) -> tuple[int, int]:
    dx, dy, dz = decode_state(state)
    if generator == X:
        return dx, 2
    if generator == Y:
        return dy, 2
    return dz, 3


def derivation_on_word(word: tuple[int, ...], state: int) -> int:
    """Apply d using the graded Leibniz rule over F_2."""

    source_degree = word_degree(word)
    target_index = INDICES[source_degree + 1]
    result = 0
    prefix_degree = 0
    for position, generator in enumerate(word):
        image_mask, image_degree = generator_differential(generator, state)
        # The formal coefficient is (-1)^prefix_degree.  In F_2 it is 1.
        _formal_sign_parity = prefix_degree & 1
        for image_index in set_bits(image_mask):
            replacement = BASES[image_degree][image_index]
            new_word = word[:position] + replacement + word[position + 1 :]
            result ^= 1 << target_index[new_word]
        prefix_degree += GENERATOR_DEGREES[generator]
    return result


def derivation_on_polynomial(mask: int, degree: int, state: int) -> int:
    result = 0
    basis = BASES[degree]
    for index in set_bits(mask):
        result ^= derivation_on_word(basis[index], state)
    return result


def is_square_zero(state: int) -> bool:
    dx, dy, dz = decode_state(state)
    return (
        derivation_on_polynomial(dx, 2, state) == 0
        and derivation_on_polynomial(dy, 2, state) == 0
        and derivation_on_polynomial(dz, 3, state) == 0
    )


def enumerate_square_zero_derivations() -> tuple[list[int], dict[str, int]]:
    """Exhaust all 2^22 states using the exact forced-dz reduction."""

    z_index_in_degree_two = INDICES[2][(Z,)]
    assert z_index_in_degree_two == len(BASES[2]) - 1
    decomposable_mask = (1 << z_index_in_degree_two) - 1
    valid_states: list[int] = []
    rank_zero_pairs = 0
    rank_one_pairs = 0
    rank_zero_pairs_passing_generator_squares = 0
    rank_one_pairs_passing_generator_squares = 0

    for dx in range(1 << len(BASES[2])):
        for dy in range(1 << len(BASES[2])):
            alpha = (dx >> z_index_in_degree_two) & 1
            beta = (dy >> z_index_in_degree_two) & 1
            state_with_zero_dz = encode_state(dx, dy, 0)
            base_x = derivation_on_polynomial(
                dx & decomposable_mask, 2, state_with_zero_dz
            )
            base_y = derivation_on_polynomial(
                dy & decomposable_mask, 2, state_with_zero_dz
            )

            if alpha == 0 and beta == 0:
                rank_zero_pairs += 1
                if base_x or base_y:
                    continue
                rank_zero_pairs_passing_generator_squares += 1
                for dz in range(1 << len(BASES[3])):
                    state = encode_state(dx, dy, dz)
                    if derivation_on_polynomial(dz, 3, state) == 0:
                        valid_states.append(state)
                continue

            rank_one_pairs += 1
            forced_dz = base_x if alpha else base_y
            if alpha and beta and base_x != base_y:
                continue
            if not alpha and base_x:
                continue
            if not beta and base_y:
                continue
            rank_one_pairs_passing_generator_squares += 1
            state = encode_state(dx, dy, forced_dz)
            if derivation_on_polynomial(forced_dz, 3, state) == 0:
                valid_states.append(state)

    stats = {
        "raw_parameter_count": 1 << 22,
        "rank_zero_dxdy_pairs": rank_zero_pairs,
        "rank_one_dxdy_pairs": rank_one_pairs,
        "rank_zero_pairs_passing_d2_on_x_y": rank_zero_pairs_passing_generator_squares,
        "rank_one_pairs_passing_d2_on_x_y": rank_one_pairs_passing_generator_squares,
    }
    return valid_states, stats


@dataclass(frozen=True, order=True)
class GradedAutomorphism:
    """Images x->linear, y->linear, z->z+quadratic."""

    x_image: int  # mask in A^1
    y_image: int  # mask in A^1
    z_translation: int  # mask in span{x^2,xy,yx,y^2} inside A^2


def automorphisms() -> tuple[GradedAutomorphism, ...]:
    group = []
    for x_image in (1, 2, 3):
        for y_image in (1, 2, 3):
            if x_image == y_image:
                continue
            for translation in range(16):
                group.append(
                    GradedAutomorphism(x_image, y_image, translation)
                )
    assert len(group) == 96
    return tuple(group)


GROUP = automorphisms()
IDENTITY = GradedAutomorphism(1, 2, 0)


@lru_cache(maxsize=None)
def substitute_word(word: tuple[int, ...], automorphism: GradedAutomorphism) -> int:
    result = 1  # empty word in degree zero
    result_degree = 0
    for generator in word:
        if generator == X:
            image_mask, image_degree = automorphism.x_image, 1
        elif generator == Y:
            image_mask, image_degree = automorphism.y_image, 1
        else:
            z_bit = 1 << INDICES[2][(Z,)]
            image_mask = z_bit | automorphism.z_translation
            image_degree = 2
        result = multiply_polynomials(
            result, result_degree, image_mask, image_degree
        )
        result_degree += image_degree
    return result


def substitute_polynomial(
    mask: int, degree: int, automorphism: GradedAutomorphism
) -> int:
    result = 0
    for index in set_bits(mask):
        result ^= substitute_word(BASES[degree][index], automorphism)
    return result


def compose(
    outer: GradedAutomorphism, inner: GradedAutomorphism
) -> GradedAutomorphism:
    """Return outer after inner."""

    x_image = substitute_polynomial(inner.x_image, 1, outer)
    y_image = substitute_polynomial(inner.y_image, 1, outer)
    translated_inner = substitute_polynomial(inner.z_translation, 2, outer)
    z_translation = outer.z_translation ^ translated_inner
    z_bit = 1 << INDICES[2][(Z,)]
    assert not (z_translation & z_bit)
    return GradedAutomorphism(x_image, y_image, z_translation)


GROUP_SET = set(GROUP)
INVERSES: dict[GradedAutomorphism, GradedAutomorphism] = {}
for element in GROUP:
    for candidate in GROUP:
        if compose(element, candidate) == IDENTITY and compose(candidate, element) == IDENTITY:
            INVERSES[element] = candidate
            break
    assert element in INVERSES


def transform_state(state: int, automorphism: GradedAutomorphism) -> int:
    """Conjugate d by phi: d' = phi d phi^{-1}."""

    dx, dy, dz = decode_state(state)
    inverse = INVERSES[automorphism]

    pre_x_differential = 0
    if inverse.x_image & 1:
        pre_x_differential ^= dx
    if inverse.x_image & 2:
        pre_x_differential ^= dy

    pre_y_differential = 0
    if inverse.y_image & 1:
        pre_y_differential ^= dx
    if inverse.y_image & 2:
        pre_y_differential ^= dy

    new_dx = substitute_polynomial(pre_x_differential, 2, automorphism)
    new_dy = substitute_polynomial(pre_y_differential, 2, automorphism)

    inverse_translation_differential = derivation_on_polynomial(
        inverse.z_translation, 2, state
    )
    pre_z_differential = dz ^ inverse_translation_differential
    new_dz = substitute_polynomial(pre_z_differential, 3, automorphism)
    return encode_state(new_dx, new_dy, new_dz)


def gf2_rank(columns: Iterable[int]) -> int:
    pivots: dict[int, int] = {}
    for column in columns:
        vector = column
        while vector:
            pivot = vector.bit_length() - 1
            if pivot in pivots:
                vector ^= pivots[pivot]
            else:
                pivots[pivot] = vector
                break
    return len(pivots)


def differential_rank(state: int, source_degree: int) -> int:
    return gf2_rank(
        derivation_on_word(word, state) for word in BASES[source_degree]
    )


def cohomology_dimensions(state: int) -> dict[str, int]:
    ranks = {degree: differential_rank(state, degree) for degree in (1, 2, 3)}
    return {
        "H0": 1,
        "H1": len(BASES[1]) - ranks[1],
        "H2": len(BASES[2]) - ranks[2] - ranks[1],
        "H3": len(BASES[3]) - ranks[3] - ranks[2],
        "rank_d1": ranks[1],
        "rank_d2": ranks[2],
        "rank_d3": ranks[3],
    }


def indecomposable_rank(state: int) -> int:
    dx, dy, _ = decode_state(state)
    z_index = INDICES[2][(Z,)]
    return int(bool(((dx >> z_index) & 1) or ((dy >> z_index) & 1)))


def polynomial_string(mask: int, degree: int) -> str:
    if mask == 0:
        return "0"
    terms = []
    for index in set_bits(mask):
        terms.append("".join(GENERATOR_NAMES[g] for g in BASES[degree][index]) or "1")
    return " + ".join(terms)


def state_record(state: int) -> dict[str, object]:
    dx, dy, dz = decode_state(state)
    return {
        "state": state,
        "dx_mask": dx,
        "dy_mask": dy,
        "dz_mask": dz,
        "dx": polynomial_string(dx, 2),
        "dy": polynomial_string(dy, 2),
        "dz": polynomial_string(dz, 3),
        "indecomposable_rank": indecomposable_rank(state),
        "minimal": indecomposable_rank(state) == 0,
        "cohomology": cohomology_dimensions(state),
    }


def verify_group() -> None:
    assert GROUP_SET == set(GROUP)
    for left in GROUP:
        assert compose(left, IDENTITY) == left
        assert compose(IDENTITY, left) == left
        for right in GROUP:
            assert compose(left, right) in GROUP_SET


def verify_enumeration(valid_states: list[int], seed: int = 112) -> None:
    assert [len(BASES[d]) for d in range(5)] == [1, 2, 5, 12, 29]
    assert len(valid_states) == len(set(valid_states))
    for state in valid_states:
        assert is_square_zero(state)

    rng = random.Random(seed)
    valid_set = set(valid_states)
    for _ in range(25_000):
        state = rng.randrange(1 << 22)
        assert (state in valid_set) == is_square_zero(state)

    sample = valid_states if len(valid_states) <= 1_000 else rng.sample(valid_states, 1_000)
    for state in sample:
        for automorphism in GROUP:
            transformed = transform_state(state, automorphism)
            assert is_square_zero(transformed)

    for state in sample[: min(100, len(sample))]:
        for _ in range(25):
            outer = rng.choice(GROUP)
            inner = rng.choice(GROUP)
            assert transform_state(
                transform_state(state, inner), outer
            ) == transform_state(state, compose(outer, inner))


def compute_orbits(valid_states: list[int]) -> list[dict[str, object]]:
    valid_set = set(valid_states)
    unvisited = set(valid_states)
    records: list[dict[str, object]] = []
    while unvisited:
        seed = min(unvisited)
        orbit = {transform_state(seed, automorphism) for automorphism in GROUP}
        assert orbit <= valid_set
        representative = min(orbit)
        if representative != seed:
            orbit = {transform_state(representative, automorphism) for automorphism in GROUP}
        stabilizer_size = sum(
            transform_state(representative, automorphism) == representative
            for automorphism in GROUP
        )
        assert len(orbit) * stabilizer_size == len(GROUP)
        unvisited.difference_update(orbit)
        record = state_record(representative)
        record.update(
            {
                "orbit_size": len(orbit),
                "stabilizer_size": stabilizer_size,
            }
        )
        records.append(record)
    records.sort(key=lambda record: int(record["state"]))
    assert sum(int(record["orbit_size"]) for record in records) == len(valid_states)
    return records


def burnside_fixed_counts(valid_states: list[int]) -> list[int]:
    return [
        sum(transform_state(state, automorphism) == state for state in valid_states)
        for automorphism in GROUP
    ]


def summarize_orbits(records: list[dict[str, object]]) -> dict[str, object]:
    by_rank: dict[str, int] = {}
    by_orbit_size: dict[str, int] = {}
    by_h123: dict[str, int] = {}
    for record in records:
        rank_key = str(record["indecomposable_rank"])
        by_rank[rank_key] = by_rank.get(rank_key, 0) + 1
        orbit_key = str(record["orbit_size"])
        by_orbit_size[orbit_key] = by_orbit_size.get(orbit_key, 0) + 1
        cohomology = record["cohomology"]
        assert isinstance(cohomology, dict)
        h_key = f"{cohomology['H1']},{cohomology['H2']},{cohomology['H3']}"
        by_h123[h_key] = by_h123.get(h_key, 0) + 1
    return {
        "orbits_by_indecomposable_rank": by_rank,
        "orbits_by_orbit_size": by_orbit_size,
        "orbits_by_H1_H2_H3": by_h123,
    }


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def write_markdown_summary(path: Path, payload: dict[str, object]) -> None:
    counts = payload["counts"]
    orbit_summary = payload["orbit_summary"]
    tests = payload["verification"]
    assert isinstance(counts, dict)
    assert isinstance(orbit_summary, dict)
    assert isinstance(tests, dict)
    rank_counts = orbit_summary["orbits_by_indecomposable_rank"]
    assert isinstance(rank_counts, dict)
    lines = [
        "# Exact F2 orbit census for generator degrees (1,1,2)",
        "",
        "## Conventions",
        "",
        "The algebra is the unital tensor algebra `F_2<x,y,z>` with",
        "`|x|=|y|=1`, `|z|=2`; `d` has cohomological degree `+1`, and",
        "isomorphisms are degree-preserving unital DG-algebra isomorphisms.",
        "Minimality is not assumed.",
        "",
        "## Exact counts",
        "",
        f"- Raw derivations: `{counts['raw_parameter_count']}`.",
        f"- Square-zero derivations: `{counts['square_zero_derivations']}`.",
        f"- Graded automorphisms: `{counts['graded_automorphisms']}`.",
        f"- DG-isomorphism classes: `{counts['dg_isomorphism_classes']}`.",
        f"- Minimal classes (indecomposable rank 0): `{rank_counts.get('0', 0)}`.",
        f"- Nonminimal classes (indecomposable rank 1): `{rank_counts.get('1', 0)}`.",
        "",
        "## Verification gates",
        "",
        f"- Weighted word-space dimensions: `{tests['basis_dimensions']}`.",
        "- Every emitted state passed a direct generator-wise `d^2=0` check.",
        "- 25,000 deterministic random raw states agreed with the membership census.",
        "- The 96 automorphisms passed closure, inverse, identity, orbit-stabilizer,",
        "  and sampled conjugation-action tests.",
    ]
    if "burnside_sum_fixed" in tests:
        lines.extend(
            [
                f"- Burnside sum of fixed points: `{tests['burnside_sum_fixed']}`;",
                f"  quotient by 96: `{tests['burnside_orbit_count']}`.",
            ]
        )
    lines.extend(
        [
            "",
            "## Boundary",
            "",
            "This is an exact finite orbit census for the fixed presentation.  It is",
            "not yet the conceptual weighted analogue of the commutative-algebra",
            "classification, and it is not a quasi-isomorphism classification.",
            "",
        ]
    )
    path.write_text("\n".join(lines), encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--burnside",
        action="store_true",
        help="perform the full 96 x N fixed-point scan",
    )
    args = parser.parse_args()

    verify_group()
    valid_states, enumeration_stats = enumerate_square_zero_derivations()
    valid_states.sort()
    verify_enumeration(valid_states)
    orbit_records = compute_orbits(valid_states)
    orbit_summary = summarize_orbits(orbit_records)

    verification: dict[str, object] = {
        "basis_dimensions": [len(BASES[d]) for d in range(5)],
        "all_emitted_states_directly_checked": True,
        "random_raw_state_membership_checks": 25_000,
        "group_closure_checked": True,
        "group_action_sample_checked": True,
        "orbit_size_sum": sum(int(record["orbit_size"]) for record in orbit_records),
    }
    if args.burnside:
        fixed_counts = burnside_fixed_counts(valid_states)
        verification["burnside_fixed_counts"] = fixed_counts
        verification["burnside_sum_fixed"] = sum(fixed_counts)
        verification["burnside_orbit_count"] = sum(fixed_counts) // len(GROUP)
        assert sum(fixed_counts) == len(GROUP) * len(orbit_records)

    payload: dict[str, object] = {
        "schema_version": "1.0",
        "field": "F2",
        "generator_degrees": [1, 1, 2],
        "basis_words": {
            str(degree): [
                "".join(GENERATOR_NAMES[generator] for generator in word) or "1"
                for word in BASES[degree]
            ]
            for degree in range(5)
        },
        "conventions": {
            "differential_degree": 1,
            "grading": "cohomological",
            "unital": True,
            "connected": True,
            "minimal_required": False,
            "isomorphism": "degree-preserving unital DG-algebra isomorphism",
            "group_action": "d maps to phi d phi^{-1}",
        },
        "counts": {
            **enumeration_stats,
            "square_zero_derivations": len(valid_states),
            "graded_automorphisms": len(GROUP),
            "dg_isomorphism_classes": len(orbit_records),
        },
        "orbit_summary": orbit_summary,
        "verification": verification,
        "orbits": orbit_records,
    }

    root = Path(__file__).resolve().parent
    json_path = root / "CodexAIGC.f2_112_orbits.json"
    markdown_path = root / "CodexAIGC.f2_112_summary.md"
    json_path.write_text(
        json.dumps(payload, ensure_ascii=False, indent=2, sort_keys=True),
        encoding="utf-8",
    )
    write_markdown_summary(markdown_path, payload)
    print(json.dumps(payload["counts"], sort_keys=True))
    print(f"orbits_json_sha256={sha256(json_path)}")
    print(f"summary_md_sha256={sha256(markdown_path)}")


if __name__ == "__main__":
    main()
