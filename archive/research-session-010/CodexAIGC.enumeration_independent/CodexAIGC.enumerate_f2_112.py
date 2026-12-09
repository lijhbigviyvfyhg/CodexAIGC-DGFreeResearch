#!/usr/bin/env python3
"""Exhaustive, independent classification for F_2<x,y,z>, |x|=|y|=1, |z|=2.

The algebra is the unital tensor algebra.  A differential has cohomological
degree +1 and obeys the graded Leibniz rule.  In characteristic two all
Leibniz signs are +1.  DG isomorphisms are degree-zero unital graded-algebra
isomorphisms.

This implementation is deliberately self-contained and does not import any
code from the surrounding research workspace.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import random
import sys
import time
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, Iterable, Iterator, List, Sequence, Set, Tuple


GEN_NAMES = ("x", "y", "z")
GEN_WEIGHTS = (1, 1, 2)
MAX_DEGREE = 6
PARAMETER_DIMENSION = 22
DX_DIMENSION = 5
DY_DIMENSION = 5
DZ_DIMENSION = 12
RANDOM_SEED = 180502001
SCRIPT_VERSION = "1.0.0"

Word = Tuple[int, ...]


def generate_words(degree: int) -> List[Word]:
    """All weighted words of the requested degree, pure x/y words first."""

    cache: Dict[int, List[Word]] = {0: [()]}

    def rec(n: int) -> List[Word]:
        if n in cache:
            return cache[n]
        out: List[Word] = []
        for generator, weight in enumerate(GEN_WEIGHTS):
            if weight <= n:
                out.extend((generator,) + tail for tail in rec(n - weight))
        cache[n] = out
        return out

    return sorted(rec(degree), key=lambda word: (word.count(2), word))


WORDS: List[List[Word]] = [generate_words(n) for n in range(MAX_DEGREE + 1)]
WORD_INDEX: List[Dict[Word, int]] = [
    {word: index for index, word in enumerate(words)} for words in WORDS
]
DIMENSIONS = [len(words) for words in WORDS]


def word_name(word: Word) -> str:
    return "1" if not word else "".join(GEN_NAMES[g] for g in word)


def bit_indices(mask: int) -> Iterator[int]:
    while mask:
        least = mask & -mask
        yield least.bit_length() - 1
        mask ^= least


def mask_to_word_names(mask: int, degree: int) -> List[str]:
    return [word_name(WORDS[degree][index]) for index in bit_indices(mask)]


def polynomial_name(mask: int, degree: int) -> str:
    names = mask_to_word_names(mask, degree)
    return "0" if not names else " + ".join(names)


def multiply_masks(left: int, left_degree: int, right: int, right_degree: int) -> int:
    result = 0
    output_index = WORD_INDEX[left_degree + right_degree]
    for i in bit_indices(left):
        left_word = WORDS[left_degree][i]
        for j in bit_indices(right):
            result ^= 1 << output_index[left_word + WORDS[right_degree][j]]
    return result


def derive_word(word: Word, generator_differentials: Sequence[int]) -> int:
    """Differentiate one word, returning a bit mask in degree |word|+1."""

    degree = sum(GEN_WEIGHTS[g] for g in word)
    output_index = WORD_INDEX[degree + 1]
    result = 0
    for position, generator in enumerate(word):
        image_degree = GEN_WEIGHTS[generator] + 1
        image_mask = generator_differentials[generator]
        prefix = word[:position]
        suffix = word[position + 1 :]
        for image_index in bit_indices(image_mask):
            replacement = WORDS[image_degree][image_index]
            result ^= 1 << output_index[prefix + replacement + suffix]
    return result


def derive_mask(mask: int, degree: int, generator_differentials: Sequence[int]) -> int:
    result = 0
    for index in bit_indices(mask):
        result ^= derive_word(WORDS[degree][index], generator_differentials)
    return result


def substitute_word(word: Word, generator_images: Sequence[int]) -> int:
    """Apply a degree-preserving algebra map to a word."""

    result = 1  # the empty word in degree zero
    result_degree = 0
    for generator in word:
        image_degree = GEN_WEIGHTS[generator]
        result = multiply_masks(
            result, result_degree, generator_images[generator], image_degree
        )
        result_degree += image_degree
    return result


def substitute_mask(mask: int, degree: int, generator_images: Sequence[int]) -> int:
    result = 0
    for index in bit_indices(mask):
        result ^= substitute_word(WORDS[degree][index], generator_images)
    return result


def encode_differential(dx: int, dy: int, dz: int) -> int:
    return dx | (dy << DX_DIMENSION) | (dz << (DX_DIMENSION + DY_DIMENSION))


def decode_differential(code: int) -> Tuple[int, int, int]:
    dx = code & ((1 << DX_DIMENSION) - 1)
    dy = (code >> DX_DIMENSION) & ((1 << DY_DIMENSION) - 1)
    dz = (code >> (DX_DIMENSION + DY_DIMENSION)) & ((1 << DZ_DIMENSION) - 1)
    return dx, dy, dz


Z_IN_DEGREE_2 = WORD_INDEX[2][(2,)]
Z_BIT_IN_DEGREE_2 = 1 << Z_IN_DEGREE_2
PURE_DEGREE_2_MASK = Z_BIT_IN_DEGREE_2 - 1


def build_enumeration_tables() -> Tuple[List[List[int]], List[List[int]], List[int]]:
    """Precompute d^2(x), d^2(y) constant parts and the quadratic z part."""

    kx_table = [[0] * (1 << DY_DIMENSION) for _ in range(1 << DX_DIMENSION)]
    ky_table = [[0] * (1 << DY_DIMENSION) for _ in range(1 << DX_DIMENSION)]
    zero_z = 0
    for dx in range(1 << DX_DIMENSION):
        for dy in range(1 << DY_DIMENSION):
            images = (dx, dy, zero_z)
            kx_table[dx][dy] = derive_mask(dx & PURE_DEGREE_2_MASK, 2, images)
            ky_table[dx][dy] = derive_mask(dy & PURE_DEGREE_2_MASK, 2, images)

    # q_z[dz] is the part of d(dz) obtained by differentiating occurrences
    # of z in those monomials of dz, with d(x)=d(y)=0 and d(z)=dz.
    q_z = [0] * (1 << DZ_DIMENSION)
    for dz in range(1 << DZ_DIMENSION):
        q_z[dz] = derive_mask(dz, 3, (0, 0, dz))
    return kx_table, ky_table, q_z


KX_TABLE, KY_TABLE, QZ_TABLE = build_enumeration_tables()


def base_dz_columns(dx: int, dy: int) -> List[int]:
    images = (dx, dy, 0)
    return [derive_word(word, images) for word in WORDS[3]]


def subset_xor(columns: Sequence[int], mask: int) -> int:
    result = 0
    for index in bit_indices(mask):
        result ^= columns[index]
    return result


def d2_masks_fast(dx: int, dy: int, dz: int, dz_columns: Sequence[int] | None = None) -> Tuple[int, int, int]:
    if dz_columns is None:
        dz_columns = base_dz_columns(dx, dy)
    dx_has_z = (dx >> Z_IN_DEGREE_2) & 1
    dy_has_z = (dy >> Z_IN_DEGREE_2) & 1
    d2x = KX_TABLE[dx][dy] ^ (dz if dx_has_z else 0)
    d2y = KY_TABLE[dx][dy] ^ (dz if dy_has_z else 0)
    d2z = subset_xor(dz_columns, dz) ^ QZ_TABLE[dz]
    return d2x, d2y, d2z


def is_differential_fast(dx: int, dy: int, dz: int, dz_columns: Sequence[int] | None = None) -> bool:
    return d2_masks_fast(dx, dy, dz, dz_columns) == (0, 0, 0)


def enumerate_differentials_pruned() -> List[int]:
    """Exhaustive enumeration using the rank-zero/rank-one split."""

    valid: List[int] = []
    for dx in range(1 << DX_DIMENSION):
        dx_has_z = (dx >> Z_IN_DEGREE_2) & 1
        for dy in range(1 << DY_DIMENSION):
            dy_has_z = (dy >> Z_IN_DEGREE_2) & 1
            kx = KX_TABLE[dx][dy]
            ky = KY_TABLE[dx][dy]
            dz_columns = base_dz_columns(dx, dy)
            if dx_has_z or dy_has_z:
                # At least one of d^2(x)=0 or d^2(y)=0 uniquely determines dz.
                dz = kx if dx_has_z else ky
                if dz >= (1 << DZ_DIMENSION):
                    raise AssertionError("degree-three mask overflow")
                if (kx ^ (dz if dx_has_z else 0)) != 0:
                    continue
                if (ky ^ (dz if dy_has_z else 0)) != 0:
                    continue
                if (subset_xor(dz_columns, dz) ^ QZ_TABLE[dz]) == 0:
                    valid.append(encode_differential(dx, dy, dz))
            else:
                if kx or ky:
                    continue
                base_subset = [0] * (1 << DZ_DIMENSION)
                for dz in range(1, 1 << DZ_DIMENSION):
                    least = dz & -dz
                    index = least.bit_length() - 1
                    base_subset[dz] = base_subset[dz ^ least] ^ dz_columns[index]
                for dz in range(1 << DZ_DIMENSION):
                    if (base_subset[dz] ^ QZ_TABLE[dz]) == 0:
                        valid.append(encode_differential(dx, dy, dz))
    return sorted(valid)


def enumerate_differentials_full_scan() -> List[int]:
    """A literal 2^22 scan, used as a full-space cross-check."""

    valid: List[int] = []
    for dx in range(1 << DX_DIMENSION):
        dx_has_z = (dx >> Z_IN_DEGREE_2) & 1
        for dy in range(1 << DY_DIMENSION):
            dy_has_z = (dy >> Z_IN_DEGREE_2) & 1
            dz_columns = base_dz_columns(dx, dy)
            base_subset = [0] * (1 << DZ_DIMENSION)
            for dz in range(1, 1 << DZ_DIMENSION):
                least = dz & -dz
                index = least.bit_length() - 1
                base_subset[dz] = base_subset[dz ^ least] ^ dz_columns[index]
            kx = KX_TABLE[dx][dy]
            ky = KY_TABLE[dx][dy]
            for dz in range(1 << DZ_DIMENSION):
                d2x = kx ^ (dz if dx_has_z else 0)
                d2y = ky ^ (dz if dy_has_z else 0)
                d2z = base_subset[dz] ^ QZ_TABLE[dz]
                if not (d2x or d2y or d2z):
                    valid.append(encode_differential(dx, dy, dz))
    return sorted(valid)


def mask_to_sparse(mask: int, degree: int) -> Set[Word]:
    return {WORDS[degree][index] for index in bit_indices(mask)}


def sparse_derivative(poly: Set[Word], generator_differentials: Sequence[Set[Word]]) -> Set[Word]:
    """Independent set/symmetric-difference implementation over F_2."""

    result: Set[Word] = set()
    for word in poly:
        for position, generator in enumerate(word):
            prefix = word[:position]
            suffix = word[position + 1 :]
            for replacement in generator_differentials[generator]:
                term = prefix + replacement + suffix
                if term in result:
                    result.remove(term)
                else:
                    result.add(term)
    return result


def is_differential_sparse(code: int) -> bool:
    dx, dy, dz = decode_differential(code)
    images = (
        mask_to_sparse(dx, 2),
        mask_to_sparse(dy, 2),
        mask_to_sparse(dz, 3),
    )
    return all(not sparse_derivative(image, images) for image in images)


@dataclass(frozen=True)
class Automorphism:
    identifier: int
    ux: int
    uy: int
    translation: int
    images: Tuple[int, int, int]


def build_automorphisms() -> List[Automorphism]:
    automorphisms: List[Automorphism] = []
    for ux in (1, 2, 3):
        for uy in (1, 2, 3):
            if ux == uy:
                continue
            for translation in range(1 << 4):
                identifier = len(automorphisms)
                automorphisms.append(
                    Automorphism(
                        identifier=identifier,
                        ux=ux,
                        uy=uy,
                        translation=translation,
                        images=(ux, uy, Z_BIT_IN_DEGREE_2 | translation),
                    )
                )
    return automorphisms


AUTOMORPHISMS = build_automorphisms()
AUT_SIGNATURE_TO_ID = {automorphism.images: automorphism.identifier for automorphism in AUTOMORPHISMS}


def compose_automorphisms(left: Automorphism, right: Automorphism) -> int:
    """Return id(left o right); maps act by substitution on the left."""

    images = tuple(
        substitute_mask(right.images[g], GEN_WEIGHTS[g], left.images)
        for g in range(3)
    )
    return AUT_SIGNATURE_TO_ID[images]


COMPOSITION_TABLE: List[List[int]] = [
    [compose_automorphisms(left, right) for right in AUTOMORPHISMS]
    for left in AUTOMORPHISMS
]
IDENTITY_SIGNATURE = (1, 2, Z_BIT_IN_DEGREE_2)
IDENTITY_ID = AUT_SIGNATURE_TO_ID[IDENTITY_SIGNATURE]
INVERSE_IDS: List[int] = []
for g in range(len(AUTOMORPHISMS)):
    inverses = [
        h
        for h in range(len(AUTOMORPHISMS))
        if COMPOSITION_TABLE[g][h] == IDENTITY_ID
        and COMPOSITION_TABLE[h][g] == IDENTITY_ID
    ]
    if len(inverses) != 1:
        raise AssertionError(f"automorphism {g} has {len(inverses)} two-sided inverses")
    INVERSE_IDS.append(inverses[0])


def conjugate_differential_direct(code: int, automorphism_id: int) -> int:
    """Compute phi d phi^{-1}, so d' phi = phi d."""

    differential_images = decode_differential(code)
    phi = AUTOMORPHISMS[automorphism_id]
    phi_inverse = AUTOMORPHISMS[INVERSE_IDS[automorphism_id]]
    output_images: List[int] = []
    for generator in range(3):
        degree = GEN_WEIGHTS[generator]
        inverse_image = phi_inverse.images[generator]
        differentiated = derive_mask(inverse_image, degree, differential_images)
        output_images.append(substitute_mask(differentiated, degree + 1, phi.images))
    return encode_differential(*output_images)


ACTION_COLUMNS: List[List[int]] = []
for automorphism_id in range(len(AUTOMORPHISMS)):
    ACTION_COLUMNS.append(
        [
            conjugate_differential_direct(1 << parameter, automorphism_id)
            for parameter in range(PARAMETER_DIMENSION)
        ]
    )


def apply_action(automorphism_id: int, code: int) -> int:
    return subset_xor(ACTION_COLUMNS[automorphism_id], code)


def gf2_rank(columns: Iterable[int]) -> int:
    pivots: Dict[int, int] = {}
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


def differential_ranks_and_cohomology(code: int, max_cohomology_degree: int = 4) -> Tuple[List[int], List[int]]:
    images = decode_differential(code)
    ranks: List[int] = []
    for degree in range(max_cohomology_degree + 1):
        columns = [derive_word(word, images) for word in WORDS[degree]]
        ranks.append(gf2_rank(columns))
    cohomology: List[int] = []
    for degree in range(max_cohomology_degree + 1):
        incoming_rank = ranks[degree - 1] if degree else 0
        cohomology.append(DIMENSIONS[degree] - ranks[degree] - incoming_rank)
    return ranks, cohomology


def indecomposable_rank(code: int) -> int:
    dx, dy, _ = decode_differential(code)
    return int(bool((dx | dy) & Z_BIT_IN_DEGREE_2))


def differential_record(code: int, orbit: Set[int], stabilizer_ids: List[int], orbit_id: int) -> Dict[str, object]:
    dx, dy, dz = decode_differential(code)
    ranks, cohomology = differential_ranks_and_cohomology(code)
    rank = indecomposable_rank(code)
    return {
        "orbit_id": orbit_id,
        "canonical_code_decimal": code,
        "canonical_code_hex": f"0x{code:06x}",
        "parameter_bits_lsb_first": f"{code:022b}"[::-1],
        "dx_mask": dx,
        "dy_mask": dy,
        "dz_mask": dz,
        "dx_terms": mask_to_word_names(dx, 2),
        "dy_terms": mask_to_word_names(dy, 2),
        "dz_terms": mask_to_word_names(dz, 3),
        "dx": polynomial_name(dx, 2),
        "dy": polynomial_name(dy, 2),
        "dz": polynomial_name(dz, 3),
        "indecomposable_differential_rank": rank,
        "minimal": rank == 0,
        "orbit_size": len(orbit),
        "stabilizer_size": len(stabilizer_ids),
        "stabilizer_automorphism_ids": stabilizer_ids,
        "differential_map_ranks_d0_through_d4": ranks,
        "cohomology_dimensions_H0_through_H4": cohomology,
    }


def matrix_columns_to_rows(ux: int, uy: int) -> List[List[int]]:
    return [
        [ux & 1, uy & 1],
        [(ux >> 1) & 1, (uy >> 1) & 1],
    ]


def automorphism_records() -> List[Dict[str, object]]:
    records: List[Dict[str, object]] = []
    for automorphism in AUTOMORPHISMS:
        inverse_id = INVERSE_IDS[automorphism.identifier]
        records.append(
            {
                "automorphism_id": automorphism.identifier,
                "matrix_columns": matrix_columns_to_rows(automorphism.ux, automorphism.uy),
                "phi_x": polynomial_name(automorphism.ux, 1),
                "phi_y": polynomial_name(automorphism.uy, 1),
                "translation_mask_in_xx_xy_yx_yy_basis": automorphism.translation,
                "translation_terms": mask_to_word_names(automorphism.translation, 2),
                "phi_z": polynomial_name(Z_BIT_IN_DEGREE_2 | automorphism.translation, 2),
                "inverse_automorphism_id": inverse_id,
            }
        )
    return records


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def sha256_u24_sequence(codes: Iterable[int]) -> str:
    """Hash a prescribed sequence of 22-bit codes as unsigned little-endian u24."""

    digest = hashlib.sha256()
    for code in codes:
        if not 0 <= code < (1 << 24):
            raise ValueError(code)
        digest.update(code.to_bytes(3, "little"))
    return digest.hexdigest()


def json_dump_deterministic(path: Path, value: object) -> None:
    path.write_text(
        json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )


def run_self_tests(valid_codes: List[int], full_scan_codes: List[int], random_sample_size: int) -> Dict[str, object]:
    expected_dimensions = [1, 2, 5, 12, 29, 70, 169]
    if DIMENSIONS != expected_dimensions:
        raise AssertionError((DIMENSIONS, expected_dimensions))
    for n in range(2, MAX_DEGREE + 1):
        if DIMENSIONS[n] != 2 * DIMENSIONS[n - 1] + DIMENSIONS[n - 2]:
            raise AssertionError("weighted-word recurrence failed")

    if len(AUTOMORPHISMS) != 96 or len(AUT_SIGNATURE_TO_ID) != 96:
        raise AssertionError("graded automorphism group must have order 96")
    if any(len(set(row)) != 96 for row in COMPOSITION_TABLE):
        raise AssertionError("group multiplication rows are not permutations")
    for a in range(96):
        for b in range(96):
            if COMPOSITION_TABLE[a][b] not in range(96):
                raise AssertionError("group not closed")
    # Full associativity check: 96^3 = 884,736 table comparisons.
    for a in range(96):
        for b in range(96):
            ab = COMPOSITION_TABLE[a][b]
            for c in range(96):
                if COMPOSITION_TABLE[ab][c] != COMPOSITION_TABLE[a][COMPOSITION_TABLE[b][c]]:
                    raise AssertionError("group associativity failed")

    if valid_codes != full_scan_codes:
        raise AssertionError("pruned enumeration disagrees with literal 2^22 scan")

    valid_set = set(valid_codes)
    # Independent sparse-word verification on every accepted differential.
    for code in valid_codes:
        if not is_differential_sparse(code):
            raise AssertionError(f"sparse d^2 check rejected valid code {code}")

    # Check d^2 on every weighted-word basis element through degree four for
    # every accepted differential (the second derivative lands through A^6).
    word_basis_d2_checks = 0
    for code in valid_codes:
        images = decode_differential(code)
        for degree in range(5):
            for word in WORDS[degree]:
                first = derive_word(word, images)
                second = derive_mask(first, degree + 1, images)
                if second:
                    raise AssertionError(
                        f"d^2 failed on word {word_name(word)} for code {code}"
                    )
                word_basis_d2_checks += 1

    rng = random.Random(RANDOM_SEED)
    sampled_codes = [rng.randrange(1 << PARAMETER_DIMENSION) for _ in range(random_sample_size)]
    sampled_codes.extend([0, (1 << PARAMETER_DIMENSION) - 1])
    for code in sampled_codes:
        dx, dy, dz = decode_differential(code)
        fast = is_differential_fast(dx, dy, dz)
        sparse = is_differential_sparse(code)
        if fast != sparse:
            raise AssertionError(f"random fast/sparse d^2 disagreement at {code}")

    # Compiled conjugation is checked against direct phi d phi^{-1}.
    for automorphism_id in range(96):
        for parameter in range(PARAMETER_DIMENSION):
            code = 1 << parameter
            if apply_action(automorphism_id, code) != conjugate_differential_direct(code, automorphism_id):
                raise AssertionError("compiled action column mismatch")
    for _ in range(2000):
        automorphism_id = rng.randrange(96)
        code = rng.randrange(1 << PARAMETER_DIMENSION)
        if apply_action(automorphism_id, code) != conjugate_differential_direct(code, automorphism_id):
            raise AssertionError("compiled/direct conjugation mismatch")

    # Action direction: A_phi(A_psi(d)) = A_(phi o psi)(d).
    for _ in range(5000):
        phi = rng.randrange(96)
        psi = rng.randrange(96)
        code = rng.randrange(1 << PARAMETER_DIMENSION)
        composed = COMPOSITION_TABLE[phi][psi]
        if apply_action(phi, apply_action(psi, code)) != apply_action(composed, code):
            raise AssertionError("conjugation action direction mismatch")

    # Full valid-set closure under all 96 conjugations.
    fixed_counts: List[int] = []
    for automorphism_id in range(96):
        fixed = 0
        for code in valid_codes:
            image = apply_action(automorphism_id, code)
            if image not in valid_set:
                raise AssertionError("valid set is not closed under graded automorphisms")
            fixed += int(image == code)
        fixed_counts.append(fixed)

    return {
        "weighted_word_dimensions_A0_through_A6": DIMENSIONS,
        "weighted_word_recurrence": "a_n = 2 a_{n-1} + a_{n-2}",
        "d2_generator_coefficient_equation_slots": 2 * DIMENSIONS[3] + DIMENSIONS[4],
        "d2_equation_slot_breakdown": {"d2x_in_A3": 12, "d2y_in_A3": 12, "d2z_in_A4": 29},
        "candidate_space_size": 1 << PARAMETER_DIMENSION,
        "pruned_vs_literal_full_2pow22_scan": "identical",
        "independent_sparse_d2_crosscheck_all_accepted": len(valid_codes),
        "accepted_d2_word_basis_checks_degrees_0_through_4": word_basis_d2_checks,
        "independent_sparse_d2_random_universe_sample": len(sampled_codes),
        "random_seed": RANDOM_SEED,
        "automorphism_group_size": len(AUTOMORPHISMS),
        "group_closure_pairs_checked": 96 * 96,
        "group_associativity_triples_checked": 96 ** 3,
        "compiled_vs_direct_conjugation_random_checks": 2000,
        "conjugation_composition_direction_random_checks": 5000,
        "valid_set_group_closure_checks": len(valid_codes) * 96,
        "burnside_fixed_counts_by_automorphism_id": fixed_counts,
    }


def build_orbits(valid_codes: List[int]) -> Tuple[List[Dict[str, object]], List[Set[int]]]:
    unseen = set(valid_codes)
    records: List[Dict[str, object]] = []
    orbits: List[Set[int]] = []
    orbit_id = 0
    while unseen:
        canonical = min(unseen)
        orbit = {apply_action(g, canonical) for g in range(96)}
        if not orbit <= unseen:
            raise AssertionError("orbit overlaps a previously removed orbit")
        unseen.difference_update(orbit)
        stabilizer_ids = [g for g in range(96) if apply_action(g, canonical) == canonical]
        if len(orbit) * len(stabilizer_ids) != 96:
            raise AssertionError("orbit-stabilizer identity failed")
        records.append(differential_record(canonical, orbit, stabilizer_ids, orbit_id))
        orbits.append(orbit)
        orbit_id += 1
    return records, orbits


def nested_histogram(records: Sequence[Dict[str, object]]) -> Dict[str, object]:
    by_rank: Dict[str, Dict[str, object]] = {}
    for rank in (0, 1):
        selected = [record for record in records if record["indecomposable_differential_rank"] == rank]
        cohomology_histogram = Counter(
            ",".join(map(str, record["cohomology_dimensions_H0_through_H4"]))
            for record in selected
        )
        orbit_histogram = Counter(str(record["orbit_size"]) for record in selected)
        stabilizer_histogram = Counter(str(record["stabilizer_size"]) for record in selected)
        by_rank[str(rank)] = {
            "orbit_count": len(selected),
            "minimal": rank == 0,
            "orbit_size_histogram": dict(sorted(orbit_histogram.items(), key=lambda item: int(item[0]))),
            "stabilizer_size_histogram": dict(sorted(stabilizer_histogram.items(), key=lambda item: int(item[0]))),
            "cohomology_H0_to_H4_histogram": dict(sorted(cohomology_histogram.items())),
        }
    return by_rank


def write_outputs(output_dir: Path, valid_codes: List[int], records: List[Dict[str, object]], orbits: List[Set[int]], self_tests: Dict[str, object]) -> Dict[str, object]:
    output_dir.mkdir(parents=True, exist_ok=True)
    representatives_path = output_dir / "CodexAIGC.representatives.jsonl"
    group_path = output_dir / "CodexAIGC.automorphism_group.json"
    csv_path = output_dir / "CodexAIGC.orbit_summary.csv"
    summary_path = output_dir / "CodexAIGC.summary.json"
    manifest_path = output_dir / "CodexAIGC.manifest.json"

    with representatives_path.open("w", encoding="utf-8", newline="\n") as stream:
        for record in records:
            stream.write(json.dumps(record, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n")

    group_payload = {
        "convention": {
            "phi_x_phi_y": "columns of M in basis (x,y)",
            "phi_z": "z + t(x,y)",
            "composition": "compose(left,right) = left o right",
            "group_law": "(M,t)*(N,s)=(MN, t + rho(M)s) over F_2",
            "differential_action": "A_phi(d)=phi d phi^{-1}; hence d' phi = phi d",
        },
        "order": 96,
        "identity_automorphism_id": IDENTITY_ID,
        "automorphisms": automorphism_records(),
        "composition_table": COMPOSITION_TABLE,
    }
    json_dump_deterministic(group_path, group_payload)

    with csv_path.open("w", encoding="utf-8-sig", newline="") as stream:
        fieldnames = [
            "orbit_id",
            "canonical_code_decimal",
            "canonical_code_hex",
            "dx",
            "dy",
            "dz",
            "indecomposable_differential_rank",
            "minimal",
            "orbit_size",
            "stabilizer_size",
            "H0",
            "H1",
            "H2",
            "H3",
            "H4",
        ]
        writer = csv.DictWriter(stream, fieldnames=fieldnames)
        writer.writeheader()
        for record in records:
            row = {key: record[key] for key in fieldnames if key not in {"H0", "H1", "H2", "H3", "H4"}}
            for degree, dimension in enumerate(record["cohomology_dimensions_H0_through_H4"]):
                row[f"H{degree}"] = dimension
            writer.writerow(row)

    valid_by_rank = Counter(indecomposable_rank(code) for code in valid_codes)
    orbit_size_histogram = Counter(str(record["orbit_size"]) for record in records)
    stabilizer_size_histogram = Counter(str(record["stabilizer_size"]) for record in records)
    burnside_sum = sum(self_tests["burnside_fixed_counts_by_automorphism_id"])
    burnside_orbits = burnside_sum // 96
    if burnside_sum % 96 or burnside_orbits != len(records):
        raise AssertionError("Burnside orbit count mismatch")
    if sum(len(orbit) for orbit in orbits) != len(valid_codes):
        raise AssertionError("orbit sizes do not sum to valid count")

    summary: Dict[str, object] = {
        "script_version": SCRIPT_VERSION,
        "field": "F_2",
        "algebra": "unital tensor algebra T(x,y,z)",
        "generator_degrees": {"x": 1, "y": 1, "z": 2},
        "differential_degree": 1,
        "basis_order": {
            "A2": [word_name(word) for word in WORDS[2]],
            "A3": [word_name(word) for word in WORDS[3]],
            "parameter_code": "dx bits 0..4, dy bits 5..9, dz bits 10..21; each block follows the displayed basis",
        },
        "automorphism_group": {
            "description": "GL(2,2) acting on degree-one generators, semidirect with all 16 quadratic translations z -> z+t",
            "order": 96,
            "composition": "(M,t)*(N,s)=(MN,t+rho(M)s) for left-after-right composition",
            "action_on_differentials": "d -> phi d phi^{-1}",
        },
        "candidate_differentials": 1 << PARAMETER_DIMENSION,
        "valid_differentials": len(valid_codes),
        "valid_code_set_sha256_le_u24": sha256_u24_sequence(valid_codes),
        "valid_differentials_by_indecomposable_rank": {str(key): value for key, value in sorted(valid_by_rank.items())},
        "minimal_differentials": valid_by_rank[0],
        "nonminimal_differentials": valid_by_rank[1],
        "dg_isomorphism_orbits": len(records),
        "canonical_representative_code_sequence_sha256_le_u24": sha256_u24_sequence(
            int(record["canonical_code_decimal"]) for record in records
        ),
        "orbit_size_histogram": dict(sorted(orbit_size_histogram.items(), key=lambda item: int(item[0]))),
        "stabilizer_size_histogram": dict(sorted(stabilizer_size_histogram.items(), key=lambda item: int(item[0]))),
        "orbits_by_indecomposable_rank": nested_histogram(records),
        "orbit_size_sum": sum(record["orbit_size"] for record in records),
        "burnside_fixed_point_sum": burnside_sum,
        "burnside_orbit_count": burnside_orbits,
        "self_tests": self_tests,
    }
    json_dump_deterministic(summary_path, summary)

    script_path = Path(__file__).resolve()
    artifact_paths = [script_path, representatives_path, group_path, csv_path, summary_path]
    readme_path = output_dir / "CodexAIGC.README.md"
    if readme_path.exists():
        artifact_paths.append(readme_path)
    equations_path = output_dir / "CodexAIGC.coefficient_equations.md"
    if equations_path.exists():
        artifact_paths.append(equations_path)
    manifest = {
        "sha256": {path.name: sha256_file(path) for path in artifact_paths},
        "representative_count": len(records),
        "valid_differential_count": len(valid_codes),
    }
    json_dump_deterministic(manifest_path, manifest)
    manifest["manifest_sha256"] = sha256_file(manifest_path)
    return {"summary": summary, "manifest": manifest}


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output-dir",
        type=Path,
        default=Path(__file__).resolve().parent,
        help="directory for deterministic CodexAIGC.* outputs",
    )
    parser.add_argument(
        "--random-sample-size",
        type=int,
        default=25000,
        help="independent sparse-word d^2 checks on random points of the 2^22 universe",
    )
    args = parser.parse_args(argv)

    started = time.perf_counter()
    print("[1/6] pruned exhaustive enumeration", flush=True)
    valid_codes = enumerate_differentials_pruned()
    print(f"      valid={len(valid_codes)}", flush=True)
    print("[2/6] literal full 2^22 scan", flush=True)
    full_scan_codes = enumerate_differentials_full_scan()
    print(f"      valid={len(full_scan_codes)}", flush=True)
    print("[3/6] word/group/d^2/action self-tests", flush=True)
    self_tests = run_self_tests(valid_codes, full_scan_codes, args.random_sample_size)
    print("[4/6] graded-automorphism orbits", flush=True)
    records, orbits = build_orbits(valid_codes)
    print(f"      orbits={len(records)}", flush=True)
    print("[5/6] Burnside/orbit-stabilizer/cohomology summaries", flush=True)
    result = write_outputs(args.output_dir, valid_codes, records, orbits, self_tests)
    print("[6/6] deterministic artifacts and SHA-256 manifest", flush=True)
    final_elapsed = time.perf_counter() - started
    summary = result["summary"]
    manifest = result["manifest"]
    print(
        json.dumps(
            {
                "valid_differentials": summary["valid_differentials"],
                "dg_isomorphism_orbits": summary["dg_isomorphism_orbits"],
                "minimal_differentials": summary["minimal_differentials"],
                "nonminimal_differentials": summary["nonminimal_differentials"],
                "burnside_orbit_count": summary["burnside_orbit_count"],
                "representatives_sha256": manifest["sha256"]["CodexAIGC.representatives.jsonl"],
                "manifest_sha256": manifest["manifest_sha256"],
                "wall_clock_seconds": final_elapsed,
            },
            indent=2,
            sort_keys=True,
        ),
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
