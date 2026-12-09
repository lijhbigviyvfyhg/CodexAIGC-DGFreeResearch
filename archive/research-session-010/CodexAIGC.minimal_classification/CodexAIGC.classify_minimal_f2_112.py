#!/usr/bin/env python3
"""Human-readable minimal classification for F2<x,y,z>, weights (1,1,2).

This is a self-contained finite computation of the classification data

    (B, chi_L, chi_R, [t] in HH^3(B, _chi_L F2_chi_R)) / Aut(B).

It also reconstructs the corresponding differential, takes its full
96-element graded-automorphism orbit, and matches the canonical code against
the independently frozen 78 minimal representatives.

Conventions:
  * U = span(x,y), B = U^* with dual basis (e,f).
  * A tensor in U^{tensor n} is a bit mask in lexicographic word order.
  * A 2D product is encoded by q(x), q(y), four bits each, in xx,xy,yx,yy.
  * The Hochschild differential has all plus signs because char(F2)=2.
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
import math
import sys
from collections import Counter
from pathlib import Path
from typing import Dict, Iterable, List, Sequence, Set, Tuple


ROOT = Path(__file__).resolve().parent
FROZEN_REPRESENTATIVES = (
    ROOT.parent
    / "CodexAIGC.enumeration_independent"
    / "CodexAIGC.representatives.jsonl"
)
FROZEN_ENUMERATOR = (
    ROOT.parent
    / "CodexAIGC.enumeration_independent"
    / "CodexAIGC.enumerate_f2_112.py"
)

TENSOR_WORDS = {
    n: [format(i, f"0{n}b").replace("0", "x").replace("1", "y")
        for i in range(1 << n)]
    for n in range(1, 5)
}
DEGREE2_WORDS = ("xx", "xy", "yx", "yy", "z")
DEGREE3_WORDS = (
    "xxx", "xxy", "xyx", "xyy", "yxx", "yxy", "yyx", "yyy",
    "xz", "yz", "zx", "zy",
)

Vector = int
Tensor = int
QMap = Tuple[int, int]
Matrix = Tuple[int, int]  # images of x,y as bit vectors (matrix columns)
Pair = Tuple[int, int]


def bits(mask: int) -> Iterable[int]:
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def xor_subset(columns: Sequence[int], selector: int) -> int:
    value = 0
    for i in bits(selector):
        value ^= columns[i]
    return value


def span(columns: Iterable[int]) -> Set[int]:
    values = {0}
    for column in columns:
        values |= {value ^ column for value in tuple(values)}
    return values


def gf2_rank(columns: Iterable[int]) -> int:
    pivots: Dict[int, int] = {}
    for initial in columns:
        value = initial
        while value:
            pivot = value.bit_length() - 1
            if pivot in pivots:
                value ^= pivots[pivot]
            else:
                pivots[pivot] = value
                break
    return len(pivots)


def tuple_from_index(index: int, length: int) -> Tuple[int, ...]:
    return tuple((index >> (length - 1 - i)) & 1 for i in range(length))


def index_from_tuple(word: Sequence[int]) -> int:
    index = 0
    for letter in word:
        index = (index << 1) | letter
    return index


def pure_tensor(vectors: Sequence[Vector]) -> Tensor:
    """Tensor product of vectors in U, encoded as a bit mask."""

    terms = {()}
    for vector in vectors:
        terms = {
            prefix + (basis,)
            for prefix in terms
            for basis in bits(vector)
        }
    result = 0
    for word in terms:
        result ^= 1 << index_from_tuple(word)
    return result


def transform_vector(matrix: Matrix, vector: Vector) -> Vector:
    result = 0
    for i in bits(vector):
        result ^= matrix[i]
    return result


def transform_tensor(matrix: Matrix, tensor: Tensor, degree: int) -> Tensor:
    result = 0
    for index in bits(tensor):
        word = tuple_from_index(index, degree)
        result ^= pure_tensor([matrix[letter] for letter in word])
    return result


GL2: List[Matrix] = [
    (first, second)
    for first in (1, 2, 3)
    for second in (1, 2, 3)
    if first != second
]


def compose(left: Matrix, right: Matrix) -> Matrix:
    """Matrix of left after right."""

    return (
        transform_vector(left, right[0]),
        transform_vector(left, right[1]),
    )


IDENTITY: Matrix = (1, 2)


def inverse(matrix: Matrix) -> Matrix:
    matches = [
        candidate for candidate in GL2
        if compose(matrix, candidate) == IDENTITY
        and compose(candidate, matrix) == IDENTITY
    ]
    assert len(matches) == 1
    return matches[0]


def matrix_rows(matrix: Matrix) -> List[List[int]]:
    return [
        [matrix[0] & 1, matrix[1] & 1],
        [(matrix[0] >> 1) & 1, (matrix[1] >> 1) & 1],
    ]


def transpose_matrix(matrix: Matrix) -> Matrix:
    rows = matrix_rows(matrix)
    return (
        rows[0][0] | (rows[0][1] << 1),
        rows[1][0] | (rows[1][1] << 1),
    )


def dual_algebra_matrix(coalgebra_matrix: Matrix) -> Matrix:
    """For coalgebra P, return the B-automorphism (P^{-1})^*."""

    return transpose_matrix(inverse(coalgebra_matrix))


def q_linear(qmap: QMap, vector: Vector) -> Tensor:
    result = 0
    for i in bits(vector):
        result ^= qmap[i]
    return result


def replace_one(tensor: Tensor, degree: int, position: int, qmap: QMap) -> Tensor:
    result = 0
    for index in bits(tensor):
        word = tuple_from_index(index, degree)
        for pair_index in bits(qmap[word[position]]):
            pair = tuple_from_index(pair_index, 2)
            new_word = word[:position] + pair + word[position + 1:]
            result ^= 1 << index_from_tuple(new_word)
    return result


def is_coassociative(qmap: QMap) -> bool:
    return all(
        replace_one(qmap[g], 2, 0, qmap)
        == replace_one(qmap[g], 2, 1, qmap)
        for g in range(2)
    )


def transform_q(qmap: QMap, matrix: Matrix) -> QMap:
    matrix_inverse = inverse(matrix)
    images: List[int] = []
    for generator in range(2):
        source = transform_vector(matrix_inverse, 1 << generator)
        images.append(transform_tensor(matrix, q_linear(qmap, source), 2))
    return images[0], images[1]


def pack_q(qmap: QMap) -> int:
    return qmap[0] | (qmap[1] << 4)


def unpack_q(code: int) -> QMap:
    return code & 15, (code >> 4) & 15


def characters(qmap: QMap) -> List[Vector]:
    return [
        vector for vector in range(4)
        if q_linear(qmap, vector) == pure_tensor((vector, vector))
    ]


def hochschild_apply(
    qmap: QMap,
    left_character: Vector,
    right_character: Vector,
    cochain: Tensor,
    degree: int,
) -> Tensor:
    result = 0
    for index in bits(cochain):
        word = tuple_from_index(index, degree)
        for left_basis in bits(left_character):
            result ^= 1 << index_from_tuple((left_basis,) + word)
        for position in range(degree):
            basis_tensor = 1 << index
            result ^= replace_one(basis_tensor, degree, position, qmap)
        for right_basis in bits(right_character):
            result ^= 1 << index_from_tuple(word + (right_basis,))
    return result


def hochschild_columns(
    qmap: QMap,
    left_character: Vector,
    right_character: Vector,
    degree: int,
) -> List[Tensor]:
    return [
        hochschild_apply(
            qmap, left_character, right_character, 1 << i, degree
        )
        for i in range(1 << degree)
    ]


def canonical_coset(value: int, boundary_space: Set[int]) -> int:
    return min(value ^ boundary for boundary in boundary_space)


def hochschild_data(qmap: QMap, pair: Pair) -> Dict[str, object]:
    left_character, right_character = pair
    d2_columns = hochschild_columns(
        qmap, left_character, right_character, 2
    )
    d3_columns = hochschild_columns(
        qmap, left_character, right_character, 3
    )
    boundaries = span(d2_columns)
    cocycles = {
        value for value in range(1 << 8)
        if xor_subset(d3_columns, value) == 0
    }
    assert boundaries <= cocycles
    class_representatives = sorted({
        canonical_coset(value, boundaries) for value in cocycles
    })
    assert len(cocycles) % len(boundaries) == 0
    assert len(class_representatives) == len(cocycles) // len(boundaries)
    return {
        "d2_columns": d2_columns,
        "d3_columns": d3_columns,
        "boundaries": boundaries,
        "cocycles": cocycles,
        "classes": class_representatives,
        "rank_d2": gf2_rank(d2_columns),
        "rank_d3": gf2_rank(d3_columns),
        "dim_z3": int(math.log2(len(cocycles))),
        "dim_b3": int(math.log2(len(boundaries))),
        "dim_hh3": int(math.log2(len(class_representatives))),
    }


def multiply_b(qmap: QMap, left: Vector, right: Vector) -> Vector:
    product = 0
    for output_basis in range(2):
        coefficient = 0
        for left_basis in bits(left):
            for right_basis in bits(right):
                pair_index = (left_basis << 1) | right_basis
                coefficient ^= (qmap[output_basis] >> pair_index) & 1
        product |= coefficient << output_basis
    return product


def algebra_automorphisms(qmap: QMap) -> List[Matrix]:
    autos = []
    for matrix in GL2:
        if all(
            transform_vector(matrix, multiply_b(qmap, u, v))
            == multiply_b(
                qmap,
                transform_vector(matrix, u),
                transform_vector(matrix, v),
            )
            for u in range(4)
            for v in range(4)
        ):
            autos.append(matrix)
    return autos


def vector_name(vector: Vector, first: str, second: str) -> str:
    terms = []
    if vector & 1:
        terms.append(first)
    if vector & 2:
        terms.append(second)
    return "0" if not terms else "+".join(terms)


def tensor_name(tensor: Tensor, degree: int) -> str:
    terms = [TENSOR_WORDS[degree][i] for i in bits(tensor)]
    return "0" if not terms else "+".join(terms)


def character_name(character: Vector) -> str:
    return f"chi_{character & 1}{(character >> 1) & 1}"


def multiplication_table(qmap: QMap) -> Dict[str, str]:
    names = ("e", "f")
    table: Dict[str, str] = {}
    for i in range(2):
        for j in range(2):
            table[f"{names[i]}{names[j]}"] = vector_name(
                multiply_b(qmap, 1 << i, 1 << j), "e", "f"
            )
    return table


def algebra_properties(qmap: QMap) -> Dict[str, object]:
    table = multiplication_table(qmap)
    units = [
        u for u in range(1, 4)
        if all(
            multiply_b(qmap, u, v) == v
            and multiply_b(qmap, v, u) == v
            for v in range(4)
        )
    ]
    idempotents = [
        u for u in range(1, 4) if multiply_b(qmap, u, u) == u
    ]
    return {
        "commutative": table["ef"] == table["fe"],
        "zero_multiplication": all(value == "0" for value in table.values()),
        "two_sided_units": [vector_name(u, "e", "f") for u in units],
        "nonzero_idempotents": [
            vector_name(u, "e", "f") for u in idempotents
        ],
    }


def matrix_action_text(matrix: Matrix, first: str, second: str) -> str:
    return (
        f"{first}->{vector_name(matrix[0], first, second)}, "
        f"{second}->{vector_name(matrix[1], first, second)}"
    )


def pack_differential(qmap: QMap, pair: Pair, t: Tensor) -> int:
    left_character, right_character = pair
    dx = qmap[0]
    dy = qmap[1]
    dz = t | (left_character << 8) | (right_character << 10)
    return dx | (dy << 5) | (dz << 10)


def unpack_minimal_differential(code: int) -> Tuple[QMap, Pair, Tensor]:
    dx = code & 31
    dy = (code >> 5) & 31
    assert not (dx & 16) and not (dy & 16)
    dz = (code >> 10) & 4095
    qmap = (dx & 15, dy & 15)
    return qmap, ((dz >> 8) & 3, (dz >> 10) & 3), dz & 255


def differential_text(qmap: QMap, pair: Pair, t: Tensor) -> Dict[str, str]:
    left_character, right_character = pair
    dz_terms = [TENSOR_WORDS[3][i] for i in bits(t)]
    if left_character & 1:
        dz_terms.append("xz")
    if left_character & 2:
        dz_terms.append("yz")
    if right_character & 1:
        dz_terms.append("zx")
    if right_character & 2:
        dz_terms.append("zy")
    return {
        "dx": tensor_name(qmap[0], 2),
        "dy": tensor_name(qmap[1], 2),
        "dz": "0" if not dz_terms else "+".join(dz_terms),
    }


def minimal_action(
    qmap: QMap,
    pair: Pair,
    t: Tensor,
    matrix: Matrix,
    translation: Tensor,
) -> Tuple[QMap, Pair, Tensor]:
    qprime = transform_q(qmap, matrix)
    aprime = transform_vector(matrix, pair[0])
    bprime = transform_vector(matrix, pair[1])
    transformed_t = transform_tensor(matrix, t, 3)
    coboundary = hochschild_apply(
        qprime, aprime, bprime, translation, 2
    )
    return qprime, (aprime, bprime), transformed_t ^ coboundary


def full_orbit_codes(qmap: QMap, pair: Pair, t: Tensor) -> Set[int]:
    return {
        pack_differential(*minimal_action(qmap, pair, t, matrix, h))
        for matrix in GL2
        for h in range(16)
    }


def full_canonical_code(qmap: QMap, pair: Pair, t: Tensor) -> Tuple[int, int]:
    orbit = full_orbit_codes(qmap, pair, t)
    return min(orbit), len(orbit)


def load_frozen_minimal_records() -> Dict[int, Dict[str, object]]:
    records: Dict[int, Dict[str, object]] = {}
    with FROZEN_REPRESENTATIVES.open("r", encoding="utf-8") as stream:
        for line in stream:
            record = json.loads(line)
            if record["minimal"]:
                records[int(record["canonical_code_decimal"])] = record
    assert len(records) == 78
    return records


def load_independent_enumerator():
    """Load the frozen direct-substitution implementation for cross-checking."""

    module_name = "CodexAIGC_frozen_enum_for_minimal_crosscheck"
    spec = importlib.util.spec_from_file_location(module_name, FROZEN_ENUMERATOR)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[module_name] = module
    spec.loader.exec_module(module)
    return module


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def json_safe_hh(hh: Dict[str, object]) -> Dict[str, object]:
    return {
        "rank_delta2": hh["rank_d2"],
        "rank_delta3": hh["rank_d3"],
        "dim_Z3": hh["dim_z3"],
        "dim_B3": hh["dim_b3"],
        "dim_HH3": hh["dim_hh3"],
        "cocycle_count": len(hh["cocycles"]),
        "boundary_count": len(hh["boundaries"]),
        "class_count": len(hh["classes"]),
        "canonical_class_representatives": [
            {
                "mask": value,
                "terms": tensor_name(value, 3),
            }
            for value in hh["classes"]
        ],
    }


def classify() -> Dict[str, object]:
    # Sanity checks for the finite linear group.
    assert len(GL2) == 6 and IDENTITY in GL2
    assert all(compose(matrix, inverse(matrix)) == IDENTITY for matrix in GL2)

    based_q = [unpack_q(code) for code in range(256) if is_coassociative(unpack_q(code))]
    assert len(based_q) == 28
    assert all(
        multiply_b(qmap, multiply_b(qmap, u, v), w)
        == multiply_b(qmap, u, multiply_b(qmap, v, w))
        for qmap in based_q
        for u in range(4)
        for v in range(4)
        for w in range(4)
    )
    unseen_q = {pack_q(qmap) for qmap in based_q}
    q_orbits: List[Set[int]] = []
    while unseen_q:
        seed = min(unseen_q)
        qmap = unpack_q(seed)
        orbit = {pack_q(transform_q(qmap, matrix)) for matrix in GL2}
        assert orbit <= unseen_q
        unseen_q -= orbit
        q_orbits.append(orbit)
    assert len(q_orbits) == 8

    frozen = load_frozen_minimal_records()
    independent_enumerator = load_independent_enumerator()
    matched_frozen_codes: Set[int] = set()
    all_class_records: List[Dict[str, object]] = []
    algebra_records: List[Dict[str, object]] = []
    total_raw_minimal = 0
    recognition_by_qcode = {
        0x00: "二维零乘法代数",
        0x01: "F2 与一维零代数的直积（整体无幺）",
        0x08: "三步零幂代数：f^2=e，其余积为零",
        0x21: "左幺、非右幺的三角代数 span(E11,E12)",
        0x41: "B3 的反代数；右幺、非左幺",
        0x61: "对偶数代数 F2[epsilon]/(epsilon^2)",
        0x7E: "有限域 F4",
        0x81: "分裂代数 F2 x F2",
    }

    for algebra_index, q_orbit in enumerate(sorted(q_orbits, key=min)):
        qcode = min(q_orbit)
        qmap = unpack_q(qcode)
        algebra_id = f"B{algebra_index}"
        coalgebra_auts = [matrix for matrix in GL2 if transform_q(qmap, matrix) == qmap]
        induced_b_auts = [dual_algebra_matrix(matrix) for matrix in coalgebra_auts]
        independent_b_auts = algebra_automorphisms(qmap)
        assert set(induced_b_auts) == set(independent_b_auts)
        chars = characters(qmap)
        assert all(
            (((multiply_b(qmap, u, v) & char).bit_count() & 1)
             == (((u & char).bit_count() & 1) * ((v & char).bit_count() & 1)))
            for char in chars
            for u in range(4)
            for v in range(4)
        )
        pairs = [(a, b) for a in chars for b in chars]
        hh_by_pair = {pair: hochschild_data(qmap, pair) for pair in pairs}

        # Raw minimal differentials with this one based q; multiply by the
        # number of based q's in the GL2 orbit to recover parameter points.
        raw_per_based_q = sum(len(hh_by_pair[pair]["cocycles"]) for pair in pairs)
        total_raw_minimal += len(q_orbit) * raw_per_based_q

        # Ordered-character-pair orbits under Aut(B), represented via the
        # dual coalgebra matrices, which act as a -> P a and b -> P b.
        unseen_pairs = set(pairs)
        pair_orbits: List[Set[Pair]] = []
        while unseen_pairs:
            seed_pair = min(unseen_pairs)
            orbit = {
                (
                    transform_vector(matrix, seed_pair[0]),
                    transform_vector(matrix, seed_pair[1]),
                )
                for matrix in coalgebra_auts
            }
            assert orbit <= unseen_pairs
            unseen_pairs -= orbit
            pair_orbits.append(orbit)

        pair_orbit_metadata: Dict[Pair, Dict[str, object]] = {}
        block_class_count = 0
        for pair_orbit_index, pair_orbit in enumerate(sorted(pair_orbits, key=min)):
            pair_rep = min(pair_orbit)
            stabilizer = [
                matrix for matrix in coalgebra_auts
                if (
                    transform_vector(matrix, pair_rep[0]),
                    transform_vector(matrix, pair_rep[1]),
                ) == pair_rep
            ]
            hh = hh_by_pair[pair_rep]
            unseen_classes = set(hh["classes"])
            class_orbits: List[Set[int]] = []
            while unseen_classes:
                class_seed = min(unseen_classes)
                orbit = {
                    canonical_coset(
                        transform_tensor(matrix, class_seed, 3),
                        hh["boundaries"],
                    )
                    for matrix in stabilizer
                }
                assert orbit <= unseen_classes
                unseen_classes -= orbit
                class_orbits.append(orbit)

            contribution = len(class_orbits)
            class_orbit_histogram = dict(sorted(Counter(
                len(class_orbit) for class_orbit in class_orbits
            ).items()))
            block_class_count += contribution
            orbit_id = f"{algebra_id}.P{pair_orbit_index}"
            for pair in pair_orbit:
                pair_orbit_metadata[pair] = {
                    "pair_orbit_id": orbit_id,
                    "pair_orbit_representative": pair_rep,
                    "pair_orbit_size": len(pair_orbit),
                    "representative_pair_stabilizer_order": len(stabilizer),
                    "dg_orbit_contribution": contribution,
                    "HH3_class_orbit_size_histogram_under_pair_stabilizer": class_orbit_histogram,
                }

            for local_class_index, class_orbit in enumerate(sorted(class_orbits, key=min)):
                t_rep = min(class_orbit)
                canonical_code, calculated_orbit_size = full_canonical_code(
                    qmap, pair_rep, t_rep
                )
                starting_code = pack_differential(qmap, pair_rep, t_rep)
                internal_orbit = full_orbit_codes(qmap, pair_rep, t_rep)
                independent_orbit = {
                    independent_enumerator.apply_action(group_element, starting_code)
                    for group_element in range(96)
                }
                assert internal_orbit == independent_orbit
                assert canonical_code in frozen, (
                    algebra_id, pair_rep, t_rep, canonical_code
                )
                frozen_record = frozen[canonical_code]
                assert calculated_orbit_size == frozen_record["orbit_size"]
                matched_frozen_codes.add(canonical_code)
                canonical_q, canonical_pair, canonical_t = unpack_minimal_differential(
                    canonical_code
                )
                all_class_records.append({
                    "minimal_class_id": f"M{len(all_class_records):02d}",
                    "algebra_id": algebra_id,
                    "pair_orbit_id": orbit_id,
                    "class_within_pair_orbit": local_class_index,
                    "chosen_q_code": qcode,
                    "chosen_character_pair": {
                        "left_mask": pair_rep[0],
                        "left": character_name(pair_rep[0]),
                        "right_mask": pair_rep[1],
                        "right": character_name(pair_rep[1]),
                    },
                    "HH3_dimension": hh["dim_hh3"],
                    "chosen_HH3_class_mask": t_rep,
                    "chosen_HH3_class_terms": tensor_name(t_rep, 3),
                    "HH3_class_orbit_masks_under_pair_stabilizer": sorted(class_orbit),
                    "canonical_DG_code_decimal": canonical_code,
                    "canonical_DG_code_hex": f"0x{canonical_code:06x}",
                    "canonical_DG_differential": differential_text(
                        canonical_q, canonical_pair, canonical_t
                    ),
                    "frozen_orbit_id": frozen_record["orbit_id"],
                    "frozen_orbit_size": frozen_record["orbit_size"],
                    "frozen_stabilizer_size": frozen_record["stabilizer_size"],
                    "frozen_H0_through_H4": frozen_record[
                        "cohomology_dimensions_H0_through_H4"
                    ],
                })

        pair_records = []
        for pair in sorted(pairs):
            hh = hh_by_pair[pair]
            actions = []
            for aut_index, matrix in enumerate(coalgebra_auts):
                target_pair = (
                    transform_vector(matrix, pair[0]),
                    transform_vector(matrix, pair[1]),
                )
                target_hh = hh_by_pair[target_pair]
                assert all(
                    transform_tensor(matrix, class_rep, 3)
                    in target_hh["cocycles"]
                    for class_rep in hh["classes"]
                )
                class_action = {
                    str(class_rep): canonical_coset(
                        transform_tensor(matrix, class_rep, 3),
                        target_hh["boundaries"],
                    )
                    for class_rep in hh["classes"]
                }
                actions.append({
                    "automorphism_index": aut_index,
                    "target_pair_masks": list(target_pair),
                    "target_pair": [
                        character_name(target_pair[0]),
                        character_name(target_pair[1]),
                    ],
                    "HH3_class_action": class_action,
                })
            metadata = pair_orbit_metadata[pair]
            pair_records.append({
                "left_character_mask": pair[0],
                "left_character": character_name(pair[0]),
                "right_character_mask": pair[1],
                "right_character": character_name(pair[1]),
                **json_safe_hh(hh),
                **{
                    key: (
                        list(value) if key == "pair_orbit_representative" else value
                    )
                    for key, value in metadata.items()
                },
                "automorphism_action": actions,
            })

        aut_records = []
        for aut_index, matrix in enumerate(coalgebra_auts):
            b_matrix = dual_algebra_matrix(matrix)
            aut_records.append({
                "automorphism_index": aut_index,
                "coalgebra_matrix_P_rows": matrix_rows(matrix),
                "coalgebra_action": matrix_action_text(matrix, "x", "y"),
                "induced_B_automorphism_g_equals_Pinv_dual_rows": matrix_rows(b_matrix),
                "B_action": matrix_action_text(b_matrix, "e", "f"),
                "character_transport": "a -> P a",
            })

        table = multiplication_table(qmap)
        algebra_records.append({
            "algebra_id": algebra_id,
            "canonical_q_code_decimal": qcode,
            "canonical_q_code_hex": f"0x{qcode:02x}",
            "recognition": recognition_by_qcode[qcode],
            "q": {
                "q(x)": tensor_name(qmap[0], 2),
                "q(y)": tensor_name(qmap[1], 2),
            },
            "multiplication_table": table,
            "properties": algebra_properties(qmap),
            "based_q_orbit_codes": sorted(q_orbit),
            "based_q_orbit_size": len(q_orbit),
            "Aut_B_order": len(coalgebra_auts),
            "automorphisms": aut_records,
            "characters": [
                {
                    "mask": char,
                    "name": character_name(char),
                    "values_on_e_f": [char & 1, (char >> 1) & 1],
                }
                for char in chars
            ],
            "ordered_character_pair_count": len(pairs),
            "raw_minimal_differentials_per_based_q": raw_per_based_q,
            "raw_minimal_parameter_points_in_q_orbit": len(q_orbit) * raw_per_based_q,
            "pair_orbit_count": len(pair_orbits),
            "minimal_DG_orbit_contribution": block_class_count,
            "ordered_character_pairs": pair_records,
        })

    assert total_raw_minimal == 1000
    assert len(all_class_records) == 78
    assert len(matched_frozen_codes) == 78
    assert matched_frozen_codes == set(frozen)

    # Stable ordering of the detailed 78-class table by its theoretical layer.
    # Also record the frozen-code ordering separately to avoid conflating them.
    frozen_order = sorted(matched_frozen_codes)
    frozen_position = {code: i for i, code in enumerate(frozen_order)}
    for record in all_class_records:
        record["frozen_canonical_order_index"] = frozen_position[
            record["canonical_DG_code_decimal"]
        ]

    contribution_histogram = {
        record["algebra_id"]: record["minimal_DG_orbit_contribution"]
        for record in algebra_records
    }
    assert sum(contribution_histogram.values()) == 78

    return {
        "schema_version": "1.0.0",
        "field": "F2",
        "generator_weights": [1, 1, 2],
        "conventions": {
            "free_algebra": "unital associative tensor algebra F2<x,y,z>",
            "differential_degree": 1,
            "minimal": "no linear term on indecomposables",
            "dual_basis": "B=U^*, basis (e,f) dual to (x,y)",
            "character_masks": "bits are values chi(e), chi(f)",
            "HH3_tensor_order": TENSOR_WORDS[3],
            "classification": "(B,chi_L,chi_R,[t]) modulo Aut(B)",
        },
        "verification": {
            "based_coassociative_q_count": len(based_q),
            "two_dimensional_algebra_isomorphism_classes": len(algebra_records),
            "raw_minimal_differentials": total_raw_minimal,
            "minimal_DG_isomorphism_classes": len(all_class_records),
            "matched_frozen_representatives": len(matched_frozen_codes),
            "frozen_representatives_path": str(FROZEN_REPRESENTATIVES),
            "frozen_representatives_sha256": sha256_file(FROZEN_REPRESENTATIVES),
            "frozen_enumerator_path": str(FROZEN_ENUMERATOR),
            "frozen_enumerator_sha256": sha256_file(FROZEN_ENUMERATOR),
            "internal_Hochschild_action_equals_independent_direct_conjugation_on_all_78_classes": True,
            "all_frozen_minimal_codes_matched_exactly_once": True,
        },
        "contribution_by_algebra": contribution_histogram,
        "algebras": algebra_records,
        "minimal_classes": all_class_records,
    }


def markdown_report(data: Dict[str, object]) -> str:
    lines: List[str] = []
    lines += [
        "# F2、权重 (1,1,2) 的 78 个 minimal DG 类：分层表",
        "",
        "本表独立计算并落实已证明的分类：",
        "",
        "```text",
        "minimal DG 类 = (B, chi_L, chi_R, [t] in HH^3_nu(B,_chi_L F2_chi_R)) / Aut(B).",
        "```",
        "",
        "其中 `B=U*`，`U=<x,y>`；`e,f` 是 `x,y` 的对偶基。character `chi_ab` 表示 "
        "`chi(e)=a, chi(f)=b`。所有乘法均为结合但不预设交换或有幺。",
        "",
        "## Hochschild、unitization 与逆变换基约定",
        "",
        "本表中的 `HH^n_nu(B,M)` 专指非幺复形 "
        "`C^n_nu(B,M)=Hom_F2(B^tensor n,M)` 的上同调；character 允许为零。",
        "令外部 unitization `B^+=F2·1 direct_sum B`，并把 "
        "`chi` 延拓为 `hat_chi(lambda·1+b)=lambda+chi(b)`，则此复形逐链等同于 "
        "`B^+` 的 normalized Hochschild 复形。因此",
        "",
        "```text",
        "HH^n_nu(B,M) = HH^n(B^+,M) = Ext^n_{(B^+)^e}(B^+,M).",
        "```",
        "",
        "Ext 在有幺 `(B^+)^e`-模范畴中计算；这里没有含混采用非幺 `B^e` 上的 Ext。"
        "即使某个 B 本身有单位，零 character 仍给非幺 B-作用，不能省略外部 unitization。",
        "",
        "若 DG 换基的 coalgebra 矩阵为 `P`，程序把对应的通常代数自同构记作 "
        "`g=(P^{-1})^vee`。固定 B 后的左作用精确为",
        "",
        "```text",
        "(chi_L,chi_R,[t]) -> "
        "(chi_L o g^{-1}, chi_R o g^{-1}, [t o (g^{-1})^tensor3]).",
        "```",
        "",
        "这里 `P^vee(xi)=xi o P`；这一区分同时记录了 coalgebra 对偶的逆变性和 "
        "Hochschild cochain 的 pullback 方向。",
        "",
        "## 总核验",
        "",
        f"- based coassociative `q`：{data['verification']['based_coassociative_q_count']} 个。",
        f"- `GL(2,2)` 代数同构类：{data['verification']['two_dimensional_algebra_isomorphism_classes']} 个。",
        f"- minimal 平方零微分参数点：{data['verification']['raw_minimal_differentials']} 个。",
        f"- minimal DG 同构类：{data['verification']['minimal_DG_isomorphism_classes']} 个。",
        f"- 与冻结代表逐个匹配：{data['verification']['matched_frozen_representatives']}/78。",
        "",
        "## 第一层：8 个二维结合代数",
        "",
        "| B | 识别 | q(x); q(y) | ee, ef, fe, ff | 交换 | 单位 | \\|Aut(B)\\| | characters | q 轨道 | raw 参数点 | DG 类贡献 |",
        "|---|---|---|---|---:|---|---:|---|---:|---:|---:|",
    ]
    for algebra in data["algebras"]:
        table = algebra["multiplication_table"]
        product = ", ".join(f"{key}={table[key]}" for key in ("ee", "ef", "fe", "ff"))
        units = algebra["properties"]["two_sided_units"]
        lines.append(
            f"| {algebra['algebra_id']} (`{algebra['canonical_q_code_hex']}`) "
            f"| {algebra['recognition']} "
            f"| {algebra['q']['q(x)']}; {algebra['q']['q(y)']} "
            f"| {product} "
            f"| {'是' if algebra['properties']['commutative'] else '否'} "
            f"| {','.join(units) if units else '无'} "
            f"| {algebra['Aut_B_order']} "
            f"| {', '.join(c['name'] for c in algebra['characters'])} "
            f"| {algebra['based_q_orbit_size']} "
            f"| {algebra['raw_minimal_parameter_points_in_q_orbit']} "
            f"| **{algebra['minimal_DG_orbit_contribution']}** |"
        )
    lines += [
        "",
        "各块贡献总和：`" + " + ".join(
            str(algebra["minimal_DG_orbit_contribution"])
            for algebra in data["algebras"]
        ) + " = 78`。",
        "",
        "## 第二层：逐个 ordered character pair 的 HH³_nu 与 Aut 作用",
        "",
        "`pair orbit` 是 Aut(B) 对 ordered pair 的轨道；同一 pair orbit 的 DG 贡献只在代表行计数。"
        "精确的每个 automorphism 对每个 HH³_nu 类的置换见 JSON 的 `automorphism_action`。",
        "",
    ]
    for algebra in data["algebras"]:
        lines += [
            f"### {algebra['algebra_id']}",
            "",
            "Aut(B)：" + "; ".join(
                f"g{aut['automorphism_index']}[{aut['B_action']}]"
                for aut in algebra["automorphisms"]
            ),
            "",
            "| (chi_L,chi_R) | dim Z³_nu | dim B³_nu | dim HH³_nu | HH³_nu reps/数量 | pair orbit | pair stabilizer | Aut 对 HH³_nu 类的轨道尺寸直方图 | 该 pair 轨道 DG 贡献 |",
            "|---|---:|---:|---:|---|---|---:|---|---:|",
        ]
        seen_pair_orbits: Set[str] = set()
        for pair in algebra["ordered_character_pairs"]:
            pair_orbit = pair["pair_orbit_id"]
            first = pair_orbit not in seen_pair_orbits
            seen_pair_orbits.add(pair_orbit)
            class_reps = pair["canonical_class_representatives"]
            if len(class_reps) <= 8:
                reps = ", ".join(item["terms"] for item in class_reps)
            else:
                reps = f"{len(class_reps)} 个；逐项见 JSON 与第三层代表表"
            contribution = pair["dg_orbit_contribution"] if first else "-"
            action_histogram = pair[
                "HH3_class_orbit_size_histogram_under_pair_stabilizer"
            ]
            action_text = ", ".join(
                f"size {size}: {count}"
                for size, count in action_histogram.items()
            )
            lines.append(
                f"| ({pair['left_character']},{pair['right_character']}) "
                f"| {pair['dim_Z3']} | {pair['dim_B3']} | {pair['dim_HH3']} "
                f"| {reps} | {pair_orbit} | {pair['representative_pair_stabilizer_order']} "
                f"| {action_text} | {contribution} |"
            )
        lines.append("")

    lines += [
        "## 第三层：78 个理论类到冻结 DG 代表的对接",
        "",
        "以下 `t` 是选定 B 与 pair 坐标中的 HH³_nu 类代表；`dx,dy,dz` 是完整 96 元 graded automorphism "
        "轨道的最小编码代表，因此它的 B/pair 坐标可能已发生基变换。",
        "",
        "| ID | B | pair orbit | chosen pair | dim HH³_nu | chosen t | frozen orbit | orbit size | canonical code | (dx;dy;dz) |",
        "|---|---|---|---|---:|---|---:|---:|---|---|",
    ]
    for record in data["minimal_classes"]:
        diff = record["canonical_DG_differential"]
        pair = record["chosen_character_pair"]
        lines.append(
            f"| {record['minimal_class_id']} | {record['algebra_id']} | {record['pair_orbit_id']} "
            f"| ({pair['left']},{pair['right']}) | {record['HH3_dimension']} "
            f"| {record['chosen_HH3_class_terms']} | {record['frozen_orbit_id']} "
            f"| {record['frozen_orbit_size']} | `{record['canonical_DG_code_hex']}` "
            f"| {diff['dx']}; {diff['dy']}; {diff['dz']} |"
        )

    lines += [
        "",
        "## 证明/计算边界",
        "",
        "- 理论识别 `(B,chi_L,chi_R,[t])` 来自 minimal 分类定理；本程序没有重新证明该定理。",
        "- 本程序对有限部分做穷举：coassociativity、characters、Hochschild `delta2/delta3`、"
        "`Aut(B)` 作用、96 元 DG 轨道，以及与冻结代表的全双射。",
        "- 程序内部的 Hochschild/基变换轨道，已对 78 个类逐项与独立枚举器的直接代换共轭轨道比较；"
        "每一个轨道集合（不只是计数）都完全相同。",
        "- `HH^3_nu` 使用上文固定的非幺 Hochschild/unitization 约定。",
        "- Aut(B) 的 JSON 同时给出 coalgebra 矩阵 `P` 与 B 上的 `g=(P^{-1})^vee`；"
        "类作用为 `[t] -> [t o (g^{-1})^tensor3]`，避免把 dual/change-of-basis "
        "与 cochain pullback 的方向混淆。",
        "- 8 个代数只按计算规范编号 B0--B7；没有把它们强行对应到文献中依赖域或有幺约定的命名表。",
        "",
    ]
    return "\n".join(lines)


def main() -> None:
    data = classify()
    json_path = ROOT / "CodexAIGC.minimal_classification.json"
    markdown_path = ROOT / "CodexAIGC.minimal_classification.zh-CN.md"
    summary_path = ROOT / "CodexAIGC.summary.json"
    manifest_path = ROOT / "CodexAIGC.manifest.json"

    json_path.write_text(
        json.dumps(data, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    markdown_path.write_text(
        markdown_report(data), encoding="utf-8", newline="\n"
    )
    summary = {
        "based_coassociative_q": data["verification"]["based_coassociative_q_count"],
        "algebra_isomorphism_classes": data["verification"]["two_dimensional_algebra_isomorphism_classes"],
        "raw_minimal_differentials": data["verification"]["raw_minimal_differentials"],
        "minimal_DG_isomorphism_classes": data["verification"]["minimal_DG_isomorphism_classes"],
        "contribution_by_algebra": data["contribution_by_algebra"],
        "all_78_frozen_representatives_matched": True,
    }
    summary_path.write_text(
        json.dumps(summary, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    artifact_paths = [Path(__file__), json_path, markdown_path, summary_path]
    manifest = {
        "sha256": {path.name: sha256_file(path) for path in artifact_paths},
        "excluded_self_referential_file": manifest_path.name,
    }
    manifest_path.write_text(
        json.dumps(manifest, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    print(json.dumps(summary, ensure_ascii=False, indent=2))
    print(f"manifest_sha256={sha256_file(manifest_path)}")


if __name__ == "__main__":
    main()
