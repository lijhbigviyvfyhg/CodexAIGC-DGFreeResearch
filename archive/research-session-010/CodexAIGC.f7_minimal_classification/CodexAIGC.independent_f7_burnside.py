#!/usr/bin/env python3
"""Independent F_7 Burnside audit for the weight profile (1,1,2).

This program deliberately does not import the primary F_7 classifier.  Its
only classification input is the standard list of eight isomorphism types of
two-dimensional associative nonunital algebras over an odd finite field.  It
then recomputes, over F_7,

    characters, nonunital bar HH^3, Aut(B), and
    (Aut(B) x F_7^times)-orbits on the HH^3 fibres.

The zero-product block is evaluated separately by Burnside's lemma on the
eight-dimensional tensor-cube representation of GL(2,7) x F_7^times.  There
is no enumeration of the 7^8 tensors in that block and no scan of all 7^8
based multiplication tables.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, Iterable, List, Sequence, Set, Tuple


P = 7
N2 = P**2
N4 = P**4
N8 = P**8
ROOT = Path(__file__).resolve().parent
JSON_PATH = ROOT / "CodexAIGC.independent_f7_burnside.json"

Matrix = Tuple[int, int, int, int]
QMap = Tuple[int, int]
Pair = Tuple[int, int]

I2: Matrix = (1, 0, 0, 1)


def decode(code: int, length: int) -> Tuple[int, ...]:
    values = []
    for _ in range(length):
        values.append(code % P)
        code //= P
    return tuple(values)


DIG2: Tuple[Tuple[int, ...], ...] = tuple(decode(code, 2) for code in range(N2))
DIG4: Tuple[Tuple[int, ...], ...] = tuple(decode(code, 4) for code in range(N4))


def digits(code: int, length: int) -> Tuple[int, ...]:
    if length == 2 and 0 <= code < N2:
        return DIG2[code]
    if length == 4 and 0 <= code < N4:
        return DIG4[code]
    return decode(code, length)


def encode(values: Sequence[int]) -> int:
    result = 0
    place = 1
    for value in values:
        result += (value % P) * place
        place *= P
    return result


def add_code(left: int, right: int, length: int) -> int:
    return encode((a + b) % P for a, b in zip(digits(left, length), digits(right, length)))


def sub_code(left: int, right: int, length: int) -> int:
    return encode((a - b) % P for a, b in zip(digits(left, length), digits(right, length)))


def scale_code(scalar: int, value: int, length: int) -> int:
    return encode((scalar * coefficient) % P for coefficient in digits(value, length))


def lincomb(columns: Sequence[int], coefficients: int, dimension: int) -> int:
    result = 0
    for column in columns:
        coefficient = coefficients % P
        coefficients //= P
        if coefficient:
            result = add_code(result, scale_code(coefficient, column, dimension), dimension)
    return result


def det(matrix: Matrix) -> int:
    a, b, c, d = matrix
    return (a * d - b * c) % P


def inverse(matrix: Matrix) -> Matrix:
    a, b, c, d = matrix
    determinant_inverse = pow(det(matrix), -1, P)
    return (
        determinant_inverse * d % P,
        -determinant_inverse * b % P,
        -determinant_inverse * c % P,
        determinant_inverse * a % P,
    )


GL2: Tuple[Matrix, ...] = tuple(
    matrix for matrix in itertools.product(range(P), repeat=4) if det(matrix)
)


def transform_vector(matrix: Matrix, vector: int) -> int:
    a, b, c, d = matrix
    x, y = DIG2[vector]
    return encode(((a * x + b * y) % P, (c * x + d * y) % P))


def index_from_word(word: Sequence[int]) -> int:
    result = 0
    for letter in word:
        result = 2 * result + letter
    return result


def word_from_index(index: int, degree: int) -> Tuple[int, ...]:
    return tuple((index >> (degree - 1 - position)) & 1 for position in range(degree))


def tensor_action_columns_uncached(matrix: Matrix, degree: int) -> Tuple[int, ...]:
    matrix_columns = ((matrix[0], matrix[2]), (matrix[1], matrix[3]))
    output: List[int] = []
    for source_word in itertools.product(range(2), repeat=degree):
        coefficients = [0] * (1 << degree)
        for target_word in itertools.product(range(2), repeat=degree):
            coefficient = 1
            for source, target in zip(source_word, target_word):
                coefficient = coefficient * matrix_columns[source][target] % P
            coefficients[index_from_word(target_word)] = coefficient
        output.append(encode(coefficients))
    return tuple(output)


TENSOR2_COLUMNS: Dict[Matrix, Tuple[int, ...]] = {
    matrix: tensor_action_columns_uncached(matrix, 2) for matrix in GL2
}
TENSOR3_COLUMNS: Dict[Matrix, Tuple[int, ...]] = {
    matrix: tensor_action_columns_uncached(matrix, 3) for matrix in GL2
}


def transform_tensor(matrix: Matrix, tensor: int, degree: int) -> int:
    columns = TENSOR2_COLUMNS[matrix] if degree == 2 else TENSOR3_COLUMNS[matrix]
    return lincomb(columns, tensor, 1 << degree)


def pack_q(qmap: QMap) -> int:
    return qmap[0] + N4 * qmap[1]


def unpack_q(qcode: int) -> QMap:
    return qcode % N4, qcode // N4


def q_linear(qmap: QMap, vector: int) -> int:
    return lincomb(qmap, vector, 4)


def transform_q(qcode: int, matrix: Matrix) -> int:
    qmap = unpack_q(qcode)
    matrix_inverse = inverse(matrix)
    images = []
    for generator in range(2):
        source = transform_vector(matrix_inverse, P**generator)
        images.append(transform_tensor(matrix, q_linear(qmap, source), 2))
    return pack_q((images[0], images[1]))


def associative_dual(qcode: int) -> bool:
    q = tuple(DIG4[value] for value in unpack_q(qcode))
    for left, middle, right, output in itertools.product(range(2), repeat=4):
        lhs = sum(q[h][2 * left + middle] * q[output][2 * h + right] for h in range(2)) % P
        rhs = sum(q[h][2 * middle + right] * q[output][2 * left + h] for h in range(2)) % P
        if lhs != rhs:
            return False
    return True


def coassociative(qcode: int) -> bool:
    q = tuple(DIG4[value] for value in unpack_q(qcode))
    for generator, left, middle, right in itertools.product(range(2), repeat=4):
        lhs = sum(q[generator][2 * h + right] * q[h][2 * left + middle] for h in range(2)) % P
        rhs = sum(q[generator][2 * left + h] * q[h][2 * middle + right] for h in range(2)) % P
        if lhs != rhs:
            return False
    return True


def characters(qcode: int) -> Tuple[int, ...]:
    qmap = unpack_q(qcode)
    result = []
    for vector in range(N2):
        a, b = DIG2[vector]
        square = encode((a * a, a * b, b * a, b * b))
        if q_linear(qmap, vector) == square:
            result.append(vector)
    return tuple(result)


def character_is_multiplicative(qcode: int, character: int) -> bool:
    q = tuple(DIG4[value] for value in unpack_q(qcode))
    values = DIG2[character]
    for left, right in itertools.product(range(2), repeat=2):
        value_on_product = sum(values[output] * q[output][2 * left + right] for output in range(2)) % P
        if value_on_product != values[left] * values[right] % P:
            return False
    return True


def replace_one(tensor: int, degree: int, position: int, qmap: QMap) -> int:
    output_dimension = 1 << (degree + 1)
    result = 0
    for source_index, coefficient in enumerate(digits(tensor, 1 << degree)):
        if not coefficient:
            continue
        source_word = word_from_index(source_index, degree)
        for pair_index, q_coefficient in enumerate(DIG4[qmap[source_word[position]]]):
            if not q_coefficient:
                continue
            pair = word_from_index(pair_index, 2)
            target = source_word[:position] + pair + source_word[position + 1 :]
            basis = P ** index_from_word(target)
            result = add_code(
                result,
                scale_code(coefficient * q_coefficient, basis, output_dimension),
                output_dimension,
            )
    return result


def hochschild_apply(qcode: int, pair: Pair, cochain: int, degree: int) -> int:
    """Nonunital bar differential C^degree -> C^(degree+1), in dual tensor form."""

    qmap = unpack_q(qcode)
    left_character, right_character = pair
    output_dimension = 1 << (degree + 1)
    result = 0
    coefficients = digits(cochain, 1 << degree)

    for basis, a in enumerate(DIG2[left_character]):
        if a:
            for index, b in enumerate(coefficients):
                if b:
                    result = add_code(
                        result,
                        scale_code(a * b, P ** ((basis << degree) | index), output_dimension),
                        output_dimension,
                    )

    for position in range(degree):
        sign = -1 if position % 2 == 0 else 1
        result = add_code(
            result,
            scale_code(sign, replace_one(cochain, degree, position, qmap), output_dimension),
            output_dimension,
        )

    sign = -1 if (degree + 1) % 2 else 1
    for index, a in enumerate(coefficients):
        if a:
            for basis, b in enumerate(DIG2[right_character]):
                if b:
                    result = add_code(
                        result,
                        scale_code(sign * a * b, P ** ((index << 1) | basis), output_dimension),
                        output_dimension,
                    )
    return result


def hochschild_columns(qcode: int, pair: Pair, degree: int) -> Tuple[int, ...]:
    return tuple(hochschild_apply(qcode, pair, P**index, degree) for index in range(1 << degree))


def rref(columns: Sequence[int], row_count: int) -> Tuple[List[List[int]], List[int]]:
    rows = [
        [digits(columns[column], row_count)[row] for column in range(len(columns))]
        for row in range(row_count)
    ]
    pivots: List[int] = []
    pivot_row = 0
    for column in range(len(columns)):
        candidate = next((row for row in range(pivot_row, row_count) if rows[row][column]), None)
        if candidate is None:
            continue
        rows[pivot_row], rows[candidate] = rows[candidate], rows[pivot_row]
        pivot_inverse = pow(rows[pivot_row][column], -1, P)
        rows[pivot_row] = [pivot_inverse * value % P for value in rows[pivot_row]]
        for row in range(row_count):
            if row != pivot_row and rows[row][column]:
                factor = rows[row][column]
                rows[row] = [
                    (value - factor * pivot_value) % P
                    for value, pivot_value in zip(rows[row], rows[pivot_row])
                ]
        pivots.append(column)
        pivot_row += 1
        if pivot_row == row_count:
            break
    return rows, pivots


def rank_columns(columns: Sequence[int], row_count: int) -> int:
    return len(rref(columns, row_count)[1])


def kernel_basis(columns: Sequence[int], row_count: int) -> Tuple[int, ...]:
    rows, pivots = rref(columns, row_count)
    free_columns = [column for column in range(len(columns)) if column not in pivots]
    basis = []
    for free_column in free_columns:
        vector = [0] * len(columns)
        vector[free_column] = 1
        for row, pivot_column in enumerate(pivots):
            vector[pivot_column] = -rows[row][free_column] % P
        basis.append(encode(vector))
    return tuple(basis)


def independent_basis(vectors: Sequence[int], dimension: int) -> Tuple[int, ...]:
    chosen: List[int] = []
    current_rank = 0
    for vector in vectors:
        candidate_rank = rank_columns(chosen + [vector], dimension)
        if candidate_rank > current_rank:
            chosen.append(vector)
            current_rank = candidate_rank
    return tuple(chosen)


def row_echelon_vectors(vectors: Sequence[int], dimension: int) -> Tuple[Tuple[int, int], ...]:
    rows = [list(digits(vector, dimension)) for vector in vectors if vector]
    pivot_row = 0
    result: List[Tuple[int, int]] = []
    for column in range(dimension):
        candidate = next((row for row in range(pivot_row, len(rows)) if rows[row][column]), None)
        if candidate is None:
            continue
        rows[pivot_row], rows[candidate] = rows[candidate], rows[pivot_row]
        pivot_inverse = pow(rows[pivot_row][column], -1, P)
        rows[pivot_row] = [pivot_inverse * value % P for value in rows[pivot_row]]
        for row in range(len(rows)):
            if row != pivot_row and rows[row][column]:
                factor = rows[row][column]
                rows[row] = [
                    (value - factor * pivot_value) % P
                    for value, pivot_value in zip(rows[row], rows[pivot_row])
                ]
        result.append((column, encode(rows[pivot_row])))
        pivot_row += 1
        if pivot_row == len(rows):
            break
    return tuple(result)


def reduce_mod(value: int, echelon: Sequence[Tuple[int, int]], dimension: int) -> int:
    coefficients = list(digits(value, dimension))
    for pivot, row_code in echelon:
        factor = coefficients[pivot]
        if factor:
            row = digits(row_code, dimension)
            coefficients = [(a - factor * b) % P for a, b in zip(coefficients, row)]
    return encode(coefficients)


@dataclass(frozen=True)
class HHData:
    d2_columns: Tuple[int, ...]
    d3_columns: Tuple[int, ...]
    boundary_basis: Tuple[int, ...]
    cocycle_basis: Tuple[int, ...]
    boundary_echelon: Tuple[Tuple[int, int], ...]

    @property
    def dim_b3(self) -> int:
        return len(self.boundary_basis)

    @property
    def dim_z3(self) -> int:
        return len(self.cocycle_basis)

    @property
    def dim_hh3(self) -> int:
        return self.dim_z3 - self.dim_b3


def hh_data(qcode: int, pair: Pair) -> HHData:
    d2_columns = hochschild_columns(qcode, pair, 2)
    d3_columns = hochschild_columns(qcode, pair, 3)
    boundary_basis = independent_basis(d2_columns, 8)
    cocycle_basis = kernel_basis(d3_columns, 16)
    assert all(lincomb(d3_columns, boundary, 16) == 0 for boundary in boundary_basis)
    return HHData(
        d2_columns=d2_columns,
        d3_columns=d3_columns,
        boundary_basis=boundary_basis,
        cocycle_basis=cocycle_basis,
        boundary_echelon=row_echelon_vectors(boundary_basis, 8),
    )


def quotient_fixed_dimension(
    qcode: int,
    pair: Pair,
    hh: HHData,
    matrix: Matrix,
    scalar: int,
) -> int:
    """Dimension of Fix(scalar * matrix | Z^3/B^3), by ranks in C^3."""

    difference_mod_boundaries = []
    for cocycle in hh.cocycle_basis:
        transformed = scale_code(scalar, transform_tensor(matrix, cocycle, 3), 8)
        difference = sub_code(transformed, cocycle, 8)
        difference_mod_boundaries.append(reduce_mod(difference, hh.boundary_echelon, 8))
    quotient_rank = rank_columns(difference_mod_boundaries, 8)
    fixed_dimension = hh.dim_z3 - quotient_rank - hh.dim_b3
    assert 0 <= fixed_dimension <= hh.dim_hh3
    return fixed_dimension


def quotient_burnside(qcode: int, pair: Pair, stabilizer: Sequence[Matrix], hh: HHData) -> Dict[str, object]:
    for matrix in stabilizer:
        for cocycle in hh.cocycle_basis:
            transformed = transform_tensor(matrix, cocycle, 3)
            assert lincomb(hh.d3_columns, transformed, 16) == 0
        for boundary in hh.boundary_basis:
            transformed = transform_tensor(matrix, boundary, 3)
            assert reduce_mod(transformed, hh.boundary_echelon, 8) == 0

    fixed_sum = 0
    dimension_histogram: Counter[int] = Counter()
    size_histogram: Counter[int] = Counter()
    for matrix in stabilizer:
        for scalar in range(1, P):
            dimension = quotient_fixed_dimension(qcode, pair, hh, matrix, scalar)
            fixed_points = P**dimension
            fixed_sum += fixed_points
            dimension_histogram[dimension] += 1
            size_histogram[fixed_points] += 1

    group_order = len(stabilizer) * (P - 1)
    assert fixed_sum % group_order == 0
    return {
        "acting_group_order": group_order,
        "fixed_point_sum": fixed_sum,
        "orbit_count": fixed_sum // group_order,
        "fixed_dimension_histogram": stringify_counter(dimension_histogram),
        "fixed_space_size_histogram": stringify_counter(size_histogram),
    }


def zero_tensor_cube_burnside() -> Dict[str, object]:
    """Direct Burnside calculation on F_7^2 tensor-cubed (dimension 8)."""

    fixed_sum = 0
    dimension_histogram: Counter[int] = Counter()
    size_histogram: Counter[int] = Counter()
    for matrix in GL2:
        columns = TENSOR3_COLUMNS[matrix]
        for scalar in range(1, P):
            operator = [
                sub_code(scale_code(scalar, column, 8), P**index, 8)
                for index, column in enumerate(columns)
            ]
            nullity = 8 - rank_columns(operator, 8)
            fixed_points = P**nullity
            fixed_sum += fixed_points
            dimension_histogram[nullity] += 1
            size_histogram[fixed_points] += 1
    group_order = len(GL2) * (P - 1)
    assert fixed_sum % group_order == 0
    return {
        "representation": "scalar times g^tensor3 on the 8-dimensional tensor cube",
        "acting_group_order": group_order,
        "group_elements_exhaustively_ranked": group_order,
        "fixed_point_sum": fixed_sum,
        "orbit_count": fixed_sum // group_order,
        "kernel_nullity_histogram": stringify_counter(dimension_histogram),
        "fixed_space_size_histogram": stringify_counter(size_histogram),
    }


def hash_records(records: Iterable[Sequence[int]]) -> str:
    digest = hashlib.sha256()
    for record in records:
        digest.update(",".join(str(value) for value in record).encode("ascii"))
        digest.update(b"\n")
    return digest.hexdigest()


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def stringify_counter(counter: Counter[int]) -> Dict[str, int]:
    return {str(key): counter[key] for key in sorted(counter)}


def q_text(qcode: int) -> Dict[str, List[int]]:
    qx, qy = unpack_q(qcode)
    return {"q(x)_xx_xy_yx_yy": list(DIG4[qx]), "q(y)_xx_xy_yx_yy": list(DIG4[qy])}


def multiplication_table(qcode: int) -> Dict[str, List[int]]:
    q = tuple(DIG4[value] for value in unpack_q(qcode))
    names = ("e", "f")
    return {
        names[left] + names[right]: [q[output][2 * left + right] for output in range(2)]
        for left, right in itertools.product(range(2), repeat=2)
    }


def normal_forms() -> Tuple[Tuple[str, str, int], ...]:
    xx = encode((1, 0, 0, 0))
    xy = encode((0, 1, 0, 0))
    yx = encode((0, 0, 1, 0))
    yy = encode((0, 0, 0, 1))
    nonsquare = 3
    assert pow(nonsquare, (P - 1) // 2, P) == P - 1
    return (
        ("B00", "zero product", pack_q((0, 0))),
        ("B01", "e^2=e; other products zero", pack_q((xx, 0))),
        ("B02", "f^2=e; other products zero", pack_q((yy, 0))),
        ("B03", "e^2=e, ef=f; other products zero", pack_q((xx, xy))),
        ("B04", "e^2=e, fe=f; other products zero", pack_q((xx, yx))),
        ("B05", "e is a unit and f^2=0", pack_q((xx, add_code(xy, yx, 4)))),
        ("B06", "e is a unit and f^2=e (split semisimple)", pack_q((add_code(xx, yy, 4), add_code(xy, yx, 4)))),
        (
            "B07",
            "e is a unit and f^2=3e (the nonsplit quadratic field algebra)",
            pack_q((add_code(xx, scale_code(nonsquare, yy, 4), 4), add_code(xy, yx, 4))),
        ),
    )


def classify() -> Dict[str, object]:
    assert len(GL2) == (P**2 - 1) * (P**2 - P) == 2016

    forms = normal_forms()
    q_orbits: List[Set[int]] = []
    for _, _, qcode in forms:
        assert associative_dual(qcode)
        assert coassociative(qcode)
        orbit = {transform_q(qcode, matrix) for matrix in GL2}
        q_orbits.append(orbit)
    assert all(q_orbits[i].isdisjoint(q_orbits[j]) for i in range(8) for j in range(i))

    algebra_records: List[Dict[str, object]] = []
    contributions: Dict[str, int] = {}
    raw_total = 0
    translation_total = 0

    for (algebra_id, description, qcode), q_orbit in zip(forms, q_orbits):
        automorphisms = tuple(matrix for matrix in GL2 if transform_q(qcode, matrix) == qcode)
        assert len(q_orbit) * len(automorphisms) == len(GL2)
        chars = characters(qcode)
        assert all(character_is_multiplicative(qcode, char) for char in chars)
        assert all(
            transform_vector(matrix, char) in chars
            for matrix in automorphisms
            for char in chars
        )

        all_pairs = tuple(itertools.product(chars, repeat=2))
        hh_by_pair = {pair: hh_data(qcode, pair) for pair in all_pairs}
        assert all(
            lincomb(hh.d3_columns, boundary, 16) == 0
            for hh in hh_by_pair.values()
            for boundary in hh.boundary_basis
        )
        raw_per_q = sum(P**hh.dim_z3 for hh in hh_by_pair.values())
        translation_per_q = sum(P**hh.dim_hh3 for hh in hh_by_pair.values())
        raw_total += len(q_orbit) * raw_per_q
        translation_total += len(q_orbit) * translation_per_q

        unseen_pairs = set(all_pairs)
        pair_records: List[Dict[str, object]] = []
        block_contribution = 0
        while unseen_pairs:
            representative = min(unseen_pairs)
            pair_orbit = {
                (transform_vector(matrix, representative[0]), transform_vector(matrix, representative[1]))
                for matrix in automorphisms
            }
            stabilizer = tuple(
                matrix
                for matrix in automorphisms
                if (
                    transform_vector(matrix, representative[0]),
                    transform_vector(matrix, representative[1]),
                )
                == representative
            )
            assert len(pair_orbit) * len(stabilizer) == len(automorphisms)
            assert pair_orbit <= unseen_pairs
            unseen_pairs -= pair_orbit

            hh = hh_by_pair[representative]
            burnside = quotient_burnside(qcode, representative, stabilizer, hh)
            block_contribution += int(burnside["orbit_count"])
            pair_records.append(
                {
                    "representative_codes": list(representative),
                    "representative_values": [list(DIG2[representative[0]]), list(DIG2[representative[1]])],
                    "pair_orbit_size": len(pair_orbit),
                    "pair_stabilizer_order": len(stabilizer),
                    "dim_Z3": hh.dim_z3,
                    "dim_B3": hh.dim_b3,
                    "dim_HH3": hh.dim_hh3,
                    "cocycle_count": P**hh.dim_z3,
                    "HH3_class_count": P**hh.dim_hh3,
                    "quotient_burnside": burnside,
                }
            )

        pair_records.sort(key=lambda record: record["representative_codes"])
        contributions[algebra_id] = block_contribution
        algebra_records.append(
            {
                "algebra_id": algebra_id,
                "normal_form_description": description,
                "q_code_base7": qcode,
                "q": q_text(qcode),
                "multiplication_table_values_on_e_f": multiplication_table(qcode),
                "based_q_orbit_size": len(q_orbit),
                "based_q_orbit_sha256": hash_records((decode(code, 8) for code in sorted(q_orbit))),
                "Aut_B_order": len(automorphisms),
                "Aut_B_matrix_sha256": hash_records(sorted(automorphisms)),
                "characters": [
                    {"code": char, "values_on_e_f": list(DIG2[char])} for char in chars
                ],
                "ordered_character_pair_count": len(all_pairs),
                "ordered_character_pair_orbit_count": len(pair_records),
                "raw_minimal_differentials_per_based_q": raw_per_q,
                "raw_minimal_differentials_in_q_orbit": len(q_orbit) * raw_per_q,
                "translation_quotient_points_per_based_q": translation_per_q,
                "translation_quotient_points_in_q_orbit": len(q_orbit) * translation_per_q,
                "minimal_DG_orbit_contribution": block_contribution,
                "ordered_character_pair_orbits": pair_records,
            }
        )

    zero_burnside = zero_tensor_cube_burnside()
    zero_pair_burnside = algebra_records[0]["ordered_character_pair_orbits"][0]["quotient_burnside"]
    assert zero_burnside["fixed_point_sum"] == zero_pair_burnside["fixed_point_sum"]
    assert zero_burnside["orbit_count"] == contributions["B00"]
    assert zero_burnside["kernel_nullity_histogram"] == zero_pair_burnside["fixed_dimension_histogram"]

    based_count_from_eight_orbits = sum(len(orbit) for orbit in q_orbits)
    minimal_classes = sum(contributions.values())
    result: Dict[str, object] = {
        "schema_version": "1.0.0",
        "audit_kind": "independent structural/Burnside audit",
        "field": "F7",
        "generator_weights": [1, 1, 2],
        "conventions": {
            "minimal_form": "d(u)=q(u), d(z)=tau+chi_L z-z chi_R",
            "dual_algebra": "B=U^* is associative and nonunital; commutativity is not assumed",
            "translation_quotient": "z -> z+h identifies tau modulo nonunital bar B^3",
            "final_quotient": "(B,chi_L,chi_R,[tau])/(Aut(B) x F7^times)",
            "tensor_basis_order": ["xxx", "xxy", "xyx", "xyy", "yxx", "yxy", "yyx", "yyy"],
        },
        "certificate_boundary": {
            "normal_form_input": "the standard eight GL(2)-orbits of two-dimensional associative nonunital algebras over an odd finite field",
            "normal_form_completeness_reproved_here": False,
            "all_7_power_8_based_products_scanned": False,
            "primary_F7_classifier_imported_or_read": False,
            "counts_of_based_products_raw_points_and_DG_classes_are_conditional_only_on_the_eight-form_input": True,
            "nonminimal_rank_one_stratum_recomputed": False,
            "all_DG_count_below_uses_the_external_general_field_input_of_exactly_two_nonminimal_classes": True,
        },
        "verification": {
            "GL2_order": len(GL2),
            "F7_units_order": P - 1,
            "eight_normal_forms_associative_and_coassociative": True,
            "eight_normal_form_GL2_orbits_pairwise_disjoint": True,
            "based_associative_products_from_eight_orbits": based_count_from_eight_orbits,
            "character_tensor_equation_equals_direct_multiplicativity_on_all_listed_characters": True,
            "bar_delta3_after_delta2_zero_on_all_blocks_and_character_pairs": True,
            "raw_minimal_square_zero_parameter_points": raw_total,
            "parameter_points_after_translation_only": translation_total,
            "minimal_DG_isomorphism_classes": minimal_classes,
            "conditional_nonminimal_DG_isomorphism_classes": 2,
            "conditional_all_DG_isomorphism_classes": minimal_classes + 2,
            "zero_block_tensor_cube_Burnside_matches_bar_quotient_Burnside": True,
        },
        "contribution_by_algebra": contributions,
        "zero_product_block_tensor_cube_burnside": zero_burnside,
        "algebras": algebra_records,
    }
    result["reproducibility"] = {
        "script": Path(__file__).name,
        "script_sha256": sha256_file(Path(__file__).resolve()),
        "write_command": f"python .\\{Path(__file__).name} --write",
        "check_command": f"python .\\{Path(__file__).name} --check",
        "arithmetic": "exact integer arithmetic modulo 7; no randomness and no floating point",
    }
    return result


def serialized(data: Dict[str, object]) -> str:
    return json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n"


def summary(data: Dict[str, object]) -> Dict[str, object]:
    return {
        "verification": data["verification"],
        "contribution_by_algebra": data["contribution_by_algebra"],
        "zero_product_block_tensor_cube_burnside": data["zero_product_block_tensor_cube_burnside"],
        "certificate_boundary": data["certificate_boundary"],
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="write the independent JSON certificate")
    mode.add_argument("--check", action="store_true", help="recompute and compare with the frozen JSON certificate")
    args = parser.parse_args()

    data = classify()
    content = serialized(data)
    if args.write:
        JSON_PATH.write_text(content, encoding="utf-8", newline="\n")
        print(json.dumps(summary(data), ensure_ascii=False, indent=2))
    elif args.check:
        assert JSON_PATH.exists(), JSON_PATH
        assert JSON_PATH.read_text(encoding="utf-8") == content, "frozen independent certificate mismatch"
        print("CHECK PASS: independent F7 structural/Burnside certificate matches")
    else:
        print(json.dumps(summary(data), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
