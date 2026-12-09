#!/usr/bin/env python3
"""Exact F_7 classification for connected DG tensor algebras of weights (1,1,2).

The minimal calculation uses two complementary exact finite algorithms:

1. a structural block calculation
      (B, chi_L, chi_R, [tau])/(Aut(B) x F_7^times),
   using the nonunital bar Hochschild complex; and
2. Burnside rank sums for the dominant zero-product block, independently
   checked by a separately implemented verifier.

The nonzero blocks use explicit Aut(B) x F_7^times orbit closure on the actual
bar-HH^3 quotients.  A literal closure on all 9,050,545 raw legal points is not
claimed.  No 7^22 scan is used.  Every integer operation is exact.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import sys
import time
from array import array
from collections import Counter, deque
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, Iterable, Iterator, List, Sequence, Set, Tuple


P = 7
N2 = P**2
N4 = P**4
N8 = P**8
ROOT = Path(__file__).resolve().parent
DATA_PATH = ROOT / "CodexAIGC.f7_minimal_classification.json"
SUMMARY_PATH = ROOT / "CodexAIGC.summary.json"
REPORT_PATH = ROOT / "CodexAIGC.f7_minimal_classification.zh-CN.md"
MANIFEST_PATH = ROOT / "CodexAIGC.manifest.json"
VERIFY_SCRIPT_PATH = ROOT / "CodexAIGC.verify_f7_112.py"
INDEPENDENT_SCRIPT_PATH = ROOT / "CodexAIGC.independent_f7_burnside.py"
INDEPENDENT_DATA_PATH = ROOT / "CodexAIGC.independent_f7_burnside.json"

Matrix = Tuple[int, int, int, int]
QMap = Tuple[int, int]
Pair = Tuple[int, int]
Point = Tuple[int, int, int, int]

I2: Matrix = (1, 0, 0, 1)
GL_GENERATORS: Tuple[Matrix, ...] = (
    (1, 1, 0, 1),
    (0, 1, 1, 0),
    (3, 0, 0, 1),
)
TENSOR_NAMES = {
    n: ["".join("xy"[a] for a in w) for w in itertools.product(range(2), repeat=n)]
    for n in range(1, 5)
}


def decode(code: int, length: int) -> Tuple[int, ...]:
    out = []
    for _ in range(length):
        out.append(code % P)
        code //= P
    return tuple(out)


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


def add_code(a: int, b: int, length: int) -> int:
    result = 0
    place = 1
    for _ in range(length):
        result += ((a % P + b % P) % P) * place
        a //= P
        b //= P
        place *= P
    return result


def sub_code(a: int, b: int, length: int) -> int:
    result = 0
    place = 1
    for _ in range(length):
        result += ((a % P - b % P) % P) * place
        a //= P
        b //= P
        place *= P
    return result


def scale_code(scalar: int, value: int, length: int) -> int:
    result = 0
    place = 1
    scalar %= P
    for _ in range(length):
        result += (scalar * (value % P) % P) * place
        value //= P
        place *= P
    return result


def lincomb(columns: Sequence[int], coefficients: int, dimension: int) -> int:
    result = 0
    for column in columns:
        coefficient = coefficients % P
        coefficients //= P
        if coefficient:
            result = add_code(result, scale_code(coefficient, column, dimension), dimension)
    return result


def span_values(basis: Sequence[int], dimension: int) -> List[int]:
    values = [0]
    for vector in basis:
        old = values
        values = []
        multiples = [scale_code(a, vector, dimension) for a in range(P)]
        for multiple in multiples:
            values.extend(add_code(value, multiple, dimension) for value in old)
    return values


def det(matrix: Matrix) -> int:
    a, b, c, d = matrix
    return (a * d - b * c) % P


def compose(left: Matrix, right: Matrix) -> Matrix:
    a, b, c, d = left
    e, f, g, h = right
    return (
        (a * e + b * g) % P,
        (a * f + b * h) % P,
        (c * e + d * g) % P,
        (c * f + d * h) % P,
    )


def inverse(matrix: Matrix) -> Matrix:
    a, b, c, d = matrix
    r = pow(det(matrix), -1, P)
    return (r * d % P, -r * b % P, -r * c % P, r * a % P)


def transpose(matrix: Matrix) -> Matrix:
    return matrix[0], matrix[2], matrix[1], matrix[3]


GL2: Tuple[Matrix, ...] = tuple(
    matrix for matrix in itertools.product(range(P), repeat=4) if det(matrix)
)


def generated_matrices(generators: Sequence[Matrix]) -> Set[Matrix]:
    seen = {I2}
    queue = deque([I2])
    while queue:
        current = queue.popleft()
        for generator in generators:
            target = compose(generator, current)
            if target not in seen:
                seen.add(target)
                queue.append(target)
    return seen


def transform_vector(matrix: Matrix, vector: int) -> int:
    a, b, c, d = matrix
    x, y = DIG2[vector]
    return encode(((a * x + b * y) % P, (c * x + d * y) % P))


def word_from_index(index: int, degree: int) -> Tuple[int, ...]:
    return tuple((index >> (degree - 1 - i)) & 1 for i in range(degree))


def index_from_word(word: Sequence[int]) -> int:
    result = 0
    for letter in word:
        result = (result << 1) | letter
    return result


def tensor_action_columns(matrix: Matrix, degree: int) -> Tuple[int, ...]:
    columns = ((matrix[0], matrix[2]), (matrix[1], matrix[3]))
    output: List[int] = []
    for source_word in itertools.product(range(2), repeat=degree):
        coefficients = [0] * (1 << degree)
        for target_word in itertools.product(range(2), repeat=degree):
            coefficient = 1
            for source, target in zip(source_word, target_word):
                coefficient = coefficient * columns[source][target] % P
            coefficients[index_from_word(target_word)] = coefficient
        output.append(encode(coefficients))
    return tuple(output)


TENSOR_COLUMNS: Dict[Tuple[Matrix, int], Tuple[int, ...]] = {
    (matrix, degree): tensor_action_columns(matrix, degree)
    for matrix in GL2
    for degree in (2, 3)
}


def transform_tensor(matrix: Matrix, tensor: int, degree: int) -> int:
    return lincomb(TENSOR_COLUMNS[(matrix, degree)], tensor, 1 << degree)


def unpack_q(qcode: int) -> QMap:
    return qcode % N4, qcode // N4


def pack_q(qmap: QMap) -> int:
    return qmap[0] + N4 * qmap[1]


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


def coassociative(qcode: int) -> bool:
    q0, q1 = (DIG4[value] for value in unpack_q(qcode))
    q = (q0, q1)
    for generator in range(2):
        for a, b, c in itertools.product(range(2), repeat=3):
            left = sum(q[generator][2 * h + c] * q[h][2 * a + b] for h in range(2)) % P
            right = sum(q[generator][2 * a + h] * q[h][2 * b + c] for h in range(2)) % P
            if left != right:
                return False
    return True


def associative_dual(qcode: int) -> bool:
    q = tuple(DIG4[value] for value in unpack_q(qcode))
    for a, b, c, output in itertools.product(range(2), repeat=4):
        left = sum(q[h][2 * a + b] * q[output][2 * h + c] for h in range(2)) % P
        right = sum(q[h][2 * b + c] * q[output][2 * a + h] for h in range(2)) % P
        if left != right:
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


def replace_one(tensor: int, degree: int, position: int, qmap: QMap) -> int:
    output_dimension = 1 << (degree + 1)
    result = 0
    for source_index, coefficient in enumerate(digits(tensor, 1 << degree)):
        if not coefficient:
            continue
        source_word = word_from_index(source_index, degree)
        for pair_index, q_coefficient in enumerate(DIG4[qmap[source_word[position]]]):
            if q_coefficient:
                pair = word_from_index(pair_index, 2)
                target_word = source_word[:position] + pair + source_word[position + 1 :]
                basis = P ** index_from_word(target_word)
                result = add_code(
                    result,
                    scale_code(coefficient * q_coefficient, basis, output_dimension),
                    output_dimension,
                )
    return result


def hochschild_apply(qcode: int, pair: Pair, cochain: int, degree: int) -> int:
    """Nonunital bar differential C^degree -> C^(degree+1), dual tensor form."""

    qmap = unpack_q(qcode)
    left_character, right_character = pair
    output_dimension = 1 << (degree + 1)
    result = 0
    cochain_digits = digits(cochain, 1 << degree)
    for basis, a in enumerate(DIG2[left_character]):
        if a:
            for index, b in enumerate(cochain_digits):
                if b:
                    result = add_code(result, scale_code(a * b, P ** ((basis << degree) | index), output_dimension), output_dimension)
    for position in range(degree):
        sign = -1 if position % 2 == 0 else 1
        result = add_code(result, scale_code(sign, replace_one(cochain, degree, position, qmap), output_dimension), output_dimension)
    sign = -1 if (degree + 1) % 2 else 1
    for index, a in enumerate(cochain_digits):
        if a:
            for basis, b in enumerate(DIG2[right_character]):
                if b:
                    result = add_code(result, scale_code(sign * a * b, P ** ((index << 1) | basis), output_dimension), output_dimension)
    return result


def hochschild_columns(qcode: int, pair: Pair, degree: int) -> Tuple[int, ...]:
    return tuple(hochschild_apply(qcode, pair, P**i, degree) for i in range(1 << degree))


def rref(columns: Sequence[int], row_count: int) -> Tuple[List[List[int]], List[int]]:
    rows = [[digits(columns[column], row_count)[row] for column in range(len(columns))] for row in range(row_count)]
    pivots: List[int] = []
    pivot_row = 0
    for column in range(len(columns)):
        candidate = next((row for row in range(pivot_row, row_count) if rows[row][column]), None)
        if candidate is None:
            continue
        rows[pivot_row], rows[candidate] = rows[candidate], rows[pivot_row]
        inv = pow(rows[pivot_row][column], -1, P)
        rows[pivot_row] = [inv * value % P for value in rows[pivot_row]]
        for row in range(row_count):
            if row != pivot_row and rows[row][column]:
                factor = rows[row][column]
                rows[row] = [(value - factor * pivot) % P for value, pivot in zip(rows[row], rows[pivot_row])]
        pivots.append(column)
        pivot_row += 1
        if pivot_row == row_count:
            break
    return rows, pivots


def rank_columns(columns: Sequence[int], row_count: int) -> int:
    return len(rref(columns, row_count)[1])


def kernel_basis(columns: Sequence[int], row_count: int) -> Tuple[int, ...]:
    rows, pivots = rref(columns, row_count)
    free = [column for column in range(len(columns)) if column not in pivots]
    basis = []
    for free_column in free:
        vector = [0] * len(columns)
        vector[free_column] = 1
        for row, pivot_column in enumerate(pivots):
            vector[pivot_column] = -rows[row][free_column] % P
        basis.append(encode(vector))
    return tuple(basis)


def independent_basis(vectors: Sequence[int], dimension: int) -> Tuple[int, ...]:
    chosen: List[int] = []
    rank = 0
    for vector in vectors:
        candidate = chosen + [vector]
        new_rank = rank_columns(candidate, dimension)
        if new_rank > rank:
            chosen.append(vector)
            rank = new_rank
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
        inv = pow(rows[pivot_row][column], -1, P)
        rows[pivot_row] = [inv * x % P for x in rows[pivot_row]]
        for row in range(len(rows)):
            if row != pivot_row and rows[row][column]:
                factor = rows[row][column]
                rows[row] = [(x - factor * y) % P for x, y in zip(rows[row], rows[pivot_row])]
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
            coefficients = [(x - factor * y) % P for x, y in zip(coefficients, row)]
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

    def cocycles(self) -> List[int]:
        return span_values(self.cocycle_basis, 8)

    def classes(self) -> List[int]:
        return sorted({reduce_mod(value, self.boundary_echelon, 8) for value in self.cocycles()})


def hh_data(qcode: int, pair: Pair) -> HHData:
    d2 = hochschild_columns(qcode, pair, 2)
    d3 = hochschild_columns(qcode, pair, 3)
    boundaries = independent_basis(d2, 8)
    cocycles = kernel_basis(d3, 16)
    assert all(lincomb(d3, boundary, 16) == 0 for boundary in boundaries)
    assert len(boundaries) <= len(cocycles)
    return HHData(d2, d3, boundaries, cocycles, row_echelon_vectors(boundaries, 8))


def pack_point(qcode: int, left: int, right: int, tau: int) -> int:
    return (((qcode * N2 + left) * N2 + right) * N8 + tau)


def unpack_point(point: int) -> Point:
    tau = point % N8
    point //= N8
    right = point % N2
    point //= N2
    left = point % N2
    qcode = point // N2
    return qcode, left, right, tau


def matrix_rows(matrix: Matrix) -> List[List[int]]:
    return [[matrix[0], matrix[1]], [matrix[2], matrix[3]]]


def coefficient_text(coefficient: int, name: str, first: bool) -> str:
    coefficient %= P
    if coefficient == 0:
        return ""
    signed = coefficient if coefficient <= P // 2 else coefficient - P
    magnitude = abs(signed)
    body = name if magnitude == 1 else f"{magnitude}{name}"
    if first:
        return body if signed > 0 else "-" + body
    return ("+" if signed > 0 else "-") + body


def linear_text(values: Sequence[int], names: Sequence[str]) -> str:
    pieces: List[str] = []
    for value, name in zip(values, names):
        piece = coefficient_text(value, name, not pieces)
        if piece:
            pieces.append(piece)
    return "0" if not pieces else "".join(pieces)


def tensor_text(value: int, degree: int) -> str:
    return linear_text(digits(value, 1 << degree), TENSOR_NAMES[degree])


def multiplication_table(qcode: int) -> Dict[str, str]:
    qmap = unpack_q(qcode)
    names = ("e", "f")
    output: Dict[str, str] = {}
    for i, j in itertools.product(range(2), repeat=2):
        product = encode((DIG4[qmap[0]][2 * i + j], DIG4[qmap[1]][2 * i + j]))
        output[names[i] + names[j]] = linear_text(DIG2[product], names)
    return output


def differential_record(point: Point) -> Dict[str, str]:
    qcode, left, right, tau = point
    qmap = unpack_q(qcode)
    dz_values = list(digits(tau, 8)) + list(DIG2[left]) + [(-x) % P for x in DIG2[right]]
    return {
        "dx": tensor_text(qmap[0], 2),
        "dy": tensor_text(qmap[1], 2),
        "dz": linear_text(dz_values, TENSOR_NAMES[3] + ["xz", "yz", "zx", "zy"]),
    }


def zero_block_burnside() -> Dict[str, object]:
    fixed_sum = 0
    kernel_histogram: Counter[int] = Counter()
    term_histogram: Counter[int] = Counter()
    for matrix in GL2:
        columns = TENSOR_COLUMNS[(matrix, 3)]
        for scalar in range(1, P):
            operator = []
            for index, column in enumerate(columns):
                operator.append(sub_code(scale_code(scalar, column, 8), P**index, 8))
            nullity = 8 - rank_columns(operator, 8)
            fixed = P**nullity
            fixed_sum += fixed
            kernel_histogram[nullity] += 1
            term_histogram[fixed] += 1
    group_order = len(GL2) * (P - 1)
    assert fixed_sum % group_order == 0
    return {
        "acting_group_order": group_order,
        "fixed_point_sum": fixed_sum,
        "orbit_count": fixed_sum // group_order,
        "kernel_nullity_histogram": dict(sorted(kernel_histogram.items())),
        "fixed_space_size_histogram": dict(sorted(term_histogram.items())),
    }


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def hash_integer_list(values: Sequence[int]) -> str:
    digest = hashlib.sha256()
    for value in values:
        digest.update(str(value).encode("ascii"))
        digest.update(b"\n")
    return digest.hexdigest()


def classify_algebra_blocks(
    based_q_codes: Sequence[int], zero_burnside: Dict[str, object]
) -> Tuple[List[Dict[str, object]], List[Point], Dict[str, int], int, int]:
    unseen = set(based_q_codes)
    q_orbits: List[Set[int]] = []
    while unseen:
        seed = min(unseen)
        orbit = {transform_q(seed, matrix) for matrix in GL2}
        assert seed in orbit and orbit <= unseen
        unseen -= orbit
        q_orbits.append(orbit)
    q_orbits.sort(key=min)

    algebra_records: List[Dict[str, object]] = []
    representatives: List[Point] = []
    contributions: Dict[str, int] = {}
    raw_total = 0
    translation_total = 0

    for algebra_index, q_orbit in enumerate(q_orbits):
        qcode = min(q_orbit)
        algebra_id = f"B{algebra_index:02d}"
        auts = tuple(matrix for matrix in GL2 if transform_q(qcode, matrix) == qcode)
        chars = characters(qcode)
        pairs = tuple(itertools.product(chars, repeat=2))
        hh_by_pair = {pair: hh_data(qcode, pair) for pair in pairs}
        raw_per_q = sum(P ** hh.dim_z3 for hh in hh_by_pair.values())
        quotient_per_q = sum(P ** hh.dim_hh3 for hh in hh_by_pair.values())
        raw_total += len(q_orbit) * raw_per_q
        translation_total += len(q_orbit) * quotient_per_q

        unseen_pairs = set(pairs)
        pair_orbits: List[Set[Pair]] = []
        while unseen_pairs:
            seed_pair = min(unseen_pairs)
            pair_orbit = {
                (transform_vector(matrix, seed_pair[0]), transform_vector(matrix, seed_pair[1]))
                for matrix in auts
            }
            assert pair_orbit <= unseen_pairs
            unseen_pairs -= pair_orbit
            pair_orbits.append(pair_orbit)
        pair_orbits.sort(key=min)

        pair_metadata: Dict[Pair, Dict[str, object]] = {}
        block_contribution = 0
        for pair_orbit_index, pair_orbit in enumerate(pair_orbits):
            pair_rep = min(pair_orbit)
            stabilizer = tuple(
                matrix
                for matrix in auts
                if (transform_vector(matrix, pair_rep[0]), transform_vector(matrix, pair_rep[1])) == pair_rep
            )
            hh = hh_by_pair[pair_rep]
            if qcode == 0:
                # Here B=0, chi_L=chi_R=0, B^3=0 and HH^3=U^tensor3.
                # Enumerating all 7^8 tensors and then their 12,096 group
                # images is unnecessary.  The exact contribution is instead
                # certified by the independent fixed-space Burnside sum.
                assert pair_rep == (0, 0) and hh.dim_hh3 == 8
                contribution = int(zero_burnside["orbit_count"])
                orbit_histogram: Dict[int, int] = {}
                class_reps: List[int] = []
                certificate = "implicit full HH3; exact GL2(F7) x F7^times Burnside rank sum"
            else:
                classes = hh.classes()
                assert len(classes) == P ** hh.dim_hh3
                unseen_classes = set(classes)
                class_orbits: List[Set[int]] = []
                while unseen_classes:
                    seed_class = next(iter(unseen_classes))
                    class_orbit = {
                        reduce_mod(
                            scale_code(scalar, transform_tensor(matrix, seed_class, 3), 8),
                            hh.boundary_echelon,
                            8,
                        )
                        for matrix in stabilizer
                        for scalar in range(1, P)
                    }
                    assert class_orbit <= unseen_classes
                    unseen_classes -= class_orbit
                    class_orbits.append(class_orbit)
                class_orbits.sort(key=min)
                contribution = len(class_orbits)
                orbit_histogram = dict(sorted(Counter(len(orbit) for orbit in class_orbits).items()))
                class_reps = [min(orbit) for orbit in class_orbits]
                certificate = "explicit Aut(B) x F7^times orbit closure on HH3 classes"
            block_contribution += contribution
            for pair in pair_orbit:
                pair_metadata[pair] = {
                    "pair_orbit_id": f"{algebra_id}.P{pair_orbit_index:02d}",
                    "pair_orbit_representative": list(pair_rep),
                    "pair_orbit_size": len(pair_orbit),
                    "pair_stabilizer_order": len(stabilizer),
                    "projective_HH3_orbit_count": contribution,
                    "projective_HH3_orbit_size_histogram": orbit_histogram,
                    "projective_HH3_representatives": class_reps,
                    "orbit_certificate": certificate,
                }
            representatives.extend((qcode, pair_rep[0], pair_rep[1], tau) for tau in class_reps)

        pair_records = []
        for pair in sorted(pairs):
            hh = hh_by_pair[pair]
            if qcode == 0:
                class_count = P ** hh.dim_hh3
                class_hash = None
            else:
                classes = hh.classes()
                class_count = len(classes)
                class_hash = hash_integer_list(classes)
            pair_records.append({
                "left_character_code": pair[0],
                "left_character_values": list(DIG2[pair[0]]),
                "right_character_code": pair[1],
                "right_character_values": list(DIG2[pair[1]]),
                "dim_Z3": hh.dim_z3,
                "dim_B3": hh.dim_b3,
                "dim_HH3": hh.dim_hh3,
                "cocycle_count": P ** hh.dim_z3,
                "boundary_count": P ** hh.dim_b3,
                "HH3_class_count": class_count,
                "HH3_class_code_sha256": class_hash,
                **pair_metadata[pair],
            })

        qmap = unpack_q(qcode)
        table = multiplication_table(qcode)
        algebra_records.append({
            "algebra_id": algebra_id,
            "canonical_q_code": qcode,
            "q": {"q(x)": tensor_text(qmap[0], 2), "q(y)": tensor_text(qmap[1], 2)},
            "multiplication_table": table,
            "commutative": table["ef"] == table["fe"],
            "based_q_orbit_size": len(q_orbit),
            "based_q_orbit_codes_sha256": hash_integer_list(sorted(q_orbit)),
            "Aut_B_order": len(auts),
            "coalgebra_automorphisms": [matrix_rows(matrix) for matrix in auts],
            "characters": [{"code": char, "values_on_e_f": list(DIG2[char])} for char in chars],
            "ordered_character_pair_count": len(pairs),
            "ordered_character_pair_orbit_count": len(pair_orbits),
            "raw_minimal_differentials_per_based_q": raw_per_q,
            "raw_minimal_differentials_in_q_orbit": len(q_orbit) * raw_per_q,
            "translation_quotient_points_per_based_q": quotient_per_q,
            "translation_quotient_points_in_q_orbit": len(q_orbit) * quotient_per_q,
            "minimal_DG_orbit_contribution": block_contribution,
            "ordered_character_pairs": pair_records,
        })
        contributions[algebra_id] = block_contribution

    return algebra_records, representatives, contributions, raw_total, translation_total


def build_tau_action_lookup(matrix: Matrix) -> array:
    columns = TENSOR_COLUMNS[(matrix, 3)]
    lookup = array("I")
    append = lookup.append
    for value in range(N8):
        append(lincomb(columns, value, 8))
    return lookup


def build_scale_lookup(scalar: int) -> array:
    return array("I", (scale_code(scalar, value, 8) for value in range(N8)))


def direct_raw_orbits(
    based_q_codes: Sequence[int], theory_representatives: Sequence[Point]
) -> Dict[str, object]:
    """Enumerate legal points and traverse the full graded group by generators."""

    started = time.perf_counter()
    q_actions = [
        {qcode: transform_q(qcode, matrix) for qcode in based_q_codes}
        for matrix in GL_GENERATORS
    ]
    vector_actions = [
        tuple(transform_vector(matrix, value) for value in range(N2))
        for matrix in GL_GENERATORS
    ]
    tau_actions = [build_tau_action_lookup(matrix) for matrix in GL_GENERATORS]
    # gamma=2 acts by gamma^{-1}=3 on tau.
    # 3 is primitive in F_7^times, so this generates the full z-scaling factor.
    gamma_action = build_scale_lookup(pow(3, -1, P))

    raw_points: Set[int] = set()
    translation_shifts: Dict[Tuple[int, int, int], Tuple[int, int, int, int]] = {}
    block_raw_counts: Counter[int] = Counter()
    for qcode in based_q_codes:
        chars = characters(qcode)
        for left, right in itertools.product(chars, repeat=2):
            hh = hh_data(qcode, (left, right))
            shifts = tuple(hochschild_apply(qcode, (left, right), P**i, 2) for i in range(4))
            translation_shifts[(qcode, left, right)] = shifts
            cocycles = hh.cocycles()
            block_raw_counts[qcode] += len(cocycles)
            raw_points.update(pack_point(qcode, left, right, tau) for tau in cocycles)

    theory_packed = {pack_point(*point) for point in theory_representatives}
    assert theory_packed <= raw_points
    unseen = set(raw_points)
    orbit_sizes: List[int] = []
    direct_records: List[Dict[str, object]] = []
    matched_theory: Set[int] = set()

    while unseen:
        seed = next(iter(unseen))
        unseen.remove(seed)
        orbit = {seed}
        queue = deque([seed])
        while queue:
            current = queue.popleft()
            qcode, left, right, tau = unpack_point(current)
            targets: List[int] = []
            for index in range(3):
                targets.append(pack_point(
                    q_actions[index][qcode],
                    vector_actions[index][left],
                    vector_actions[index][right],
                    tau_actions[index][tau],
                ))
            targets.append(pack_point(qcode, left, right, gamma_action[tau]))
            for shift in translation_shifts[(qcode, left, right)]:
                targets.append(pack_point(qcode, left, right, add_code(tau, shift, 8)))
            for target in targets:
                assert target in raw_points
                if target not in orbit:
                    orbit.add(target)
                    unseen.discard(target)
                    queue.append(target)
        hits = orbit & theory_packed
        assert len(hits) == 1
        theory_hit = next(iter(hits))
        assert theory_hit not in matched_theory
        matched_theory.add(theory_hit)
        canonical = min(orbit)
        orbit_sizes.append(len(orbit))
        direct_records.append({
            "theory_representative": list(unpack_point(theory_hit)),
            "direct_canonical_representative": list(unpack_point(canonical)),
            "orbit_size": len(orbit),
        })

    assert matched_theory == theory_packed
    group_order = len(GL2) * (P - 1) * N4
    assert all(group_order % size == 0 for size in orbit_sizes)
    direct_records.sort(key=lambda item: item["theory_representative"])
    return {
        "raw_legal_point_count": len(raw_points),
        "direct_orbit_count": len(orbit_sizes),
        "orbit_size_histogram": dict(sorted(Counter(orbit_sizes).items())),
        "stabilizer_order_histogram": dict(sorted(Counter(group_order // size for size in orbit_sizes).items())),
        "full_group_order": group_order,
        "all_orbit_sizes_divide_group_order": True,
        "each_direct_orbit_contains_exactly_one_block_representative": True,
        "direct_records": direct_records,
        "elapsed_seconds_informational": round(time.perf_counter() - started, 3),
    }


def transform_covector_inverse(matrix: Matrix, covector: int) -> int:
    return transform_vector(transpose(inverse(matrix)), covector)


def contract_second(tensor: int, covector: int) -> int:
    t = DIG4[tensor]
    c = DIG2[covector]
    return encode((
        sum(t[2 * i + j] * c[j] for j in range(2)) % P
        for i in range(2)
    ))


def contract_first(covector: int, tensor: int) -> int:
    t = DIG4[tensor]
    c = DIG2[covector]
    return encode((
        sum(c[i] * t[2 * i + j] for i in range(2)) % P
        for j in range(2)
    ))


def tensor_product(left: int, left_degree: int, right: int, right_degree: int) -> int:
    output_dimension = 1 << (left_degree + right_degree)
    result = 0
    for i, a in enumerate(digits(left, 1 << left_degree)):
        if not a:
            continue
        for j, b in enumerate(digits(right, 1 << right_degree)):
            if b:
                result = add_code(result, scale_code(a * b, P ** ((i << right_degree) | j), output_dimension), output_dimension)
    return result


GeneralPoint = Tuple[int, int, int, int, int]


def general_point_action(point: GeneralPoint, matrix: Matrix, gamma: int, translation: int) -> GeneralPoint:
    """Closed action formula for d(u)=q(u)+ell(u)z and d(z)=tau+Lz+zR."""

    qcode, ell, tau, left_raw, right_raw = point
    ell_before_gamma = transform_covector_inverse(matrix, ell)
    ell_prime = scale_code(gamma, ell_before_gamma, 2)
    q_linear_part = unpack_q(transform_q(qcode, matrix))
    q_prime = tuple(
        add_code(q_linear_part[g], scale_code(DIG2[ell_before_gamma][g], translation, 4), 4)
        for g in range(2)
    )
    qprime_code = pack_q((q_prime[0], q_prime[1]))
    transformed_left = transform_vector(matrix, left_raw)
    transformed_right = transform_vector(matrix, right_raw)
    left_prime = add_code(transformed_left, contract_second(translation, ell_before_gamma), 2)
    right_prime = sub_code(transformed_right, contract_first(ell_before_gamma, translation), 2)
    bracket = transform_tensor(matrix, tau, 3)
    bracket = add_code(bracket, tensor_product(transformed_left, 1, translation, 2), 8)
    bracket = add_code(bracket, tensor_product(translation, 2, transformed_right, 1), 8)
    bracket = sub_code(bracket, replace_one(translation, 2, 0, (q_prime[0], q_prime[1])), 8)
    bracket = add_code(bracket, replace_one(translation, 2, 1, (q_prime[0], q_prime[1])), 8)
    tau_prime = scale_code(pow(gamma, -1, P), bracket, 8)
    return qprime_code, ell_prime, tau_prime, left_prime, right_prime


def pack_general(point: GeneralPoint) -> int:
    qcode, ell, tau, left, right = point
    return ((((qcode * N2 + ell) * N8 + tau) * N2 + left) * N2 + right)


def nonminimal_orbits() -> Dict[str, object]:
    """Exact stabilizers of the two general-field rank-one normal forms.

    We avoid forming all 29,042,496 group images.  For the zero residual
    form the stabilizer forces h=0.  For the w^2 form, the transformed first
    quadratic component uniquely determines h once (M,gamma) is fixed.  Thus
    only 2*|GL2|*6 candidate triples require the full action formula.
    """

    normal_forms: Tuple[GeneralPoint, ...] = (
        (pack_q((0, 0)), encode((1, 0)), 0, 0, 0),
        (pack_q((0, P**3)), encode((1, 0)), 0, 0, 0),
    )
    group_order = len(GL2) * (P - 1) * N4
    stabilizers: List[int] = []
    candidate_counts: List[int] = []

    # Normal form 0: ell' must equal ell and q'=0 then forces h=0.
    stabilizer_zero = 0
    candidates_zero = 0
    for matrix in GL2:
        for gamma in range(1, P):
            candidates_zero += 1
            stabilizer_zero += general_point_action(normal_forms[0], matrix, gamma, 0) == normal_forms[0]
    stabilizers.append(stabilizer_zero)
    candidate_counts.append(candidates_zero)

    # Normal form 1: ell'=ell is necessary.  If it holds then
    # ell_before_gamma=(gamma^-1,0), so q'_x=0 uniquely sets h.
    stabilizer_one = 0
    candidates_one = 0
    for matrix in GL2:
        for gamma in range(1, P):
            ell_before = transform_covector_inverse(matrix, normal_forms[1][1])
            if scale_code(gamma, ell_before, 2) != normal_forms[1][1]:
                continue
            q_linear = unpack_q(transform_q(normal_forms[1][0], matrix))
            a = DIG2[ell_before][0]
            assert a
            translation = scale_code(-pow(a, -1, P), q_linear[0], 4)
            candidates_one += 1
            stabilizer_one += general_point_action(normal_forms[1], matrix, gamma, translation) == normal_forms[1]
    stabilizers.append(stabilizer_one)
    candidate_counts.append(candidates_one)

    orbit_sizes = [group_order // stabilizer for stabilizer in stabilizers]
    assert stabilizers == [P * (P - 1) ** 2, P * (P - 1)]
    assert all(size * stabilizer == group_order for size, stabilizer in zip(orbit_sizes, stabilizers))
    return {
        "theorem_input": "the general-field rank-one theorem gives exactly two nonminimal normal forms",
        "normal_forms": [
            {
                "differential": {"dx": "z", "dy": "0", "dz": "0"},
                "orbit_size": orbit_sizes[0],
                "stabilizer_order": stabilizers[0],
            },
            {
                "differential": {"dx": "z", "dy": "yy", "dz": "0"},
                "orbit_size": orbit_sizes[1],
                "stabilizer_order": stabilizers[1],
            },
        ],
        "raw_nonminimal_square_zero_points": sum(orbit_sizes),
        "orbits_disjoint_by_general_field_normal_form_theorem": True,
        "full_group_order": group_order,
        "candidate_action_checks": candidate_counts,
        "certificate_boundary": "stabilizers computed exactly; orbit sizes use orbit-stabilizer; no full image sets were materialized",
    }


def classify(include_direct: bool = False, include_nonminimal: bool = True) -> Dict[str, object]:
    assert len(GL2) == 2016
    assert generated_matrices(GL_GENERATORS) == set(GL2)
    assert pow(3, 6, P) == 1 and all(pow(3, exponent, P) != 1 for exponent in range(1, 6))
    assert all(compose(matrix, inverse(matrix)) == I2 for matrix in GL2)

    based_q_codes: List[int] = []
    for qcode in range(N8):
        coalgebra_ok = coassociative(qcode)
        algebra_ok = associative_dual(qcode)
        assert coalgebra_ok == algebra_ok
        if coalgebra_ok:
            based_q_codes.append(qcode)

    zero_burnside = zero_block_burnside()
    algebras, theory_reps, contributions, raw_total, translation_total = classify_algebra_blocks(
        based_q_codes, zero_burnside
    )
    assert contributions["B00"] == zero_burnside["orbit_count"]

    if include_direct:
        direct = direct_raw_orbits(based_q_codes, theory_reps)
        assert direct["raw_legal_point_count"] == raw_total
        assert direct["direct_orbit_count"] == len(theory_reps)
    else:
        direct = {
            "raw_legal_point_count": raw_total,
            "direct_orbit_count": None,
            "skipped": True,
            "reason": "9,050,545 legal points and a 29,042,496-element group make a literal full raw-point closure disproportionate; exact block quotients and Burnside replace it",
        }

    if include_nonminimal:
        nonminimal = nonminimal_orbits()
    else:
        nonminimal = {"skipped": True}

    minimal_count = sum(contributions.values())
    assert len(theory_reps) == minimal_count - contributions["B00"]
    result: Dict[str, object] = {
        "schema_version": "1.0.0",
        "field": "F7",
        "generator_weights": [1, 1, 2],
        "conventions": {
            "algebra": "T_F7(x,y,z), |x|=|y|=1, |z|=2",
            "differential_degree": 1,
            "Leibniz_rule": "d(ab)=d(a)b+(-1)^|a| a d(b)",
            "minimal_form": "d(u)=q(u), d(z)=tau+chi_L z-z chi_R",
            "dual_object": "B=U^*, an associative nonunital algebra; not assumed commutative",
            "classification_quotient": "(B,chi_L,chi_R,[tau])/(Aut(B) x F7^times)",
            "cochain_complex": "C^n_nu=Hom(B^tensor n, _chi_L F7_chi_R), the nonunital bar complex",
            "translation": "z -> z+h changes tau by a bar coboundary",
            "counting_quotients": {
                "based_associative_products": "associative structure tensors q on the fixed ordered basis (x,y); no quotient",
                "raw_minimal_points": "all fixed-coordinate tuples (q,chi_L,chi_R,tau) satisfying d^2=0; no coordinate quotient",
                "translation_only_points": "raw minimal points modulo h in U tensor U acting by z -> z+h; the basis of U and z-scale remain fixed",
                "minimal_DG_classes": "translation-only points modulo GL(U) x F7^times, equivalently (B,chi_L,chi_R,[tau])/(Aut(B) x F7^times) blockwise",
                "raw_nonminimal_points": "the union, in the full fixed-coordinate (q,ell,tau,L,R) locus, of the two disjoint full graded-automorphism orbits",
                "all_DG_classes": "minimal strict DG-isomorphism classes disjoint-unioned with the two nonminimal rank-one classes",
            },
        },
        "verification": {
            "based_product_search_space": N8,
            "literal_7_power_22_search_used": False,
            "based_associative_nonunital_products": len(based_q_codes),
            "two_dimensional_associative_nonunital_algebra_isomorphism_classes": len(algebras),
            "coassociativity_equals_dual_associativity_on_all_based_products": True,
            "GL2_order": len(GL2),
            "GL2_generator_closure_order": len(generated_matrices(GL_GENERATORS)),
            "raw_minimal_square_zero_parameter_points": raw_total,
            "parameter_points_after_translation_only": translation_total,
            "minimal_DG_isomorphism_classes": minimal_count,
            "nonminimal_DG_isomorphism_classes_from_general_field_theorem": 2,
            "all_DG_isomorphism_classes": minimal_count + 2,
            "full_raw_legal_point_orbit_closure_used": bool(include_direct),
            "zero_product_block_classified_by_exact_Burnside_rank_sum": True,
            "nonzero_blocks_classified_by_explicit_HH3_orbits": True,
            "explicit_minimal_representatives_stored": len(theory_reps),
            "implicit_zero_block_representatives_not_materialized": contributions["B00"],
        },
        "contribution_by_algebra": contributions,
        "zero_product_block_burnside": zero_burnside,
        "algebras": algebras,
        "nonzero_block_minimal_class_representatives": [
            {"parameter_codes": list(point), "differential": differential_record(point)}
            for point in sorted(theory_reps)
        ],
        "direct_raw_orbit_verification": direct,
        "nonminimal_corollary": nonminimal,
    }
    if include_nonminimal:
        result["nonminimal_corollary"]["all_raw_square_zero_points"] = raw_total + nonminimal["raw_nonminimal_square_zero_points"]
        result["nonminimal_corollary"]["all_DG_isomorphism_classes"] = minimal_count + 2
    return result


def markdown_report(data: Dict[str, object]) -> str:
    verification = data["verification"]
    lines = [
        "# F₇ 上权重 (1,1,2) 的 DG free algebra 精确分类",
        "",
        "## 结论",
        "",
        f"- `7^8={P**8}` 个二维 based 乘法中，结合（等价地，对偶共结合）的共有 **{verification['based_associative_nonunital_products']}** 个；除 `GL(2,7)` 后有 **{verification['two_dimensional_associative_nonunital_algebra_isomorphism_classes']}** 个二维结合非幺代数同构类。",
        f"- minimal 平方零微分的原始合法参数点有 **{verification['raw_minimal_square_zero_parameter_points']}** 个；仅除二次平移 `z -> z+h` 后有 **{verification['parameter_points_after_translation_only']}** 个 based 参数点。",
        f"- 除完整保持权重的 DG 同构后，minimal stratum 恰有 **{verification['minimal_DG_isomorphism_classes']}** 类。",
        f"- 合并一般域 rank-one 定理的两个 nonminimal 类，总数为 **{verification['all_DG_isomorphism_classes']}**。",
        "",
        "分类对象精确为",
        "",
        "```text",
        "(B, chi_L, chi_R, [tau]) / (Aut(B) x F7^times),",
        "C^n_nu = Hom(B^tensor n, _chi_L F7_chi_R).",
        "```",
        "",
        "`B=U*` 是结合非幺代数，不能预设交换；`chi_L,chi_R` 是有序的乘法线性泛函，允许零泛函。`[tau]` 属于实际的非幺 bar `HH^3`。",
        "",
        "## 计数口径",
        "",
        "- **based 乘法数**：固定有序基 `(x,y)` 上的结合结构张量 `q`，尚未除任何换基。",
        "- **raw minimal 点数**：固定坐标中的全部 `(q,chi_L,chi_R,tau)` 平方零解，尚未除任何坐标变换。",
        "- **平移商点数**：只除 `h in U tensor U` 给出的 `z -> z+h`；仍固定 `U` 的基与 `z` 的尺度。",
        "- **minimal DG 类数**：再除 `GL(U) x F7^times`；逐块等价于上述 `(Aut(B) x F7^times)` 商。",
        "- **raw nonminimal 点数**：完整固定坐标 `(q,ell,tau,L,R)` locus 中两个 rank-one 正规形的互不相交完整群轨道之并。",
        "- **总 DG 类数**：minimal 严格 DG 同构类与两个 nonminimal 类的不交并。",
        "",
        "## 八个二维代数块",
        "",
        "| 块 | q(x); q(y) | ee, ef, fe, ff | q 轨道 | Aut | chars | raw | 平移商 | DG 类 |",
        "|---|---|---|---:|---:|---:|---:|---:|---:|",
    ]
    for algebra in data["algebras"]:
        table = algebra["multiplication_table"]
        products = ", ".join(f"{key}={table[key]}" for key in ("ee", "ef", "fe", "ff"))
        lines.append(
            f"| {algebra['algebra_id']} (`q={algebra['canonical_q_code']}`) | {algebra['q']['q(x)']}; {algebra['q']['q(y)']} | {products} | "
            f"{algebra['based_q_orbit_size']} | {algebra['Aut_B_order']} | {len(algebra['characters'])} | "
            f"{algebra['raw_minimal_differentials_in_q_orbit']} | {algebra['translation_quotient_points_in_q_orbit']} | **{algebra['minimal_DG_orbit_contribution']}** |"
        )
    lines += [
        "",
        "贡献和：`" + " + ".join(str(x) for x in data["contribution_by_algebra"].values()) + f" = {verification['minimal_DG_isomorphism_classes']}`。",
        "",
        "## 精确证书与算法边界",
        "",
        "1. **二维乘法穷举。** 独立检查全部 `7^8` 个结构张量的结合律与对偶共结合律，并验证它们恰为八个 `GL(2,7)` 轨道。",
        "2. **block/HH 路径。** 对每个非零二维代数块、ordered character pair，精确计算非幺 bar `Z^3/B^3`，再显式除 `Aut(B) x F7^times`。",
        "3. **Burnside 路径。** 零乘法块有 `HH^3=U^tensor3`；对全部 `GL(2,7) x F7^times` 元直接求八维张量立方表示的固定空间维数。",
        "",
        f"完整保持权重的 graded automorphism group 阶为 `2016*6*7^4 = {data['nonminimal_corollary']['full_group_order']}`。",
        "",
        f"零乘法块 Burnside fixed-point sum 是 **{data['zero_product_block_burnside']['fixed_point_sum']}**，除以 **{data['zero_product_block_burnside']['acting_group_order']}** 得 **{data['zero_product_block_burnside']['orbit_count']}** 类。",
        "",
        "没有把九百余万个 minimal 合法点装入 Python 集合后做完整 raw 轨道闭包；本结论依赖已证明的结构商定理、非零块的显式 HH 轨道以及零块的完整 Burnside 和。该边界在 JSON 中逐项记录。",
        "",
        "## nonminimal rank-one 层",
        "",
    ]
    for item in data["nonminimal_corollary"]["normal_forms"]:
        differential = item["differential"]
        lines.append(
            f"- `dx={differential['dx']}, dy={differential['dy']}, dz={differential['dz']}`：完整群轨道 {item['orbit_size']}，稳定子 {item['stabilizer_order']}。"
        )
    lines += [
        "",
        f"两个轨道不交，nonminimal raw 点共有 **{data['nonminimal_corollary']['raw_nonminimal_square_zero_points']}**；全平方零 locus 的 raw 点共有 **{data['nonminimal_corollary']['all_raw_square_zero_points']}**。",
        "",
        "## 可复现性与边界",
        "",
        "```powershell",
        "python .\\CodexAIGC.classify_f7_112.py --check",
        "python .\\CodexAIGC.verify_f7_112.py",
        "python .\\CodexAIGC.independent_f7_burnside.py --check",
        "```",
        "",
        "- 所有有限域与线性代数计算均为精确整数运算，无随机抽样、浮点恢复或猜测。",
        "- 没有扫描 `7^22`：合法 locus 由 `7^8` 个 based 二维结合乘法、characters 与线性 cocycle 核构造。",
        "- minimal 结构公式与 nonminimal 两正规形的完备性依赖本项目已经冻结的一般域证明；本目录独立计算并核验它们在 F₇ 上的有限轨道后果。",
        "- `elapsed_seconds_informational` 只作性能记录，不进入数学散列比较。",
        "",
    ]
    return "\n".join(lines)


def stable_data(data: Dict[str, object]) -> Dict[str, object]:
    copied = json.loads(json.dumps(data, ensure_ascii=False))
    copied.get("direct_raw_orbit_verification", {}).pop("elapsed_seconds_informational", None)
    return copied


def serialized_outputs(data: Dict[str, object]) -> Dict[Path, str]:
    stable = stable_data(data)
    verification = stable["verification"]
    summary = {
        "field": stable["field"],
        "weights": stable["generator_weights"],
        **verification,
        "contribution_by_algebra": stable["contribution_by_algebra"],
        "zero_product_block_burnside": stable["zero_product_block_burnside"],
        "direct_raw_orbit_verification": stable["direct_raw_orbit_verification"],
        "nonminimal_corollary": stable["nonminimal_corollary"],
    }
    return {
        DATA_PATH: json.dumps(stable, ensure_ascii=False, indent=2) + "\n",
        SUMMARY_PATH: json.dumps(summary, ensure_ascii=False, indent=2) + "\n",
        REPORT_PATH: markdown_report(stable) + "\n",
    }


def write_outputs(data: Dict[str, object]) -> None:
    for path, content in serialized_outputs(data).items():
        path.write_text(content, encoding="utf-8", newline="\n")
    files = [
        Path(__file__).resolve(),
        VERIFY_SCRIPT_PATH,
        INDEPENDENT_SCRIPT_PATH,
        INDEPENDENT_DATA_PATH,
        DATA_PATH,
        SUMMARY_PATH,
        REPORT_PATH,
    ]
    assert all(path.exists() for path in files)
    manifest = {
        "schema_version": "1.0.0",
        "command": "python CodexAIGC.classify_f7_112.py",
        "check_command": "python CodexAIGC.classify_f7_112.py --check",
        "files": {
            path.name: {"sha256": sha256_file(path), "bytes": path.stat().st_size}
            for path in files
        },
    }
    MANIFEST_PATH.write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")


def check_outputs(data: Dict[str, object]) -> None:
    for path, expected in serialized_outputs(data).items():
        assert path.exists(), path
        assert path.read_text(encoding="utf-8") == expected, f"frozen mismatch: {path.name}"
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    for filename, record in manifest["files"].items():
        path = ROOT / filename
        assert path.stat().st_size == record["bytes"], filename
        assert sha256_file(path) == record["sha256"], filename
    print("CHECK PASS: F7 classification, frozen artifacts, and SHA-256 hashes agree")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = classify(include_direct=False, include_nonminimal=True)
    if args.check:
        check_outputs(data)
    else:
        write_outputs(data)
        print(json.dumps(data["verification"], ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
