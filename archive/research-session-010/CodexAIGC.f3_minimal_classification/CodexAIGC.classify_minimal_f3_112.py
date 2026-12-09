#!/usr/bin/env python3
"""Exact minimal classification over F_3 for generator weights (1,1,2).

This program deliberately avoids a literal 3^22 enumeration.  It uses the
proved minimal classification

  (B, chi_L, chi_R, [tau] in HH^3(B, _chi_L F_3_chi_R))
                    /(Aut(B) x F_3^times)

and then cross-checks the answer by a direct orbit traversal of every legal
minimal parameter point under generators of the full 7,776-element graded
automorphism group GL(2,3) x F_3^times x (U tensor U).

Conventions:
  * A=T_F3(x,y,z), |x|=|y|=1, |z|=2, and d has degree +1.
  * d(ab)=d(a)b+(-1)^|a| a d(b).
  * In the minimal stratum d(u)=q(u) and
        d(z)=tau+chi_L z-z chi_R.
  * B=U^*, with basis (e,f) dual to (x,y).
  * Tensor coordinates use lexicographic words xxx,xxy,...,yyy.
  * All small vectors are encoded by little-endian base-3 digits.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import sys
from collections import Counter, deque
from functools import lru_cache
from pathlib import Path
from typing import Dict, Iterable, List, Sequence, Set, Tuple


P = 3
ROOT = Path(__file__).resolve().parent
JSON_PATH = ROOT / "CodexAIGC.f3_minimal_classification.json"
REPORT_PATH = ROOT / "CodexAIGC.f3_minimal_classification.zh-CN.md"
SUMMARY_PATH = ROOT / "CodexAIGC.summary.json"
MANIFEST_PATH = ROOT / "CodexAIGC.manifest.json"

Vector = int
Tensor = int
Matrix = Tuple[int, int, int, int]  # row-major, acts on columns
QMap = Tuple[int, int]
Pair = Tuple[int, int]
Point = Tuple[int, int, int, int]  # packed q, chi_L, chi_R, tau
GeneralPoint = Tuple[int, int, int, int, int]  # q, ell, tau, L, R
Word = Tuple[int, ...]  # 0=x, 1=y, 2=z
Polynomial = Dict[Word, int]

IDENTITY: Matrix = (1, 0, 0, 1)
TENSOR_WORDS = {
    n: [
        "".join("xy"[letter] for letter in word)
        for word in itertools.product(range(2), repeat=n)
    ]
    for n in range(1, 5)
}


def pow3(n: int) -> int:
    return P**n


@lru_cache(maxsize=None)
def digits(code: int, length: int) -> Tuple[int, ...]:
    return tuple((code // pow3(i)) % P for i in range(length))


def encode(coefficients: Sequence[int]) -> int:
    return sum((coefficient % P) * pow3(i) for i, coefficient in enumerate(coefficients))


def vadd(left: int, right: int, length: int) -> int:
    return encode([(a + b) % P for a, b in zip(digits(left, length), digits(right, length))])


def vscale(scalar: int, vector: int, length: int) -> int:
    return encode([(scalar * value) % P for value in digits(vector, length)])


def lincomb(columns: Sequence[int], coefficients: int, output_dimension: int) -> int:
    result = 0
    for coefficient, column in zip(digits(coefficients, len(columns)), columns):
        if coefficient:
            result = vadd(result, vscale(coefficient, column, output_dimension), output_dimension)
    return result


def span(basis: Sequence[int], dimension: int) -> Set[int]:
    return {lincomb(basis, coefficients, dimension) for coefficients in range(pow3(len(basis)))}


def matrix_det(matrix: Matrix) -> int:
    a, b, c, d = matrix
    return (a * d - b * c) % P


GL2: List[Matrix] = [
    matrix
    for matrix in itertools.product(range(P), repeat=4)
    if matrix_det(matrix) != 0
]


def transform_vector(matrix: Matrix, vector: Vector) -> Vector:
    a, b, c, d = matrix
    x, y = digits(vector, 2)
    return encode(((a * x + b * y) % P, (c * x + d * y) % P))


def compose(left: Matrix, right: Matrix) -> Matrix:
    """Matrix of left after right."""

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
    det = matrix_det(matrix)
    inv_det = pow(det, -1, P)
    return (
        inv_det * d % P,
        -inv_det * b % P,
        -inv_det * c % P,
        inv_det * a % P,
    )


def matrix_rows(matrix: Matrix) -> List[List[int]]:
    return [[matrix[0], matrix[1]], [matrix[2], matrix[3]]]


def matrix_transpose(matrix: Matrix) -> Matrix:
    return matrix[0], matrix[2], matrix[1], matrix[3]


def dual_algebra_matrix(coalgebra_matrix: Matrix) -> Matrix:
    return matrix_transpose(inverse(coalgebra_matrix))


def word_from_index(index: int, degree: int) -> Tuple[int, ...]:
    return tuple((index >> (degree - 1 - i)) & 1 for i in range(degree))


def index_from_word(word: Sequence[int]) -> int:
    value = 0
    for letter in word:
        value = (value << 1) | letter
    return value


def pure_tensor(vectors: Sequence[Vector]) -> Tensor:
    degree = len(vectors)
    output = [0] * (1 << degree)
    for word in itertools.product(range(2), repeat=degree):
        coefficient = 1
        for vector, letter in zip(vectors, word):
            coefficient = coefficient * digits(vector, 2)[letter] % P
        output[index_from_word(word)] = coefficient
    return encode(output)


@lru_cache(maxsize=None)
def transform_tensor(matrix: Matrix, tensor: Tensor, degree: int) -> Tensor:
    output_dimension = 1 << degree
    output = 0
    columns = (encode((matrix[0], matrix[2])), encode((matrix[1], matrix[3])))
    for coefficient, word in zip(digits(tensor, output_dimension), TENSOR_WORDS[degree]):
        if not coefficient:
            continue
        vectors = [columns["xy".index(letter)] for letter in word]
        output = vadd(output, vscale(coefficient, pure_tensor(vectors), output_dimension), output_dimension)
    return output


def q_linear(qmap: QMap, vector: Vector) -> Tensor:
    return lincomb(qmap, vector, 4)


def replace_one(tensor: Tensor, degree: int, position: int, qmap: QMap) -> Tensor:
    result_dimension = 1 << (degree + 1)
    result = 0
    for index, coefficient in enumerate(digits(tensor, 1 << degree)):
        if not coefficient:
            continue
        word = word_from_index(index, degree)
        for pair_index, q_coefficient in enumerate(digits(qmap[word[position]], 4)):
            if not q_coefficient:
                continue
            pair = word_from_index(pair_index, 2)
            new_word = word[:position] + pair + word[position + 1 :]
            term = encode([0] * index_from_word(new_word) + [coefficient * q_coefficient % P])
            result = vadd(result, term, result_dimension)
    return result


def is_coassociative(qmap: QMap) -> bool:
    return all(
        replace_one(qmap[generator], 2, 0, qmap)
        == replace_one(qmap[generator], 2, 1, qmap)
        for generator in range(2)
    )


def pack_q(qmap: QMap) -> int:
    return qmap[0] + pow3(4) * qmap[1]


def unpack_q(code: int) -> QMap:
    return code % pow3(4), code // pow3(4)


@lru_cache(maxsize=None)
def transform_q_code(qcode: int, matrix: Matrix) -> int:
    qmap = unpack_q(qcode)
    matrix_inverse = inverse(matrix)
    images = []
    for generator in range(2):
        source = transform_vector(matrix_inverse, pow3(generator))
        images.append(transform_tensor(matrix, q_linear(qmap, source), 2))
    return pack_q((images[0], images[1]))


def characters(qmap: QMap) -> List[Vector]:
    return [
        vector
        for vector in range(pow3(2))
        if q_linear(qmap, vector) == pure_tensor((vector, vector))
    ]


def hochschild_apply(qmap: QMap, pair: Pair, cochain: Tensor, degree: int) -> Tensor:
    """Nonunital Hochschild delta:C^degree -> C^(degree+1)."""

    left_character, right_character = pair
    output_dimension = 1 << (degree + 1)
    result = 0

    # chi_L tensor f
    for left_basis, left_coefficient in enumerate(digits(left_character, 2)):
        if not left_coefficient:
            continue
        for index, coefficient in enumerate(digits(cochain, 1 << degree)):
            if coefficient:
                new_index = (left_basis << degree) | index
                term = encode([0] * new_index + [left_coefficient * coefficient % P])
                result = vadd(result, term, output_dimension)

    # Sum_i (-1)^i f(...,b_i b_(i+1),...), dualized by inserting q.
    for position in range(degree):
        sign = -1 if position % 2 == 0 else 1  # i=position+1
        result = vadd(
            result,
            vscale(sign, replace_one(cochain, degree, position, qmap), output_dimension),
            output_dimension,
        )

    # (-1)^(degree+1) f tensor chi_R
    right_sign = -1 if (degree + 1) % 2 else 1
    for index, coefficient in enumerate(digits(cochain, 1 << degree)):
        if not coefficient:
            continue
        for right_basis, right_coefficient in enumerate(digits(right_character, 2)):
            if right_coefficient:
                new_index = (index << 1) | right_basis
                term = encode([0] * new_index + [coefficient * right_coefficient % P])
                result = vadd(result, vscale(right_sign, term, output_dimension), output_dimension)
    return result


def hochschild_columns(qmap: QMap, pair: Pair, degree: int) -> List[Tensor]:
    return [
        hochschild_apply(qmap, pair, pow3(i), degree)
        for i in range(1 << degree)
    ]


def rref_rows(columns: Sequence[int], row_count: int) -> Tuple[List[List[int]], List[int]]:
    column_count = len(columns)
    rows = [[digits(columns[column], row_count)[row] for column in range(column_count)] for row in range(row_count)]
    pivot_columns: List[int] = []
    pivot_row = 0
    for column in range(column_count):
        candidate = next((row for row in range(pivot_row, row_count) if rows[row][column]), None)
        if candidate is None:
            continue
        rows[pivot_row], rows[candidate] = rows[candidate], rows[pivot_row]
        inverse_pivot = pow(rows[pivot_row][column], -1, P)
        rows[pivot_row] = [(inverse_pivot * value) % P for value in rows[pivot_row]]
        for row in range(row_count):
            if row == pivot_row or not rows[row][column]:
                continue
            factor = rows[row][column]
            rows[row] = [
                (value - factor * pivot_value) % P
                for value, pivot_value in zip(rows[row], rows[pivot_row])
            ]
        pivot_columns.append(column)
        pivot_row += 1
        if pivot_row == row_count:
            break
    return rows, pivot_columns


def independent_column_basis(columns: Sequence[int], row_count: int) -> List[int]:
    chosen: List[int] = []
    old_rank = 0
    for column in columns:
        candidate = chosen + [column]
        _, pivots = rref_rows(candidate, row_count)
        if len(pivots) > old_rank:
            chosen.append(column)
            old_rank += 1
    return chosen


def kernel_basis(columns: Sequence[int], row_count: int) -> List[int]:
    rows, pivots = rref_rows(columns, row_count)
    free_columns = [column for column in range(len(columns)) if column not in pivots]
    basis: List[int] = []
    for free_column in free_columns:
        vector = [0] * len(columns)
        vector[free_column] = 1
        for row, pivot_column in enumerate(pivots):
            vector[pivot_column] = -rows[row][free_column] % P
        basis.append(encode(vector))
    return basis


def canonical_coset(value: int, boundary_space: Set[int], dimension: int = 8) -> int:
    return min(vadd(value, boundary, dimension) for boundary in boundary_space)


@lru_cache(maxsize=None)
def hochschild_data_cached(qcode: int, left: int, right: int) -> Tuple[object, ...]:
    qmap = unpack_q(qcode)
    pair = (left, right)
    d2_columns = hochschild_columns(qmap, pair, 2)
    d3_columns = hochschild_columns(qmap, pair, 3)
    boundary_basis = independent_column_basis(d2_columns, 8)
    cocycle_basis = kernel_basis(d3_columns, 16)
    boundaries = span(boundary_basis, 8)
    cocycles = span(cocycle_basis, 8)
    assert boundaries <= cocycles
    classes = sorted({canonical_coset(value, boundaries) for value in cocycles})
    assert len(classes) * len(boundaries) == len(cocycles)
    return (
        tuple(d2_columns),
        tuple(d3_columns),
        tuple(boundary_basis),
        tuple(cocycle_basis),
        frozenset(boundaries),
        frozenset(cocycles),
        tuple(classes),
    )


def hochschild_data(qcode: int, pair: Pair) -> Dict[str, object]:
    raw = hochschild_data_cached(qcode, pair[0], pair[1])
    boundaries = set(raw[4])
    cocycles = set(raw[5])
    classes = list(raw[6])
    return {
        "d2_columns": list(raw[0]),
        "d3_columns": list(raw[1]),
        "boundary_basis": list(raw[2]),
        "cocycle_basis": list(raw[3]),
        "boundaries": boundaries,
        "cocycles": cocycles,
        "classes": classes,
        "rank_delta2": len(raw[2]),
        "dim_Z3": len(raw[3]),
        "dim_B3": len(raw[2]),
        "dim_HH3": len(raw[3]) - len(raw[2]),
    }


def multiply_b(qmap: QMap, left: Vector, right: Vector) -> Vector:
    left_coefficients = digits(left, 2)
    right_coefficients = digits(right, 2)
    output = []
    for output_basis in range(2):
        coefficient = 0
        q_coefficients = digits(qmap[output_basis], 4)
        for i in range(2):
            for j in range(2):
                coefficient += left_coefficients[i] * right_coefficients[j] * q_coefficients[(i << 1) | j]
        output.append(coefficient % P)
    return encode(output)


def is_associative(qmap: QMap) -> bool:
    return all(
        multiply_b(qmap, multiply_b(qmap, a, b), c)
        == multiply_b(qmap, a, multiply_b(qmap, b, c))
        for a in range(pow3(2))
        for b in range(pow3(2))
        for c in range(pow3(2))
    )


def is_multiplicative_character(qmap: QMap, character: Vector) -> bool:
    character_coefficients = digits(character, 2)

    def evaluate(vector: Vector) -> int:
        return sum(a * b for a, b in zip(character_coefficients, digits(vector, 2))) % P

    return all(
        evaluate(multiply_b(qmap, a, b)) == evaluate(a) * evaluate(b) % P
        for a in range(pow3(2))
        for b in range(pow3(2))
    )


def vector_text(vector: Vector, names: Tuple[str, str] = ("x", "y")) -> str:
    return linear_text(digits(vector, 2), names)


def linear_text(coefficients: Sequence[int], names: Sequence[str]) -> str:
    pieces: List[str] = []
    for coefficient, name in zip(coefficients, names):
        coefficient %= P
        if coefficient == 0:
            continue
        if not pieces:
            pieces.append(name if coefficient == 1 else f"-{name}")
        else:
            pieces.append(("+" if coefficient == 1 else "-") + name)
    return "0" if not pieces else "".join(pieces)


def tensor_text(tensor: Tensor, degree: int) -> str:
    return linear_text(digits(tensor, 1 << degree), TENSOR_WORDS[degree])


def character_text(character: Vector) -> str:
    a, b = digits(character, 2)
    return f"chi_{a}{b}"


def multiplication_table(qmap: QMap) -> Dict[str, str]:
    names = ("e", "f")
    table: Dict[str, str] = {}
    for i in range(2):
        for j in range(2):
            table[names[i] + names[j]] = vector_text(
                multiply_b(qmap, pow3(i), pow3(j)), names
            )
    return table


def differential_text(qmap: QMap, pair: Pair, tau: Tensor) -> Dict[str, str]:
    left, right = pair
    dz_names = TENSOR_WORDS[3] + ["xz", "yz", "zx", "zy"]
    dz_coefficients = list(digits(tau, 8))
    dz_coefficients += list(digits(left, 2))
    dz_coefficients += [(-value) % P for value in digits(right, 2)]
    return {
        "dx": tensor_text(qmap[0], 2),
        "dy": tensor_text(qmap[1], 2),
        "dz": linear_text(dz_coefficients, dz_names),
    }


def gl_generated(generators: Sequence[Matrix]) -> Set[Matrix]:
    seen = {IDENTITY}
    queue = deque([IDENTITY])
    while queue:
        current = queue.popleft()
        for generator in generators:
            target = compose(generator, current)
            if target not in seen:
                seen.add(target)
                queue.append(target)
    return seen


GL_GENERATORS: Tuple[Matrix, ...] = (
    (1, 1, 0, 1),
    (0, 1, 1, 0),
    (2, 0, 0, 1),
)


def point_action(point: Point, matrix: Matrix, gamma: int, translation: Tensor) -> Point:
    qcode, left, right, tau = point
    qprime = transform_q_code(qcode, matrix)
    left_prime = transform_vector(matrix, left)
    right_prime = transform_vector(matrix, right)
    transformed_tau = transform_tensor(matrix, tau, 3)
    coboundary = coboundary_cached(qprime, left_prime, right_prime, translation)
    gamma_inverse = pow(gamma, -1, P)
    tau_prime = vscale(
        gamma_inverse, vadd(transformed_tau, coboundary, 8), 8
    )
    return qprime, left_prime, right_prime, tau_prime


@lru_cache(maxsize=None)
def coboundary_cached(qcode: int, left: int, right: int, translation: Tensor) -> Tensor:
    return hochschild_apply(unpack_q(qcode), (left, right), translation, 2)


def tensor_product(left: Tensor, left_degree: int, right: Tensor, right_degree: int) -> Tensor:
    output_dimension = 1 << (left_degree + right_degree)
    output = 0
    for left_index, left_coefficient in enumerate(digits(left, 1 << left_degree)):
        if not left_coefficient:
            continue
        for right_index, right_coefficient in enumerate(digits(right, 1 << right_degree)):
            if not right_coefficient:
                continue
            index = (left_index << right_degree) | right_index
            term = encode([0] * index + [left_coefficient * right_coefficient % P])
            output = vadd(output, term, output_dimension)
    return output


def transform_covector_for_inverse(matrix: Matrix, covector: Vector) -> Vector:
    """Return covector o matrix^{-1}, encoded by values on (x,y)."""

    return transform_vector(matrix_transpose(inverse(matrix)), covector)


def contract_second(tensor: Tensor, covector: Vector) -> Vector:
    tensor_coefficients = digits(tensor, 4)
    covector_coefficients = digits(covector, 2)
    return encode([
        sum(tensor_coefficients[(i << 1) | j] * covector_coefficients[j] for j in range(2)) % P
        for i in range(2)
    ])


def contract_first(covector: Vector, tensor: Tensor) -> Vector:
    tensor_coefficients = digits(tensor, 4)
    covector_coefficients = digits(covector, 2)
    return encode([
        sum(covector_coefficients[i] * tensor_coefficients[(i << 1) | j] for i in range(2)) % P
        for j in range(2)
    ])


def general_point_action(
    point: GeneralPoint, matrix: Matrix, gamma: int, translation: Tensor
) -> GeneralPoint:
    """The full 22-parameter action, using d(z)=tau+Lz+zR."""

    qcode, ell, tau, left_raw, right_raw = point
    qmap = unpack_q(qcode)
    matrix_inverse = inverse(matrix)
    ell_before_gamma = transform_covector_for_inverse(matrix, ell)
    ell_prime = vscale(gamma, ell_before_gamma, 2)

    q_linear_part = unpack_q(transform_q_code(qcode, matrix))
    q_prime = tuple(
        vadd(q_linear_part[generator], vscale(digits(ell_before_gamma, 2)[generator], translation, 4), 4)
        for generator in range(2)
    )
    qprime_code = pack_q((q_prime[0], q_prime[1]))

    transformed_left = transform_vector(matrix, left_raw)
    transformed_right = transform_vector(matrix, right_raw)
    left_prime = vadd(transformed_left, contract_second(translation, ell_before_gamma), 2)
    right_prime = vadd(transformed_right, vscale(-1, contract_first(ell_before_gamma, translation), 2), 2)

    bracket = transform_tensor(matrix, tau, 3)
    bracket = vadd(bracket, tensor_product(transformed_left, 1, translation, 2), 8)
    bracket = vadd(bracket, tensor_product(translation, 2, transformed_right, 1), 8)
    bracket = vadd(bracket, vscale(-1, replace_one(translation, 2, 0, q_prime), 8), 8)
    bracket = vadd(bracket, replace_one(translation, 2, 1, q_prime), 8)
    tau_prime = vscale(pow(gamma, -1, P), bracket, 8)
    return qprime_code, ell_prime, tau_prime, left_prime, right_prime


def poly_normalize(polynomial: Polynomial) -> Polynomial:
    return {word: coefficient % P for word, coefficient in polynomial.items() if coefficient % P}


def poly_add(left: Polynomial, right: Polynomial) -> Polynomial:
    result = dict(left)
    for word, coefficient in right.items():
        result[word] = (result.get(word, 0) + coefficient) % P
    return poly_normalize(result)


def poly_scale(scalar: int, polynomial: Polynomial) -> Polynomial:
    return poly_normalize({word: scalar * coefficient for word, coefficient in polynomial.items()})


def poly_multiply(left: Polynomial, right: Polynomial) -> Polynomial:
    result: Polynomial = {}
    for left_word, left_coefficient in left.items():
        for right_word, right_coefficient in right.items():
            word = left_word + right_word
            result[word] = (result.get(word, 0) + left_coefficient * right_coefficient) % P
    return poly_normalize(result)


def tensor_polynomial(tensor: Tensor, degree: int) -> Polynomial:
    return {
        word_from_index(index, degree): coefficient
        for index, coefficient in enumerate(digits(tensor, 1 << degree))
        if coefficient
    }


def minimal_generator_differential(point: Point, generator: int) -> Polynomial:
    qcode, left, right, tau = point
    qmap = unpack_q(qcode)
    if generator < 2:
        return tensor_polynomial(qmap[generator], 2)
    result = tensor_polynomial(tau, 3)
    for basis, coefficient in enumerate(digits(left, 2)):
        if coefficient:
            result = poly_add(result, {(basis, 2): coefficient})
    for basis, coefficient in enumerate(digits(right, 2)):
        if coefficient:
            result = poly_add(result, {(2, basis): -coefficient % P})
    return result


def general_generator_differential(point: GeneralPoint, generator: int) -> Polynomial:
    qcode, ell, tau, left_raw, right_raw = point
    qmap = unpack_q(qcode)
    if generator < 2:
        result = tensor_polynomial(qmap[generator], 2)
        ell_coefficient = digits(ell, 2)[generator]
        return poly_add(result, {(2,): ell_coefficient} if ell_coefficient else {})
    result = tensor_polynomial(tau, 3)
    for basis, coefficient in enumerate(digits(left_raw, 2)):
        if coefficient:
            result = poly_add(result, {(basis, 2): coefficient})
    for basis, coefficient in enumerate(digits(right_raw, 2)):
        if coefficient:
            result = poly_add(result, {(2, basis): coefficient})
    return result


GENERATOR_DEGREES = (1, 1, 2)


def derivation_on_word(
    word: Word,
    generator_differential,
) -> Polynomial:
    result: Polynomial = {}
    prefix_degree = 0
    for position, generator in enumerate(word):
        term = poly_multiply(
            {word[:position]: 1},
            poly_multiply(generator_differential(generator), {word[position + 1 :]: 1}),
        )
        if prefix_degree % 2:
            term = poly_scale(-1, term)
        result = poly_add(result, term)
        prefix_degree += GENERATOR_DEGREES[generator]
    return result


def derivation_on_polynomial(polynomial: Polynomial, generator_differential) -> Polynomial:
    result: Polynomial = {}
    for word, coefficient in polynomial.items():
        result = poly_add(
            result,
            poly_scale(coefficient, derivation_on_word(word, generator_differential)),
        )
    return result


def automorphism_generator_image(
    generator: int, matrix: Matrix, gamma: int, translation: Tensor
) -> Polynomial:
    if generator < 2:
        column = encode((matrix[generator], matrix[generator + 2]))
        return {(basis,): coefficient for basis, coefficient in enumerate(digits(column, 2)) if coefficient}
    return poly_add({(2,): gamma}, tensor_polynomial(translation, 2))


def automorphism_on_polynomial(
    polynomial: Polynomial, matrix: Matrix, gamma: int, translation: Tensor
) -> Polynomial:
    result: Polynomial = {}
    for word, coefficient in polynomial.items():
        image: Polynomial = {(): coefficient}
        for generator in word:
            image = poly_multiply(
                image,
                automorphism_generator_image(generator, matrix, gamma, translation),
            )
        result = poly_add(result, image)
    return result


DIRECT_ACTION_GENERATORS: Tuple[Tuple[Matrix, int, Tensor], ...] = tuple(
    (matrix, 1, 0) for matrix in GL_GENERATORS
) + ((IDENTITY, 2, 0),) + tuple(
    (IDENTITY, 1, pow3(index)) for index in range(4)
)


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def point_record(point: Point) -> Dict[str, object]:
    qcode, left, right, tau = point
    return {
        "q_code": qcode,
        "left_character": character_text(left),
        "left_character_code": left,
        "right_character": character_text(right),
        "right_character_code": right,
        "tau_code": tau,
        "tau": tensor_text(tau, 3),
        "differential": differential_text(unpack_q(qcode), (left, right), tau),
    }


def classify() -> Dict[str, object]:
    assert len(GL2) == 48
    assert gl_generated(GL_GENERATORS) == set(GL2)
    assert len(DIRECT_ACTION_GENERATORS) == 8
    assert all(compose(matrix, inverse(matrix)) == IDENTITY for matrix in GL2)

    # First structural layer: all 2D associative products, only 3^8 cases.
    based_q_codes = [
        qcode
        for qcode in range(pow3(8))
        if is_coassociative(unpack_q(qcode))
    ]
    assert all(is_associative(unpack_q(qcode)) for qcode in based_q_codes)
    assert all(
        is_coassociative(unpack_q(qcode)) == is_associative(unpack_q(qcode))
        for qcode in range(pow3(8))
    )

    unseen_q = set(based_q_codes)
    q_orbits: List[Set[int]] = []
    while unseen_q:
        seed = min(unseen_q)
        orbit = {transform_q_code(seed, matrix) for matrix in GL2}
        assert orbit <= unseen_q
        unseen_q -= orbit
        q_orbits.append(orbit)
    q_orbits.sort(key=min)

    algebra_records: List[Dict[str, object]] = []
    theory_representatives: List[Point] = []
    total_raw = 0
    total_after_translations = 0

    for algebra_index, q_orbit in enumerate(q_orbits):
        qcode = min(q_orbit)
        qmap = unpack_q(qcode)
        algebra_id = f"B{algebra_index:02d}"
        auts = [matrix for matrix in GL2 if transform_q_code(qcode, matrix) == qcode]
        chars = characters(qmap)
        assert all(is_multiplicative_character(qmap, char) for char in chars)
        assert all(
            (char in chars) == is_multiplicative_character(qmap, char)
            for char in range(pow3(2))
        )
        pairs = [(left, right) for left in chars for right in chars]
        hh_by_pair = {pair: hochschild_data(qcode, pair) for pair in pairs}
        assert all(
            lincomb(hh["d3_columns"], column, 16) == 0
            for hh in hh_by_pair.values()
            for column in hh["boundary_basis"]
        )

        raw_per_based_q = sum(len(hh_by_pair[pair]["cocycles"]) for pair in pairs)
        translation_quotient_per_based_q = sum(len(hh_by_pair[pair]["classes"]) for pair in pairs)
        total_raw += len(q_orbit) * raw_per_based_q
        total_after_translations += len(q_orbit) * translation_quotient_per_based_q

        unseen_pairs = set(pairs)
        pair_orbits: List[Set[Pair]] = []
        while unseen_pairs:
            pair_seed = min(unseen_pairs)
            orbit = {
                (transform_vector(matrix, pair_seed[0]), transform_vector(matrix, pair_seed[1]))
                for matrix in auts
            }
            assert orbit <= unseen_pairs
            unseen_pairs -= orbit
            pair_orbits.append(orbit)
        pair_orbits.sort(key=min)

        pair_metadata: Dict[Pair, Dict[str, object]] = {}
        block_contribution = 0
        for pair_orbit_index, pair_orbit in enumerate(pair_orbits):
            pair_rep = min(pair_orbit)
            stabilizer = [
                matrix
                for matrix in auts
                if (
                    transform_vector(matrix, pair_rep[0]),
                    transform_vector(matrix, pair_rep[1]),
                ) == pair_rep
            ]
            hh = hh_by_pair[pair_rep]
            boundaries: Set[int] = hh["boundaries"]
            unseen_classes = set(hh["classes"])
            class_orbits: List[Set[int]] = []
            while unseen_classes:
                class_seed = min(unseen_classes)
                orbit = {
                    canonical_coset(
                        vscale(scalar, transform_tensor(matrix, class_seed, 3), 8),
                        boundaries,
                    )
                    for matrix in stabilizer
                    for scalar in (1, 2)
                }
                assert orbit <= unseen_classes
                unseen_classes -= orbit
                class_orbits.append(orbit)
            class_orbits.sort(key=min)
            contribution = len(class_orbits)
            block_contribution += contribution
            pair_orbit_id = f"{algebra_id}.P{pair_orbit_index:02d}"
            histogram = dict(sorted(Counter(len(orbit) for orbit in class_orbits).items()))
            for pair in pair_orbit:
                pair_metadata[pair] = {
                    "pair_orbit_id": pair_orbit_id,
                    "pair_orbit_representative": list(pair_rep),
                    "pair_orbit_size": len(pair_orbit),
                    "representative_pair_stabilizer_order": len(stabilizer),
                    "projective_HH3_orbit_histogram": histogram,
                    "DG_orbit_contribution": contribution,
                }
            for class_orbit_index, class_orbit in enumerate(class_orbits):
                tau_rep = min(class_orbit)
                point = (qcode, pair_rep[0], pair_rep[1], tau_rep)
                theory_representatives.append(point)

        pair_records: List[Dict[str, object]] = []
        for pair in sorted(pairs):
            hh = hh_by_pair[pair]
            metadata = pair_metadata[pair]
            pair_records.append({
                "left_character": character_text(pair[0]),
                "left_character_code": pair[0],
                "right_character": character_text(pair[1]),
                "right_character_code": pair[1],
                "rank_delta2": hh["rank_delta2"],
                "dim_Z3": hh["dim_Z3"],
                "dim_B3": hh["dim_B3"],
                "dim_HH3": hh["dim_HH3"],
                "cocycle_count": len(hh["cocycles"]),
                "boundary_count": len(hh["boundaries"]),
                "HH3_class_count": len(hh["classes"]),
                "canonical_HH3_class_codes": hh["classes"],
                **metadata,
            })

        algebra_records.append({
            "algebra_id": algebra_id,
            "canonical_q_code": qcode,
            "q": {
                "q(x)": tensor_text(qmap[0], 2),
                "q(y)": tensor_text(qmap[1], 2),
            },
            "multiplication_table": multiplication_table(qmap),
            "commutative": multiplication_table(qmap)["ef"] == multiplication_table(qmap)["fe"],
            "based_q_orbit_size": len(q_orbit),
            "based_q_orbit_codes": sorted(q_orbit),
            "Aut_B_order": len(auts),
            "coalgebra_automorphisms": [matrix_rows(matrix) for matrix in auts],
            "induced_B_automorphisms": [matrix_rows(dual_algebra_matrix(matrix)) for matrix in auts],
            "characters": [
                {
                    "code": char,
                    "name": character_text(char),
                    "values_on_e_f": list(digits(char, 2)),
                }
                for char in chars
            ],
            "ordered_character_pair_count": len(pairs),
            "pair_orbit_count": len(pair_orbits),
            "raw_minimal_differentials_per_based_q": raw_per_based_q,
            "raw_minimal_differentials_in_q_orbit": len(q_orbit) * raw_per_based_q,
            "translation_quotient_points_per_based_q": translation_quotient_per_based_q,
            "translation_quotient_points_in_q_orbit": len(q_orbit) * translation_quotient_per_based_q,
            "minimal_DG_orbit_contribution": block_contribution,
            "ordered_character_pairs": pair_records,
        })

    # Independent direct layer: explicitly form every legal minimal point.
    raw_points: Set[Point] = set()
    for qcode in based_q_codes:
        qmap = unpack_q(qcode)
        chars = characters(qmap)
        for left in chars:
            for right in chars:
                hh = hochschild_data(qcode, (left, right))
                raw_points.update((qcode, left, right, tau) for tau in hh["cocycles"])
    assert len(raw_points) == total_raw

    # A separate free-word Leibniz engine checks d^2 directly, without using
    # the Hochschild matrices that selected these points.
    for point in raw_points:
        generator_differential = lambda generator, fixed=point: minimal_generator_differential(fixed, generator)
        assert all(
            not derivation_on_polynomial(generator_differential(generator), generator_differential)
            for generator in range(3)
        )

    # Also verify the closed action formula by the defining relation
    # d' phi = phi d on generators for every legal point and every action
    # generator.  This is independent of the orbit traversal below.
    for point in raw_points:
        source_differential = lambda generator, fixed=point: minimal_generator_differential(fixed, generator)
        for matrix, gamma, translation in DIRECT_ACTION_GENERATORS:
            target = point_action(point, matrix, gamma, translation)
            target_differential = lambda generator, fixed=target: minimal_generator_differential(fixed, generator)
            for generator in range(3):
                phi_generator = automorphism_generator_image(generator, matrix, gamma, translation)
                left_side = derivation_on_polynomial(phi_generator, target_differential)
                right_side = automorphism_on_polynomial(
                    source_differential(generator), matrix, gamma, translation
                )
                assert left_side == right_side

    unseen_points = set(raw_points)
    direct_orbits: List[Set[Point]] = []
    point_to_canonical: Dict[Point, Point] = {}
    while unseen_points:
        seed = min(unseen_points)
        unseen_points.remove(seed)
        orbit = {seed}
        queue = deque([seed])
        while queue:
            current = queue.popleft()
            for matrix, gamma, translation in DIRECT_ACTION_GENERATORS:
                target = point_action(current, matrix, gamma, translation)
                assert target in raw_points
                if target not in orbit:
                    orbit.add(target)
                    unseen_points.discard(target)
                    queue.append(target)
        canonical = min(orbit)
        assert canonical == seed
        for point in orbit:
            point_to_canonical[point] = canonical
        direct_orbits.append(orbit)

    direct_canonicals = {min(orbit) for orbit in direct_orbits}
    theory_canonicals = [point_to_canonical[point] for point in theory_representatives]
    assert len(theory_representatives) == len(set(theory_canonicals))
    assert set(theory_canonicals) == direct_canonicals
    assert sum(len(orbit) for orbit in direct_orbits) == total_raw
    group_order = len(GL2) * 2 * pow3(4)
    assert group_order == 7776
    assert all(group_order % len(orbit) == 0 for orbit in direct_orbits)

    all_group_elements = [
        (matrix, gamma, translation)
        for matrix in GL2
        for gamma in (1, 2)
        for translation in range(pow3(4))
    ]
    assert len(all_group_elements) == group_order
    orbit_size_by_canonical = {min(orbit): len(orbit) for orbit in direct_orbits}
    explicit_stabilizer_by_canonical = {
        canonical: sum(
            point_action(canonical, matrix, gamma, translation) == canonical
            for matrix, gamma, translation in all_group_elements
        )
        for canonical in direct_canonicals
    }
    assert all(
        orbit_size_by_canonical[canonical] * stabilizer == group_order
        for canonical, stabilizer in explicit_stabilizer_by_canonical.items()
    )
    burnside_fixed_pair_sum = sum(
        orbit_size_by_canonical[canonical] * stabilizer
        for canonical, stabilizer in explicit_stabilizer_by_canonical.items()
    )
    assert burnside_fixed_pair_sum == len(direct_orbits) * group_order

    # Rank-one/nonminimal corollary.  The general-field theorem proves these
    # two normal forms are exhaustive.  Here the full finite group directly
    # computes their F_3 orbits and stabilizers.
    ell_x = encode((1, 0))
    rank_one_zero: GeneralPoint = (pack_q((0, 0)), ell_x, 0, 0, 0)
    rank_one_one: GeneralPoint = (pack_q((0, pow3(3))), ell_x, 0, 0, 0)
    rank_one_orbits: List[Set[GeneralPoint]] = []
    rank_one_stabilizers: List[int] = []
    for normal_form in (rank_one_zero, rank_one_one):
        orbit: Set[GeneralPoint] = set()
        source_differential = lambda generator, fixed=normal_form: general_generator_differential(fixed, generator)
        for matrix, gamma, translation in all_group_elements:
            target = general_point_action(normal_form, matrix, gamma, translation)
            orbit.add(target)
            target_differential = lambda generator, fixed=target: general_generator_differential(fixed, generator)
            for generator in range(3):
                left_side = derivation_on_polynomial(
                    automorphism_generator_image(generator, matrix, gamma, translation),
                    target_differential,
                )
                right_side = automorphism_on_polynomial(
                    source_differential(generator), matrix, gamma, translation
                )
                assert left_side == right_side
        stabilizer = sum(
            general_point_action(normal_form, matrix, gamma, translation) == normal_form
            for matrix, gamma, translation in all_group_elements
        )
        assert len(orbit) * stabilizer == group_order
        rank_one_orbits.append(orbit)
        rank_one_stabilizers.append(stabilizer)
    assert rank_one_orbits[0].isdisjoint(rank_one_orbits[1])
    assert [len(orbit) for orbit in rank_one_orbits] == [648, 1296]
    assert rank_one_stabilizers == [12, 6]
    for point in rank_one_orbits[0] | rank_one_orbits[1]:
        assert point[1] != 0
        generator_differential = lambda generator, fixed=point: general_generator_differential(fixed, generator)
        assert all(
            not derivation_on_polynomial(generator_differential(generator), generator_differential)
            for generator in range(3)
        )
    nonminimal_raw_count = sum(len(orbit) for orbit in rank_one_orbits)
    assert nonminimal_raw_count == 1944

    class_records = []
    for index, point in enumerate(theory_representatives):
        canonical = point_to_canonical[point]
        orbit_size = orbit_size_by_canonical[canonical]
        explicit_stabilizer = explicit_stabilizer_by_canonical[canonical]
        class_records.append({
            "class_id": f"M{index:04d}",
            "theoretical_representative": point_record(point),
            "direct_canonical_representative": point_record(canonical),
            "direct_orbit_size": orbit_size,
            "direct_stabilizer_order": explicit_stabilizer,
        })

    contribution_by_algebra = {
        algebra["algebra_id"]: algebra["minimal_DG_orbit_contribution"]
        for algebra in algebra_records
    }
    direct_orbit_histogram = dict(sorted(Counter(len(orbit) for orbit in direct_orbits).items()))
    stabilizer_histogram = dict(sorted(Counter(group_order // len(orbit) for orbit in direct_orbits).items()))

    return {
        "schema_version": "1.0.0",
        "field": "F3",
        "generator_weights": [1, 1, 2],
        "conventions": {
            "free_algebra": "unital associative tensor algebra F3<x,y,z>",
            "differential_degree": 1,
            "minimal": "no linear term on indecomposables",
            "dual_algebra": "B=U^*, not assumed unital or commutative",
            "d_z": "tau + chi_L z - z chi_R",
            "classification": "(B,chi_L,chi_R,[tau])/(Aut(B) x F3^times)",
            "Hochschild_complex": "nonunital bar cochains C^n_nu=Hom(B^tensor n,F3), chain-isomorphic to the normalized Hochschild complex of the external unitization B^+=F3 direct_sum B",
        },
        "verification": {
            "search_space_for_algebra_products": pow3(8),
            "literal_3_power_22_search_used": False,
            "based_coassociative_q_count": len(based_q_codes),
            "two_dimensional_associative_nonunital_algebra_isomorphism_classes": len(q_orbits),
            "raw_minimal_square_zero_parameter_points": total_raw,
            "parameter_points_after_translation_only": total_after_translations,
            "minimal_DG_isomorphism_classes": len(theory_representatives),
            "nonminimal_DG_isomorphism_classes_from_general_field_theorem": 2,
            "all_DG_isomorphism_classes_minimal_plus_nonminimal": len(theory_representatives) + 2,
            "full_minimal_graded_automorphism_group_order": group_order,
            "direct_legal_parameter_points_enumerated": len(raw_points),
            "direct_group_orbits": len(direct_orbits),
            "theoretical_representatives_match_direct_orbits_bijectively": True,
            "coassociativity_equals_dual_associativity_on_all_3_power_8_products": True,
            "character_tensor_equation_equals_multiplicativity_on_all_blocks": True,
            "delta3_after_delta2_zero_on_all_blocks_and_character_pairs": True,
            "direct_action_generators_preserve_all_legal_points": True,
            "direct_free_word_Leibniz_d_squared_zero_on_all_minimal_points": True,
            "direct_free_word_DG_intertwining_for_all_points_and_action_generators": True,
            "GL2_generator_subgroup_order": len(gl_generated(GL_GENERATORS)),
            "explicit_orbitwise_stabilizer_enumeration_passed": True,
            "direct_generator_closure_equals_full_group_orbits": True,
            "Burnside_fixed_pair_sum_via_explicit_orbit_stabilizers": burnside_fixed_pair_sum,
            "Burnside_orbit_count": burnside_fixed_pair_sum // group_order,
        },
        "nonminimal_corollary": {
            "theorem_input": "over every field the rank-one stratum has exactly the two forms dv=z,dw=0,dz=0 and dv=z,dw=w^2,dz=0",
            "normal_form_0": {
                "differential": {"dx": "z", "dy": "0", "dz": "0"},
                "orbit_size": len(rank_one_orbits[0]),
                "stabilizer_order": rank_one_stabilizers[0],
            },
            "normal_form_1": {
                "differential": {"dx": "z", "dy": "yy", "dz": "0"},
                "orbit_size": len(rank_one_orbits[1]),
                "stabilizer_order": rank_one_stabilizers[1],
            },
            "nonminimal_raw_square_zero_parameter_points": nonminimal_raw_count,
            "all_raw_square_zero_parameter_points": total_raw + nonminimal_raw_count,
            "all_DG_isomorphism_classes": len(theory_representatives) + 2,
            "two_computed_rank_one_orbits_are_disjoint": True,
            "direct_free_word_d_squared_zero_on_both_full_orbits": True,
            "direct_free_word_DG_intertwining_on_all_rank_one_group_images": True,
        },
        "contribution_by_algebra": contribution_by_algebra,
        "direct_orbit_size_histogram": direct_orbit_histogram,
        "direct_stabilizer_order_histogram": stabilizer_histogram,
        "algebras": algebra_records,
        "minimal_classes": class_records,
    }


def markdown_report(data: Dict[str, object]) -> str:
    verification = data["verification"]
    lines = [
        "# F₃、权重 (1,1,2) 的 minimal DG free algebra 精确分类",
        "",
        "## 精确结论",
        "",
        f"- 二维结合非幺代数的 based 乘法共有 **{verification['based_coassociative_q_count']}** 个，"
        f"除以 `GL(2,3)` 后共有 **{verification['two_dimensional_associative_nonunital_algebra_isomorphism_classes']}** 类。",
        f"- minimal 平方零微分的原始合法参数点共有 **{verification['raw_minimal_square_zero_parameter_points']}** 个。",
        f"- 只除去二次平移 `z -> z+h` 后共有 **{verification['parameter_points_after_translation_only']}** 个 based 参数点。",
        f"- 除以完整保持权重的 DG 同构后，minimal stratum 恰有 **{verification['minimal_DG_isomorphism_classes']}** 类。",
        "",
        "这里采用",
        "",
        "```text",
        "d(u)=q(u),   d(z)=tau+chi_L z-z chi_R,",
        "minimal classes=(B,chi_L,chi_R,[tau])/(Aut(B) x F3^times).",
        "```",
        "",
        "`B=U*` 是二维结合非幺代数，不预设交换；characters 允许零映射。"
        "这里实际使用非幺 bar cochains `C^n_nu=Hom(B^tensor n,M)`；它逐链同构于外部幺化 "
        "`B^+=F3 direct_sum B` 的 normalized Hochschild 复形（`B^+/F3*1 ~= B`），不在此把它含混地改写为未注明约定的 `Ext_{B^e}`。",
        "",
        "## 按二维代数块的贡献",
        "",
        "| 块 | q(x); q(y) | ee, ef, fe, ff | 交换 | q 轨道 | |Aut(B)| | chars | raw 参数点 | 平移商参数点 | DG 类贡献 |",
        "|---|---|---|---:|---:|---:|---|---:|---:|---:|",
    ]
    for algebra in data["algebras"]:
        table = algebra["multiplication_table"]
        products = ", ".join(f"{key}={table[key]}" for key in ("ee", "ef", "fe", "ff"))
        chars = ",".join(char["name"] for char in algebra["characters"])
        lines.append(
            f"| {algebra['algebra_id']} (`q={algebra['canonical_q_code']}`) "
            f"| {algebra['q']['q(x)']}; {algebra['q']['q(y)']} "
            f"| {products} | {'是' if algebra['commutative'] else '否'} "
            f"| {algebra['based_q_orbit_size']} | {algebra['Aut_B_order']} | {chars} "
            f"| {algebra['raw_minimal_differentials_in_q_orbit']} "
            f"| {algebra['translation_quotient_points_in_q_orbit']} "
            f"| **{algebra['minimal_DG_orbit_contribution']}** |"
        )
    lines += [
        "",
        "贡献和：`" + " + ".join(str(value) for value in data["contribution_by_algebra"].values())
        + f" = {verification['minimal_DG_isomorphism_classes']}`。",
        "",
        "## 双重算法核验",
        "",
        "第一套算法先取二维代数同构类，再对 ordered character pairs 计算 actual nonunital bar `HH^3`，"
        "最后取 `Aut(B) x F3^times` 轨道。第二套算法不使用这个分块计数：它显式列出全部合法 minimal 参数点，"
        "并在三个 `GL(2,3)` 生成元、一个 `F3^times` 生成元和四个平移生成元下直接遍历轨道。",
        "",
        f"- 完整群阶：`|GL(2,3)| * |F3^times| * |U^tensor2| = 48 * 2 * 3^4 = `**{verification['full_minimal_graded_automorphism_group_order']}**。",
        f"- 直接遍历合法点：**{verification['direct_legal_parameter_points_enumerated']}**。",
        f"- 直接轨道数：**{verification['direct_group_orbits']}**。",
        "- Hochschild 理论代表与直接轨道逐个形成双射：**PASS**。",
        "- 在全部 `3^8=6561` 个 based products 上逐一核验 `q` 共结合等价于 `B` 结合：**PASS**。",
        "- 每块所有 9 个可能线性泛函上逐一核验 character 张量方程等价于乘法性：**PASS**。",
        "- 每块每个 ordered character pair 上核验 `delta_3 delta_2=0`：**PASS**。",
        f"- 逐轨道代表显式枚举完整群稳定子；orbit--stabilizer 全部通过，Burnside fixed-pair sum 为 "
        f"**{verification['Burnside_fixed_pair_sum_via_explicit_orbit_stabilizers']} = "
        f"{verification['full_minimal_graded_automorphism_group_order']} * {verification['Burnside_orbit_count']}**。",
        "",
        "直接轨道尺寸直方图：`" + json.dumps(data["direct_orbit_size_histogram"], ensure_ascii=False, sort_keys=True) + "`。",
        "",
        "这里的 **7177 个平移商参数点** 精确定义为：对每一个 based `q` 和每一个 ordered character pair，"
        "把 cocycles `Z^3` 仅按 `tau ~ tau+delta h` 商掉后所得 `HH^3` 类数求和；此时尚未除 `GL(2,3)`、"
        "`Aut(B)` 或 `F3^times` 标度。",
        "",
        "## 与 nonminimal 两类合并",
        "",
        "一般域 rank-one 定理给出恰好两个 nonminimal 正规形。程序另用完整 7776 元群直接计算其轨道：",
        "",
        f"- `dx=z, dy=0, dz=0`：轨道 **{data['nonminimal_corollary']['normal_form_0']['orbit_size']}**，"
        f"稳定子 **{data['nonminimal_corollary']['normal_form_0']['stabilizer_order']}**；",
        f"- `dx=z, dy=y^2, dz=0`：轨道 **{data['nonminimal_corollary']['normal_form_1']['orbit_size']}**，"
        f"稳定子 **{data['nonminimal_corollary']['normal_form_1']['stabilizer_order']}**。",
        "",
        f"两轨道不交，所以 nonminimal raw 点共 **{data['nonminimal_corollary']['nonminimal_raw_square_zero_parameter_points']}**；"
        f"全平方零 locus 的 raw 点共 **{data['nonminimal_corollary']['all_raw_square_zero_parameter_points']}**。"
        f"因此 profile `(1,1,2)` 在 F3 上全部 DG 同构类为 **188+2={data['nonminimal_corollary']['all_DG_isomorphism_classes']}**。",
        "",
        "## 逐 character pair 数据的位置",
        "",
        "完整 JSON 的每个 `algebras[*].ordered_character_pairs[*]` 记录 `dim Z^3`、`dim B^3`、"
        "`dim HH^3`、canonical class codes、pair orbit、稳定子与射影 `HH^3` 轨道尺寸。"
        "`minimal_classes` 进一步给出每一类的理论代表、直接轨道 canonical 代表、轨道尺寸与稳定子阶。",
        "",
        "## 复现与冻结证书",
        "",
        "在本目录运行：",
        "",
        "```powershell",
        "python .\\CodexAIGC.classify_minimal_f3_112.py --check",
        "```",
        "",
        "程序会从头重算全部结构层、直接轨道、稳定子、rank-one 轨道和自由词 Leibniz 检查，"
        "再逐字节比较冻结 JSON/Markdown/summary，并核对 `CodexAIGC.manifest.json` 中的 SHA-256。",
        "",
        "## 证明与计算边界",
        "",
        "- 结构定理 `(B,chi_L,chi_R,[tau])/(Aut(B) x k^times)` 取自已冻结的一般域证明；本程序验证其 F₃ 有限后果，不重新替代手工证明。",
        "- 数值完全精确；没有随机抽样，也没有从浮点计算恢复整数。",
        "- 直接轨道遍历只进入已经由结合律、character 方程与线性 cocycle 方程证明合法的参数点，因此没有执行 `3^22` 搜索。",
        "- 主分块枚举分类 minimal stratum；末尾的 nonminimal 数量使用一般域 rank-one 两类定理，并用完整有限群轨道作了直接验证。",
        "",
    ]
    return "\n".join(lines)


def serialized_outputs(data: Dict[str, object]) -> Dict[Path, str]:
    summary = {
        "field": data["field"],
        "weights": data["generator_weights"],
        **data["verification"],
        "contribution_by_algebra": data["contribution_by_algebra"],
        "direct_orbit_size_histogram": data["direct_orbit_size_histogram"],
        "nonminimal_corollary": data["nonminimal_corollary"],
    }
    return {
        JSON_PATH: json.dumps(data, ensure_ascii=False, indent=2) + "\n",
        REPORT_PATH: markdown_report(data) + "\n",
        SUMMARY_PATH: json.dumps(summary, ensure_ascii=False, indent=2) + "\n",
    }


def write_outputs(data: Dict[str, object]) -> None:
    for path, content in serialized_outputs(data).items():
        path.write_text(content, encoding="utf-8", newline="\n")
    manifest = {
        "schema_version": "1.0.0",
        "command": "python CodexAIGC.classify_minimal_f3_112.py",
        "check_command": "python CodexAIGC.classify_minimal_f3_112.py --check",
        "files": {
            path.name: {"sha256": sha256_file(path), "bytes": path.stat().st_size}
            for path in (Path(__file__).resolve(), JSON_PATH, REPORT_PATH, SUMMARY_PATH)
        },
    }
    MANIFEST_PATH.write_text(
        json.dumps(manifest, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
        newline="\n",
    )


def check_outputs(data: Dict[str, object]) -> None:
    expected = serialized_outputs(data)
    for path, content in expected.items():
        if not path.exists() or path.read_text(encoding="utf-8") != content:
            raise AssertionError(f"frozen output mismatch: {path}")
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    for filename, record in manifest["files"].items():
        path = ROOT / filename
        assert sha256_file(path) == record["sha256"], filename
        assert path.stat().st_size == record["bytes"], filename
    print("CHECK PASS: all computations, frozen outputs, and hashes agree")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = classify()
    if args.check:
        check_outputs(data)
    else:
        write_outputs(data)
        print(json.dumps(data["verification"], ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
