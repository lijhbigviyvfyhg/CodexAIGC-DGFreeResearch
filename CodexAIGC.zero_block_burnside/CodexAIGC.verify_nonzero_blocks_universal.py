#!/usr/bin/env python3
"""Independent universal and extension-field audit of the seven nonzero blocks.

Part A constructs the integral nonunital bar differentials for the five
nonseparable/nonunital normal forms and computes Smith normal forms.  Every
nonzero invariant factor is 1, so the ranks and HH^3 dimensions are unchanged
over every characteristic.

Part B implements GF(4), GF(8), GF(9), and prime fields directly, enumerates
characters and algebra automorphisms, computes character-pair orbits and bar
HH^3 ranks, and verifies the contribution 5+2+4+4+5+5+1=26.
"""

from __future__ import annotations

import hashlib
import itertools
import json
from collections import Counter, deque
from pathlib import Path
from typing import Dict, Iterable, List, Sequence, Tuple

from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form


ROOT = Path(__file__).resolve().parent
DATA_PATH = ROOT / "CodexAIGC.zero_block_burnside.json"
MANIFEST_PATH = ROOT / "CodexAIGC.manifest.json"
TEST_Q = (4, 8, 9, 11, 13)
Vector = Tuple[int, int]
Matrix2 = Tuple[int, int, int, int]


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


class FiniteField:
    """Small polynomial-basis finite field with integer-coded elements."""

    MODULI = {
        4: (1, 1, 1),       # x^2+x+1 over F2
        8: (1, 1, 0, 1),    # x^3+x+1 over F2
        9: (1, 0, 1),       # x^2+1 over F3
    }

    def __init__(self, q: int):
        if q in self.MODULI:
            self.modulus = self.MODULI[q]
            self.n = len(self.modulus) - 1
            self.p = 2 if q in (4, 8) else 3
        else:
            self.p = q
            self.n = 1
            self.modulus = (0, 1)
        self.q = q
        assert self.p**self.n == q
        self._digits = tuple(self.decode(value) for value in range(q))

    def decode(self, value: int) -> Tuple[int, ...]:
        digits = []
        for _ in range(self.n):
            digits.append(value % self.p)
            value //= self.p
        return tuple(digits)

    def encode(self, digits: Sequence[int]) -> int:
        value = 0
        place = 1
        for digit in digits:
            value += (digit % self.p) * place
            place *= self.p
        return value

    def add(self, left: int, right: int) -> int:
        return self.encode([(a + b) % self.p for a, b in zip(self._digits[left], self._digits[right])])

    def neg(self, value: int) -> int:
        return self.encode([(-a) % self.p for a in self._digits[value]])

    def sub(self, left: int, right: int) -> int:
        return self.add(left, self.neg(right))

    def mul(self, left: int, right: int) -> int:
        if self.n == 1:
            return left * right % self.p
        a = self._digits[left]
        b = self._digits[right]
        coefficients = [0] * (2 * self.n - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                coefficients[i + j] = (coefficients[i + j] + x * y) % self.p
        for degree in range(2 * self.n - 2, self.n - 1, -1):
            lead = coefficients[degree] % self.p
            if not lead:
                continue
            for i in range(self.n):
                coefficients[degree - self.n + i] = (
                    coefficients[degree - self.n + i] - lead * self.modulus[i]
                ) % self.p
        return self.encode(coefficients[: self.n])

    def power(self, value: int, exponent: int) -> int:
        result = 1
        base = value
        while exponent:
            if exponent & 1:
                result = self.mul(result, base)
            base = self.mul(base, base)
            exponent >>= 1
        return result

    def inv(self, value: int) -> int:
        if not value:
            raise ZeroDivisionError
        result = self.power(value, self.q - 2)
        assert self.mul(value, result) == 1
        return result


def add_vector(field: FiniteField, left: Vector, right: Vector) -> Vector:
    return field.add(left[0], right[0]), field.add(left[1], right[1])


def scale_vector(field: FiniteField, scalar: int, vector: Vector) -> Vector:
    return field.mul(scalar, vector[0]), field.mul(scalar, vector[1])


def algebra_tables(field: FiniteField) -> Dict[str, List[List[Vector]]]:
    zero = (0, 0)
    e = (1, 0)
    f = (0, 1)

    def table(ee: Vector, ef: Vector, fe: Vector, ff: Vector) -> List[List[Vector]]:
        return [[ee, ef], [fe, ff]]

    if field.p == 2:
        trace_one = None
        for candidate in range(field.q):
            trace = 0
            term = candidate
            for _ in range(field.n):
                trace = field.add(trace, term)
                term = field.power(term, 2)
            if trace == 1:
                trace_one = candidate
                break
        assert trace_one is not None
        split_ff = f                       # t^2=t
        field_ff = (trace_one, 1)          # t^2=t+a, Tr(a)=1
    else:
        nonsquare = next(
            candidate for candidate in range(1, field.q)
            if field.power(candidate, (field.q - 1) // 2) != 1
        )
        split_ff = e                       # t^2=1
        field_ff = (nonsquare, 0)          # t^2=d, d nonsquare

    return {
        "B1_idempotent_plus_annihilator": table(e, zero, zero, zero),
        "B2_nilpotent_square": table(zero, zero, zero, e),
        "B3_left_unital": table(e, f, zero, zero),
        "B4_right_unital": table(e, zero, f, zero),
        "B5_dual_numbers": table(e, f, f, zero),
        "B6_split_etale": table(e, f, f, split_ff),
        "B7_quadratic_field": table(e, f, f, field_ff),
    }


def multiply_vectors(field: FiniteField, table: List[List[Vector]], left: Vector, right: Vector) -> Vector:
    result = (0, 0)
    for i in range(2):
        for j in range(2):
            coefficient = field.mul(left[i], right[j])
            result = add_vector(field, result, scale_vector(field, coefficient, table[i][j]))
    return result


def apply_matrix(field: FiniteField, matrix: Matrix2, vector: Vector) -> Vector:
    a, b, c, d = matrix
    return (
        field.add(field.mul(a, vector[0]), field.mul(b, vector[1])),
        field.add(field.mul(c, vector[0]), field.mul(d, vector[1])),
    )


def determinant(field: FiniteField, matrix: Matrix2) -> int:
    a, b, c, d = matrix
    return field.sub(field.mul(a, d), field.mul(b, c))


def gl2(field: FiniteField) -> List[Matrix2]:
    return [
        matrix for matrix in itertools.product(range(field.q), repeat=4)
        if determinant(field, matrix)
    ]


def is_automorphism(field: FiniteField, table: List[List[Vector]], matrix: Matrix2) -> bool:
    basis = ((1, 0), (0, 1))
    for i in range(2):
        for j in range(2):
            left = apply_matrix(field, matrix, table[i][j])
            right = multiply_vectors(
                field, table, apply_matrix(field, matrix, basis[i]), apply_matrix(field, matrix, basis[j])
            )
            if left != right:
                return False
    return True


def evaluate_character(field: FiniteField, character: Vector, vector: Vector) -> int:
    return field.add(field.mul(character[0], vector[0]), field.mul(character[1], vector[1]))


def characters(field: FiniteField, table: List[List[Vector]]) -> List[Vector]:
    output = []
    for character in itertools.product(range(field.q), repeat=2):
        if all(
            evaluate_character(field, character, table[i][j])
            == field.mul(character[i], character[j])
            for i in range(2) for j in range(2)
        ):
            output.append(character)
    return output


def transport_character(field: FiniteField, character: Vector, matrix: Matrix2) -> Vector:
    # character o matrix; using inverse instead gives the same group orbits.
    a, b, c, d = matrix
    return (
        field.add(field.mul(character[0], a), field.mul(character[1], c)),
        field.add(field.mul(character[0], b), field.mul(character[1], d)),
    )


def pair_orbits(field: FiniteField, chars: List[Vector], automorphisms: List[Matrix2]) -> List[List[Tuple[Vector, Vector]]]:
    unseen = set(itertools.product(chars, repeat=2))
    orbits = []
    while unseen:
        seed = min(unseen)
        orbit = {
            (transport_character(field, seed[0], matrix), transport_character(field, seed[1], matrix))
            for matrix in automorphisms
        }
        assert orbit <= unseen
        unseen -= orbit
        orbits.append(sorted(orbit))
    return orbits


def bar_delta(
    field: FiniteField,
    table: List[List[Vector]],
    left: Vector,
    right: Vector,
    degree: int,
) -> List[List[int]]:
    source_words = list(itertools.product(range(2), repeat=degree))
    source_index = {word: index for index, word in enumerate(source_words)}
    target_words = list(itertools.product(range(2), repeat=degree + 1))
    matrix = [[0] * len(source_words) for _ in target_words]
    for row, word in enumerate(target_words):
        matrix[row][source_index[word[1:]]] = field.add(
            matrix[row][source_index[word[1:]]], left[word[0]]
        )
        for position in range(degree):
            sign = field.neg(1) if (position + 1) % 2 else 1
            product = table[word[position]][word[position + 1]]
            for basis_index, coefficient in enumerate(product):
                if coefficient:
                    shortened = word[:position] + (basis_index,) + word[position + 2 :]
                    column = source_index[shortened]
                    matrix[row][column] = field.add(
                        matrix[row][column], field.mul(sign, coefficient)
                    )
        sign = 1 if (degree + 1) % 2 == 0 else field.neg(1)
        column = source_index[word[:-1]]
        matrix[row][column] = field.add(
            matrix[row][column], field.mul(sign, right[word[-1]])
        )
    return matrix


def rank_field(field: FiniteField, matrix: Sequence[Sequence[int]]) -> int:
    work = [list(row) for row in matrix]
    rank = 0
    for column in range(len(work[0]) if work else 0):
        pivot = next((row for row in range(rank, len(work)) if work[row][column]), None)
        if pivot is None:
            continue
        work[rank], work[pivot] = work[pivot], work[rank]
        inverse = field.inv(work[rank][column])
        for row in range(rank + 1, len(work)):
            if not work[row][column]:
                continue
            factor = field.mul(work[row][column], inverse)
            for next_column in range(column + 1, len(work[row])):
                work[row][next_column] = field.sub(
                    work[row][next_column], field.mul(factor, work[rank][next_column])
                )
            work[row][column] = 0
        rank += 1
    return rank


def hh3_dimension(field: FiniteField, table: List[List[Vector]], pair: Tuple[Vector, Vector]) -> int:
    delta2 = bar_delta(field, table, pair[0], pair[1], 2)
    delta3 = bar_delta(field, table, pair[0], pair[1], 3)
    return 8 - rank_field(field, delta2) - rank_field(field, delta3)


def finite_field_record(q: int) -> Dict[str, object]:
    field = FiniteField(q)
    assert all(field.mul(value, field.inv(value)) == 1 for value in range(1, q))
    matrices = gl2(field)
    assert len(matrices) == q * (q - 1) ** 2 * (q + 1)
    blocks = []
    for block_id, table in algebra_tables(field).items():
        chars = characters(field, table)
        automorphisms = [matrix for matrix in matrices if is_automorphism(field, table, matrix)]
        orbits = pair_orbits(field, chars, automorphisms)
        hh_dimensions = []
        contribution = 0
        for orbit in orbits:
            dimensions = {hh3_dimension(field, table, pair) for pair in orbit}
            assert len(dimensions) == 1
            dimension = dimensions.pop()
            assert dimension in (0, 1)
            hh_dimensions.append(dimension)
            contribution += 1 + dimension
        blocks.append({
            "block": block_id,
            "character_count": len(chars),
            "Aut_order": len(automorphisms),
            "ordered_character_pair_orbit_count": len(orbits),
            "HH3_dimensions_by_pair_orbit": hh_dimensions,
            "minimal_DG_contribution": contribution,
        })
    contributions = [block["minimal_DG_contribution"] for block in blocks]
    assert contributions == [5, 2, 4, 4, 5, 5, 1]
    return {
        "q": q,
        "field_model": {"p": field.p, "degree": field.n, "modulus_low_to_high": list(field.modulus)},
        "blocks": blocks,
        "nonzero_block_contributions": contributions,
        "nonzero_block_total": sum(contributions),
    }


def integer_delta(
    table: List[List[Tuple[int, int]]], left: Tuple[int, int], right: Tuple[int, int], degree: int
) -> Matrix:
    source_words = list(itertools.product(range(2), repeat=degree))
    source_index = {word: index for index, word in enumerate(source_words)}
    rows = list(itertools.product(range(2), repeat=degree + 1))
    output = [[0] * len(source_words) for _ in rows]
    for row, word in enumerate(rows):
        output[row][source_index[word[1:]]] += left[word[0]]
        for position in range(degree):
            sign = (-1) ** (position + 1)
            for basis_index, coefficient in enumerate(table[word[position]][word[position + 1]]):
                if coefficient:
                    shortened = word[:position] + (basis_index,) + word[position + 2 :]
                    output[row][source_index[shortened]] += sign * coefficient
        output[row][source_index[word[:-1]]] += (-1) ** (degree + 1) * right[word[-1]]
    return Matrix(output)


def smith_certificate() -> List[Dict[str, object]]:
    zero = (0, 0)
    e = (1, 0)
    f = (0, 1)
    tables = {
        "B1": [[e, zero], [zero, zero]],
        "B2": [[zero, zero], [zero, e]],
        "B3": [[e, f], [zero, zero]],
        "B4": [[e, zero], [f, zero]],
        "B5": [[e, f], [f, zero]],
    }
    chars = {"B1": [zero, e], "B2": [zero], "B3": [zero, e], "B4": [zero, e], "B5": [zero, e]}
    records = []
    for block, table in tables.items():
        for left, right in itertools.product(chars[block], repeat=2):
            delta2 = integer_delta(table, left, right, 2)
            delta3 = integer_delta(table, left, right, 3)
            assert delta3 * delta2 == Matrix.zeros(16, 4)
            smith2 = smith_normal_form(delta2, domain=ZZ)
            smith3 = smith_normal_form(delta3, domain=ZZ)
            factors2 = [abs(int(smith2[i, i])) for i in range(min(smith2.shape)) if smith2[i, i]]
            factors3 = [abs(int(smith3[i, i])) for i in range(min(smith3.shape)) if smith3[i, i]]
            assert set(factors2 + factors3) <= {1}
            hh_dimension = 8 - len(factors2) - len(factors3)
            records.append({
                "block": block,
                "left_character": list(left),
                "right_character": list(right),
                "rank_delta2": len(factors2),
                "rank_delta3": len(factors3),
                "HH3_dimension_every_field": hh_dimension,
                "all_nonzero_Smith_factors_are_1": True,
            })
    return records


def main() -> None:
    data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    expected = {record["q"]: record for record in data["full_classification"]["finite_field_audits"]}
    smith = smith_certificate()
    assert smith == data["full_classification"]["universal_bar_Smith_certificate"]
    records = [finite_field_record(q) for q in TEST_Q]
    for record in records:
        assert record == expected[record["q"]]

    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    for filename, frozen in manifest["files"].items():
        path = ROOT / filename
        assert path.stat().st_size == frozen["bytes"], filename
        assert sha256_file(path) == frozen["sha256"], filename
    print("UNIVERSAL NONZERO-BLOCK CHECK PASS")
    print(json.dumps({"Smith_records": len(smith), "finite_fields": records}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
