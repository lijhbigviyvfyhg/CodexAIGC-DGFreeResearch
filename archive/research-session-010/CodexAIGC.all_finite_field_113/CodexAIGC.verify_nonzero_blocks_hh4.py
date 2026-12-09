#!/usr/bin/env python3
"""Independent HH^4 and Aut x scaling audit of the seven nonzero blocks.

Part A builds integral delta_3 and delta_4 matrices for B1--B5 and computes
their Smith normal forms.  Part B independently constructs each requested
finite field (including GF(4), GF(8), and GF(9)), enumerates characters and
algebra automorphisms, computes ordered-character-pair orbits, and row-reduces
the bar matrices over that actual field.  The etale blocks are represented by
genuine split and nonsplit quadratic multiplication tables in every field.
"""

from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path
from typing import Sequence

from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form


ROOT = Path(__file__).resolve().parent
OUTPUT_PATH = ROOT / "CodexAIGC.nonzero_blocks_hh4_verification.json"
TEST_Q = (2, 3, 4, 5, 7, 8, 9)
Vector = tuple[int, int]
Matrix2 = tuple[int, int, int, int]


class FiniteField:
    MODELS = {
        2: (2, (0, 1)),
        3: (3, (0, 1)),
        4: (2, (1, 1, 1)),
        5: (5, (0, 1)),
        7: (7, (0, 1)),
        8: (2, (1, 1, 0, 1)),
        9: (3, (1, 0, 1)),
    }

    def __init__(self, q: int):
        if q not in self.MODELS:
            raise ValueError(q)
        self.q = q
        self.p, self.modulus = self.MODELS[q]
        self.degree = len(self.modulus) - 1
        self.digits = tuple(self.decode(value) for value in range(q))

    def decode(self, value: int) -> tuple[int, ...]:
        output = []
        for _ in range(self.degree):
            output.append(value % self.p)
            value //= self.p
        return tuple(output)

    def encode(self, digits: Sequence[int]) -> int:
        output = 0
        place = 1
        for digit in digits:
            output += (digit % self.p) * place
            place *= self.p
        return output

    def add(self, left: int, right: int) -> int:
        return self.encode([(a + b) % self.p for a, b in zip(self.digits[left], self.digits[right])])

    def neg(self, value: int) -> int:
        return self.encode([(-a) % self.p for a in self.digits[value]])

    def sub(self, left: int, right: int) -> int:
        return self.add(left, self.neg(right))

    def mul(self, left: int, right: int) -> int:
        if self.degree == 1:
            return left * right % self.p
        coefficients = [0] * (2 * self.degree - 1)
        for i, a in enumerate(self.digits[left]):
            for j, b in enumerate(self.digits[right]):
                coefficients[i + j] = (coefficients[i + j] + a * b) % self.p
        for power in range(2 * self.degree - 2, self.degree - 1, -1):
            lead = coefficients[power]
            if not lead:
                continue
            for index in range(self.degree):
                coefficients[power - self.degree + index] = (
                    coefficients[power - self.degree + index] - lead * self.modulus[index]
                ) % self.p
        return self.encode(coefficients[: self.degree])

    def power(self, value: int, exponent: int) -> int:
        output = 1
        base = value
        while exponent:
            if exponent & 1:
                output = self.mul(output, base)
            base = self.mul(base, base)
            exponent >>= 1
        return output

    def inv(self, value: int) -> int:
        if not value:
            raise ZeroDivisionError
        output = self.power(value, self.q - 2)
        assert self.mul(value, output) == 1
        return output


def vector_add(field: FiniteField, left: Vector, right: Vector) -> Vector:
    return field.add(left[0], right[0]), field.add(left[1], right[1])


def vector_scale(field: FiniteField, scalar: int, vector: Vector) -> Vector:
    return field.mul(scalar, vector[0]), field.mul(scalar, vector[1])


def algebra_tables(field: FiniteField) -> dict[str, list[list[Vector]]]:
    zero = (0, 0)
    e = (1, 0)
    f = (0, 1)

    def table(ee: Vector, ef: Vector, fe: Vector, ff: Vector) -> list[list[Vector]]:
        return [[ee, ef], [fe, ff]]

    if field.p == 2:
        # X^2+X+a is irreducible over F_q exactly when Tr_Fq/F2(a)=1.
        trace_one = None
        for candidate in range(field.q):
            trace = 0
            term = candidate
            for _ in range(field.degree):
                trace = field.add(trace, term)
                term = field.power(term, 2)
            if trace == 1:
                trace_one = candidate
                break
        assert trace_one is not None
        split_ff = f                    # t^2=t gives F_q x F_q
        field_ff = (trace_one, 1)       # t^2=t+a gives F_(q^2)
    else:
        nonsquare = next(
            value for value in range(1, field.q)
            if field.power(value, (field.q - 1) // 2) != 1
        )
        split_ff = e                    # t^2=1
        field_ff = (nonsquare, 0)       # t^2=d, d nonsquare

    return {
        "B1_idempotent_plus_annihilator": table(e, zero, zero, zero),
        "B2_nilpotent_square": table(zero, zero, zero, e),
        "B3_left_unital": table(e, f, zero, zero),
        "B4_right_unital": table(e, zero, f, zero),
        "B5_dual_numbers": table(e, f, f, zero),
        "B6_split_etale": table(e, f, f, split_ff),
        "B7_quadratic_field": table(e, f, f, field_ff),
    }


def multiply_vectors(field: FiniteField, table: list[list[Vector]], left: Vector, right: Vector) -> Vector:
    output = (0, 0)
    for i in range(2):
        for j in range(2):
            coefficient = field.mul(left[i], right[j])
            output = vector_add(field, output, vector_scale(field, coefficient, table[i][j]))
    return output


def apply_matrix(field: FiniteField, matrix: Matrix2, vector: Vector) -> Vector:
    a, b, c, d = matrix
    return (
        field.add(field.mul(a, vector[0]), field.mul(b, vector[1])),
        field.add(field.mul(c, vector[0]), field.mul(d, vector[1])),
    )


def determinant(field: FiniteField, matrix: Matrix2) -> int:
    a, b, c, d = matrix
    return field.sub(field.mul(a, d), field.mul(b, c))


def gl2(field: FiniteField) -> list[Matrix2]:
    return [matrix for matrix in itertools.product(range(field.q), repeat=4) if determinant(field, matrix)]


def is_automorphism(field: FiniteField, table: list[list[Vector]], matrix: Matrix2) -> bool:
    basis = ((1, 0), (0, 1))
    for i in range(2):
        for j in range(2):
            if apply_matrix(field, matrix, table[i][j]) != multiply_vectors(
                field, table, apply_matrix(field, matrix, basis[i]), apply_matrix(field, matrix, basis[j])
            ):
                return False
    return True


def character_value(field: FiniteField, character: Vector, vector: Vector) -> int:
    return field.add(field.mul(character[0], vector[0]), field.mul(character[1], vector[1]))


def characters(field: FiniteField, table: list[list[Vector]]) -> list[Vector]:
    output = []
    for character in itertools.product(range(field.q), repeat=2):
        if all(
            character_value(field, character, table[i][j]) == field.mul(character[i], character[j])
            for i in range(2) for j in range(2)
        ):
            output.append(character)
    return output


def transport_character(field: FiniteField, character: Vector, matrix: Matrix2) -> Vector:
    # character o matrix.  Replacing matrix by its inverse yields the same orbits.
    a, b, c, d = matrix
    return (
        field.add(field.mul(character[0], a), field.mul(character[1], c)),
        field.add(field.mul(character[0], b), field.mul(character[1], d)),
    )


def pair_orbits(
    field: FiniteField, chars: list[Vector], automorphisms: list[Matrix2]
) -> list[list[tuple[Vector, Vector]]]:
    unseen = set(itertools.product(chars, repeat=2))
    output = []
    while unseen:
        seed = min(unseen)
        orbit = {
            (transport_character(field, seed[0], matrix), transport_character(field, seed[1], matrix))
            for matrix in automorphisms
        }
        assert orbit <= unseen
        unseen -= orbit
        output.append(sorted(orbit))
    return output


def bar_delta(
    field: FiniteField,
    table: list[list[Vector]],
    left: Vector,
    right: Vector,
    degree: int,
) -> list[list[int]]:
    source_words = list(itertools.product(range(2), repeat=degree))
    source_index = {word: index for index, word in enumerate(source_words)}
    target_words = list(itertools.product(range(2), repeat=degree + 1))
    matrix = [[0] * len(source_words) for _ in target_words]
    for row, word in enumerate(target_words):
        column = source_index[word[1:]]
        matrix[row][column] = field.add(matrix[row][column], left[word[0]])
        for position in range(degree):
            sign = field.neg(1) if (position + 1) % 2 else 1
            product = table[word[position]][word[position + 1]]
            for basis_index, coefficient in enumerate(product):
                if coefficient:
                    shortened = word[:position] + (basis_index,) + word[position + 2 :]
                    column = source_index[shortened]
                    matrix[row][column] = field.add(matrix[row][column], field.mul(sign, coefficient))
        sign = 1 if (degree + 1) % 2 == 0 else field.neg(1)
        column = source_index[word[:-1]]
        matrix[row][column] = field.add(matrix[row][column], field.mul(sign, right[word[-1]]))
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


def hh4_dimension(
    field: FiniteField, table: list[list[Vector]], pair: tuple[Vector, Vector]
) -> tuple[int, int, int]:
    delta3 = bar_delta(field, table, pair[0], pair[1], 3)
    delta4 = bar_delta(field, table, pair[0], pair[1], 4)
    for row in range(32):
        for column in range(8):
            composite_entry = 0
            for middle in range(16):
                composite_entry = field.add(
                    composite_entry,
                    field.mul(delta4[row][middle], delta3[middle][column]),
                )
            assert composite_entry == 0
    rank3 = rank_field(field, delta3)
    rank4 = rank_field(field, delta4)
    dimension = 16 - rank3 - rank4
    assert dimension >= 0
    return dimension, rank3, rank4


def finite_field_record(q: int) -> dict[str, object]:
    field = FiniteField(q)
    matrices = gl2(field)
    assert len(matrices) == q * (q - 1) ** 2 * (q + 1)
    blocks = []
    for block, table in algebra_tables(field).items():
        chars = characters(field, table)
        automorphisms = [matrix for matrix in matrices if is_automorphism(field, table, matrix)]
        orbits = pair_orbits(field, chars, automorphisms)
        orbit_records = []
        contribution = 0
        for orbit in orbits:
            calculations = {hh4_dimension(field, table, pair) for pair in orbit}
            assert len(calculations) == 1
            dimension, rank3, rank4 = calculations.pop()
            assert dimension in (0, 1)
            # Scaling has one orbit on nonzero vectors of a 1D cohomology
            # fiber.  An automorphism between two pairs induces an invertible
            # cohomology map, so a pair orbit contributes 1+dim(HH4).
            aut_scaling_orbits = 1 + dimension
            contribution += aut_scaling_orbits
            orbit_records.append({
                "representative": [list(orbit[0][0]), list(orbit[0][1])],
                "pair_orbit_size": len(orbit),
                "rank_delta3": rank3,
                "rank_delta4": rank4,
                "HH4_dimension": dimension,
                "Aut_x_scaling_orbits_over_this_pair_orbit": aut_scaling_orbits,
            })
        blocks.append({
            "block": block,
            "character_count": len(chars),
            "Aut_order": len(automorphisms),
            "ordered_character_pair_orbit_count": len(orbits),
            "pair_orbits": orbit_records,
            "Aut_x_scaling_contribution": contribution,
        })
    vector = [record["Aut_x_scaling_contribution"] for record in blocks]
    assert [record["character_count"] for record in blocks] == [2, 1, 2, 2, 2, 3, 1]
    assert [record["Aut_order"] for record in blocks] == [
        q - 1,
        q * (q - 1),
        q * (q - 1),
        q * (q - 1),
        q - 1,
        2,
        2,
    ]
    assert [record["ordered_character_pair_orbit_count"] for record in blocks] == [4, 1, 4, 4, 4, 5, 1]
    assert vector == [5, 2, 4, 4, 5, 5, 1]
    return {
        "q": q,
        "field_model": {"p": field.p, "degree": field.degree, "modulus_low_to_high": list(field.modulus)},
        "blocks": blocks,
        "contribution_vector": vector,
        "nonzero_block_total": sum(vector),
    }


def integer_delta(
    table: list[list[tuple[int, int]]],
    left: tuple[int, int],
    right: tuple[int, int],
    degree: int,
) -> Matrix:
    source_words = list(itertools.product(range(2), repeat=degree))
    source_index = {word: index for index, word in enumerate(source_words)}
    target_words = list(itertools.product(range(2), repeat=degree + 1))
    output = [[0] * len(source_words) for _ in target_words]
    for row, word in enumerate(target_words):
        output[row][source_index[word[1:]]] += left[word[0]]
        for position in range(degree):
            sign = (-1) ** (position + 1)
            for basis_index, coefficient in enumerate(table[word[position]][word[position + 1]]):
                if coefficient:
                    shortened = word[:position] + (basis_index,) + word[position + 2 :]
                    output[row][source_index[shortened]] += sign * coefficient
        output[row][source_index[word[:-1]]] += (-1) ** (degree + 1) * right[word[-1]]
    return Matrix(output)


def smith_certificate() -> list[dict[str, object]]:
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
            delta3 = integer_delta(table, left, right, 3)
            delta4 = integer_delta(table, left, right, 4)
            assert delta4 * delta3 == Matrix.zeros(32, 8)
            smith3 = smith_normal_form(delta3, domain=ZZ)
            smith4 = smith_normal_form(delta4, domain=ZZ)
            factors3 = [abs(int(smith3[i, i])) for i in range(min(smith3.shape)) if smith3[i, i]]
            factors4 = [abs(int(smith4[i, i])) for i in range(min(smith4.shape)) if smith4[i, i]]
            assert set(factors3 + factors4) <= {1}
            hh4 = 16 - len(factors3) - len(factors4)
            records.append({
                "block": block,
                "left_character": list(left),
                "right_character": list(right),
                "rank_delta3_every_field": len(factors3),
                "rank_delta4_every_field": len(factors4),
                "HH4_dimension_every_field": hh4,
                "all_nonzero_Smith_factors_are_1": True,
            })
    return records


def build_certificate() -> dict[str, object]:
    smith = smith_certificate()
    finite = [finite_field_record(q) for q in TEST_Q]
    return {
        "schema_version": "1.0.0",
        "material_passport": {
            "origin_skill": "experiment-agent",
            "origin_mode": "validate",
            "origin_date": "2026-08-26",
            "verification_status": "VERIFIED",
            "version_label": "validation_v1",
            "reproducibility_verdict": "REPRODUCIBLE",
        },
        "integral_Smith_records": smith,
        "finite_field_records": finite,
        "etale_boundary": {
            "split": "B6=F_q x F_q has characters 0,pi1,pi2; factor swap gives 5 ordered-pair orbits; positive HH vanishes",
            "nonsplit": "B7=F_(q^2) has only the zero F_q-valued character; Frobenius is Aut of order 2; positive HH vanishes",
            "reason": "the external unitizations are finite separable F_q-algebras",
        },
        "theorem": {
            "contribution_vector": [5, 2, 4, 4, 5, 5, 1],
            "total": 26,
            "nonzero_HH4_pairs": ["B1:(0,0)", "B2:(0,0)", "B5:(epsilon,epsilon)"],
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.write and args.check:
        parser.error("choose at most one of --write and --check")
    certificate = build_certificate()
    text = json.dumps(certificate, ensure_ascii=False, indent=2) + "\n"
    if args.write:
        OUTPUT_PATH.write_text(text, encoding="utf-8", newline="\n")
        print(f"WROTE {OUTPUT_PATH.name}")
    elif args.check:
        assert OUTPUT_PATH.read_text(encoding="utf-8") == text, "nonzero-block certificate mismatch"
        print("INDEPENDENT NONZERO-BLOCK HH4 CHECK PASS")
    else:
        print(json.dumps({
            "Smith_records": len(certificate["integral_Smith_records"]),
            "fields": [
                {"q": row["q"], "contribution_vector": row["contribution_vector"], "total": row["nonzero_block_total"]}
                for row in certificate["finite_field_records"]
            ],
        }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
