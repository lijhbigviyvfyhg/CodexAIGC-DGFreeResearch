#!/usr/bin/env python3
"""Independent direct finite-field Burnside check for U^tensor4.

This verifier deliberately does not import CodexAIGC.finite_field_113.py.
For q=2,3,4,5,7,8,9 it constructs the field, enumerates every matrix in
GL_2(F_q), every nonzero scalar, forms c*g^tensor4-I as an explicit 16x16
matrix, and row-reduces it over that field.  It never extrapolates an
extension-field answer from a prime-field answer and never scans q^16 tensors.
"""

from __future__ import annotations

import argparse
import itertools
import json
import time
from collections import Counter
from pathlib import Path
from typing import Iterable, Sequence


ROOT = Path(__file__).resolve().parent
OUTPUT_PATH = ROOT / "CodexAIGC.direct_zero_block_verification.json"
DEFAULT_Q = (2, 3, 4, 5, 7, 8, 9)
BITS = tuple(itertools.product(range(2), repeat=4))

# Independent frozen targets.  These are compared only after the literal
# matrix scan has completed.
EXPECTED_ORBITS = {
    2: 11072,
    3: 899481,
    4: 23867620,
    5: 317935269,
    7: 16484886569,
    8: 79783489454,
    9: 321706164069,
}


class FiniteField:
    """Small polynomial-basis finite field with integer-coded elements."""

    MODELS = {
        2: (2, (0, 1)),
        3: (3, (0, 1)),
        4: (2, (1, 1, 1)),       # x^2+x+1
        5: (5, (0, 1)),
        7: (7, (0, 1)),
        8: (2, (1, 1, 0, 1)),    # x^3+x+1
        9: (3, (1, 0, 1)),       # x^2+1
    }

    def __init__(self, q: int):
        if q not in self.MODELS:
            raise ValueError(f"no independent field model frozen for q={q}")
        self.q = q
        self.p, self.modulus = self.MODELS[q]
        self.degree = len(self.modulus) - 1
        assert self.p**self.degree == q
        self.digits = tuple(self.decode(value) for value in range(q))
        self.add_table = tuple(tuple(self._add_raw(a, b) for b in range(q)) for a in range(q))
        self.neg_table = tuple(self._neg_raw(a) for a in range(q))
        self.sub_table = tuple(tuple(self.add_table[a][self.neg_table[b]] for b in range(q)) for a in range(q))
        self.mul_table = tuple(tuple(self._mul_raw(a, b) for b in range(q)) for a in range(q))
        self.inv_table = (0,) + tuple(self._power_raw(value, q - 2) for value in range(1, q))
        assert all(self.mul_table[value][self.inv_table[value]] == 1 for value in range(1, q))

    def decode(self, value: int) -> tuple[int, ...]:
        digits = []
        for _ in range(self.degree):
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

    def _add_raw(self, left: int, right: int) -> int:
        return self.encode([(a + b) % self.p for a, b in zip(self.digits[left], self.digits[right])])

    def _neg_raw(self, value: int) -> int:
        return self.encode([(-a) % self.p for a in self.digits[value]])

    def _mul_raw(self, left: int, right: int) -> int:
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

    def _power_raw(self, value: int, exponent: int) -> int:
        result = 1
        base = value
        while exponent:
            if exponent & 1:
                result = self._mul_raw(result, base)
            base = self._mul_raw(base, base)
            exponent >>= 1
        return result


def determinant(field: FiniteField, matrix: tuple[int, int, int, int]) -> int:
    a, b, c, d = matrix
    return field.sub_table[field.mul_table[a][d]][field.mul_table[b][c]]


def invertible_matrices(field: FiniteField) -> Iterable[tuple[int, int, int, int]]:
    for matrix in itertools.product(range(field.q), repeat=4):
        if determinant(field, matrix):
            yield matrix


def tensor_four(field: FiniteField, matrix: tuple[int, int, int, int]) -> list[list[int]]:
    a, b, c, d = matrix
    g = ((a, b), (c, d))
    mul = field.mul_table
    output = []
    for row_bits in BITS:
        row = []
        for column_bits in BITS:
            value = 1
            for position in range(4):
                value = mul[value][g[row_bits[position]][column_bits[position]]]
            row.append(value)
        output.append(row)
    return output


def rank_field(field: FiniteField, matrix: Sequence[Sequence[int]]) -> int:
    work = [list(row) for row in matrix]
    mul = field.mul_table
    sub = field.sub_table
    inv = field.inv_table
    rank = 0
    row_count = len(work)
    column_count = len(work[0]) if work else 0
    for column in range(column_count):
        pivot = next((row for row in range(rank, row_count) if work[row][column]), None)
        if pivot is None:
            continue
        work[rank], work[pivot] = work[pivot], work[rank]
        pivot_inverse = inv[work[rank][column]]
        pivot_row = work[rank]
        for row in range(rank + 1, row_count):
            entry = work[row][column]
            if not entry:
                continue
            factor = mul[entry][pivot_inverse]
            target = work[row]
            for next_column in range(column + 1, column_count):
                target[next_column] = sub[target[next_column]][mul[factor][pivot_row[next_column]]]
            target[column] = 0
        rank += 1
        if rank == row_count:
            break
    return rank


def direct_record(q: int) -> tuple[dict[str, object], float]:
    started = time.perf_counter()
    field = FiniteField(q)
    histogram: Counter[int] = Counter()
    matrix_count = 0
    mul = field.mul_table
    sub = field.sub_table
    for matrix in invertible_matrices(field):
        matrix_count += 1
        tensor = tensor_four(field, matrix)
        for scalar in range(1, q):
            operator = [
                [sub[mul[scalar][tensor[row][column]]][1 if row == column else 0] for column in range(16)]
                for row in range(16)
            ]
            nullity = 16 - rank_field(field, operator)
            histogram[nullity] += 1
    gl_order = q * (q - 1) ** 2 * (q + 1)
    acting_order = gl_order * (q - 1)
    assert matrix_count == gl_order
    assert sum(histogram.values()) == acting_order
    fixed_sum = sum(count * q**nullity for nullity, count in histogram.items())
    orbit_count, remainder = divmod(fixed_sum, acting_order)
    assert remainder == 0
    assert orbit_count == EXPECTED_ORBITS[q]
    record = {
        "q": q,
        "characteristic": field.p,
        "extension_degree": field.degree,
        "modulus_low_to_high": list(field.modulus),
        "GL2_matrices_scanned": matrix_count,
        "group_pairs_scanned": acting_order,
        "explicit_matrix_size": 16,
        "fixed_kernel_nullity_histogram": {
            str(key): histogram[key] for key in sorted(histogram) if histogram[key]
        },
        "Burnside_fixed_point_sum": fixed_sum,
        "zero_block_orbits_including_zero": orbit_count,
    }
    return record, time.perf_counter() - started


def build_certificate(q_values: tuple[int, ...]) -> tuple[dict[str, object], dict[int, float]]:
    records = []
    timings = {}
    for q in q_values:
        record, elapsed = direct_record(q)
        records.append(record)
        timings[q] = elapsed
        print(f"q={q}: {record['zero_block_orbits_including_zero']} orbits; {elapsed:.3f}s")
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
        "independence": "does not import the conjugacy-class implementation",
        "method": "explicit scan of every (g,c), construction and row reduction of c*g^tensor4-I over the actual finite field",
        "tensor_enumeration_used": False,
        "records": records,
    }, timings


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--q", nargs="+", type=int)
    args = parser.parse_args()
    if args.write and args.check:
        parser.error("choose at most one of --write and --check")
    q_values = tuple(args.q) if args.q else DEFAULT_Q
    certificate, timings = build_certificate(q_values)
    text = json.dumps(certificate, ensure_ascii=False, indent=2) + "\n"
    if args.write:
        if q_values != DEFAULT_Q:
            parser.error("--write requires the full default field list")
        OUTPUT_PATH.write_text(text, encoding="utf-8", newline="\n")
        print(f"WROTE {OUTPUT_PATH.name}")
    elif args.check:
        if q_values != DEFAULT_Q:
            parser.error("--check requires the full default field list")
        assert OUTPUT_PATH.read_text(encoding="utf-8") == text, "direct certificate mismatch"
        print("INDEPENDENT DIRECT ZERO-BLOCK CHECK PASS")
    else:
        print(json.dumps({"records": certificate["records"], "elapsed_seconds_informational": timings}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
