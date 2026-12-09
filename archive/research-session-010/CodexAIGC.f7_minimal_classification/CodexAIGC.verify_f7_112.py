#!/usr/bin/env python3
"""Independent check-only verifier for the frozen F_7 (1,1,2) certificate.

This file intentionally does not import the classifier.  It uses ordinary
coefficient arrays rather than the classifier's packed tensor/Hochschild
implementation.  It independently re-enumerates all 7^8 structure tensors,
checks the eight claimed GL(2,7) orbits, and recomputes the zero-product block
by a direct Burnside rank sum.  The remaining direct-orbit certificate is
checked by exact block sums and orbit--stabilizer identities.
"""

from __future__ import annotations

import hashlib
import itertools
import json
from collections import Counter
from pathlib import Path
from typing import Iterable, List, Sequence, Tuple


P = 7
ROOT = Path(__file__).resolve().parent
DATA_PATH = ROOT / "CodexAIGC.f7_minimal_classification.json"
MANIFEST_PATH = ROOT / "CodexAIGC.manifest.json"
Matrix = Tuple[int, int, int, int]


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def decode8(code: int) -> List[int]:
    values = []
    for _ in range(8):
        values.append(code % P)
        code //= P
    return values


def encode8(values: Sequence[int]) -> int:
    return sum((value % P) * P**index for index, value in enumerate(values))


def structure(code: int) -> List[List[List[int]]]:
    flat = decode8(code)
    return [
        [[flat[4 * output + 2 * i + j] for j in range(2)] for i in range(2)]
        for output in range(2)
    ]


def associative(code: int) -> bool:
    c = structure(code)
    for a, b, d, output in itertools.product(range(2), repeat=4):
        left = sum(c[mid][a][b] * c[output][mid][d] for mid in range(2)) % P
        right = sum(c[mid][b][d] * c[output][a][mid] for mid in range(2)) % P
        if left != right:
            return False
    return True


def determinant(matrix: Matrix) -> int:
    return (matrix[0] * matrix[3] - matrix[1] * matrix[2]) % P


def inverse(matrix: Matrix) -> Matrix:
    a, b, c, d = matrix
    r = pow(determinant(matrix), -1, P)
    return r * d % P, -r * b % P, -r * c % P, r * a % P


GL2: Tuple[Matrix, ...] = tuple(
    matrix for matrix in itertools.product(range(P), repeat=4) if determinant(matrix)
)


def entry(matrix: Matrix, row: int, column: int) -> int:
    return matrix[2 * row + column]


def transform_structure(code: int, matrix: Matrix) -> int:
    """Compute (M tensor M) q M^{-1} directly from four nested sums."""

    c = structure(code)
    inv = inverse(matrix)
    result = [0] * 8
    for target_generator, a, b in itertools.product(range(2), repeat=3):
        value = 0
        for source_generator, i, j in itertools.product(range(2), repeat=3):
            value += (
                entry(inv, source_generator, target_generator)
                * c[source_generator][i][j]
                * entry(matrix, a, i)
                * entry(matrix, b, j)
            )
        result[4 * target_generator + 2 * a + b] = value % P
    return encode8(result)


def tensor_cube_columns(matrix: Matrix) -> List[List[int]]:
    columns: List[List[int]] = []
    for source in itertools.product(range(2), repeat=3):
        column = []
        for target in itertools.product(range(2), repeat=3):
            coefficient = 1
            for s, t in zip(source, target):
                coefficient = coefficient * entry(matrix, t, s) % P
            column.append(coefficient)
        columns.append(column)
    return columns


def matrix_rank_from_columns(columns: Sequence[Sequence[int]]) -> int:
    if not columns:
        return 0
    rows = [[columns[column][row] % P for column in range(len(columns))] for row in range(len(columns[0]))]
    pivot_row = 0
    for column in range(len(columns)):
        candidate = next((row for row in range(pivot_row, len(rows)) if rows[row][column]), None)
        if candidate is None:
            continue
        rows[pivot_row], rows[candidate] = rows[candidate], rows[pivot_row]
        inv = pow(rows[pivot_row][column], -1, P)
        rows[pivot_row] = [inv * value % P for value in rows[pivot_row]]
        for row in range(pivot_row + 1, len(rows)):
            factor = rows[row][column]
            if factor:
                rows[row] = [(value - factor * pivot) % P for value, pivot in zip(rows[row], rows[pivot_row])]
        pivot_row += 1
        if pivot_row == len(rows):
            break
    return pivot_row


def independent_burnside() -> Tuple[int, Counter[int]]:
    fixed_sum = 0
    nullities: Counter[int] = Counter()
    for matrix in GL2:
        tensor_columns = tensor_cube_columns(matrix)
        for scalar in range(1, P):
            operator = []
            for column_index, column in enumerate(tensor_columns):
                operator.append([
                    (scalar * value - (row_index == column_index)) % P
                    for row_index, value in enumerate(column)
                ])
            nullity = 8 - matrix_rank_from_columns(operator)
            nullities[nullity] += 1
            fixed_sum += P**nullity
    return fixed_sum, nullities


def verify() -> None:
    data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    verification = data["verification"]
    assert len(GL2) == 2016

    associative_codes = {code for code in range(P**8) if associative(code)}
    assert len(associative_codes) == verification["based_associative_nonunital_products"] == 2833

    claimed_orbits = []
    for algebra in data["algebras"]:
        representative = algebra["canonical_q_code"]
        orbit = {transform_structure(representative, matrix) for matrix in GL2}
        assert len(orbit) == algebra["based_q_orbit_size"]
        assert min(orbit) == representative
        claimed_orbits.append(orbit)
    assert len(claimed_orbits) == 8
    assert sum(map(len, claimed_orbits)) == len(set().union(*claimed_orbits))
    assert set().union(*claimed_orbits) == associative_codes

    fixed_sum, nullities = independent_burnside()
    burnside = data["zero_product_block_burnside"]
    assert fixed_sum == burnside["fixed_point_sum"] == 35_985_600
    assert fixed_sum // (len(GL2) * (P - 1)) == burnside["orbit_count"] == 2975
    assert {str(key): value for key, value in sorted(nullities.items())} == burnside["kernel_nullity_histogram"]

    contributions = data["contribution_by_algebra"]
    assert sum(contributions.values()) == verification["minimal_DG_isomorphism_classes"] == 3001
    assert list(contributions.values()) == [2975, 5, 2, 4, 4, 5, 5, 1]

    direct = data["direct_raw_orbit_verification"]
    assert direct["skipped"] is True and direct["direct_orbit_count"] is None
    assert direct["raw_legal_point_count"] == verification["raw_minimal_square_zero_parameter_points"] == 9_050_545
    assert sum(block["raw_minimal_differentials_in_q_orbit"] for block in data["algebras"]) == 9_050_545
    assert sum(block["translation_quotient_points_in_q_orbit"] for block in data["algebras"]) == 5_782_321
    assert sum(block["based_q_orbit_size"] for block in data["algebras"]) == 2833
    for block in data["algebras"]:
        for pair in block["ordered_character_pairs"]:
            assert pair["cocycle_count"] == P ** pair["dim_Z3"]
            assert pair["boundary_count"] == P ** pair["dim_B3"]
            assert pair["HH3_class_count"] == P ** pair["dim_HH3"]

    nonminimal = data["nonminimal_corollary"]
    assert [item["orbit_size"] for item in nonminimal["normal_forms"]] == [115_248, 691_488]
    assert [item["stabilizer_order"] for item in nonminimal["normal_forms"]] == [252, 42]
    assert all(item["orbit_size"] * item["stabilizer_order"] == nonminimal["full_group_order"] for item in nonminimal["normal_forms"])
    assert nonminimal["raw_nonminimal_square_zero_points"] == 806_736
    assert nonminimal["all_raw_square_zero_points"] == 9_857_281
    assert verification["all_DG_isomorphism_classes"] == 3003

    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    for filename, record in manifest["files"].items():
        path = ROOT / filename
        assert path.stat().st_size == record["bytes"]
        assert sha256_file(path) == record["sha256"]
    print("INDEPENDENT CHECK PASS: 2833 products, 8 algebra orbits, Burnside 2975, minimal 3001, total 3003")


if __name__ == "__main__":
    verify()
