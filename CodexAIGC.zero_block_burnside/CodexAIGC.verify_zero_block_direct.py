#!/usr/bin/env python3
"""Independent prime-field verification of the zero-block Burnside counts.

This file deliberately does not import CodexAIGC.zero_block_burnside.py.
For every g in GL_2(F_p) and c in F_p^times it constructs the explicit 8x8
matrix c*g^tensor3-I and computes its kernel dimension by modular Gaussian
elimination.  It scans group elements, never the p^8 tensors.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import time
from collections import Counter
from pathlib import Path
from typing import Dict, Iterable, List, Sequence, Tuple


ROOT = Path(__file__).resolve().parent
DATA_PATH = ROOT / "CodexAIGC.zero_block_burnside.json"
MANIFEST_PATH = ROOT / "CodexAIGC.manifest.json"
DEFAULT_PRIMES = (2, 3, 5, 7, 11, 13)
BITS = tuple(tuple((index >> shift) & 1 for shift in (2, 1, 0)) for index in range(8))


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def invertible_matrices(p: int) -> Iterable[Tuple[int, int, int, int]]:
    for a, b, c, d in itertools.product(range(p), repeat=4):
        if (a * d - b * c) % p:
            yield a, b, c, d


def tensor_cube(matrix: Tuple[int, int, int, int], p: int) -> List[List[int]]:
    a, b, c, d = matrix
    g = ((a, b), (c, d))
    output: List[List[int]] = []
    for row_bits in BITS:
        row: List[int] = []
        for col_bits in BITS:
            value = 1
            for position in range(3):
                value = value * g[row_bits[position]][col_bits[position]] % p
            row.append(value)
        output.append(row)
    return output


def rank_mod(matrix: Sequence[Sequence[int]], p: int) -> int:
    work = [list(row) for row in matrix]
    row_count = len(work)
    column_count = len(work[0]) if work else 0
    rank = 0
    for column in range(column_count):
        pivot = next((row for row in range(rank, row_count) if work[row][column] % p), None)
        if pivot is None:
            continue
        work[rank], work[pivot] = work[pivot], work[rank]
        pivot_inverse = pow(work[rank][column] % p, -1, p)
        for row in range(rank + 1, row_count):
            entry = work[row][column] % p
            if not entry:
                continue
            factor = entry * pivot_inverse % p
            for next_column in range(column + 1, column_count):
                work[row][next_column] = (
                    work[row][next_column] - factor * work[rank][next_column]
                ) % p
            work[row][column] = 0
        rank += 1
        if rank == row_count:
            break
    return rank


def direct_record(p: int) -> Dict[str, object]:
    started = time.perf_counter()
    histogram: Counter[int] = Counter()
    matrix_count = 0
    for matrix in invertible_matrices(p):
        matrix_count += 1
        cube = tensor_cube(matrix, p)
        for scalar in range(1, p):
            operator = [
                [
                    (scalar * cube[row][column] - (1 if row == column else 0)) % p
                    for column in range(8)
                ]
                for row in range(8)
            ]
            nullity = 8 - rank_mod(operator, p)
            histogram[nullity] += 1
    gl_order = p * (p - 1) ** 2 * (p + 1)
    acting_order = gl_order * (p - 1)
    assert matrix_count == gl_order
    assert sum(histogram.values()) == acting_order
    fixed_sum = sum(count * p**nullity for nullity, count in histogram.items())
    orbit_count, remainder = divmod(fixed_sum, acting_order)
    assert remainder == 0
    return {
        "q": p,
        "GL2_matrices_scanned": matrix_count,
        "group_pairs_scanned": acting_order,
        "fixed_kernel_nullity_histogram": {
            str(key): histogram[key] for key in sorted(histogram) if histogram[key]
        },
        "Burnside_fixed_point_sum": fixed_sum,
        "orbit_count_including_zero": orbit_count,
        "elapsed_seconds_informational": round(time.perf_counter() - started, 3),
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--quick", action="store_true", help="check only p=2,3,5,7")
    args = parser.parse_args()
    data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    expected = {record["q"]: record for record in data["values"]}
    primes = (2, 3, 5, 7) if args.quick else DEFAULT_PRIMES
    records = []
    for p in primes:
        record = direct_record(p)
        claim = expected[p]
        assert record["fixed_kernel_nullity_histogram"] == claim["fixed_kernel_nullity_histogram"], p
        assert record["Burnside_fixed_point_sum"] == claim["Burnside_fixed_point_sum"], p
        assert record["orbit_count_including_zero"] == claim["orbit_count_including_zero"], p
        records.append(record)

    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    for filename, frozen in manifest["files"].items():
        path = ROOT / filename
        assert path.stat().st_size == frozen["bytes"], filename
        assert sha256_file(path) == frozen["sha256"], filename

    print("INDEPENDENT DIRECT CHECK PASS")
    print(json.dumps(records, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
