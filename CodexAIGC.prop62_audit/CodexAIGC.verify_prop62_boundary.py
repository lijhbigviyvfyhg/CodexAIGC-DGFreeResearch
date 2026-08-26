#!/usr/bin/env python3
"""Exact finite-degree checks for the Proposition 6.2 boundary cases.

For B = T_k(x_1,...,x_n) with zero differential, the semi-free resolution
used in the paper has dual complex

    C = (B u*) direct_sum (direct_sum_i B v_i*),
    delta(u* w) = - sum_i v_i* (x_i w),
    delta(v_i* w) = 0.

Signs do not affect ranks, so the script builds the actual matrices over F_2.
Their columns have disjoint supports; the same ranks therefore hold over every
field.  This is a computational check of the hand calculation, not its proof.
"""

from __future__ import annotations

import argparse
import itertools
import json
from dataclasses import dataclass, asdict


def words(n: int, degree: int) -> list[tuple[int, ...]]:
    if degree == 0:
        return [()]
    if n == 0:
        return []
    return list(itertools.product(range(n), repeat=degree))


def basis(n: int, degree: int) -> list[tuple]:
    ws = words(n, degree)
    out: list[tuple] = [("u", w) for w in ws]
    out.extend(("v", i, w) for i in range(n) for w in ws)
    return out


def differential_columns(n: int, degree: int) -> tuple[list[int], list[tuple], list[tuple]]:
    """Return columns of d:C^degree -> C^(degree+1) as row-bitsets."""
    source = basis(n, degree)
    target = basis(n, degree + 1)
    row = {key: idx for idx, key in enumerate(target)}
    columns: list[int] = []
    for key in source:
        bits = 0
        if key[0] == "u":
            w = key[1]
            for i in range(n):
                bits ^= 1 << row[("v", i, (i,) + w)]
        columns.append(bits)
    return columns, source, target


def rank_gf2(columns: list[int]) -> int:
    pivots: dict[int, int] = {}
    for col in columns:
        value = col
        while value:
            pivot = value.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = value
                break
            value ^= pivots[pivot]
    return len(pivots)


def expected_h(n: int, degree: int) -> int:
    if n == 0:
        return 1 if degree == 0 else 0
    if degree == 0:
        return n
    return n ** (degree - 1) * (n * n - 1)


@dataclass(frozen=True)
class DegreeCheck:
    degree: int
    dim_c: int
    rank_d_out: int
    rank_d_in: int
    dim_h: int
    expected_dim_h: int
    d_squared_zero: bool


def check_case(n: int, max_degree: int) -> dict:
    checks: list[DegreeCheck] = []
    previous_rank = 0
    for degree in range(max_degree + 1):
        columns, source, target = differential_columns(n, degree)
        rank_out = rank_gf2(columns)

        # Every nonzero image is a sum of v-rows, and d vanishes on all v's.
        d_squared_zero = True
        for col in columns:
            value = col
            while value:
                low_bit = value & -value
                idx = low_bit.bit_length() - 1
                d_squared_zero = d_squared_zero and target[idx][0] == "v"
                value ^= low_bit

        dim_h = len(source) - rank_out - previous_rank
        expected = expected_h(n, degree)
        if dim_h != expected:
            raise AssertionError((n, degree, dim_h, expected))
        if not d_squared_zero:
            raise AssertionError((n, degree, "d^2 != 0"))

        checks.append(
            DegreeCheck(
                degree=degree,
                dim_c=len(source),
                rank_d_out=rank_out,
                rank_d_in=previous_rank,
                dim_h=dim_h,
                expected_dim_h=expected,
                d_squared_zero=d_squared_zero,
            )
        )
        previous_rank = rank_out

    return {
        "n": n,
        "max_degree": max_degree,
        "checks": [asdict(item) for item in checks],
        "total_h_in_checked_range": sum(item.dim_h for item in checks),
        "gorenstein_if_no_later_cohomology": sum(item.dim_h for item in checks) == 1,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=4)
    parser.add_argument("--max-degree", type=int, default=5)
    args = parser.parse_args()
    if args.max_n < 0 or args.max_degree < 0:
        raise SystemExit("bounds must be nonnegative")

    result = {
        "schema_version": "1.0",
        "field_for_matrix_rank": "F_2",
        "field_independence_reason": "nonzero differential columns have pairwise disjoint supports and coefficients are units (+/-1)",
        "formula": {
            "n=0": "dim H^0=1 and dim H^m=0 for m>0",
            "n>=1,m=0": "dim H^0=n",
            "n>=1,m>=1": "dim H^m=n^(m-1)*(n^2-1)",
        },
        "cases": [check_case(n, args.max_degree) for n in range(args.max_n + 1)],
        "status": "pass",
    }
    print(json.dumps(result, ensure_ascii=False, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
