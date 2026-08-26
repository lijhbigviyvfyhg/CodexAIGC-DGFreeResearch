#!/usr/bin/env python3
"""Sign/rank checks for the rank-one Calabi--Yau calculation.

The standard DG enveloping algebra has generators
L=x tensor 1 and R=1 tensor x^op, with R*L=-L*R.  In PBW order L^p R^q,
the script checks both the semi-free resolution differential (right
multiplication by L-R) and its Hom-dual (left multiplication by L-R), over
Q and F_2.  It also checks the canonical right-A^e comparison map.
"""

from __future__ import annotations

import argparse
import json
from fractions import Fraction


def sign(exponent: int, characteristic: int) -> int:
    if characteristic == 2:
        return 1
    return -1 if exponent % 2 else 1


def rank(matrix: list[list[int]], characteristic: int) -> int:
    if not matrix:
        return 0
    rows = len(matrix)
    cols = len(matrix[0]) if rows else 0
    if characteristic == 0:
        work = [[Fraction(value) for value in row] for row in matrix]
    else:
        work = [[value % characteristic for value in row] for row in matrix]

    pivot_row = 0
    for col in range(cols):
        pivot = next((r for r in range(pivot_row, rows) if work[r][col] != 0), None)
        if pivot is None:
            continue
        work[pivot_row], work[pivot] = work[pivot], work[pivot_row]
        pivot_value = work[pivot_row][col]
        if characteristic == 0:
            work[pivot_row] = [value / pivot_value for value in work[pivot_row]]
        else:
            inverse = pow(int(pivot_value), -1, characteristic)
            work[pivot_row] = [(int(value) * inverse) % characteristic for value in work[pivot_row]]
        for r in range(rows):
            if r == pivot_row or work[r][col] == 0:
                continue
            factor = work[r][col]
            if characteristic == 0:
                work[r] = [a - factor * b for a, b in zip(work[r], work[pivot_row])]
            else:
                work[r] = [
                    (int(a) - int(factor) * int(b)) % characteristic
                    for a, b in zip(work[r], work[pivot_row])
                ]
        pivot_row += 1
        if pivot_row == rows:
            break
    return pivot_row


def add_entry(matrix: list[list[int]], row: int, col: int, value: int, characteristic: int) -> None:
    if characteristic == 0:
        matrix[row][col] += value
    else:
        matrix[row][col] = (matrix[row][col] + value) % characteristic


def standard_matrices(total_degree: int, characteristic: int) -> tuple[list[list[int]], list[list[int]]]:
    """Matrices E^(m-1)->E^m for c |-> c(L-R) and a |-> (L-R)a."""
    if total_degree == 0:
        return [[]], [[]]
    rows = total_degree + 1
    cols = total_degree
    resolution = [[0 for _ in range(cols)] for _ in range(rows)]
    dual = [[0 for _ in range(cols)] for _ in range(rows)]

    # Degree-(m-1) basis is L^p R^q with q=m-1-p; degree-m rows use p'=0,...,m.
    for p in range(total_degree):
        q = total_degree - 1 - p
        # L^p R^q (L-R) = (-1)^q L^(p+1)R^q - L^p R^(q+1).
        add_entry(resolution, p + 1, p, sign(q, characteristic), characteristic)
        add_entry(resolution, p, p, -1, characteristic)

        # (L-R)L^p R^q = L^(p+1)R^q - (-1)^p L^p R^(q+1).
        add_entry(dual, p + 1, p, 1, characteristic)
        add_entry(dual, p, p, -sign(p, characteristic), characteristic)
    return resolution, dual


def naive_ungraded_matrix(total_degree: int, characteristic: int) -> list[list[int]]:
    """Commuting L,R model obtained only after dropping every Koszul sign."""
    if total_degree == 0:
        return [[]]
    matrix = [[0 for _ in range(total_degree)] for _ in range(total_degree + 1)]
    for p in range(total_degree):
        add_entry(matrix, p + 1, p, 1, characteristic)
        add_entry(matrix, p, p, -1, characteristic)
    return matrix


def dot(row: list[int], matrix: list[list[int]], characteristic: int) -> list[int]:
    if not matrix or not matrix[0]:
        return []
    out = []
    for col in range(len(matrix[0])):
        value = sum(row[r] * matrix[r][col] for r in range(len(matrix)))
        out.append(value if characteristic == 0 else value % characteristic)
    return out


def mu_row(total_degree: int, characteristic: int) -> list[int]:
    # (L^p R^q).1 = (-1)^(q(q-1)/2) x^m for the standard left A^e-action.
    return [
        sign(q * (q - 1) // 2, characteristic)
        for p in range(total_degree + 1)
        for q in [total_degree - p]
    ]


def theta_row(total_degree: int, characteristic: int) -> list[int]:
    # 1.(L^p R^q) under the canonical right A^e-action.
    return [
        sign(p * q + q * (q - 1) // 2, characteristic)
        for p in range(total_degree + 1)
        for q in [total_degree - p]
    ]


def check_characteristic(characteristic: int, max_degree: int) -> dict:
    label = "Q" if characteristic == 0 else f"F_{characteristic}"
    degree_checks = []
    for degree in range(max_degree + 1):
        resolution, dual = standard_matrices(degree, characteristic)
        rank_resolution = rank(resolution, characteristic)
        rank_dual = rank(dual, characteristic)
        mu_after_resolution = dot(mu_row(degree, characteristic), resolution, characteristic)
        theta_after_dual = dot(theta_row(degree, characteristic), dual, characteristic)

        if rank_resolution != degree or rank_dual != degree:
            raise AssertionError((label, degree, rank_resolution, rank_dual))
        if any(mu_after_resolution) or any(theta_after_dual):
            raise AssertionError((label, degree, mu_after_resolution, theta_after_dual))

        # theta([eL])=theta([e]).L and theta([eR])=theta([e]).R.
        if degree < max_degree:
            source_theta = theta_row(degree, characteristic)
            target_theta = theta_row(degree + 1, characteristic)
            for p in range(degree + 1):
                q = degree - p
                lhs_l = sign(q, characteristic) * target_theta[p + 1]
                rhs_l = source_theta[p]
                lhs_r = target_theta[p]
                rhs_r = source_theta[p] * sign(degree, characteristic)
                if characteristic != 0:
                    lhs_l %= characteristic
                    rhs_l %= characteristic
                    lhs_r %= characteristic
                    rhs_r %= characteristic
                if lhs_l != rhs_l or lhs_r != rhs_r:
                    raise AssertionError((label, degree, p, q, lhs_l, rhs_l, lhs_r, rhs_r))

        naive = naive_ungraded_matrix(degree, characteristic)
        if rank(naive, characteristic) != degree:
            raise AssertionError((label, degree, "naive rank"))

        degree_checks.append(
            {
                "degree": degree,
                "dim_E": degree + 1,
                "rank_resolution_d": rank_resolution,
                "dim_H_of_resolution": 1,
                "rank_dual_d": rank_dual,
                "dim_H_of_dual": 1,
                "mu_kills_resolution_image": True,
                "theta_kills_dual_image": True,
                "theta_is_right_Ae_linear_on_L_and_R": True,
                "naive_ungraded_rank": degree,
            }
        )

    plus_relation_on_one = 0 if characteristic == 2 else 2
    return {
        "field": label,
        "characteristic": characteristic,
        "relation_RL": "RL=LR" if characteristic == 2 else "RL=-LR",
        "valid_resolution_relation": "L-R (which equals L+R in characteristic 2)",
        "invalid_plus_relation_value_on_1": plus_relation_on_one,
        "checks": degree_checks,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-degree", type=int, default=8)
    args = parser.parse_args()
    if args.max_degree < 0:
        raise SystemExit("max-degree must be nonnegative")

    result = {
        "schema_version": "1.0",
        "object": "A=T_k(x), |x|=1, d=0",
        "graded_opposite_convention": "a *_op b=(-1)^(|a||b|)ba",
        "enveloping_generators": {"L": "x tensor 1", "R": "1 tensor x^op"},
        "resolution": "F=E u direct_sum E v, d(v)=(L-R)u",
        "dual": "Hom_E(F,E), d(u*)=-v*(L-R)",
        "cohomology_right_module": "E/(L-R)E isomorphic to A",
        "calabi_yau_dimension_under_paper_suspension": 0,
        "cases": [check_characteristic(0, args.max_degree), check_characteristic(2, args.max_degree)],
        "status": "pass",
    }
    print(json.dumps(result, ensure_ascii=False, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
