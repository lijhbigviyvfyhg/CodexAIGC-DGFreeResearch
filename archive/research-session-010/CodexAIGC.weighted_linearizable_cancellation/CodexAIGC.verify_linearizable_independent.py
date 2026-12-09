#!/usr/bin/env python3
"""Independent finite-window verifier for linearizable cancellation.

This implementation imports no primary code.  It uses immutable row-major
matrices, explicit coordinate multiplication, and row reduction.  It repeats
the same bounded F2 orbit and stabilization audit and compares only the final
canonical mathematical-payload hash with the primary certificate.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter
from dataclasses import dataclass
from pathlib import Path


HERE = Path(__file__).resolve().parent
OUTPUT = HERE / "CodexAIGC.linearizable_independent_certificate.json"
PRIMARY_OUTPUT = HERE / "CodexAIGC.linearizable_primary_certificate.json"
WEIGHTS = (4, 5, 6)
BOUND = 2


@dataclass(frozen=True, order=True)
class Matrix:
    rows: int
    columns: int
    entries: tuple[int, ...]

    def __post_init__(self) -> None:
        assert len(self.entries) == self.rows * self.columns
        assert all(value in (0, 1) for value in self.entries)

    def at(self, row: int, column: int) -> int:
        return self.entries[row * self.columns + column]


def matrices(rows: int, columns: int) -> tuple[Matrix, ...]:
    return tuple(
        Matrix(rows, columns, entries)
        for entries in itertools.product((0, 1), repeat=rows * columns)
    )


def product(left: Matrix, right: Matrix) -> Matrix:
    assert left.columns == right.rows
    entries = tuple(
        sum(left.at(i, k) * right.at(k, j) for k in range(left.columns)) % 2
        for i in range(left.rows)
        for j in range(right.columns)
    )
    return Matrix(left.rows, right.columns, entries)


def zero(rows: int, columns: int) -> Matrix:
    return Matrix(rows, columns, (0,) * (rows * columns))


def identity(dimension: int) -> Matrix:
    return Matrix(
        dimension,
        dimension,
        tuple(1 if i == j else 0 for i in range(dimension) for j in range(dimension)),
    )


def rank(matrix: Matrix) -> int:
    rows = [
        [matrix.at(i, j) for j in range(matrix.columns)]
        for i in range(matrix.rows)
    ]
    pivot_row = 0
    for column in range(matrix.columns):
        candidate = next(
            (i for i in range(pivot_row, matrix.rows) if rows[i][column]),
            None,
        )
        if candidate is None:
            continue
        rows[pivot_row], rows[candidate] = rows[candidate], rows[pivot_row]
        for i in range(matrix.rows):
            if i != pivot_row and rows[i][column]:
                rows[i] = [x ^ y for x, y in zip(rows[i], rows[pivot_row])]
        pivot_row += 1
    return pivot_row


def general_linear(dimension: int) -> tuple[Matrix, ...]:
    return tuple(matrix for matrix in matrices(dimension, dimension) if rank(matrix) == dimension)


GL = {dimension: general_linear(dimension) for dimension in range(BOUND + 1)}


def inverse(matrix: Matrix) -> Matrix:
    target = identity(matrix.rows)
    choices = [
        candidate
        for candidate in GL[matrix.rows]
        if product(matrix, candidate) == target and product(candidate, matrix) == target
    ]
    assert len(choices) == 1
    return choices[0]


INV = {
    dimension: {matrix: inverse(matrix) for matrix in GL[dimension]}
    for dimension in range(BOUND + 1)
}


State = tuple[Matrix, Matrix]


def valid(state: State) -> bool:
    first, second = state
    return product(second, first) == zero(second.rows, first.columns)


def invariant(profile: tuple[int, int, int], state: State) -> tuple[int, int, int, int, int]:
    a, b, c = profile
    first_rank = rank(state[0])
    second_rank = rank(state[1])
    assert first_rank + second_rank <= b
    return (a - first_rank, b - first_rank - second_rank, c - second_rank, first_rank, second_rank)


def conjugate(state: State, basis: tuple[Matrix, Matrix, Matrix]) -> State:
    p4, p5, p6 = basis
    first = product(product(p5, state[0]), INV[p4.rows][p4])
    second = product(product(p6, state[1]), INV[p5.rows][p5])
    return first, second


def block_diagonal(left: Matrix, right: Matrix) -> Matrix:
    result_rows = left.rows + right.rows
    result_columns = left.columns + right.columns
    entries = []
    for i in range(result_rows):
        for j in range(result_columns):
            if i < left.rows and j < left.columns:
                entries.append(left.at(i, j))
            elif i >= left.rows and j >= left.columns:
                entries.append(right.at(i - left.rows, j - left.columns))
            else:
                entries.append(0)
    return Matrix(result_rows, result_columns, tuple(entries))


def sum_state(left: State, right: State) -> State:
    return block_diagonal(left[0], right[0]), block_diagonal(left[1], right[1])


def key(profile: tuple[int, int, int]) -> str:
    return "(" + ",".join(str(value) for value in profile) + ")"


def size_histogram(values: list[int]) -> dict[str, int]:
    return {str(size): count for size, count in sorted(Counter(values).items())}


def classify(profile: tuple[int, int, int]) -> dict[str, object]:
    a, b, c = profile
    states = [
        (first, second)
        for first in matrices(b, a)
        for second in matrices(c, b)
        if valid((first, second))
    ]
    bases = tuple(itertools.product(GL[a], GL[b], GL[c]))
    unvisited = set(states)
    representatives: list[State] = []
    orbit_sizes: list[int] = []
    orbit_number: dict[State, int] = {}
    while unvisited:
        seed = min(unvisited)
        orbit = {conjugate(seed, basis) for basis in bases}
        assert orbit <= set(states)
        number = len(representatives)
        representatives.append(min(orbit))
        orbit_sizes.append(len(orbit))
        for member in orbit:
            assert member not in orbit_number
            orbit_number[member] = number
        unvisited -= orbit

    invariants = [invariant(profile, representative) for representative in representatives]
    assert len(invariants) == len(set(invariants))
    assert set(invariants) == {invariant(profile, state) for state in states}
    assert all(
        invariant(profile, state) == invariants[orbit_number[state]]
        for state in states
    )
    return {
        "profile": profile,
        "raw_candidates": 2 ** (a * b + b * c),
        "square_zero_states": len(states),
        "group_order": len(bases),
        "orbits": len(representatives),
        "signatures": len(set(invariants)),
        "orbit_size_histogram": size_histogram(orbit_sizes),
        "representatives": representatives,
        "orbit_number": orbit_number,
    }


def build_payload() -> dict[str, object]:
    profiles = tuple(itertools.product(range(BOUND + 1), repeat=3))
    data = {profile: classify(profile) for profile in profiles}
    maps_checked = 0
    evaluations = 0
    collision_count = 0

    for source_profile in profiles:
        for fixed_profile in profiles:
            if fixed_profile == (0, 0, 0):
                continue
            target_profile = tuple(x + y for x, y in zip(source_profile, fixed_profile))
            if max(target_profile) > BOUND:
                continue
            for fixed in data[fixed_profile]["representatives"]:
                maps_checked += 1
                fibers: dict[int, int] = {}
                for source_number, source in enumerate(data[source_profile]["representatives"]):
                    target_state = sum_state(source, fixed)
                    target_number = data[target_profile]["orbit_number"][target_state]
                    evaluations += 1
                    if target_number in fibers:
                        collision_count += 1
                    else:
                        fibers[target_number] = source_number

    profiles_payload = {
        key(profile): {
            "raw_candidates": data[profile]["raw_candidates"],
            "square_zero_states": data[profile]["square_zero_states"],
            "group_order": data[profile]["group_order"],
            "orbits": data[profile]["orbits"],
            "signatures": data[profile]["signatures"],
            "orbit_size_histogram": data[profile]["orbit_size_histogram"],
        }
        for profile in profiles
    }
    assert collision_count == 0
    return {
        "scope": {
            "field": "F2",
            "weights": list(WEIGHTS),
            "dimension_bound_each_weight": BOUND,
            "profiles_exhausted": len(profiles),
            "raw_differentials_exhausted_per_profile": True,
            "complete_base_change_groups_used": True,
            "logical_limit": "Finite regression only; the arbitrary-field theorem is proved separately.",
        },
        "profiles": profiles_payload,
        "totals": {
            "raw_candidates": sum(record["raw_candidates"] for record in data.values()),
            "square_zero_states": sum(record["square_zero_states"] for record in data.values()),
            "orbits": sum(record["orbits"] for record in data.values()),
        },
        "cancellation": {
            "stabilization_maps": maps_checked,
            "source_class_evaluations": evaluations,
            "collisions": collision_count,
        },
    }


def payload_hash(payload: dict[str, object]) -> str:
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(canonical).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()

    payload = build_payload()
    digest = payload_hash(payload)
    primary = json.loads(PRIMARY_OUTPUT.read_text(encoding="utf-8"))
    assert primary["mathematical_payload_sha256"] == digest
    result = {
        "status": "PASS",
        "implementation": "independent immutable row-major matrices; coordinate multiplication and RREF",
        "imports_primary_code": False,
        "matches_primary_mathematical_payload": True,
        "mathematical_payload_sha256": digest,
        "mathematical_payload": payload,
    }
    text = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.check_only:
        assert OUTPUT.read_text(encoding="utf-8") == text
    else:
        OUTPUT.write_text(text, encoding="utf-8")
    print("PASS independent", payload["totals"], payload["cancellation"], digest)


if __name__ == "__main__":
    main()
