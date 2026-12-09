#!/usr/bin/env python3
"""Primary finite-window regression for the linearizable cancellation theorem.

The theorem itself is proved on paper for arbitrary fields and finite positive
profiles.  This script makes only the following bounded claim: over F2, for
complexes in weights 4, 5, 6 with each chain-group dimension at most 2, it
enumerates every differential, every complete graded base-change orbit, and
every stabilization map whose total dimensions remain in the same box.

Implementation: bit-packed column matrices and exhaustive GL actions.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter
from pathlib import Path


HERE = Path(__file__).resolve().parent
OUTPUT = HERE / "CodexAIGC.linearizable_primary_certificate.json"
DEGREES = (4, 5, 6)
DIMENSION_BOUND = 2


def gf2_rank(columns: tuple[int, ...], rows: int) -> int:
    vectors = list(columns)
    rank = 0
    for pivot in range(rows):
        candidate = next(
            (j for j in range(rank, len(vectors)) if (vectors[j] >> pivot) & 1),
            None,
        )
        if candidate is None:
            continue
        vectors[rank], vectors[candidate] = vectors[candidate], vectors[rank]
        for j in range(len(vectors)):
            if j != rank and ((vectors[j] >> pivot) & 1):
                vectors[j] ^= vectors[rank]
        rank += 1
    return rank


def all_matrices(rows: int, columns: int) -> tuple[tuple[int, ...], ...]:
    return tuple(itertools.product(range(1 << rows), repeat=columns))


def gl_matrices(dimension: int) -> tuple[tuple[int, ...], ...]:
    return tuple(
        matrix
        for matrix in all_matrices(dimension, dimension)
        if gf2_rank(matrix, dimension) == dimension
    )


GL = {dimension: gl_matrices(dimension) for dimension in range(DIMENSION_BOUND + 1)}


def apply_matrix(matrix: tuple[int, ...], vector: int) -> int:
    answer = 0
    for column, image in enumerate(matrix):
        if (vector >> column) & 1:
            answer ^= image
    return answer


def compose(
    outer: tuple[int, ...], inner: tuple[int, ...]
) -> tuple[int, ...]:
    return tuple(apply_matrix(outer, column) for column in inner)


def identity(dimension: int) -> tuple[int, ...]:
    return tuple(1 << j for j in range(dimension))


def inverse(matrix: tuple[int, ...], dimension: int) -> tuple[int, ...]:
    target = identity(dimension)
    matches = [
        candidate
        for candidate in GL[dimension]
        if compose(matrix, candidate) == target and compose(candidate, matrix) == target
    ]
    assert len(matches) == 1
    return matches[0]


INVERSES = {
    dimension: {matrix: inverse(matrix, dimension) for matrix in GL[dimension]}
    for dimension in range(DIMENSION_BOUND + 1)
}


def square_zero(state: tuple[tuple[int, ...], tuple[int, ...]]) -> bool:
    first, second = state
    return all(column == 0 for column in compose(second, first))


def signature(
    profile: tuple[int, int, int],
    state: tuple[tuple[int, ...], tuple[int, ...]],
) -> tuple[int, int, int, int, int]:
    a, b, c = profile
    first, second = state
    r4 = gf2_rank(first, b)
    r5 = gf2_rank(second, c)
    assert r4 + r5 <= b
    return (a - r4, b - r4 - r5, c - r5, r4, r5)


def transform(
    state: tuple[tuple[int, ...], tuple[int, ...]],
    change: tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]],
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    first, second = state
    p4, p5, p6 = change
    first_new = compose(p5, compose(first, INVERSES[len(p4)][p4]))
    second_new = compose(p6, compose(second, INVERSES[len(p5)][p5]))
    return first_new, second_new


def direct_sum_matrix(
    left: tuple[int, ...], left_rows: int,
    right: tuple[int, ...], right_rows: int,
) -> tuple[int, ...]:
    return tuple(left) + tuple(column << left_rows for column in right)


def direct_sum_state(
    left_profile: tuple[int, int, int],
    left: tuple[tuple[int, ...], tuple[int, ...]],
    right_profile: tuple[int, int, int],
    right: tuple[tuple[int, ...], tuple[int, ...]],
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    la, lb, lc = left_profile
    ra, rb, rc = right_profile
    first = direct_sum_matrix(left[0], lb, right[0], rb)
    second = direct_sum_matrix(left[1], lc, right[1], rc)
    assert len(first) == la + ra
    assert len(second) == lb + rb
    return first, second


def profile_key(profile: tuple[int, int, int]) -> str:
    return "(" + ",".join(map(str, profile)) + ")"


def histogram(values: list[int]) -> dict[str, int]:
    return {str(key): count for key, count in sorted(Counter(values).items())}


def census(profile: tuple[int, int, int]) -> dict[str, object]:
    a, b, c = profile
    states = [
        (first, second)
        for first in all_matrices(b, a)
        for second in all_matrices(c, b)
        if square_zero((first, second))
    ]
    changes = tuple(itertools.product(GL[a], GL[b], GL[c]))
    remaining = set(states)
    orbits: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
    orbit_sizes: list[int] = []
    orbit_of: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {}
    representatives: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
    while remaining:
        seed = min(remaining)
        orbit = {transform(seed, change) for change in changes}
        assert orbit <= set(states)
        index = len(orbits)
        representative = min(orbit)
        representatives.append(representative)
        orbits.append(representative)
        orbit_sizes.append(len(orbit))
        for member in orbit:
            assert member not in orbit_of
            orbit_of[member] = index
        remaining.difference_update(orbit)

    orbit_signatures = [signature(profile, representative) for representative in representatives]
    assert len(set(orbit_signatures)) == len(orbit_signatures)
    assert {signature(profile, state) for state in states} == set(orbit_signatures)
    for state in states:
        assert signature(profile, state) == orbit_signatures[orbit_of[state]]

    return {
        "profile": profile,
        "raw_candidates": 1 << (a * b + b * c),
        "square_zero_states": len(states),
        "group_order": len(changes),
        "orbits": len(orbits),
        "signatures": len(set(orbit_signatures)),
        "orbit_size_histogram": histogram(orbit_sizes),
        "representatives": representatives,
        "orbit_of": orbit_of,
    }


def mathematical_payload() -> dict[str, object]:
    profiles = tuple(itertools.product(range(DIMENSION_BOUND + 1), repeat=3))
    censuses = {profile: census(profile) for profile in profiles}
    stabilization_maps = 0
    source_class_evaluations = 0
    collisions: list[dict[str, object]] = []

    for left_profile in profiles:
        left_data = censuses[left_profile]
        for common_profile in profiles:
            if common_profile == (0, 0, 0):
                continue
            target = tuple(x + y for x, y in zip(left_profile, common_profile))
            if any(value > DIMENSION_BOUND for value in target):
                continue
            target_data = censuses[target]
            for common in censuses[common_profile]["representatives"]:
                stabilization_maps += 1
                images: dict[int, int] = {}
                for left_index, left in enumerate(left_data["representatives"]):
                    summed = direct_sum_state(left_profile, left, common_profile, common)
                    target_index = target_data["orbit_of"][summed]
                    source_class_evaluations += 1
                    if target_index in images:
                        collisions.append({
                            "left_profile": left_profile,
                            "common_profile": common_profile,
                            "target_profile": target,
                            "common_state": common,
                            "first_source_orbit": images[target_index],
                            "second_source_orbit": left_index,
                            "target_orbit": target_index,
                        })
                    else:
                        images[target_index] = left_index

    profile_records = {}
    for profile in profiles:
        data = censuses[profile]
        profile_records[profile_key(profile)] = {
            "raw_candidates": data["raw_candidates"],
            "square_zero_states": data["square_zero_states"],
            "group_order": data["group_order"],
            "orbits": data["orbits"],
            "signatures": data["signatures"],
            "orbit_size_histogram": data["orbit_size_histogram"],
        }

    assert not collisions
    return {
        "scope": {
            "field": "F2",
            "weights": list(DEGREES),
            "dimension_bound_each_weight": DIMENSION_BOUND,
            "profiles_exhausted": len(profiles),
            "raw_differentials_exhausted_per_profile": True,
            "complete_base_change_groups_used": True,
            "logical_limit": "Finite regression only; the arbitrary-field theorem is proved separately.",
        },
        "profiles": profile_records,
        "totals": {
            "raw_candidates": sum(data["raw_candidates"] for data in censuses.values()),
            "square_zero_states": sum(data["square_zero_states"] for data in censuses.values()),
            "orbits": sum(data["orbits"] for data in censuses.values()),
        },
        "cancellation": {
            "stabilization_maps": stabilization_maps,
            "source_class_evaluations": source_class_evaluations,
            "collisions": len(collisions),
        },
    }


def canonical_hash(payload: dict[str, object]) -> str:
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(encoded).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()

    payload = mathematical_payload()
    result = {
        "status": "PASS",
        "implementation": "bit-packed column matrices; exhaustive complete GL orbit action",
        "mathematical_payload_sha256": canonical_hash(payload),
        "mathematical_payload": payload,
    }
    text = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.check_only:
        assert OUTPUT.read_text(encoding="utf-8") == text
    else:
        OUTPUT.write_text(text, encoding="utf-8")
    print(
        "PASS primary",
        payload["totals"],
        payload["cancellation"],
        result["mathematical_payload_sha256"],
    )


if __name__ == "__main__":
    main()
