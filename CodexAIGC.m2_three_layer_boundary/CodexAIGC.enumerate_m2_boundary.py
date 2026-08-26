#!/usr/bin/env python3
"""Exact F2 enumeration for the m=2 three-layer DG boundary.

This is the primary implementation.  It deliberately checks the displayed
coordinate equations against a literal free-word differential before taking
orbits under the full one-dimensional triangular automorphism group.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path
from typing import Dict, FrozenSet, Iterable, List, Sequence, Tuple


HERE = Path(__file__).resolve().parent
RESULT_PATH = HERE / "CodexAIGC.m2_boundary_results.json"

Word = Tuple[str, ...]
Poly = FrozenSet[Word]
StableState = Tuple[int, int, int, int]  # l, q, a, b
CornerState = Tuple[int, int, int, int, int]  # c, l, q, a, b


def xor_polys(*polys: Iterable[Word]) -> Poly:
    answer: set[Word] = set()
    for poly in polys:
        for word in poly:
            if word in answer:
                answer.remove(word)
            else:
                answer.add(word)
    return frozenset(answer)


def mul(left: Poly, right: Poly) -> Poly:
    return xor_polys(
        *(frozenset({u + v}) for u in left for v in right)
    )


def monomial(*letters: str) -> Poly:
    return frozenset({tuple(letters)})


def derivative_word(word: Word, differential: Dict[str, Poly]) -> Poly:
    """Leibniz differential over F2; all Koszul signs equal +1."""
    answer: Poly = frozenset()
    for index, letter in enumerate(word):
        prefix = frozenset({word[:index]})
        suffix = frozenset({word[index + 1 :]})
        answer = xor_polys(answer, mul(mul(prefix, differential[letter]), suffix))
    return answer


def derivative(poly: Poly, differential: Dict[str, Poly]) -> Poly:
    return xor_polys(*(derivative_word(word, differential) for word in poly))


def stable_differential(state: StableState, n: int) -> Dict[str, Poly]:
    l, q, a, b = state
    return {
        "x": frozenset(),
        "z": xor_polys(
            monomial("y") if l else frozenset(),
            monomial(*("x" * n)) if q else frozenset(),
        ),
        "y": xor_polys(
            monomial("x", "z") if a else frozenset(),
            monomial("z", "x") if b else frozenset(),
        ),
    }


def corner_differential(state: CornerState) -> Dict[str, Poly]:
    c, l, q, a, b = state
    return {
        "x": monomial("z") if c else frozenset(),
        "z": xor_polys(
            monomial("y") if l else frozenset(),
            monomial("x", "x") if q else frozenset(),
        ),
        "y": xor_polys(
            monomial("x", "z") if a else frozenset(),
            monomial("z", "x") if b else frozenset(),
        ),
    }


def square_zero(differential: Dict[str, Poly]) -> bool:
    return all(not derivative(differential[g], differential) for g in "xzy")


def stable_equations(state: StableState) -> bool:
    l, q, a, b = state
    return (a * l == 0 and b * l == 0 and q * (a ^ b) == 0)


def corner_equations(state: CornerState) -> bool:
    c, l, q, a, b = state
    return all(
        value == 0
        for value in (
            l * c,
            q * c,
            (a * l) ^ (c * q),
            (b * l) ^ (c * q),
            c * (a ^ b),
            a * l,
            b * l,
            q * (a ^ b),
        )
    )


def stable_action(state: StableState, h: int) -> StableState:
    l, q, a, b = state
    return (l, q ^ (h * l), a, b)


def corner_action(state: CornerState, h: int) -> CornerState:
    c, l, q, a, b = state
    return (c, l, q ^ (h * l), a ^ (h * c), b ^ (h * c))


def stable_homology_signature(state: StableState) -> Tuple[int, ...]:
    l, q, a, b = state
    if l:
        return (0, 1, 1, 0, 0, 0, 0, 0)
    return (0, 0, 1, 1, 1, q, a, b)


def corner_homology_signature(state: CornerState) -> Tuple[int, ...]:
    c, l, q, a, b = state
    if l:
        return (0, 1, 1, 0, 0, 0, 0, 0)
    if c:
        return (1, 0, 0, 0, 1, 0, 0, 0)
    return (0, 0, 1, 1, 1, q, a, b)


def signature_partition(states: Sequence[Tuple[int, ...]], signature) -> List[List[Tuple[int, ...]]]:
    buckets: Dict[Tuple[int, ...], List[Tuple[int, ...]]] = {}
    for state in states:
        buckets.setdefault(signature(state), []).append(state)
    return sorted((sorted(bucket) for bucket in buckets.values()), key=lambda bucket: bucket[0])


def orbit_partition(states: Sequence[Tuple[int, ...]], action) -> List[List[Tuple[int, ...]]]:
    remaining = set(states)
    orbits: List[List[Tuple[int, ...]]] = []
    while remaining:
        seed = min(remaining)
        orbit = sorted({action(seed, h) for h in (0, 1)})
        assert all(item in remaining for item in orbit)
        for item in orbit:
            remaining.remove(item)
        orbits.append(orbit)
    return sorted(orbits, key=lambda orbit: orbit[0])


def factor_partition_exists(differential: Dict[str, Poly]) -> bool:
    letters = ("x", "z", "y")
    for mask in range(1, 1 << (len(letters) - 1)):
        left = {letters[i] for i in range(len(letters)) if (mask >> i) & 1}
        right = set(letters) - left
        if not left or not right:
            continue
        okay = True
        for generator in letters:
            own = left if generator in left else right
            for word in differential[generator]:
                if not set(word).issubset(own):
                    okay = False
                    break
            if not okay:
                break
        if okay:
            return True
    return False


def format_poly(poly: Poly) -> str:
    if not poly:
        return "0"
    return "+".join("".join(word) for word in sorted(poly))


def orbit_record(orbit, differential_builder, labels: Sequence[str], n: int | None = None):
    representative = orbit[0]
    differential = differential_builder(representative) if n is None else differential_builder(representative, n)
    decomposable = any(
        factor_partition_exists(differential_builder(state) if n is None else differential_builder(state, n))
        for state in orbit
    )
    return {
        "representative": dict(zip(labels, representative)),
        "members": [dict(zip(labels, state)) for state in orbit],
        "orbit_size": len(orbit),
        "stabilizer_size_in_H_F2": 2 // len(orbit),
        "differential": {g: format_poly(differential[g]) for g in "xzy"},
        "decomposable_in_profile_111": decomposable,
    }


def canonical_payload() -> dict:
    stable_all = list(itertools.product((0, 1), repeat=4))
    stable_valid_by_n = {}
    for n in range(3, 9):
        literal = [state for state in stable_all if square_zero(stable_differential(state, n))]
        formula = [state for state in stable_all if stable_equations(state)]
        assert literal == formula
        stable_valid_by_n[str(n)] = [list(state) for state in literal]

    stable_valid = [tuple(state) for state in stable_valid_by_n["3"]]
    stable_orbits = orbit_partition(stable_valid, stable_action)
    assert len(stable_valid) == 8
    assert len(stable_orbits) == 7
    assert stable_orbits == signature_partition(stable_valid, stable_homology_signature)
    assert all(
        stable_action(state, h) in stable_valid
        for state in stable_valid
        for h in (0, 1)
    )

    corner_all = list(itertools.product((0, 1), repeat=5))
    corner_literal = [state for state in corner_all if square_zero(corner_differential(state))]
    corner_formula = [state for state in corner_all if corner_equations(state)]
    assert corner_literal == corner_formula
    corner_orbits = orbit_partition(corner_literal, corner_action)
    assert len(corner_literal) == 10
    assert len(corner_orbits) == 8
    assert corner_orbits == signature_partition(corner_literal, corner_homology_signature)
    assert all(
        corner_action(state, h) in corner_literal
        for state in corner_literal
        for h in (0, 1)
    )

    stable_records = [
        orbit_record(orbit, stable_differential, ("l", "q", "a", "b"), n=3)
        for orbit in stable_orbits
    ]
    corner_records = [
        orbit_record(orbit, corner_differential, ("c", "l", "q", "a", "b"))
        for orbit in corner_orbits
    ]

    return {
        "schema": "CodexAIGC.m2-three-layer-boundary.results.v1",
        "field": "F2",
        "profile": {"dim_X": 1, "dim_Z": 1, "dim_Y": 1},
        "stable_n_ge_3": {
            "tested_literal_n_values": list(range(3, 9)),
            "raw_parameter_points": 16,
            "square_zero_points": len(stable_valid),
            "strict_orbits": len(stable_orbits),
            "atomic_orbits": sum(not row["decomposable_in_profile_111"] for row in stable_records),
            "decomposable_orbits": sum(row["decomposable_in_profile_111"] for row in stable_records),
            "formula_literal_agreement": True,
            "strict_orbits_equal_homology_reduced_invariant_partition": True,
            "valid_state_lists_are_n_independent_for_tested_n": len({json.dumps(v) for v in stable_valid_by_n.values()}) == 1,
            "orbits": stable_records,
        },
        "corner_n_eq_2": {
            "raw_parameter_points": 32,
            "square_zero_points": len(corner_literal),
            "strict_orbits": len(corner_orbits),
            "atomic_orbits": sum(not row["decomposable_in_profile_111"] for row in corner_records),
            "decomposable_orbits": sum(row["decomposable_in_profile_111"] for row in corner_records),
            "formula_literal_agreement": True,
            "strict_orbits_equal_homology_reduced_invariant_partition": True,
            "orbits": corner_records,
        },
        "finite_computation_boundary": "The finite calculation verifies only F2 profile (1,1,1); it is not a proof of the arbitrary-field equations.",
    }


def payload_sha256(payload: dict) -> str:
    encoded = json.dumps(payload, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def rendered_document() -> dict:
    payload = canonical_payload()
    return {
        "payload_sha256": payload_sha256(payload),
        "payload": payload,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    document = rendered_document()
    rendered = json.dumps(document, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    if args.check_only:
        assert RESULT_PATH.read_text(encoding="utf-8") == rendered
    else:
        RESULT_PATH.write_text(rendered, encoding="utf-8")
    p = document["payload"]
    print(
        "PASS primary m=2 boundary: "
        f"n>=3 {p['stable_n_ge_3']['square_zero_points']} points/"
        f"{p['stable_n_ge_3']['strict_orbits']} orbits; "
        f"n=2 {p['corner_n_eq_2']['square_zero_points']} points/"
        f"{p['corner_n_eq_2']['strict_orbits']} orbits; "
        f"payload {document['payload_sha256']}"
    )


if __name__ == "__main__":
    main()
