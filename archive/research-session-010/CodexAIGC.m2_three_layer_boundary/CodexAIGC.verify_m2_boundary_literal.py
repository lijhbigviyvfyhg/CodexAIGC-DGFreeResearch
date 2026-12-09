#!/usr/bin/env python3
"""Independent literal-word verifier for the F2 m=2 boundary package.

This file does not import the primary enumerator and does not use its closed
coordinate action formulas.  Equivalence is detected by evaluating the chain
map identity for the two literal substitutions y |-> y + h*x^n.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
import hashlib
import itertools
import json
from pathlib import Path
from typing import Dict, Iterable, List, Tuple


HERE = Path(__file__).resolve().parent
CERTIFICATE_PATH = HERE / "CodexAIGC.m2_boundary_literal_certificate.json"
Poly = Dict[str, int]


def normalized(terms: Iterable[str]) -> Poly:
    out: Poly = {}
    for word in terms:
        out[word] = out.get(word, 0) ^ 1
        if not out[word]:
            del out[word]
    return out


def plus(*polys: Poly) -> Poly:
    return normalized(word for poly in polys for word in poly)


def times(left: Poly, right: Poly) -> Poly:
    return normalized(u + v for u in left for v in right)


def atom(word: str) -> Poly:
    return {word: 1}


ZERO: Poly = {}
ONE: Poly = {"": 1}


def d_word(word: str, table: Dict[str, Poly]) -> Poly:
    total: Poly = {}
    # Coefficients are F2, so the Koszul sign disappears after reduction.
    for i, letter in enumerate(word):
        total = plus(total, times(times(atom(word[:i]), table[letter]), atom(word[i + 1 :])))
    return total


def d_poly(poly: Poly, table: Dict[str, Poly]) -> Poly:
    return plus(*(d_word(word, table) for word in poly))


def stable_table(state: Tuple[int, ...], n: int) -> Dict[str, Poly]:
    l, q, a, b = state
    return {
        "x": {},
        "z": normalized((["y"] if l else []) + (["x" * n] if q else [])),
        "y": normalized((["xz"] if a else []) + (["zx"] if b else [])),
    }


def corner_table(state: Tuple[int, ...]) -> Dict[str, Poly]:
    c, l, q, a, b = state
    return {
        "x": atom("z") if c else {},
        "z": normalized((["y"] if l else []) + (["xx"] if q else [])),
        "y": normalized((["xz"] if a else []) + (["zx"] if b else [])),
    }


def square_zero(table: Dict[str, Poly]) -> bool:
    return all(d_poly(table[g], table) == ZERO for g in "xzy")


def substitute_word(word: str, images: Dict[str, Poly]) -> Poly:
    answer = ONE
    for letter in word:
        answer = times(answer, images[letter])
    return answer


def substitute(poly: Poly, images: Dict[str, Poly]) -> Poly:
    return plus(*(substitute_word(word, images) for word in poly))


def triangular_images(n: int, h: int) -> Dict[str, Poly]:
    return {
        "x": atom("x"),
        "z": atom("z"),
        "y": plus(atom("y"), atom("x" * n) if h else ZERO),
    }


def is_chain_map(source: Dict[str, Poly], target: Dict[str, Poly], n: int, h: int) -> bool:
    images = triangular_images(n, h)
    for generator in "xzy":
        left = d_poly(images[generator], target)
        right = substitute(source[generator], images)
        if left != right:
            return False
    return True


def components(states: List[Tuple[int, ...]], table_builder, n: int) -> List[List[Tuple[int, ...]]]:
    adjacency = defaultdict(set)
    for source in states:
        for target in states:
            source_table = table_builder(source, n) if table_builder is stable_table else table_builder(source)
            target_table = table_builder(target, n) if table_builder is stable_table else table_builder(target)
            if any(is_chain_map(source_table, target_table, n, h) for h in (0, 1)):
                adjacency[source].add(target)
                adjacency[target].add(source)
    unseen = set(states)
    answer: List[List[Tuple[int, ...]]] = []
    while unseen:
        seed = min(unseen)
        stack = [seed]
        component = set()
        while stack:
            item = stack.pop()
            if item in component:
                continue
            component.add(item)
            stack.extend(adjacency[item] - component)
        unseen -= component
        answer.append(sorted(component))
    return sorted(answer, key=lambda c: c[0])


def has_literal_two_block_factorization(table: Dict[str, Poly]) -> bool:
    """Test generator partitions; valid here because every weight space is 1D."""
    letters = ("x", "z", "y")
    # Keep x in the first block to avoid checking a partition twice.
    for other_mask in range(4):
        first = {"x"}
        if other_mask & 1:
            first.add("z")
        if other_mask & 2:
            first.add("y")
        second = set(letters) - first
        if not second:
            continue
        if all(
            all(set(word).issubset(first if generator in first else second) for word in table[generator])
            for generator in letters
        ):
            return True
    return False


def orbit_decomposability(partition, table_builder, n: int) -> List[bool]:
    answer = []
    for orbit in partition:
        answer.append(
            any(
                has_literal_two_block_factorization(
                    table_builder(state, n) if table_builder is stable_table else table_builder(state)
                )
                for state in orbit
            )
        )
    return answer


EXPECTED_STABLE = sorted(
    [
        [(0, 0, 0, 0)],
        [(0, 0, 0, 1)],
        [(0, 0, 1, 0)],
        [(0, 0, 1, 1)],
        [(0, 1, 0, 0)],
        [(0, 1, 1, 1)],
        [(1, 0, 0, 0), (1, 1, 0, 0)],
    ],
    key=lambda c: c[0],
)

EXPECTED_CORNER = sorted(
    [
        [(0, 0, 0, 0, 0)],
        [(0, 0, 0, 0, 1)],
        [(0, 0, 0, 1, 0)],
        [(0, 0, 0, 1, 1)],
        [(0, 0, 1, 0, 0)],
        [(0, 0, 1, 1, 1)],
        [(0, 1, 0, 0, 0), (0, 1, 1, 0, 0)],
        [(1, 0, 0, 0, 0), (1, 0, 0, 1, 1)],
    ],
    key=lambda c: c[0],
)


def witness_table(all_states, table_builder, n: int):
    rows = []
    for state in all_states:
        table = table_builder(state, n) if table_builder is stable_table else table_builder(state)
        d2 = {g: sorted(d_poly(table[g], table)) for g in "xzy"}
        rows.append({"state": list(state), "square_zero": all(not d2[g] for g in "xzy"), "d2": d2})
    return rows


def build_payload() -> dict:
    stable_all = list(itertools.product((0, 1), repeat=4))
    stable_signatures = {}
    for n in range(3, 11):
        valid = [state for state in stable_all if square_zero(stable_table(state, n))]
        partition = components(valid, stable_table, n)
        assert partition == EXPECTED_STABLE
        stable_signatures[str(n)] = [[list(state) for state in orbit] for orbit in partition]

    corner_all = list(itertools.product((0, 1), repeat=5))
    corner_valid = [state for state in corner_all if square_zero(corner_table(state))]
    corner_partition = components(corner_valid, corner_table, 2)
    assert corner_partition == EXPECTED_CORNER

    stable_decomposable = orbit_decomposability(EXPECTED_STABLE, stable_table, 3)
    corner_decomposable = orbit_decomposability(corner_partition, corner_table, 2)
    assert sum(stable_decomposable) == 3
    assert sum(corner_decomposable) == 4

    return {
        "schema": "CodexAIGC.m2-three-layer-boundary.literal-certificate.v1",
        "method": "literal noncommutative words; direct d^2; orbit edges from direct chain-map substitution",
        "does_not_import_primary": True,
        "stable_n_ge_3": {
            "tested_n_values": list(range(3, 11)),
            "square_zero_points": sum(len(orbit) for orbit in EXPECTED_STABLE),
            "strict_orbits": len(EXPECTED_STABLE),
            "atomic_orbits": len(EXPECTED_STABLE) - sum(stable_decomposable),
            "decomposable_orbits": sum(stable_decomposable),
            "orbit_decomposable_flags": stable_decomposable,
            "orbit_partitions": stable_signatures,
            "all_state_d2_witnesses_at_n3": witness_table(stable_all, stable_table, 3),
        },
        "corner_n_eq_2": {
            "square_zero_points": sum(len(orbit) for orbit in EXPECTED_CORNER),
            "strict_orbits": len(EXPECTED_CORNER),
            "atomic_orbits": len(EXPECTED_CORNER) - sum(corner_decomposable),
            "decomposable_orbits": sum(corner_decomposable),
            "orbit_decomposable_flags": corner_decomposable,
            "orbit_partition": [[list(state) for state in orbit] for orbit in corner_partition],
            "all_state_d2_witnesses": witness_table(corner_all, corner_table, 2),
        },
        "scope_boundary": "F2 and the one-dimensional profile only; no general theorem is inferred from this certificate.",
    }


def document() -> dict:
    payload = build_payload()
    encoded = json.dumps(payload, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return {"payload_sha256": hashlib.sha256(encoded).hexdigest(), "payload": payload}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    result = document()
    rendered = json.dumps(result, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    if args.check_only:
        assert CERTIFICATE_PATH.read_text(encoding="utf-8") == rendered
    else:
        CERTIFICATE_PATH.write_text(rendered, encoding="utf-8")
    print(
        "PASS independent literal m=2 boundary: "
        f"n>=3 {result['payload']['stable_n_ge_3']['strict_orbits']} orbits; "
        f"n=2 {result['payload']['corner_n_eq_2']['strict_orbits']} orbits; "
        f"payload {result['payload_sha256']}"
    )


if __name__ == "__main__":
    main()
