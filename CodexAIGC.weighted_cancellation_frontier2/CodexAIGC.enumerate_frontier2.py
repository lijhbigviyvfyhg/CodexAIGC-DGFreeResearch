#!/usr/bin/env python3
"""Exact F2 frontier enumeration for weights (m, 2m-1, 2m), m >= 3.

The finite certificate uses m=3, hence generator names X_3, Z_5, Y_6.
For a profile (a,b,c), every differential is

    dX = dY = 0,        dZ = L(Z) + q(Z) in Y + X tensor X.

The complete graded automorphism group is

    X -> P X,  Z -> Q Z,  Y -> R Y + H(Y),

with H: Y -> X tensor X.  Thus the orbit computation includes every
nonlinear triangular automorphism, not merely the linear quotient action.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter, defaultdict
from pathlib import Path


ROOT = Path(__file__).resolve().parent
OUTPUT = ROOT / "CodexAIGC.frontier2_results.json"


def bit_parity(n: int) -> int:
    return n.bit_count() & 1


def apply_matrix(matrix: tuple[int, ...], vector: int) -> int:
    out = 0
    for j, column in enumerate(matrix):
        if (vector >> j) & 1:
            out ^= column
    return out


def compose(left: tuple[int, ...], right: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(apply_matrix(left, column) for column in right)


def identity_matrix(n: int) -> tuple[int, ...]:
    return tuple(1 << i for i in range(n))


def rank_vectors(vectors: list[int]) -> int:
    pivots: dict[int, int] = {}
    for original in vectors:
        value = original
        while value:
            pivot = value.bit_length() - 1
            if pivot in pivots:
                value ^= pivots[pivot]
            else:
                pivots[pivot] = value
                break
    return len(pivots)


def span(vectors: list[int]) -> frozenset[int]:
    values = {0}
    for vector in vectors:
        values |= {value ^ vector for value in tuple(values)}
    return frozenset(values)


def gl(n: int) -> tuple[tuple[int, ...], ...]:
    if n == 0:
        return ((),)
    result = []
    for columns in itertools.product(range(1 << n), repeat=n):
        if rank_vectors(list(columns)) == n:
            result.append(tuple(columns))
    return tuple(result)


GL = {n: gl(n) for n in range(3)}
INVERSE: dict[tuple[int, tuple[int, ...]], tuple[int, ...]] = {}
for n, matrices in GL.items():
    ident = identity_matrix(n)
    for matrix in matrices:
        inverse = next(candidate for candidate in matrices
                       if compose(matrix, candidate) == ident
                       and compose(candidate, matrix) == ident)
        INVERSE[(n, matrix)] = inverse


def tensor_square_action(matrix: tuple[int, ...], word_vector: int) -> int:
    n = len(matrix)
    out = 0
    for position in range(n * n):
        if not ((word_vector >> position) & 1):
            continue
        i, j = divmod(position, n)
        left = matrix[i]
        right = matrix[j]
        for u in range(n):
            if not ((left >> u) & 1):
                continue
            for v in range(n):
                if (right >> v) & 1:
                    out ^= 1 << (u * n + v)
    return out


def decode_state(profile: tuple[int, int, int], state: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    a, b, c = profile
    width = c + a * a
    l_columns = []
    q_columns = []
    for j in range(b):
        image = (state >> (j * width)) & ((1 << width) - 1)
        l_columns.append(image & ((1 << c) - 1))
        q_columns.append(image >> c)
    return tuple(l_columns), tuple(q_columns)


def encode_state(profile: tuple[int, int, int], l_columns: tuple[int, ...], q_columns: tuple[int, ...]) -> int:
    a, b, c = profile
    width = c + a * a
    state = 0
    for j in range(b):
        state |= (l_columns[j] | (q_columns[j] << c)) << (j * width)
    return state


def h_maps(a: int, c: int):
    width = a * a
    for code in range(1 << (c * width)):
        yield tuple((code >> (j * width)) & ((1 << width) - 1) for j in range(c))


def automorphisms(profile: tuple[int, int, int]):
    a, b, c = profile
    for p in GL[a]:
        for q in GL[b]:
            for r in GL[c]:
                for h in h_maps(a, c):
                    yield p, q, r, h


def automorphism_order(profile: tuple[int, int, int]) -> int:
    a, b, c = profile
    return len(GL[a]) * len(GL[b]) * len(GL[c]) * (1 << (c * a * a))


def act(profile: tuple[int, int, int], state: int, automorphism) -> int:
    a, b, c = profile
    p, q, r, h = automorphism
    q_inverse = INVERSE[(b, q)]
    l_columns, quad_columns = decode_state(profile, state)
    new_l = []
    new_quad = []
    for new_z in range(b):
        old_combination = q_inverse[new_z]
        linear = 0
        quadratic = 0
        for old_z in range(b):
            if (old_combination >> old_z) & 1:
                linear ^= l_columns[old_z]
                quadratic ^= quad_columns[old_z]
        transformed_linear = apply_matrix(r, linear)
        transformed_quadratic = tensor_square_action(p, quadratic)
        transformed_quadratic ^= apply_matrix(h, linear)
        new_l.append(transformed_linear)
        new_quad.append(transformed_quadratic)
    return encode_state(profile, tuple(new_l), tuple(new_quad))


def all_profiles() -> tuple[tuple[int, int, int], ...]:
    profiles = [(a, b, c) for a in range(3) for b in range(3) for c in range(3)
                if 0 < a + b + c <= 5]
    return tuple(sorted(profiles, key=lambda p: (sum(p), p)))


PROFILES = all_profiles()


def classify(profile: tuple[int, int, int]):
    a, b, c = profile
    state_count = 1 << (b * (c + a * a))
    group = tuple(automorphisms(profile))
    assert len(group) == automorphism_order(profile)
    canonical = [-1] * state_count
    orbit_sizes: dict[int, int] = {}
    for state in range(state_count):
        if canonical[state] >= 0:
            continue
        orbit = {act(profile, state, element) for element in group}
        representative = min(orbit)
        for member in orbit:
            canonical[member] = representative
        orbit_sizes[representative] = len(orbit)
    assert all(value >= 0 for value in canonical)
    return {
        "state_count": state_count,
        "group_order": len(group),
        "canonical": canonical,
        "representatives": sorted(orbit_sizes),
        "orbit_sizes": orbit_sizes,
    }


def embed_bits(vector: int, old_dim: int, new_dim: int, offset: int) -> int:
    result = 0
    for i in range(old_dim):
        if (vector >> i) & 1:
            result |= 1 << (i + offset)
    return result


def embed_quadratic(vector: int, old_a: int, new_a: int, offset: int) -> int:
    result = 0
    for position in range(old_a * old_a):
        if not ((vector >> position) & 1):
            continue
        i, j = divmod(position, old_a)
        result |= 1 << ((i + offset) * new_a + (j + offset))
    return result


def block_sum(profile_left, state_left, profile_right, state_right):
    al, bl, cl = profile_left
    ar, br, cr = profile_right
    target = (al + ar, bl + br, cl + cr)
    lt, qt = decode_state(profile_left, state_left)
    lr, qr = decode_state(profile_right, state_right)
    l_columns = []
    q_columns = []
    for column in lt:
        l_columns.append(embed_bits(column, cl, cl + cr, 0))
    for column in lr:
        l_columns.append(embed_bits(column, cr, cl + cr, cl))
    for column in qt:
        q_columns.append(embed_quadratic(column, al, al + ar, 0))
    for column in qr:
        q_columns.append(embed_quadratic(column, ar, al + ar, al))
    return encode_state(target, tuple(l_columns), tuple(q_columns))


def profile_key(profile) -> str:
    return ",".join(map(str, profile))


def class_label(profile, representative) -> str:
    return f"{profile_key(profile)}:{representative}"


def splits(target, ordered=False):
    a, b, c = target
    result = []
    for left in itertools.product(*(range(value + 1) for value in target)):
        right = (a - left[0], b - left[1], c - left[2])
        if sum(left) == 0 or sum(right) == 0:
            continue
        if ordered or left <= right:
            result.append((left, right))
    return result


def kernel_vectors(columns: tuple[int, ...]) -> list[int]:
    domain = len(columns)
    return [v for v in range(1 << domain) if apply_matrix(columns, v) == 0]


def square_tensor(a: int, vector: int) -> int:
    out = 0
    for i in range(a):
        if not ((vector >> i) & 1):
            continue
        for j in range(a):
            if (vector >> j) & 1:
                out |= 1 << (i * a + j)
    return out


def diagonal_signature(profile, state):
    """Return (N,S_m,S_z,D,S_y), or None outside the diagonal family."""
    a, b, c = profile
    l_columns, q_columns = decode_state(profile, state)
    rank_l = rank_vectors(list(l_columns))
    kernel = kernel_vectors(l_columns)
    reduced_images = [apply_matrix(q_columns, vector) for vector in kernel]
    image_space = span(reduced_images)
    rank_q = (len(image_space)).bit_length() - 1
    found = False
    if rank_q == 0:
        found = True
    else:
        nonzero_x = list(range(1, 1 << a))
        for basis in itertools.combinations(nonzero_x, rank_q):
            if rank_vectors(list(basis)) != rank_q:
                continue
            if span([square_tensor(a, value) for value in basis]) == image_space:
                found = True
                break
    if not found:
        return None
    kernel_dim = b - rank_l
    return (rank_q, a - rank_q, kernel_dim - rank_q, rank_l, c - rank_l)


def compute():
    classifications = {profile: classify(profile) for profile in PROFILES}
    decompositions: dict[tuple[int, int, int], dict[int, set[tuple[str, str]]]] = {}
    atom_signatures: dict[tuple[tuple[int, int, int], int], set[tuple[str, ...]]] = {}

    for target in PROFILES:
        target_class = classifications[target]
        witnesses: dict[int, set[tuple[str, str]]] = defaultdict(set)
        for left, right in splits(target, ordered=False):
            left_class = classifications[left]
            right_class = classifications[right]
            for left_rep in left_class["representatives"]:
                for right_rep in right_class["representatives"]:
                    raw = block_sum(left, left_rep, right, right_rep)
                    target_rep = target_class["canonical"][raw]
                    labels = tuple(sorted((class_label(left, left_rep), class_label(right, right_rep))))
                    witnesses[target_rep].add(labels)
        decompositions[target] = witnesses
        for representative in target_class["representatives"]:
            key = (target, representative)
            if representative not in witnesses:
                atom_signatures[key] = {(class_label(target, representative),)}
                continue
            signatures = set()
            for left_label, right_label in witnesses[representative]:
                left_profile_text, left_rep_text = left_label.split(":")
                right_profile_text, right_rep_text = right_label.split(":")
                left_profile = tuple(map(int, left_profile_text.split(",")))
                right_profile = tuple(map(int, right_profile_text.split(",")))
                left_key = (left_profile, int(left_rep_text))
                right_key = (right_profile, int(right_rep_text))
                for sig_left in atom_signatures[left_key]:
                    for sig_right in atom_signatures[right_key]:
                        signatures.add(tuple(sorted(sig_left + sig_right)))
            atom_signatures[key] = signatures

    cancellation_maps = []
    cancellation_collisions = []
    source_evaluations = 0
    for target in PROFILES:
        for source, factor in splits(target, ordered=True):
            source_class = classifications[source]
            factor_class = classifications[factor]
            target_class = classifications[target]
            for factor_rep in factor_class["representatives"]:
                images: dict[int, list[int]] = defaultdict(list)
                mapping = []
                for source_rep in source_class["representatives"]:
                    raw = block_sum(source, source_rep, factor, factor_rep)
                    image = target_class["canonical"][raw]
                    images[image].append(source_rep)
                    mapping.append([source_rep, image])
                    source_evaluations += 1
                collisions = [[image, reps] for image, reps in sorted(images.items()) if len(reps) > 1]
                entry = {
                    "target": profile_key(target),
                    "source": profile_key(source),
                    "factor": profile_key(factor),
                    "factor_representative": factor_rep,
                    "source_class_count": len(source_class["representatives"]),
                    "mapping": mapping,
                    "injective": not collisions,
                }
                cancellation_maps.append(entry)
                if collisions:
                    cancellation_collisions.append({**entry, "collisions": collisions})

    profile_payload = {}
    diagonal_mismatches = []
    for profile in PROFILES:
        info = classifications[profile]
        reps = info["representatives"]
        signatures = {rep: diagonal_signature(profile, rep) for rep in reps}
        for rep in reps:
            signature = signatures[rep]
            for state, canonical in enumerate(info["canonical"]):
                if canonical == rep and diagonal_signature(profile, state) != signature:
                    diagonal_mismatches.append([profile_key(profile), rep, state])
        profile_payload[profile_key(profile)] = {
            "raw_square_zero_differentials": info["state_count"],
            "complete_triangular_group_order": info["group_order"],
            "strict_orbit_count": len(reps),
            "orbit_size_histogram": {str(k): v for k, v in sorted(Counter(info["orbit_sizes"].values()).items())},
            "representatives": reps,
            "orbit_sizes_in_representative_order": [info["orbit_sizes"][rep] for rep in reps],
            "decomposable_representatives": sorted(decompositions[profile]),
            "indecomposable_representatives": [rep for rep in reps if rep not in decompositions[profile]],
            "factorization_ambiguity_representatives": [rep for rep in reps if len(atom_signatures[(profile, rep)]) > 1],
            "diagonal_representatives": [rep for rep in reps if signatures[rep] is not None],
            "diagonal_signatures": {str(rep): list(sig) for rep, sig in signatures.items() if sig is not None},
        }

    payload = {
        "schema": "CodexAIGC.weighted-cancellation-frontier2.v1",
        "field": "F2",
        "finite_window": {
            "weights": [3, 5, 6],
            "profile_coordinates": ["dim_X3", "dim_Z5", "dim_Y6"],
            "profiles": "each coordinate 0..2, nonzero total dimension <=5",
            "profile_count": len(PROFILES),
            "all_differentials_square_zero": True,
            "automorphism_normal_form": "X->PX; Z->QZ; Y->RY+H(Y), H:Y->X tensor X",
        },
        "totals": {
            "raw_square_zero_differentials": sum(value["state_count"] for value in classifications.values()),
            "strict_orbits": sum(len(value["representatives"]) for value in classifications.values()),
            "decomposable_orbits": sum(len(decompositions[p]) for p in PROFILES),
            "factorization_ambiguity_orbits": sum(len(atom_signatures[(p, rep)]) > 1 for p in PROFILES for rep in classifications[p]["representatives"]),
            "stabilization_maps": len(cancellation_maps),
            "source_class_evaluations": source_evaluations,
            "cancellation_collisions": len(cancellation_collisions),
            "diagonal_signature_orbit_mismatches": len(diagonal_mismatches),
        },
        "profiles": profile_payload,
        "stabilization_maps": cancellation_maps,
        "cancellation_collisions": cancellation_collisions,
        "diagonal_signature_orbit_mismatches": diagonal_mismatches,
        "logic_boundary": [
            "The enumeration is exact only over F2 and only for the listed 25 finite profiles.",
            "The arbitrary-field generator-separated and three-layer theorems are proved on paper and are not inferred from zero finite collisions.",
            "All nonlinear triangular H:Y->X tensor X automorphisms are included in every orbit and stabilization map.",
        ],
    }
    hash_input = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    payload["mathematical_payload_sha256"] = hashlib.sha256(hash_input).hexdigest()
    return payload


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    payload = compute()
    rendered = json.dumps(payload, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    if args.check_only:
        if not OUTPUT.exists():
            raise SystemExit(f"missing frozen output: {OUTPUT}")
        if OUTPUT.read_text(encoding="utf-8") != rendered:
            raise SystemExit("FAIL: frozen primary JSON differs from exact recomputation")
    else:
        OUTPUT.write_text(rendered, encoding="utf-8", newline="\n")
    totals = payload["totals"]
    print("PASS")
    print(json.dumps(totals, sort_keys=True))
    print(payload["mathematical_payload_sha256"])


if __name__ == "__main__":
    main()
