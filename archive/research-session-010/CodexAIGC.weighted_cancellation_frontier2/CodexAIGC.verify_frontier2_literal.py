#!/usr/bin/env python3
"""Independent literal-word verifier for the frontier2 F2 certificate.

This file does not import the primary enumerator.  Polynomials are symmetric-
difference sets of literal noncommutative words.  Complete orbits are generated
by literal substitutions for GL_2 swaps/shears and every nonlinear translation
Y_j -> Y_j + X_u X_v.  Each generator is an involution over F2, so conjugation
is evaluated directly as phi d phi on literal words.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter, defaultdict
from pathlib import Path


ROOT = Path(__file__).resolve().parent
PRIMARY = ROOT / "CodexAIGC.frontier2_results.json"
OUTPUT = ROOT / "CodexAIGC.frontier2_literal_certificate.json"


def add(left: frozenset[tuple], right: frozenset[tuple]) -> frozenset[tuple]:
    return left.symmetric_difference(right)


def singleton(*letters) -> frozenset[tuple]:
    return frozenset({tuple(letters)})


def symbol(kind: str, index: int):
    return kind, index


def all_symbols(profile):
    a, b, c = profile
    return ([symbol("x", i) for i in range(a)]
            + [symbol("z", i) for i in range(b)]
            + [symbol("y", i) for i in range(c)])


def substitute(poly: frozenset[tuple], images: dict[tuple, frozenset[tuple]]) -> frozenset[tuple]:
    result = frozenset()
    for word in poly:
        partial = frozenset({()})
        for letter in word:
            next_partial = frozenset()
            for prefix in partial:
                for suffix in images[letter]:
                    next_partial = add(next_partial, frozenset({prefix + suffix}))
            partial = next_partial
        result = add(result, partial)
    return result


def derivative(poly: frozenset[tuple], differential: dict[tuple, frozenset[tuple]]) -> frozenset[tuple]:
    result = frozenset()
    for word in poly:
        for position, letter in enumerate(word):
            for replacement in differential[letter]:
                result = add(result, frozenset({word[:position] + replacement + word[position + 1:]}))
    return result


def decode(profile, state):
    a, b, c = profile
    width = c + a * a
    differential = {letter: frozenset() for letter in all_symbols(profile)}
    for z_index in range(b):
        image = (state >> (z_index * width)) & ((1 << width) - 1)
        poly = frozenset()
        for y_index in range(c):
            if (image >> y_index) & 1:
                poly = add(poly, singleton(symbol("y", y_index)))
        quadratic = image >> c
        for position in range(a * a):
            if (quadratic >> position) & 1:
                i, j = divmod(position, a)
                poly = add(poly, singleton(symbol("x", i), symbol("x", j)))
        differential[symbol("z", z_index)] = poly
    return differential


def encode(profile, differential):
    a, b, c = profile
    width = c + a * a
    state = 0
    for x_index in range(a):
        assert not differential[symbol("x", x_index)]
    for y_index in range(c):
        assert not differential[symbol("y", y_index)]
    for z_index in range(b):
        image = 0
        for word in differential[symbol("z", z_index)]:
            if len(word) == 1 and word[0][0] == "y":
                image ^= 1 << word[0][1]
            elif len(word) == 2 and word[0][0] == word[1][0] == "x":
                image ^= 1 << (c + word[0][1] * a + word[1][1])
            else:
                raise AssertionError((profile, z_index, word))
        state |= image << (z_index * width)
    return state


def identity_images(profile):
    return {letter: singleton(letter) for letter in all_symbols(profile)}


def group_generators(profile):
    a, b, c = profile
    generators = []
    for kind, dimension in (("x", a), ("z", b), ("y", c)):
        if dimension != 2:
            continue
        swap = identity_images(profile)
        swap[symbol(kind, 0)] = singleton(symbol(kind, 1))
        swap[symbol(kind, 1)] = singleton(symbol(kind, 0))
        generators.append(swap)
        shear = identity_images(profile)
        shear[symbol(kind, 0)] = frozenset({(symbol(kind, 0),), (symbol(kind, 1),)})
        generators.append(shear)
    for y_index in range(c):
        for i in range(a):
            for j in range(a):
                translation = identity_images(profile)
                y = symbol("y", y_index)
                translation[y] = frozenset({(y,), (symbol("x", i), symbol("x", j))})
                generators.append(translation)
    # Every displayed generator is an involutive graded algebra automorphism.
    for images in generators:
        for letter in all_symbols(profile):
            assert substitute(substitute(singleton(letter), images), images) == singleton(letter)
    return generators


def conjugate(profile, state, images):
    differential = decode(profile, state)
    transformed = {}
    for letter in all_symbols(profile):
        preimage = images[letter]  # each chosen generator is its own inverse
        transformed[letter] = substitute(derivative(preimage, differential), images)
    return encode(profile, transformed)


def gl_order(n):
    if n == 0:
        return 1
    result = 1
    for j in range(n):
        result *= (1 << n) - (1 << j)
    return result


def group_order(profile):
    a, b, c = profile
    return gl_order(a) * gl_order(b) * gl_order(c) * (1 << (c * a * a))


def profiles():
    return tuple(sorted(((a, b, c) for a in range(3) for b in range(3) for c in range(3)
                         if 0 < a + b + c <= 5), key=lambda p: (sum(p), p)))


PROFILES = profiles()


def classify(profile):
    a, b, c = profile
    state_count = 1 << (b * (c + a * a))
    generators = group_generators(profile)
    canonical = [-1] * state_count
    orbit_sizes = {}
    for seed in range(state_count):
        if canonical[seed] >= 0:
            continue
        orbit = {seed}
        stack = [seed]
        while stack:
            state = stack.pop()
            for images in generators:
                target = conjugate(profile, state, images)
                if target not in orbit:
                    orbit.add(target)
                    stack.append(target)
        representative = min(orbit)
        for member in orbit:
            canonical[member] = representative
        orbit_sizes[representative] = len(orbit)
        assert group_order(profile) % len(orbit) == 0
    return {
        "state_count": state_count,
        "canonical": canonical,
        "representatives": sorted(orbit_sizes),
        "orbit_sizes": orbit_sizes,
        "group_order": group_order(profile),
    }


def rename_poly(poly, x_offset=0, z_offset=0, y_offset=0):
    offsets = {"x": x_offset, "z": z_offset, "y": y_offset}
    return frozenset(tuple((kind, index + offsets[kind]) for kind, index in word) for word in poly)


def block_sum(left_profile, left_state, right_profile, right_state):
    al, bl, cl = left_profile
    ar, br, cr = right_profile
    target = (al + ar, bl + br, cl + cr)
    left_d = decode(left_profile, left_state)
    right_d = decode(right_profile, right_state)
    target_d = {letter: frozenset() for letter in all_symbols(target)}
    for z_index in range(bl):
        target_d[symbol("z", z_index)] = rename_poly(left_d[symbol("z", z_index)])
    for z_index in range(br):
        target_d[symbol("z", bl + z_index)] = rename_poly(
            right_d[symbol("z", z_index)], x_offset=al, z_offset=bl, y_offset=cl)
    return encode(target, target_d)


def key(profile):
    return ",".join(map(str, profile))


def label(profile, representative):
    return f"{key(profile)}:{representative}"


def splits(target, ordered=False):
    result = []
    for left in itertools.product(*(range(value + 1) for value in target)):
        right = tuple(target[i] - left[i] for i in range(3))
        if sum(left) and sum(right) and (ordered or left <= right):
            result.append((left, right))
    return result


def compute():
    classifications = {profile: classify(profile) for profile in PROFILES}
    decompositions = {}
    atom_signatures = {}
    for target in PROFILES:
        witnesses = defaultdict(set)
        for left, right in splits(target):
            for left_rep in classifications[left]["representatives"]:
                for right_rep in classifications[right]["representatives"]:
                    raw = block_sum(left, left_rep, right, right_rep)
                    image = classifications[target]["canonical"][raw]
                    witnesses[image].add(tuple(sorted((label(left, left_rep), label(right, right_rep)))))
        decompositions[target] = witnesses
        for representative in classifications[target]["representatives"]:
            if representative not in witnesses:
                atom_signatures[(target, representative)] = {(label(target, representative),)}
                continue
            signatures = set()
            for left_label, right_label in witnesses[representative]:
                lp, lr = left_label.split(":")
                rp, rr = right_label.split(":")
                left_key = (tuple(map(int, lp.split(","))), int(lr))
                right_key = (tuple(map(int, rp.split(","))), int(rr))
                for left_sig in atom_signatures[left_key]:
                    for right_sig in atom_signatures[right_key]:
                        signatures.add(tuple(sorted(left_sig + right_sig)))
            atom_signatures[(target, representative)] = signatures

    maps = []
    collisions = []
    evaluations = 0
    for target in PROFILES:
        for source, factor in splits(target, ordered=True):
            for factor_rep in classifications[factor]["representatives"]:
                fibers = defaultdict(list)
                mapping = []
                for source_rep in classifications[source]["representatives"]:
                    raw = block_sum(source, source_rep, factor, factor_rep)
                    image = classifications[target]["canonical"][raw]
                    fibers[image].append(source_rep)
                    mapping.append([source_rep, image])
                    evaluations += 1
                collision = [[image, reps] for image, reps in sorted(fibers.items()) if len(reps) > 1]
                entry = {
                    "target": key(target),
                    "source": key(source),
                    "factor": key(factor),
                    "factor_representative": factor_rep,
                    "source_class_count": len(classifications[source]["representatives"]),
                    "mapping": mapping,
                    "injective": not collision,
                }
                maps.append(entry)
                if collision:
                    collisions.append({**entry, "collisions": collision})
    profile_checks = {}
    for profile in PROFILES:
        info = classifications[profile]
        profile_checks[key(profile)] = {
            "raw_square_zero_differentials": info["state_count"],
            "complete_triangular_group_order": info["group_order"],
            "strict_orbit_count": len(info["representatives"]),
            "orbit_size_histogram": {str(k): v for k, v in sorted(Counter(info["orbit_sizes"].values()).items())},
            "representatives": info["representatives"],
            "orbit_sizes_in_representative_order": [info["orbit_sizes"][rep] for rep in info["representatives"]],
            "decomposable_representatives": sorted(decompositions[profile]),
            "indecomposable_representatives": [rep for rep in info["representatives"] if rep not in decompositions[profile]],
            "factorization_ambiguity_representatives": [rep for rep in info["representatives"] if len(atom_signatures[(profile, rep)]) > 1],
        }
    totals = {
        "raw_square_zero_differentials": sum(info["state_count"] for info in classifications.values()),
        "strict_orbits": sum(len(info["representatives"]) for info in classifications.values()),
        "decomposable_orbits": sum(len(decompositions[p]) for p in PROFILES),
        "factorization_ambiguity_orbits": sum(len(atom_signatures[(p, rep)]) > 1 for p in PROFILES for rep in classifications[p]["representatives"]),
        "stabilization_maps": len(maps),
        "source_class_evaluations": evaluations,
        "cancellation_collisions": len(collisions),
    }
    return profile_checks, maps, totals


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    primary = json.loads(PRIMARY.read_text(encoding="utf-8"))
    profile_checks, maps, totals = compute()
    for profile, checks in profile_checks.items():
        for field, value in checks.items():
            assert primary["profiles"][profile][field] == value, (profile, field)
    assert primary["stabilization_maps"] == maps
    for field, value in totals.items():
        assert primary["totals"][field] == value, field
    payload = {
        "schema": "CodexAIGC.weighted-cancellation-frontier2.literal.v1",
        "method": "literal noncommutative frozenset words; involutive GL2 generators and every Y->Y+XX translation; no import from primary",
        "profiles_checked": len(PROFILES),
        "totals": totals,
        "primary_mathematical_payload_sha256": primary["mathematical_payload_sha256"],
        "exact_core_profile_payload_match": True,
        "core_profile_fields_checked": [
            "raw_square_zero_differentials",
            "complete_triangular_group_order",
            "strict_orbit_count",
            "orbit_size_histogram",
            "representatives",
            "orbit_sizes_in_representative_order",
            "decomposable_representatives",
            "indecomposable_representatives",
            "factorization_ambiguity_representatives",
        ],
        "exact_stabilization_map_match": True,
        "diagonal_metadata_checked": False,
        "diagonal_metadata_note": "The literal verifier does not independently recompute primary diagonal_representatives, diagonal_signatures, or diagonal_signature_orbit_mismatches.",
    }
    digest_input = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["literal_certificate_sha256"] = hashlib.sha256(digest_input).hexdigest()
    rendered = json.dumps(payload, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    if args.check_only:
        if not OUTPUT.exists() or OUTPUT.read_text(encoding="utf-8") != rendered:
            raise SystemExit("FAIL: frozen literal certificate differs from exact recomputation")
    else:
        OUTPUT.write_text(rendered, encoding="utf-8", newline="\n")
    print("PASS")
    print(json.dumps(totals, sort_keys=True))
    print(payload["literal_certificate_sha256"])


if __name__ == "__main__":
    main()
