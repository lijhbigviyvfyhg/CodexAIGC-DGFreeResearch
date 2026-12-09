#!/usr/bin/env python3
"""Exact F2 regression for the general three-layer theorem at (m,n)=(3,3).

The support is {3,8,9}.  For a profile (a,b,c) every differential is

    dX = dY = 0,       dZ = L(Z) + q(Z),

where L:Z->Y and q:Z->X^{tensor 3}.  The full graded automorphism group is

    X -> P X,  Z -> Q Z,  Y -> R Y + H(Y),

including every ordered cubic translation H:Y->X^{tensor 3}.  This program
enumerates complete strict orbits and independently partitions the same raw
states by the proposed invariant

    [(X, ker L, q|ker L)], rank L, dim coker L.

The arbitrary-field theorem is a paper proof.  This finite program is only an
exact nonlinear-triangular regression and is never used to infer that theorem.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import defaultdict
from pathlib import Path


ROOT = Path(__file__).resolve().parent
OUTPUT = ROOT / "CodexAIGC.three_layer_n3_results.json"
ARITY = 3


def canonical_json(value) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False).encode("utf-8")


def sha256_json(value) -> str:
    return hashlib.sha256(canonical_json(value)).hexdigest()


def apply_matrix(matrix: tuple[int, ...], vector: int) -> int:
    """Apply an F2-linear map represented by its output-bit columns."""
    out = 0
    for column_index, column in enumerate(matrix):
        if (vector >> column_index) & 1:
            out ^= column
    return out


def compose(left: tuple[int, ...], right: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(apply_matrix(left, column) for column in right)


def identity_matrix(dimension: int) -> tuple[int, ...]:
    return tuple(1 << index for index in range(dimension))


def rank_vectors(vectors: list[int] | tuple[int, ...]) -> int:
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


def gl(dimension: int) -> tuple[tuple[int, ...], ...]:
    if dimension == 0:
        return ((),)
    result = []
    for columns in itertools.product(range(1 << dimension), repeat=dimension):
        if rank_vectors(columns) == dimension:
            result.append(tuple(columns))
    return tuple(result)


GL = {dimension: gl(dimension) for dimension in range(3)}
INVERSE: dict[tuple[int, tuple[int, ...]], tuple[int, ...]] = {}
for dimension, matrices in GL.items():
    identity = identity_matrix(dimension)
    for matrix in matrices:
        inverse = next(candidate for candidate in matrices
                       if compose(matrix, candidate) == identity
                       and compose(candidate, matrix) == identity)
        INVERSE[(dimension, matrix)] = inverse


def decode_word_position(position: int, alphabet_size: int,
                         arity: int = ARITY) -> tuple[int, ...]:
    if alphabet_size == 0:
        raise ValueError("the empty alphabet has no words")
    letters = [0] * arity
    value = position
    for slot in range(arity - 1, -1, -1):
        letters[slot] = value % alphabet_size
        value //= alphabet_size
    assert value == 0
    return tuple(letters)


def encode_word_position(letters: tuple[int, ...], alphabet_size: int) -> int:
    value = 0
    for letter in letters:
        value = value * alphabet_size + letter
    return value


def tensor_power_action(matrix: tuple[int, ...], word_vector: int,
                        arity: int = ARITY) -> int:
    """Apply P^{tensor arity} to an ordered noncommutative word vector."""
    dimension = len(matrix)
    if dimension == 0:
        assert word_vector == 0
        return 0
    out = 0
    for position in range(dimension ** arity):
        if not ((word_vector >> position) & 1):
            continue
        source_letters = decode_word_position(position, dimension, arity)
        choices = []
        for source_letter in source_letters:
            image = matrix[source_letter]
            choices.append(tuple(index for index in range(dimension)
                                 if (image >> index) & 1))
        for target_letters in itertools.product(*choices):
            out ^= 1 << encode_word_position(tuple(target_letters), dimension)
    return out


def decode_state(profile: tuple[int, int, int], state: int
                 ) -> tuple[tuple[int, ...], tuple[int, ...]]:
    a, b, c = profile
    word_width = a ** ARITY
    column_width = c + word_width
    linear_columns = []
    cubic_columns = []
    for z_index in range(b):
        image = (state >> (z_index * column_width)) & ((1 << column_width) - 1)
        linear_columns.append(image & ((1 << c) - 1))
        cubic_columns.append(image >> c)
    return tuple(linear_columns), tuple(cubic_columns)


def encode_state(profile: tuple[int, int, int],
                 linear_columns: tuple[int, ...],
                 cubic_columns: tuple[int, ...]) -> int:
    a, b, c = profile
    assert len(linear_columns) == len(cubic_columns) == b
    word_width = a ** ARITY
    column_width = c + word_width
    state = 0
    for z_index in range(b):
        image = linear_columns[z_index] | (cubic_columns[z_index] << c)
        state |= image << (z_index * column_width)
    return state


def h_maps(a: int, c: int):
    word_width = a ** ARITY
    for code in range(1 << (c * word_width)):
        yield tuple((code >> (y_index * word_width)) & ((1 << word_width) - 1)
                    for y_index in range(c))


def automorphisms(profile: tuple[int, int, int]):
    a, b, c = profile
    for p_matrix in GL[a]:
        for q_matrix in GL[b]:
            for r_matrix in GL[c]:
                for h_matrix in h_maps(a, c):
                    yield p_matrix, q_matrix, r_matrix, h_matrix


def gl_order(dimension: int) -> int:
    result = 1
    for index in range(dimension):
        result *= (1 << dimension) - (1 << index)
    return result


def automorphism_order(profile: tuple[int, int, int]) -> int:
    a, b, c = profile
    return (gl_order(a) * gl_order(b) * gl_order(c)
            * (1 << (c * (a ** ARITY))))


def act(profile: tuple[int, int, int], state: int, automorphism) -> int:
    """Use L'=RLQ^-1 and q'=P^3 q Q^-1 + H L Q^-1."""
    a, b, _ = profile
    p_matrix, q_matrix, r_matrix, h_matrix = automorphism
    q_inverse = INVERSE[(b, q_matrix)]
    linear_columns, cubic_columns = decode_state(profile, state)
    new_linear = []
    new_cubic = []
    for new_z_index in range(b):
        old_combination = q_inverse[new_z_index]
        linear = apply_matrix(linear_columns, old_combination)
        cubic = apply_matrix(cubic_columns, old_combination)
        transformed_linear = apply_matrix(r_matrix, linear)
        transformed_cubic = tensor_power_action(p_matrix, cubic)
        transformed_cubic ^= apply_matrix(h_matrix, linear)
        new_linear.append(transformed_linear)
        new_cubic.append(transformed_cubic)
    return encode_state(profile, tuple(new_linear), tuple(new_cubic))


def all_profiles() -> tuple[tuple[int, int, int], ...]:
    values = ((a, b, c)
              for a in range(3) for b in range(3) for c in range(3)
              if 0 < a + b + c <= 4)
    return tuple(sorted(values, key=lambda profile: (sum(profile), profile)))


PROFILES = all_profiles()
PROFILE_SET = set(PROFILES)


def kernel_basis(linear_columns: tuple[int, ...]) -> tuple[int, ...]:
    """A deterministic basis of the kernel of the column map Z->Y."""
    dimension = len(linear_columns)
    basis: list[int] = []
    for candidate in range(1, 1 << dimension):
        if apply_matrix(linear_columns, candidate) != 0:
            continue
        if rank_vectors(basis + [candidate]) > len(basis):
            basis.append(candidate)
    expected = dimension - rank_vectors(linear_columns)
    assert len(basis) == expected
    return tuple(basis)


def reduced_canonical(a: int, cubic_on_kernel: tuple[int, ...]) -> int:
    """Canonical GL(X) x GL(kernel) orbit code for K->X^{tensor 3}."""
    kernel_dimension = len(cubic_on_kernel)
    word_width = a ** ARITY
    best = None
    for p_matrix in GL[a]:
        transformed = tuple(tensor_power_action(p_matrix, column)
                            for column in cubic_on_kernel)
        for kernel_change in GL[kernel_dimension]:
            code = 0
            for new_index, combination in enumerate(kernel_change):
                column = apply_matrix(transformed, combination)
                code |= column << (new_index * word_width)
            if best is None or code < best:
                best = code
    assert best is not None
    return best


def invariant_signature(profile: tuple[int, int, int], state: int
                       ) -> tuple[int, int, int, int, int]:
    """Return (dim X, dim ker L, rank L, dim coker L, reduced orbit)."""
    a, b, c = profile
    linear_columns, cubic_columns = decode_state(profile, state)
    rank = rank_vectors(linear_columns)
    basis = kernel_basis(linear_columns)
    cubic_on_kernel = tuple(apply_matrix(cubic_columns, vector) for vector in basis)
    return a, b - rank, rank, c - rank, reduced_canonical(a, cubic_on_kernel)


def classify(profile: tuple[int, int, int]):
    a, b, c = profile
    state_count = 1 << (b * (c + a ** ARITY))
    canonical = [-1] * state_count
    orbit_sizes: dict[int, int] = {}
    if state_count == 1:
        canonical[0] = 0
        orbit_sizes[0] = 1
    else:
        group = tuple(automorphisms(profile))
        assert len(group) == automorphism_order(profile)
        for state in range(state_count):
            if canonical[state] >= 0:
                continue
            orbit = {act(profile, state, element) for element in group}
            representative = min(orbit)
            for member in orbit:
                canonical[member] = representative
            orbit_sizes[representative] = len(orbit)
    assert all(value >= 0 for value in canonical)

    signatures = [invariant_signature(profile, state) for state in range(state_count)]
    signature_minimum: dict[tuple[int, ...], int] = {}
    for state, signature in enumerate(signatures):
        signature_minimum.setdefault(signature, state)
    invariant_canonical = [signature_minimum[signature] for signature in signatures]

    # This is the exhaustive finite test of necessity and sufficiency of the
    # proposed invariant, not merely a comparison of class counts.
    assert invariant_canonical == canonical

    representative_rows = []
    for representative in sorted(orbit_sizes):
        representative_rows.append({
            "representative": representative,
            "orbit_size": orbit_sizes[representative],
            "invariant": list(signatures[representative]),
        })
    assert sum(orbit_sizes.values()) == state_count
    assert all(automorphism_order(profile) % size == 0
               for size in orbit_sizes.values())
    return {
        "profile": list(profile),
        "raw_differentials": state_count,
        "automorphism_group_order": automorphism_order(profile),
        "strict_orbits": len(orbit_sizes),
        "canonical": canonical,
        "partition_sha256": sha256_json(canonical),
        "invariant_partition_exact_match": True,
        "representatives": representative_rows,
    }


def embed_bits(vector: int, old_dimension: int, new_dimension: int,
               offset: int) -> int:
    result = 0
    for index in range(old_dimension):
        if (vector >> index) & 1:
            result |= 1 << (index + offset)
    return result


def embed_words(vector: int, old_a: int, new_a: int, offset: int) -> int:
    if old_a == 0:
        assert vector == 0
        return 0
    result = 0
    for position in range(old_a ** ARITY):
        if not ((vector >> position) & 1):
            continue
        letters = decode_word_position(position, old_a)
        embedded = tuple(letter + offset for letter in letters)
        result |= 1 << encode_word_position(embedded, new_a)
    return result


def block_sum(left_profile: tuple[int, int, int], left_state: int,
              right_profile: tuple[int, int, int], right_state: int
             ) -> tuple[tuple[int, int, int], int]:
    al, bl, cl = left_profile
    ar, br, cr = right_profile
    target = al + ar, bl + br, cl + cr
    left_linear, left_cubic = decode_state(left_profile, left_state)
    right_linear, right_cubic = decode_state(right_profile, right_state)
    linear_columns = []
    cubic_columns = []
    for column in left_linear:
        linear_columns.append(embed_bits(column, cl, cl + cr, 0))
    for column in right_linear:
        linear_columns.append(embed_bits(column, cr, cl + cr, cl))
    for column in left_cubic:
        cubic_columns.append(embed_words(column, al, al + ar, 0))
    for column in right_cubic:
        cubic_columns.append(embed_words(column, ar, al + ar, al))
    return target, encode_state(target, tuple(linear_columns), tuple(cubic_columns))


def profile_key(profile: tuple[int, int, int]) -> str:
    return ",".join(str(value) for value in profile)


def class_label(profile: tuple[int, int, int], representative: int) -> str:
    return f"{profile_key(profile)}:{representative}"


def label_profile(label: str) -> tuple[int, int, int]:
    profile_text, _ = label.split(":", 1)
    return tuple(int(value) for value in profile_text.split(","))


def enumerate_decompositions(classifications):
    representatives = {
        profile: tuple(row["representative"] for row in data["representatives"])
        for profile, data in classifications.items()
    }
    decompositions: dict[str, set[tuple[str, str]]] = defaultdict(set)
    block_evaluations = 0
    for target in PROFILES:
        for left in itertools.product(*(range(value + 1) for value in target)):
            right = tuple(target[index] - left[index] for index in range(3))
            left = tuple(left)
            if left not in PROFILE_SET or right not in PROFILE_SET:
                continue
            if left > right:
                continue
            for left_rep in representatives[left]:
                for right_rep in representatives[right]:
                    left_label = class_label(left, left_rep)
                    right_label = class_label(right, right_rep)
                    if left == right and left_label > right_label:
                        continue
                    actual_target, state = block_sum(left, left_rep, right, right_rep)
                    assert actual_target == target
                    target_rep = classifications[target]["canonical"][state]
                    target_label = class_label(target, target_rep)
                    decompositions[target_label].add(tuple(sorted((left_label, right_label))))
                    block_evaluations += 1

    labels = []
    for profile in PROFILES:
        labels.extend(class_label(profile, representative)
                      for representative in representatives[profile])
    labels.sort(key=lambda label: (sum(label_profile(label)), label_profile(label), label))
    factorizations: dict[str, set[tuple[str, ...]]] = {}
    for label in labels:
        witnesses = decompositions.get(label, set())
        if not witnesses:
            factorizations[label] = {(label,)}
            continue
        possibilities: set[tuple[str, ...]] = set()
        for left_label, right_label in witnesses:
            for left_factors in factorizations[left_label]:
                for right_factors in factorizations[right_label]:
                    possibilities.add(tuple(sorted(left_factors + right_factors)))
        assert possibilities
        factorizations[label] = possibilities

    ambiguities = {label: sorted(values) for label, values in factorizations.items()
                   if len(values) != 1}
    return {
        "block_decomposition_evaluations": block_evaluations,
        "decomposable_orbits": sum(bool(decompositions.get(label)) for label in labels),
        "atomic_orbits": sum(not decompositions.get(label) for label in labels),
        "decomposition_witness_pairs": sum(len(values) for values in decompositions.values()),
        "atom_multiset_ambiguities": len(ambiguities),
        "ambiguity_details": ambiguities,
        "factorization_digest_sha256": sha256_json({
            label: sorted(values) for label, values in factorizations.items()
        }),
    }


def enumerate_cancellation(classifications):
    representatives = {
        profile: tuple(row["representative"] for row in data["representatives"])
        for profile, data in classifications.items()
    }
    fibers: dict[tuple[str, str], set[str]] = defaultdict(set)
    evaluations = 0
    for source_profile in PROFILES:
        for common_profile in PROFILES:
            target_profile = tuple(source_profile[index] + common_profile[index]
                                   for index in range(3))
            if target_profile not in PROFILE_SET:
                continue
            for source_rep in representatives[source_profile]:
                for common_rep in representatives[common_profile]:
                    target, state = block_sum(source_profile, source_rep,
                                              common_profile, common_rep)
                    assert target == target_profile
                    target_rep = classifications[target_profile]["canonical"][state]
                    common_label = class_label(common_profile, common_rep)
                    source_label = class_label(source_profile, source_rep)
                    target_label = class_label(target_profile, target_rep)
                    fibers[(common_label, target_label)].add(source_label)
                    evaluations += 1
    collisions = {
        f"{common}|{target}": sorted(sources)
        for (common, target), sources in fibers.items() if len(sources) > 1
    }
    return {
        "ordered_coproduct_evaluations": evaluations,
        "stabilization_fibers": len(fibers),
        "cancellation_collisions": len(collisions),
        "collision_details": collisions,
        "stabilization_digest_sha256": sha256_json({
            f"{common}|{target}": sorted(sources)
            for (common, target), sources in fibers.items()
        }),
    }


def build_document():
    classifications = {profile: classify(profile) for profile in PROFILES}

    # The smallest nonlinear triangular orbit: dz=y and dz=y+x^3.
    p111 = classifications[(1, 1, 1)]
    assert p111["strict_orbits"] == 3
    assert p111["canonical"][1] == p111["canonical"][3]
    assert p111["canonical"][0] != p111["canonical"][1]
    assert p111["canonical"][2] not in (p111["canonical"][0],
                                         p111["canonical"][1])

    decomposition = enumerate_decompositions(classifications)
    cancellation = enumerate_cancellation(classifications)
    assert decomposition["atom_multiset_ambiguities"] == 0
    assert cancellation["cancellation_collisions"] == 0

    profile_payload = {
        profile_key(profile): classifications[profile] for profile in PROFILES
    }
    totals = {
        "profiles": len(PROFILES),
        "raw_square_zero_differentials": sum(
            data["raw_differentials"] for data in classifications.values()),
        "strict_orbits": sum(data["strict_orbits"] for data in classifications.values()),
        **{key: value for key, value in decomposition.items()
           if key not in ("ambiguity_details",)},
        **{key: value for key, value in cancellation.items()
           if key not in ("collision_details",)},
    }
    payload = {
        "field": "F2",
        "parameters": {"m": 3, "n": 3, "support": [3, 8, 9],
                       "tensor_arity": ARITY},
        "window": {"coordinate_dimensions": [0, 1, 2],
                   "nonzero_total_dimension_at_most": 4},
        "classification_invariant": [
            "strict isoclass of (X, ker(L), q restricted to ker(L))",
            "rank(L)",
            "dim(coker(L))",
        ],
        "profiles": profile_payload,
        "totals": totals,
        "explicit_profile_1_1_1": {
            "raw_states": {
                "0": "zero",
                "1": "dz=y",
                "2": "dz=x^3",
                "3": "dz=y+x^3",
            },
            "strict_orbits": [[0], [1, 3], [2]],
            "triangular_isomorphism": "y maps to y+x^3",
        },
    }
    payload_hash = sha256_json(payload)
    return {
        "schema": "CodexAIGC.weighted-three-layer-n3-f2.v1",
        "purpose": "finite exact regression for the arbitrary-field m>=3,n>=2 theorem",
        "logic_boundary": "the general theorem is not inferred from this finite computation",
        "payload_sha256": payload_hash,
        "payload": payload,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    document = build_document()
    if args.check_only:
        stored = json.loads(OUTPUT.read_text(encoding="utf-8"))
        assert stored == document
    else:
        OUTPUT.write_text(json.dumps(document, ensure_ascii=False, indent=2) + "\n",
                          encoding="utf-8", newline="\n")
    totals = document["payload"]["totals"]
    print("PASS primary F2 {3,8,9}", json.dumps(totals, sort_keys=True))
    print("payload_sha256", document["payload_sha256"])


if __name__ == "__main__":
    main()
