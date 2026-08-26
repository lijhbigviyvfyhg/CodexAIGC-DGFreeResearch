#!/usr/bin/env python3
"""Exact F2 classification for DG tensor algebras of generator profile (1,1,3).

The 2^28 raw space is not scanned.  It is reduced exactly by:
  coassociative q + ordered multiplicative characters + nonunital bar HH^4,
followed by the six-element GL_2 action.  The normal translation subgroup
z -> z+h, h in U^3, is quotiented as im(delta_3).  Full 1536-element
Burnside and stabilizer certificates are then reconstructed by linear algebra.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path


HERE = Path(__file__).resolve().parent
OUTPUT = HERE / "CodexAIGC.f2_113_classification.json"
EQUATIONS_OUTPUT = HERE / "CodexAIGC.f2_113_equations.json"
SUMMARY_OUTPUT = HERE / "CodexAIGC.f2_113_summary.zh-CN.md"

U_NAMES = ("x", "y")
WEIGHTS = (1, 1, 3)
GEN_NAMES = ("x", "y", "z")


def bits(mask: int):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def parity_xor(columns: list[int] | tuple[int, ...], selector: int) -> int:
    answer = 0
    for i in bits(selector):
        answer ^= columns[i]
    return answer


def tensor_index(word: tuple[int, ...]) -> int:
    answer = 0
    for letter in word:
        answer = (answer << 1) | letter
    return answer


def tensor_word(index: int, degree: int) -> tuple[int, ...]:
    return tuple((index >> (degree - 1 - i)) & 1 for i in range(degree))


def tensor_name(mask: int, degree: int) -> str:
    terms = [
        "".join(U_NAMES[i] for i in tensor_word(index, degree))
        for index in bits(mask)
    ]
    return "0" if not terms else " + ".join(terms)


def vector_name(vector: int) -> str:
    terms = [U_NAMES[i] for i in bits(vector)]
    return "0" if not terms else " + ".join(terms)


# A matrix is its two column vectors over F2.
Matrix = tuple[int, int]
IDENTITY: Matrix = (1, 2)
GL2: tuple[Matrix, ...] = tuple(
    (first, second)
    for first in (1, 2, 3)
    for second in (1, 2, 3)
    if first != second
)


def transform_vector(matrix: Matrix, vector: int) -> int:
    answer = 0
    for i in bits(vector):
        answer ^= matrix[i]
    return answer


def compose(outer: Matrix, inner: Matrix) -> Matrix:
    return (
        transform_vector(outer, inner[0]),
        transform_vector(outer, inner[1]),
    )


def inverse(matrix: Matrix) -> Matrix:
    matches = [
        candidate
        for candidate in GL2
        if compose(matrix, candidate) == IDENTITY
        and compose(candidate, matrix) == IDENTITY
    ]
    assert len(matches) == 1
    return matches[0]


def transform_tensor(matrix: Matrix, tensor: int, degree: int) -> int:
    answer = 0
    for index in bits(tensor):
        partial = {()}
        for letter in tensor_word(index, degree):
            partial = {
                prefix + (image_letter,)
                for prefix in partial
                for image_letter in bits(matrix[letter])
            }
        for word in partial:
            answer ^= 1 << tensor_index(word)
    return answer


def tensor_product_vectors(*vectors: int) -> int:
    answer = 0
    for word in itertools.product(*(tuple(bits(vector)) for vector in vectors)):
        answer ^= 1 << tensor_index(tuple(word))
    return answer


QMap = tuple[int, int]


def q_linear(qmap: QMap, vector: int) -> int:
    return parity_xor(qmap, vector)


def replace_slot(tensor: int, degree: int, position: int, qmap: QMap) -> int:
    answer = 0
    for index in bits(tensor):
        word = tensor_word(index, degree)
        for pair_index in bits(qmap[word[position]]):
            pair = tensor_word(pair_index, 2)
            answer ^= 1 << tensor_index(word[:position] + pair + word[position + 1 :])
    return answer


def coassociative(qmap: QMap) -> bool:
    return all(
        replace_slot(qmap[g], 2, 0, qmap)
        == replace_slot(qmap[g], 2, 1, qmap)
        for g in range(2)
    )


def transform_q(qmap: QMap, matrix: Matrix) -> QMap:
    inv = inverse(matrix)
    return tuple(
        transform_tensor(matrix, q_linear(qmap, transform_vector(inv, 1 << g)), 2)
        for g in range(2)
    )  # type: ignore[return-value]


def pack_q(qmap: QMap) -> int:
    return qmap[0] | (qmap[1] << 4)


def unpack_q(code: int) -> QMap:
    return code & 15, (code >> 4) & 15


def characters(qmap: QMap) -> tuple[int, ...]:
    return tuple(
        value
        for value in range(4)
        if q_linear(qmap, value) == tensor_product_vectors(value, value)
    )


def delta_apply(qmap: QMap, left: int, right: int, cochain: int, degree: int) -> int:
    """Nonunital bar/Hochschild delta_n in characteristic two."""
    answer = 0
    for index in bits(cochain):
        word = tensor_word(index, degree)
        for first in bits(left):
            answer ^= 1 << tensor_index((first,) + word)
        one = 1 << index
        for position in range(degree):
            answer ^= replace_slot(one, degree, position, qmap)
        for last in bits(right):
            answer ^= 1 << tensor_index(word + (last,))
    return answer


def delta_columns(qmap: QMap, left: int, right: int, degree: int) -> tuple[int, ...]:
    return tuple(
        delta_apply(qmap, left, right, 1 << i, degree)
        for i in range(1 << degree)
    )


def echelon(vectors) -> dict[int, int]:
    basis: dict[int, int] = {}
    for original in vectors:
        value = original
        for pivot in sorted(basis, reverse=True):
            if (value >> pivot) & 1:
                value ^= basis[pivot]
        if value:
            basis[value.bit_length() - 1] = value
    return basis


def reduce_by(value: int, basis: dict[int, int]) -> int:
    for pivot in sorted(basis, reverse=True):
        if (value >> pivot) & 1:
            value ^= basis[pivot]
    return value


def nullspace_basis(columns: tuple[int, ...]) -> tuple[int, ...]:
    """Basis of selectors x satisfying xor_i x_i columns[i] = 0."""
    image_basis: dict[int, tuple[int, int]] = {}
    null: list[int] = []
    for i, column in enumerate(columns):
        value = column
        combination = 1 << i
        for pivot in sorted(image_basis, reverse=True):
            if (value >> pivot) & 1:
                old_value, old_combination = image_basis[pivot]
                value ^= old_value
                combination ^= old_combination
        if value:
            image_basis[value.bit_length() - 1] = (value, combination)
        else:
            null.append(combination)
    assert len(null) == len(columns) - len(image_basis)
    return tuple(null)


def span_from_basis(vectors: tuple[int, ...] | list[int]) -> tuple[int, ...]:
    answer = [0]
    for vector in vectors:
        answer += [value ^ vector for value in answer]
    return tuple(answer)


def quotient_representatives(
    kernel_basis: tuple[int, ...],
    boundary_echelon: dict[int, int],
) -> tuple[int, ...]:
    combined = dict(boundary_echelon)
    quotient_generators = []
    for vector in kernel_basis:
        remainder = reduce_by(vector, combined)
        if remainder:
            quotient_generators.append(reduce_by(vector, boundary_echelon))
            combined[remainder.bit_length() - 1] = remainder
    representatives = {
        reduce_by(value, boundary_echelon)
        for value in span_from_basis(quotient_generators)
    }
    return tuple(sorted(representatives))


@dataclass
class Block:
    qcode: int
    left: int
    right: int
    delta3: tuple[int, ...]
    delta4: tuple[int, ...]
    boundary_basis: dict[int, int]
    kernel_basis: tuple[int, ...]
    classes: tuple[int, ...]
    rank_d3: int
    dim_z4: int
    dim_hh4: int


def build_blocks() -> tuple[dict[tuple[int, int, int], Block], tuple[int, ...]]:
    qcodes = tuple(
        code for code in range(256) if coassociative(unpack_q(code))
    )
    assert len(qcodes) == 28
    blocks: dict[tuple[int, int, int], Block] = {}
    for qcode in qcodes:
        qmap = unpack_q(qcode)
        chars = characters(qmap)
        for left in chars:
            for right in chars:
                d3 = delta_columns(qmap, left, right, 3)
                d4 = delta_columns(qmap, left, right, 4)
                boundary_basis = echelon(d3)
                kernel_basis = nullspace_basis(d4)
                assert all(parity_xor(d4, boundary) == 0 for boundary in d3)
                classes = quotient_representatives(kernel_basis, boundary_basis)
                dim_z4 = len(kernel_basis)
                dim_hh4 = dim_z4 - len(boundary_basis)
                assert len(classes) == 1 << dim_hh4
                blocks[(qcode, left, right)] = Block(
                    qcode=qcode,
                    left=left,
                    right=right,
                    delta3=d3,
                    delta4=d4,
                    boundary_basis=boundary_basis,
                    kernel_basis=kernel_basis,
                    classes=classes,
                    rank_d3=len(boundary_basis),
                    dim_z4=dim_z4,
                    dim_hh4=dim_hh4,
                )
    return blocks, qcodes


def raw_code(qcode: int, left: int, right: int, tau: int) -> int:
    return qcode | (left << 8) | (right << 10) | (tau << 12)


def object_from_code(code: int) -> tuple[int, int, int, int]:
    return code & 255, (code >> 8) & 3, (code >> 10) & 3, (code >> 12) & 65535


def transform_object(
    obj: tuple[int, int, int, int],
    matrix: Matrix,
    blocks: dict[tuple[int, int, int], Block],
) -> tuple[int, int, int, int]:
    qcode, left, right, tau = obj
    q2 = pack_q(transform_q(unpack_q(qcode), matrix))
    left2 = transform_vector(matrix, left)
    right2 = transform_vector(matrix, right)
    block2 = blocks[(q2, left2, right2)]
    tau2 = reduce_by(transform_tensor(matrix, tau, 4), block2.boundary_basis)
    assert tau2 in block2.classes
    return q2, left2, right2, tau2


def classify_objects(blocks: dict[tuple[int, int, int], Block]):
    objects = {
        (qcode, left, right, tau)
        for (qcode, left, right), block in blocks.items()
        for tau in block.classes
    }
    unseen = set(objects)
    orbit_records = []
    object_to_orbit: dict[tuple[int, int, int, int], int] = {}
    while unseen:
        seed = min(unseen, key=lambda item: raw_code(*item))
        orbit = {
            transform_object(seed, matrix, blocks)
            for matrix in GL2
        }
        assert orbit <= objects
        representative = min(orbit, key=lambda item: raw_code(*item))
        orbit_id = len(orbit_records)
        for item in orbit:
            object_to_orbit[item] = orbit_id
        unseen.difference_update(orbit)
        qcode, left, right, tau = representative
        block = blocks[(qcode, left, right)]
        p_stabilizer = sum(
            transform_object(representative, matrix, blocks) == representative
            for matrix in GL2
        )
        translation_kernel = 1 << (8 - block.rank_d3)
        full_stabilizer = p_stabilizer * translation_kernel
        assert 1536 % full_stabilizer == 0
        qmap = unpack_q(qcode)
        orbit_records.append({
            "id": orbit_id,
            "canonical_code": raw_code(*representative),
            "qcode": qcode,
            "dx": tensor_name(qmap[0], 2),
            "dy": tensor_name(qmap[1], 2),
            "left_character_mask": left,
            "left_character": vector_name(left),
            "right_character_mask": right,
            "right_character": vector_name(right),
            "tau_mask": tau,
            "tau": tensor_name(tau, 4),
            "dim_Z4_nu": block.dim_z4,
            "dim_B4_nu": block.rank_d3,
            "dim_HH4_nu": block.dim_hh4,
            "GL2_quotient_orbit_size": len(orbit),
            "GL2_class_stabilizer_size": p_stabilizer,
            "translation_kernel_size": translation_kernel,
            "full_stabilizer_size": full_stabilizer,
            "full_orbit_size": 1536 // full_stabilizer,
        })
    orbit_records.sort(key=lambda record: record["canonical_code"])
    # Reassign stable sorted IDs and rebuild the lookup.
    code_to_new_id = {
        record["canonical_code"]: new_id
        for new_id, record in enumerate(orbit_records)
    }
    for new_id, record in enumerate(orbit_records):
        record["id"] = new_id
    object_to_sorted_orbit = {}
    for obj in objects:
        canonical = min(
            (transform_object(obj, matrix, blocks) for matrix in GL2),
            key=lambda item: raw_code(*item),
        )
        object_to_sorted_orbit[obj] = code_to_new_id[raw_code(*canonical)]
    return objects, orbit_records, object_to_sorted_orbit


def burnside_certificate(
    blocks: dict[tuple[int, int, int], Block],
    orbit_count: int,
) -> list[dict[str, object]]:
    records = []
    for matrix_index, matrix in enumerate(GL2):
        for h in range(256):
            fixed = 0
            for (qcode, left, right), block in blocks.items():
                if pack_q(transform_q(unpack_q(qcode), matrix)) != qcode:
                    continue
                if transform_vector(matrix, left) != left or transform_vector(matrix, right) != right:
                    continue
                # tau = P^4 tau + delta_3(h), restricted to Z^4.
                equation_columns = tuple(
                    basis_vector ^ transform_tensor(matrix, basis_vector, 4)
                    for basis_vector in block.kernel_basis
                )
                image_basis = echelon(equation_columns)
                rhs = parity_xor(block.delta3, h)
                if reduce_by(rhs, image_basis) == 0:
                    fixed += 1 << (block.dim_z4 - len(image_basis))
            records.append({
                "matrix_index": matrix_index,
                "matrix_columns": list(matrix),
                "h_mask": h,
                "h": tensor_name(h, 3),
                "fixed_square_zero_differentials": fixed,
            })
    assert len(records) == 1536
    assert sum(record["fixed_square_zero_differentials"] for record in records) == 1536 * orbit_count
    return records


def q_orbits(qcodes: tuple[int, ...]) -> list[tuple[int, tuple[int, ...]]]:
    unseen = set(qcodes)
    answer = []
    while unseen:
        seed = min(unseen)
        orbit = tuple(sorted({
            pack_q(transform_q(unpack_q(seed), matrix))
            for matrix in GL2
        }))
        answer.append((min(orbit), orbit))
        unseen.difference_update(orbit)
    return sorted(answer)


def q_type_records(
    qcodes: tuple[int, ...],
    blocks: dict[tuple[int, int, int], Block],
    orbit_records: list[dict[str, object]],
):
    records = []
    for type_index, (representative, orbit) in enumerate(q_orbits(qcodes)):
        orbit_set = set(orbit)
        qmap = unpack_q(representative)
        relevant_blocks = [
            block for key, block in blocks.items() if key[0] in orbit_set
        ]
        relevant_dg = [
            record for record in orbit_records if record["qcode"] in orbit_set
        ]
        records.append({
            "type": type_index,
            "representative_qcode": representative,
            "dx": tensor_name(qmap[0], 2),
            "dy": tensor_name(qmap[1], 2),
            "based_q_orbit_size": len(orbit),
            "coalgebra_automorphism_order": 6 // len(orbit),
            "characters_at_representative": [
                {"mask": value, "name": vector_name(value)}
                for value in characters(qmap)
            ],
            "based_ordered_character_blocks": len(relevant_blocks),
            "HH4_dimension_histogram_on_based_blocks": dict(sorted(Counter(
                block.dim_hh4 for block in relevant_blocks
            ).items())),
            "raw_square_zero_contribution": sum(
                1 << block.dim_z4 for block in relevant_blocks
            ),
            "quotient_objects_before_GL2": sum(
                1 << block.dim_hh4 for block in relevant_blocks
            ),
            "DG_isomorphism_orbits": len(relevant_dg),
        })
    return records


def factor_classifications():
    # Profile (1): a=0/1, both atomic.
    p1 = {
        0: ("Atom(1)[0]",),
        1: ("Atom(1)[1]",),
    }
    p3 = {0: ("Atom(3)[0]",)}

    # Profile (1,1): coassociative q modulo GL2.
    qcodes = tuple(code for code in range(256) if coassociative(unpack_q(code)))
    q_reps = sorted({min(
        pack_q(transform_q(unpack_q(code), matrix)) for matrix in GL2
    ) for code in qcodes})
    diagonal_signatures: dict[int, set[tuple[str, ...]]] = defaultdict(set)
    for a, b in ((0, 0), (0, 1), (1, 1)):
        qcode = pack_q((a * 1, b * 8))
        rep = min(pack_q(transform_q(unpack_q(qcode), matrix)) for matrix in GL2)
        diagonal_signatures[rep].add(tuple(sorted((p1[a][0], p1[b][0]))))
    p11 = {}
    for index, rep in enumerate(q_reps):
        p11[rep] = diagonal_signatures.get(rep, {(f"Atom(1,1)[{index}]",)})

    # Profile (1,3): (a,b,c,e), with b changed by z -> z+x^3.
    valid13 = []
    for state in range(16):
        a, b, c, e = ((state >> i) & 1 for i in range(4))
        if b * (c ^ e) == 0 and c * (a ^ c) == 0 and e * (a ^ e) == 0:
            valid13.append(state)
    def action13(state: int, shift: int) -> int:
        a, b, c, e = ((state >> i) & 1 for i in range(4))
        b2 = b ^ (shift & (a ^ c ^ e))
        return a | (b2 << 1) | (c << 2) | (e << 3)
    reps13 = sorted({min(action13(state, 0), action13(state, 1)) for state in valid13})
    assert len(valid13) == 8 and len(reps13) == 6
    p13 = {}
    for index, rep in enumerate(reps13):
        if rep in (0, 1):
            p13[rep] = {(p1[rep][0], p3[0][0])}
        else:
            p13[rep] = {(f"Atom(1,3)[{index}]",)}
    return p1, p3, q_reps, p11, reps13, p13


def coproduct_and_cancellation(
    blocks: dict[tuple[int, int, int], Block],
    object_to_orbit: dict[tuple[int, int, int, int], int],
    orbit_count: int,
):
    p1, p3, reps11, p11, reps13, p13 = factor_classifications()

    def target(qcode: int, left: int, right: int, tau: int) -> int:
        block = blocks[(qcode, left, right)]
        tau_class = reduce_by(tau, block.boundary_basis)
        return object_to_orbit[(qcode, left, right, tau_class)]

    signatures: dict[int, set[tuple[str, ...]]] = defaultdict(set)
    witnesses: dict[int, list[dict[str, object]]] = defaultdict(list)

    # (1,1)+(3)
    stable11 = {}
    for qrep in reps11:
        orbit_id = target(qrep, 0, 0, 0)
        stable11[qrep] = orbit_id
        for signature11 in p11[qrep]:
            signatures[orbit_id].add(tuple(sorted(signature11 + p3[0])))
        witnesses[orbit_id].append({
            "split": "(1,1)+(3)",
            "factor_11_representative": qrep,
        })

    # (1)+(1,3): first degree-one generator belongs to (1), second to (1,3).
    stable_1_13 = {}
    for a1 in (0, 1):
        for rep13 in reps13:
            a, b, c, e = ((rep13 >> i) & 1 for i in range(4))
            qcode = pack_q((a1 * 1, a * 8))
            left = c * 2
            right = e * 2
            tau = b * (1 << 15)  # y^4
            orbit_id = target(qcode, left, right, tau)
            stable_1_13[(a1, rep13)] = orbit_id
            for signature13 in p13[rep13]:
                signatures[orbit_id].add(tuple(sorted(p1[a1] + signature13)))
            witnesses[orbit_id].append({
                "split": "(1)+(1,3)",
                "factor_1_representative": a1,
                "factor_13_representative": rep13,
            })

    ambiguous = {key: value for key, value in signatures.items() if len(value) > 1}
    decomposable_records = [
        {
            "target_orbit_id": orbit_id,
            "atomic_signatures": [list(value) for value in sorted(signatures[orbit_id])],
            "witnesses": witnesses[orbit_id],
        }
        for orbit_id in sorted(signatures)
    ]

    # Every orientation and every common-factor orbit for total profile (1,1,3).
    maps = []
    counterexamples = []

    def audit_map(varying_profile, common_profile, common_rep, domain, image_function):
        fibers: dict[int, list[int]] = defaultdict(list)
        for varying_rep in domain:
            fibers[image_function(varying_rep)].append(varying_rep)
        collisions = {target_id: values for target_id, values in fibers.items() if len(values) > 1}
        record = {
            "varying_profile": varying_profile,
            "common_profile": common_profile,
            "common_representative": common_rep,
            "domain_orbits": len(domain),
            "image_orbits": len(fibers),
            "injective": not collisions,
        }
        maps.append(record)
        for target_id, values in collisions.items():
            counterexamples.append({
                **record,
                "target_orbit_id": target_id,
                "distinct_varying_representatives": values,
            })

    audit_map("(1,1)", "(3)", 0, reps11, lambda qrep: stable11[qrep])
    for qrep in reps11:
        audit_map("(3)", "(1,1)", qrep, (0,), lambda _zero, qrep=qrep: stable11[qrep])
    for rep13 in reps13:
        audit_map("(1)", "(1,3)", rep13, (0, 1), lambda a1, rep13=rep13: stable_1_13[(a1, rep13)])
    for a1 in (0, 1):
        audit_map("(1,3)", "(1)", a1, reps13, lambda rep13, a1=a1: stable_1_13[(a1, rep13)])

    assert len(maps) == 17
    return {
        "factor_profiles": {
            "(1)": {"orbits": 2},
            "(3)": {"orbits": 1},
            "(1,1)": {"orbits": len(reps11)},
            "(1,3)": {"raw_square_zero": 8, "orbits": len(reps13)},
        },
        "block_witnesses": len(reps11) + 2 * len(reps13),
        "decomposable_orbits": len(signatures),
        "indecomposable_orbits": orbit_count - len(signatures),
        "ambiguous_atomic_multiset_orbits": len(ambiguous),
        "decomposable_records": decomposable_records,
        "ambiguous_records": {
            str(key): [list(value) for value in sorted(values)]
            for key, values in ambiguous.items()
        },
        "cancellation": {
            "target_profile": "(1,1,3)",
            "stabilization_maps_checked": len(maps),
            "maps": maps,
            "counterexample_count": len(counterexamples),
            "counterexamples": counterexamples,
            "finite_window_only": True,
        },
    }


# Symbolic ANF equations in the raw 28 coordinates.
SymPoly = frozenset[tuple[int, ...]]


def sym_add(left: SymPoly, right: SymPoly) -> SymPoly:
    return frozenset(set(left) ^ set(right))


def sym_mul(left: SymPoly, right: SymPoly) -> SymPoly:
    result: set[tuple[int, ...]] = set()
    for first in left:
        for second in right:
            term = tuple(sorted(first + second))
            if term in result:
                result.remove(term)
            else:
                result.add(term)
    return frozenset(result)


def weighted_words(degree: int):
    if degree == 0:
        return ((),)
    if degree < 0:
        return ()
    answer = []
    for generator, weight in enumerate(WEIGHTS):
        for tail in weighted_words(degree - weight):
            answer.append((generator,) + tail)
    return tuple(answer)


def symbolic_equations():
    bases = {degree: weighted_words(degree) for degree in range(6)}
    parameter_names = [
        *(f"d{g}_{''.join(GEN_NAMES[i] for i in word)}" for g in ("x", "y") for word in itertools.product((0, 1), repeat=2)),
        "dz_xz", "dz_yz", "dz_zx", "dz_zy",
        *(f"dz_{''.join(GEN_NAMES[i] for i in word)}" for word in itertools.product((0, 1), repeat=4)),
    ]
    assert len(parameter_names) == 28
    images: list[dict[tuple[int, ...], SymPoly]] = [{}, {}, {}]
    parameter = 0
    for generator in (0, 1):
        for word in itertools.product((0, 1), repeat=2):
            images[generator][word] = frozenset({(parameter,)})
            parameter += 1
    for word in ((0, 2), (1, 2), (2, 0), (2, 1)):
        images[2][word] = frozenset({(parameter,)})
        parameter += 1
    for word in itertools.product((0, 1), repeat=4):
        images[2][word] = frozenset({(parameter,)})
        parameter += 1
    assert parameter == 28

    def derivation_word(word):
        result: dict[tuple[int, ...], SymPoly] = {}
        for position, generator in enumerate(word):
            for replacement, coefficient in images[generator].items():
                target = word[:position] + replacement + word[position + 1 :]
                value = sym_add(result.get(target, frozenset()), coefficient)
                if value:
                    result[target] = value
                elif target in result:
                    del result[target]
        return result

    equations = []
    for generator, weight in enumerate(WEIGHTS):
        d2: dict[tuple[int, ...], SymPoly] = {}
        for source, outer in images[generator].items():
            for target, inner in derivation_word(source).items():
                value = sym_add(d2.get(target, frozenset()), sym_mul(outer, inner))
                if value:
                    d2[target] = value
                elif target in d2:
                    del d2[target]
        for word in bases[weight + 2]:
            polynomial = d2.get(word, frozenset())
            equations.append({
                "generator": GEN_NAMES[generator],
                "word": "".join(GEN_NAMES[i] for i in word),
                "monomials": [list(term) for term in sorted(polynomial)],
                "identically_zero": not polynomial,
            })
    assert len(equations) == 62
    assert sum(not item["identically_zero"] for item in equations) == 56
    return parameter_names, equations


def write_summary(result):
    lines = [
        "# F₂ profile (1,1,3)：冻结摘要",
        "",
        f"- 原始参数 28 位，形式方程槽 62，其中 56 个非零。",
        f"- coassociative q：28 个 based 点、8 个 GL₂ 轨道。",
        f"- raw square-zero differential：{result['exact_results']['raw_square_zero_differentials']}。",
        f"- 完整三角自同构群阶 1536；严格 DG 同构类：{result['exact_results']['DG_isomorphism_classes']}。",
        f"- coproduct：{result['coproduct']['decomposable_orbits']} 个可分解，"
        f"{result['coproduct']['indecomposable_orbits']} 个原子，"
        f"原子多重集歧义 {result['coproduct']['ambiguous_atomic_multiset_orbits']}。",
        f"- 固定总 profile (1,1,3) 的 17 个稳定化映射中 cancellation 反例 "
        f"{result['coproduct']['cancellation']['counterexample_count']}。",
        "",
        "分类使用经逐词符号核验的非幺 bar 复形 C³→C⁴→C⁵；"
        "独立 verifier 不 import 主实现并使用 literal-word 多项式。",
    ]
    SUMMARY_OUTPUT.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()

    parameter_names, equations = symbolic_equations()
    blocks, qcodes = build_blocks()
    objects, orbit_records, object_to_orbit = classify_objects(blocks)
    raw_square_zero = sum(1 << block.dim_z4 for block in blocks.values())
    quotient_objects = len(objects)
    assert sum(record["full_orbit_size"] for record in orbit_records) == raw_square_zero
    burnside = burnside_certificate(blocks, len(orbit_records))
    coproduct = coproduct_and_cancellation(blocks, object_to_orbit, len(orbit_records))

    orbit_histogram = Counter(record["full_orbit_size"] for record in orbit_records)
    stabilizer_histogram = Counter(record["full_stabilizer_size"] for record in orbit_records)
    equations_payload = {
        "profile": [1, 1, 3],
        "parameter_names": parameter_names,
        "equation_slots": len(equations),
        "nonzero_equations": sum(not item["identically_zero"] for item in equations),
        "equations": equations,
    }
    equations_digest = hashlib.sha256(
        json.dumps(equations_payload, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()

    result = {
        "schema_version": "1.0",
        "field": "F2",
        "profile": [1, 1, 3],
        "conventions": {
            "differential_degree": 1,
            "isomorphism": "strict degree-preserving unital DG-algebra isomorphism",
            "general_differential": "du=q(u); dz=tau+Lz+zR",
            "structural_quotient": "(q, ordered characters L,R, [tau] in HH^4_nu) / GL2",
            "bar_complex": "delta_3:C^3->C^4 supplies z-translations; delta_4:C^4->C^5 supplies square-zero",
        },
        "exact_results": {
            "parameter_bits": 28,
            "raw_candidates": 1 << 28,
            "d2_equation_slots": len(equations),
            "nonzero_formal_equations": sum(not item["identically_zero"] for item in equations),
            "coassociative_q_maps": len(qcodes),
            "coassociative_q_GL2_orbits": len(q_orbits(qcodes)),
            "ordered_character_blocks": len(blocks),
            "raw_square_zero_differentials": raw_square_zero,
            "translation_quotient_objects_before_GL2": quotient_objects,
            "graded_automorphism_group_order": 1536,
            "DG_isomorphism_classes": len(orbit_records),
            "orbit_size_histogram": dict(sorted(orbit_histogram.items())),
            "stabilizer_size_histogram": dict(sorted(stabilizer_histogram.items())),
            "burnside_fixed_sum": sum(item["fixed_square_zero_differentials"] for item in burnside),
            "equations_certificate_sha256": equations_digest,
        },
        "q_types": q_type_records(qcodes, blocks, orbit_records),
        "block_dimension_histogram": {
            "dim_Z4": dict(sorted(Counter(block.dim_z4 for block in blocks.values()).items())),
            "dim_B4": dict(sorted(Counter(block.rank_d3 for block in blocks.values()).items())),
            "dim_HH4": dict(sorted(Counter(block.dim_hh4 for block in blocks.values()).items())),
        },
        "coproduct": coproduct,
        "burnside": burnside,
        "orbit_representatives": orbit_records,
    }
    result["global_certificate_sha256"] = hashlib.sha256(
        json.dumps(result, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()

    if not args.check_only:
        EQUATIONS_OUTPUT.write_text(
            json.dumps(equations_payload, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )
        OUTPUT.write_text(
            json.dumps(result, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )
        write_summary(result)

    print(json.dumps({
        "status": "PASS",
        "raw_square_zero": raw_square_zero,
        "orbits": len(orbit_records),
        "decomposable": coproduct["decomposable_orbits"],
        "indecomposable": coproduct["indecomposable_orbits"],
        "ambiguous": coproduct["ambiguous_atomic_multiset_orbits"],
        "cancellation_counterexamples": coproduct["cancellation"]["counterexample_count"],
        "global_certificate_sha256": result["global_certificate_sha256"],
    }, indent=2))


if __name__ == "__main__":
    main()
