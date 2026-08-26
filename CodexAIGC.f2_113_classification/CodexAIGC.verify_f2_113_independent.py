#!/usr/bin/env python3
"""Independent literal-word verifier for the F2 profile (1,1,3) census.

This file does not import the primary classifier.  Polynomials are frozensets
of literal words, addition is symmetric difference, multiplication is word
concatenation, d^2 is evaluated by literal replacement, and GL2 acts by
literal substitution/conjugation.  Bit masks are used only as serialization
coordinates and for elementary F2 linear algebra.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter, defaultdict
from pathlib import Path


HERE = Path(__file__).resolve().parent
PRIMARY = HERE / "CodexAIGC.f2_113_classification.json"
EQUATIONS = HERE / "CodexAIGC.f2_113_equations.json"
OUTPUT = HERE / "CodexAIGC.independent_verification.json"

Poly = frozenset[str]
LETTERS = ("x", "y")
WORDS = {
    degree: tuple("".join(word) for word in itertools.product(LETTERS, repeat=degree))
    for degree in range(6)
}


def plus(*polys: Poly) -> Poly:
    answer: set[str] = set()
    for poly in polys:
        answer.symmetric_difference_update(poly)
    return frozenset(answer)


def times(left: Poly, right: Poly) -> Poly:
    return plus(*(frozenset((a + b,)) for a in left for b in right))


def mask_poly(mask: int, degree: int) -> Poly:
    return frozenset(word for i, word in enumerate(WORDS[degree]) if (mask >> i) & 1)


def poly_mask(poly: Poly, degree: int) -> int:
    index = {word: i for i, word in enumerate(WORDS[degree])}
    assert poly <= frozenset(index)
    return sum(1 << index[word] for word in poly)


def vector_poly(mask: int) -> Poly:
    return frozenset(LETTERS[i] for i in range(2) if (mask >> i) & 1)


def vector_mask(poly: Poly) -> int:
    assert poly <= frozenset(LETTERS)
    return sum(1 << LETTERS.index(letter) for letter in poly)


State = tuple[Poly, Poly, Poly]  # dx, dy, dz
Auto = tuple[Poly, Poly]        # images of x,y; z is fixed for quotient action


def differential_word(word: str, state: State) -> Poly:
    images = {"x": state[0], "y": state[1], "z": state[2]}
    return plus(*(
        frozenset((word[:position] + replacement + word[position + 1 :],))
        for position, letter in enumerate(word)
        for replacement in images[letter]
    ))


def differential(poly: Poly, state: State) -> Poly:
    return plus(*(differential_word(word, state) for word in poly))


def substitute_word(word: str, auto: Auto, z_image: Poly = frozenset(("z",))) -> Poly:
    images = {"x": auto[0], "y": auto[1], "z": z_image}
    answer = frozenset(("",))
    for letter in word:
        answer = times(answer, images[letter])
    return answer


def substitute(poly: Poly, auto: Auto, z_image: Poly = frozenset(("z",))) -> Poly:
    return plus(*(substitute_word(word, auto, z_image) for word in poly))


def compose(outer: Auto, inner: Auto) -> Auto:
    return tuple(substitute(image, outer) for image in inner)  # type: ignore[return-value]


NONZERO_VECTORS = (
    frozenset(("x",)),
    frozenset(("y",)),
    frozenset(("x", "y")),
)
GL2: tuple[Auto, ...] = tuple(
    (first, second)
    for first in NONZERO_VECTORS
    for second in NONZERO_VECTORS
    if first != second
)
IDENTITY: Auto = (frozenset(("x",)), frozenset(("y",)))


def inverse(auto: Auto) -> Auto:
    candidates = [
        candidate for candidate in GL2
        if compose(auto, candidate) == IDENTITY
        and compose(candidate, auto) == IDENTITY
    ]
    assert len(candidates) == 1
    return candidates[0]


def auto_columns(auto: Auto) -> tuple[int, int]:
    return vector_mask(auto[0]), vector_mask(auto[1])


def q_state(qcode: int, left: int = 0, right: int = 0, tau: int = 0) -> State:
    qx = mask_poly(qcode & 15, 2)
    qy = mask_poly((qcode >> 4) & 15, 2)
    dz = mask_poly(tau, 4)
    dz = plus(
        dz,
        frozenset(letter + "z" for letter in vector_poly(left)),
        frozenset("z" + letter for letter in vector_poly(right)),
    )
    return qx, qy, dz


def parse_state(state: State) -> tuple[int, int, int, int]:
    qcode = poly_mask(state[0], 2) | (poly_mask(state[1], 2) << 4)
    tau = poly_mask(frozenset(word for word in state[2] if "z" not in word), 4)
    left = vector_mask(frozenset(word[0] for word in state[2] if len(word) == 2 and word[1] == "z"))
    right = vector_mask(frozenset(word[1] for word in state[2] if len(word) == 2 and word[0] == "z"))
    assert state == q_state(qcode, left, right, tau)
    return qcode, left, right, tau


def conjugate_h0(data: tuple[int, int, int, int], auto: Auto) -> tuple[int, int, int, int]:
    state = q_state(*data)
    inv = inverse(auto)
    inverse_images = (inv[0], inv[1], frozenset(("z",)))
    images = tuple(
        substitute(differential(preimage, state), auto)
        for preimage in inverse_images
    )
    return parse_state(images)  # type: ignore[arg-type]


def high_echelon(vectors) -> dict[int, int]:
    basis: dict[int, int] = {}
    for original in vectors:
        value = original
        for pivot in sorted(basis, reverse=True):
            if (value >> pivot) & 1:
                value ^= basis[pivot]
        if value:
            basis[value.bit_length() - 1] = value
    return basis


def reduce_value(value: int, basis: dict[int, int]) -> int:
    for pivot in sorted(basis, reverse=True):
        if (value >> pivot) & 1:
            value ^= basis[pivot]
    return value


def xor_columns(columns, selector: int) -> int:
    answer = 0
    bit = 0
    while selector:
        if selector & 1:
            answer ^= columns[bit]
        selector >>= 1
        bit += 1
    return answer


def kernel_generators(columns: tuple[int, ...]) -> tuple[int, ...]:
    rows: dict[int, tuple[int, int]] = {}
    null = []
    for i, column in enumerate(columns):
        value = column
        selector = 1 << i
        for pivot in sorted(rows, reverse=True):
            if (value >> pivot) & 1:
                old, old_selector = rows[pivot]
                value ^= old
                selector ^= old_selector
        if value:
            rows[value.bit_length() - 1] = (value, selector)
        else:
            null.append(selector)
    return tuple(null)


def linear_span(generators) -> tuple[int, ...]:
    result = [0]
    for generator in generators:
        result += [value ^ generator for value in result]
    return tuple(result)


def quotient_classes(kernel: tuple[int, ...], boundary_basis: dict[int, int]) -> tuple[int, ...]:
    combined = dict(boundary_basis)
    quotient = []
    for vector in kernel:
        remainder = reduce_value(vector, combined)
        if remainder:
            quotient.append(reduce_value(vector, boundary_basis))
            combined[remainder.bit_length() - 1] = remainder
    return tuple(sorted({
        reduce_value(value, boundary_basis)
        for value in linear_span(quotient)
    }))


def delta3_literal(qcode: int, left: int, right: int, h: Poly) -> Poly:
    base = q_state(qcode, 0, 0, 0)
    return plus(
        differential(h, base),
        times(vector_poly(left), h),
        times(h, vector_poly(right)),
    )


def delta4_literal(qcode: int, left: int, right: int, tau: Poly) -> Poly:
    base = q_state(qcode, 0, 0, 0)
    return plus(
        differential(tau, base),
        times(vector_poly(left), tau),
        times(tau, vector_poly(right)),
    )


def structural_blocks():
    qcodes = []
    blocks = {}
    for qcode in range(256):
        state = q_state(qcode)
        if differential(state[0], state) or differential(state[1], state):
            continue
        qcodes.append(qcode)
        for left in range(4):
            for right in range(4):
                state_lr = q_state(qcode, left, right, 0)
                if differential(state_lr[2], state_lr):
                    continue
                d3 = tuple(
                    poly_mask(delta3_literal(qcode, left, right, frozenset((word,))), 4)
                    for word in WORDS[3]
                )
                d4 = tuple(
                    poly_mask(delta4_literal(qcode, left, right, frozenset((word,))), 5)
                    for word in WORDS[4]
                )
                boundaries = high_echelon(d3)
                kernel = kernel_generators(d4)
                assert all(xor_columns(d4, column) == 0 for column in d3)
                classes = quotient_classes(kernel, boundaries)
                blocks[(qcode, left, right)] = {
                    "d3": d3,
                    "d4": d4,
                    "boundaries": boundaries,
                    "kernel": kernel,
                    "classes": classes,
                    "dim_z": len(kernel),
                    "rank_b": len(boundaries),
                    "dim_h": len(kernel) - len(boundaries),
                }
    assert len(qcodes) == 28 and len(blocks) == 106
    return tuple(qcodes), blocks


def code(data) -> int:
    qcode, left, right, tau = data
    return qcode | (left << 8) | (right << 10) | (tau << 12)


def transform_object(data, auto: Auto, blocks):
    qcode, left, right, tau = conjugate_h0(data, auto)
    block = blocks[(qcode, left, right)]
    tau = reduce_value(tau, block["boundaries"])
    assert tau in block["classes"]
    return qcode, left, right, tau


def classify(blocks):
    objects = {
        (qcode, left, right, tau)
        for (qcode, left, right), block in blocks.items()
        for tau in block["classes"]
    }
    unseen = set(objects)
    reps = []
    lookup = {}
    while unseen:
        seed = min(unseen, key=code)
        orbit = {transform_object(seed, auto, blocks) for auto in GL2}
        rep = min(orbit, key=code)
        reps.append(rep)
        for item in orbit:
            lookup[item] = rep
        unseen.difference_update(orbit)
    reps.sort(key=code)
    rep_id = {rep: i for i, rep in enumerate(reps)}
    object_to_id = {
        item: rep_id[min((transform_object(item, auto, blocks) for auto in GL2), key=code)]
        for item in objects
    }
    return objects, tuple(reps), object_to_id


def fixed_counts(blocks, reps):
    result = []
    for auto in GL2:
        for hmask in range(256):
            h = mask_poly(hmask, 3)
            fixed = 0
            for (qcode, left, right), block in blocks.items():
                base = (qcode, left, right, 0)
                moved = conjugate_h0(base, auto)
                if moved[:3] != base[:3]:
                    continue
                columns = tuple(
                    basis ^ poly_mask(substitute(mask_poly(basis, 4), auto), 4)
                    for basis in block["kernel"]
                )
                image = high_echelon(columns)
                rhs = poly_mask(delta3_literal(qcode, left, right, h), 4)
                if reduce_value(rhs, image) == 0:
                    fixed += 1 << (block["dim_z"] - len(image))
            result.append(fixed)
    assert len(result) == 1536 and sum(result) == 1536 * len(reps)
    return tuple(result)


def factor_audit(blocks, object_to_id, orbit_count):
    # P11 q representatives and recursive signatures.
    qcodes = tuple(qcode for qcode in range(256) if differential(q_state(qcode)[0], q_state(qcode)) == frozenset() and differential(q_state(qcode)[1], q_state(qcode)) == frozenset())
    def q_transform(qcode, auto):
        return conjugate_h0((qcode, 0, 0, 0), auto)[0]
    reps11 = sorted({min(q_transform(q, auto) for auto in GL2) for q in qcodes})
    p1 = {0: ("Atom(1)[0]",), 1: ("Atom(1)[1]",)}
    diag = defaultdict(set)
    for a, b in ((0, 0), (0, 1), (1, 1)):
        q = a | ((b * 8) << 4)
        rep = min(q_transform(q, auto) for auto in GL2)
        diag[rep].add(tuple(sorted((p1[a][0], p1[b][0]))))
    p11 = {rep: diag.get(rep, {(f"Atom(1,1)[{i}]",)}) for i, rep in enumerate(reps11)}

    # P13 direct literal d^2 and z -> z+x^3 conjugation.
    valid13 = []
    def state13(number):
        a, b, c, e = ((number >> i) & 1 for i in range(4))
        return (
            frozenset(("xx",)) if a else frozenset(),
            frozenset(),
            plus(
                frozenset(("xxxx",)) if b else frozenset(),
                frozenset(("xz",)) if c else frozenset(),
                frozenset(("zx",)) if e else frozenset(),
            ),
        )
    def shift13(number):
        state = state13(number)
        zimage = frozenset(("z", "xxx"))
        # phi d phi^-1; phi is its own inverse here.
        images = (
            substitute(differential(frozenset(("x",)), state), IDENTITY, zimage),
            substitute(differential(zimage, state), IDENTITY, zimage),
        )
        dx = "xx" in images[0]
        dz = images[1]
        return int(dx) | (("xxxx" in dz) << 1) | (("xz" in dz) << 2) | (("zx" in dz) << 3)
    for number in range(16):
        state = state13(number)
        if not differential(state[0], state) and not differential(state[2], state):
            valid13.append(number)
    reps13 = sorted({min(number, shift13(number)) for number in valid13})
    assert len(valid13) == 8 and len(reps13) == 6
    p13 = {
        rep: ({(p1[rep][0], "Atom(3)[0]")} if rep in (0, 1) else {(f"Atom(1,3)[{i}]",)})
        for i, rep in enumerate(reps13)
    }

    def target(qcode, left, right, tau):
        block = blocks[(qcode, left, right)]
        obj = (qcode, left, right, reduce_value(tau, block["boundaries"]))
        return object_to_id[obj]

    signatures = defaultdict(set)
    stable11 = {}
    for qrep in reps11:
        target_id = target(qrep, 0, 0, 0)
        stable11[qrep] = target_id
        for sig in p11[qrep]:
            signatures[target_id].add(tuple(sorted(sig + ("Atom(3)[0]",))))

    stable113 = {}
    for a1 in (0, 1):
        for rep in reps13:
            a, b, c, e = ((rep >> i) & 1 for i in range(4))
            qcode = a1 | ((a * 8) << 4)
            target_id = target(qcode, c * 2, e * 2, b * (1 << 15))
            stable113[(a1, rep)] = target_id
            for sig in p13[rep]:
                signatures[target_id].add(tuple(sorted(p1[a1] + sig)))

    maps = 0
    collisions = []
    def injective(domain, function):
        nonlocal maps
        maps += 1
        fibers = defaultdict(list)
        for value in domain:
            fibers[function(value)].append(value)
        collisions.extend(values for values in fibers.values() if len(values) > 1)
    injective(reps11, lambda q: stable11[q])
    for q in reps11:
        injective((0,), lambda _zero, q=q: stable11[q])
    for rep in reps13:
        injective((0, 1), lambda a, rep=rep: stable113[(a, rep)])
    for a in (0, 1):
        injective(reps13, lambda rep, a=a: stable113[(a, rep)])
    assert maps == 17
    return {
        "decomposable_orbits": len(signatures),
        "indecomposable_orbits": orbit_count - len(signatures),
        "ambiguous": sum(len(value) > 1 for value in signatures.values()),
        "decomposable_ids": sorted(signatures),
        "signatures": {str(k): [list(v) for v in sorted(values)] for k, values in signatures.items()},
        "stabilization_maps": maps,
        "cancellation_counterexamples": len(collisions),
    }


def sha256(path: Path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    primary = json.loads(PRIMARY.read_text(encoding="utf-8"))
    equations = json.loads(EQUATIONS.read_text(encoding="utf-8"))

    assert equations["equation_slots"] == 62
    assert equations["nonzero_equations"] == 56

    qcodes, blocks = structural_blocks()

    # Every raw structural solution is checked by literal d^2.
    raw_count = 0
    equation_checks = 0
    parameter_equations = equations["equations"]
    for (qcode, left, right), block in blocks.items():
        for tau in linear_span(block["kernel"]):
            state = q_state(qcode, left, right, tau)
            assert not differential(state[0], state)
            assert not differential(state[1], state)
            assert not differential(state[2], state)
            raw_number = qcode | (left << 8) | (right << 10) | (tau << 12)
            for equation in parameter_equations:
                value = 0
                for monomial in equation["monomials"]:
                    term = 1
                    for parameter in monomial:
                        term &= (raw_number >> parameter) & 1
                    value ^= term
                assert value == 0
                equation_checks += 1
            raw_count += 1

    objects, reps, object_to_id = classify(blocks)
    burnside = fixed_counts(blocks, reps)
    factors = factor_audit(blocks, object_to_id, len(reps))

    # Cross every orbit representative and full stabilizer formula.
    primary_records = primary["orbit_representatives"]
    assert len(primary_records) == len(reps)
    orbit_hist = Counter()
    stabilizer_hist = Counter()
    for rep, frozen in zip(reps, primary_records):
        assert code(rep) == frozen["canonical_code"]
        block = blocks[rep[:3]]
        p_stabilizer = sum(transform_object(rep, auto, blocks) == rep for auto in GL2)
        stabilizer = p_stabilizer * (1 << (8 - block["rank_b"]))
        orbit_size = 1536 // stabilizer
        assert stabilizer == frozen["full_stabilizer_size"]
        assert orbit_size == frozen["full_orbit_size"]
        orbit_hist[orbit_size] += 1
        stabilizer_hist[stabilizer] += 1

    exact = primary["exact_results"]
    assert raw_count == exact["raw_square_zero_differentials"] == 70432
    assert len(objects) == exact["translation_quotient_objects_before_GL2"] == 65656
    assert len(reps) == exact["DG_isomorphism_classes"] == 11098
    assert Counter({int(k): v for k, v in exact["orbit_size_histogram"].items()}) == orbit_hist
    assert Counter({int(k): v for k, v in exact["stabilizer_size_histogram"].items()}) == stabilizer_hist
    assert list(burnside) == [item["fixed_square_zero_differentials"] for item in primary["burnside"]]
    assert factors["decomposable_orbits"] == primary["coproduct"]["decomposable_orbits"]
    assert factors["indecomposable_orbits"] == primary["coproduct"]["indecomposable_orbits"]
    assert factors["ambiguous"] == primary["coproduct"]["ambiguous_atomic_multiset_orbits"]
    assert factors["stabilization_maps"] == primary["coproduct"]["cancellation"]["stabilization_maps_checked"]
    assert factors["cancellation_counterexamples"] == primary["coproduct"]["cancellation"]["counterexample_count"]

    primary_decomp = {
        record["target_orbit_id"]: {tuple(sig) for sig in record["atomic_signatures"]}
        for record in primary["coproduct"]["decomposable_records"]
    }
    independent_decomp = {
        int(k): {tuple(sig) for sig in values}
        for k, values in factors["signatures"].items()
    }
    assert primary_decomp == independent_decomp

    # Full triangular group law, verified as the literal substitution formula
    # (P,h)(Q,k)=(PQ,h+P^3 k) for all 1536^2 ordered pairs.
    group_law_checks = 0
    transformed_h = {
        (i, h): poly_mask(substitute(mask_poly(h, 3), auto), 3)
        for i, auto in enumerate(GL2)
        for h in range(256)
    }
    matrix_lookup = {auto: i for i, auto in enumerate(GL2)}
    for i, outer in enumerate(GL2):
        for h in range(256):
            for j, inner in enumerate(GL2):
                composed_auto = compose(outer, inner)
                assert composed_auto in matrix_lookup
                # It suffices to loop k: equality is literal on generators.
                for k in range(256):
                    formula_h = h ^ transformed_h[(i, k)]
                    literal_z = substitute(
                        frozenset(("z",)) | mask_poly(k, 3),
                        outer,
                        frozenset(("z",)) | mask_poly(h, 3),
                    )
                    assert literal_z == (frozenset(("z",)) | mask_poly(formula_h, 3))
                    group_law_checks += 1

    result = {
        "status": "PASS",
        "implementation": "literal-word frozenset d^2 and literal substitution; imports no primary code",
        "primary_sha256": sha256(PRIMARY),
        "equations_sha256": sha256(EQUATIONS),
        "coassociative_q": len(qcodes),
        "ordered_character_blocks": len(blocks),
        "raw_square_zero_checked_literally": raw_count,
        "ANF_equation_evaluations_on_valid_states": equation_checks,
        "translation_quotient_objects": len(objects),
        "orbits_cross_checked": len(reps),
        "burnside_group_elements_cross_checked": len(burnside),
        "full_group_law_ordered_pairs_checked": group_law_checks,
        "coproduct": {
            "decomposable": factors["decomposable_orbits"],
            "indecomposable": factors["indecomposable_orbits"],
            "ambiguous": factors["ambiguous"],
        },
        "cancellation": {
            "stabilization_maps": factors["stabilization_maps"],
            "counterexamples": factors["cancellation_counterexamples"],
            "finite_window_only": True,
        },
    }
    result["certificate_sha256"] = hashlib.sha256(
        json.dumps(result, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()
    if not args.check_only:
        OUTPUT.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
