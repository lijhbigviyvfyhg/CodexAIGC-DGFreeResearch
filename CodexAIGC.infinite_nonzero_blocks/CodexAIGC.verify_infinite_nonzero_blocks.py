#!/usr/bin/env python3
"""Verify the seven nonzero blocks in the minimal (1,1,2) classification.

The script has three independent layers.

1. Integral nonunital Hochschild bar matrices for B1--B5, with Smith forms.
2. Symbolic automorphism and induced HH^3-character checks over Q(a,b).
3. Direct prime-field enumeration for p=2,3,5,7, including characters,
   algebra automorphisms, character-pair orbits, bar ranks, and stabilizers.

The mathematical report explains why B7 is a family over a general field and
why the finite-field total 26 is a strict k-rational orbit count.  It does not
claim a classification of full automorphism/character schemes or quotient
stacks.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path
from typing import Iterable, Sequence

from sympy import Matrix, Symbol, diag, kronecker_product, simplify
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import GF, ZZ
from sympy.polys.matrices import DomainMatrix


ROOT = Path(__file__).resolve().parent
CERTIFICATE = ROOT / "CodexAIGC.infinite_nonzero_blocks_certificate.json"
MANIFEST = ROOT / "CodexAIGC.manifest.json"
PRIMES = (2, 3, 5, 7)

Vector = tuple[int, int]
Matrix2 = tuple[int, int, int, int]


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def table(
    ee: tuple[int, int],
    ef: tuple[int, int],
    fe: tuple[int, int],
    ff: tuple[int, int],
) -> list[list[tuple[int, int]]]:
    return [[ee, ef], [fe, ff]]


ZERO = (0, 0)
E = (1, 0)
F = (0, 1)

INTEGRAL_TABLES = {
    "B1": table(E, ZERO, ZERO, ZERO),
    "B2": table(ZERO, ZERO, ZERO, E),
    "B3": table(E, F, ZERO, ZERO),
    "B4": table(E, ZERO, F, ZERO),
    "B5": table(E, F, F, ZERO),
}

CHARACTERS = {
    "B1": [ZERO, E],
    "B2": [ZERO],
    "B3": [ZERO, E],
    "B4": [ZERO, E],
    "B5": [ZERO, E],
}


def integer_delta(
    multiplication: list[list[tuple[int, int]]],
    left: tuple[int, int],
    right: tuple[int, int],
    degree: int,
) -> Matrix:
    """Matrix of the nonunital Hochschild coboundary C^n -> C^(n+1)."""

    source_words = list(itertools.product(range(2), repeat=degree))
    source_index = {word: index for index, word in enumerate(source_words)}
    target_words = list(itertools.product(range(2), repeat=degree + 1))
    output = [[0] * len(source_words) for _ in target_words]
    for row, word in enumerate(target_words):
        output[row][source_index[word[1:]]] += left[word[0]]
        for position in range(degree):
            sign = (-1) ** (position + 1)
            product = multiplication[word[position]][word[position + 1]]
            for basis_index, coefficient in enumerate(product):
                if coefficient:
                    shortened = word[:position] + (basis_index,) + word[position + 2 :]
                    output[row][source_index[shortened]] += sign * coefficient
        output[row][source_index[word[:-1]]] += (-1) ** (degree + 1) * right[word[-1]]
    return Matrix(output)


def smith_factors(matrix: Matrix) -> list[int]:
    smith = smith_normal_form(matrix, domain=ZZ)
    return [
        abs(int(smith[index, index]))
        for index in range(min(smith.shape))
        if smith[index, index]
    ]


def smith_certificate() -> list[dict[str, object]]:
    records: list[dict[str, object]] = []
    for block, multiplication in INTEGRAL_TABLES.items():
        for left, right in itertools.product(CHARACTERS[block], repeat=2):
            delta2 = integer_delta(multiplication, left, right, 2)
            delta3 = integer_delta(multiplication, left, right, 3)
            assert delta3 * delta2 == Matrix.zeros(16, 4)
            factors2 = smith_factors(delta2)
            factors3 = smith_factors(delta3)
            assert set(factors2 + factors3) <= {1}
            hh3 = 8 - len(factors2) - len(factors3)
            records.append(
                {
                    "block": block,
                    "left_character": list(left),
                    "right_character": list(right),
                    "rank_delta2_every_field": len(factors2),
                    "rank_delta3_every_field": len(factors3),
                    "HH3_dimension_every_field": hh3,
                    "all_nonzero_Smith_factors_are_1": True,
                }
            )
    assert [r for r in records if r["HH3_dimension_every_field"]] == [
        records[0],
        records[4],
        records[16],
    ]
    return records


def symbolic_vector_add(left: Matrix, right: Matrix) -> Matrix:
    return Matrix([simplify(left[i] + right[i]) for i in range(2)])


def symbolic_vector_scale(scalar: object, vector: Sequence[object]) -> Matrix:
    return Matrix([simplify(scalar * vector[0]), simplify(scalar * vector[1])])


def symbolic_multiply(
    multiplication: list[list[tuple[object, object]]], left: Matrix, right: Matrix
) -> Matrix:
    output = Matrix([0, 0])
    for i in range(2):
        for j in range(2):
            output = symbolic_vector_add(
                output,
                symbolic_vector_scale(left[i] * right[j], multiplication[i][j]),
            )
    return output.applyfunc(simplify)


def assert_symbolic_automorphism(
    multiplication: list[list[tuple[object, object]]], matrix: Matrix
) -> None:
    basis = (Matrix([1, 0]), Matrix([0, 1]))
    for i in range(2):
        for j in range(2):
            product = Matrix(multiplication[i][j])
            left = (matrix * product).applyfunc(simplify)
            right = symbolic_multiply(multiplication, matrix * basis[i], matrix * basis[j])
            assert left == right


def symbolic_certificate() -> dict[str, object]:
    a = Symbol("a")
    b = Symbol("b", nonzero=True)
    u = Symbol("u", nonzero=True)
    d = Symbol("d", nonzero=True)

    automorphisms = {
        "B1": diag(1, u),
        "B2": Matrix([[b**2, a], [0, b]]),
        "B3": Matrix([[1, 0], [a, b]]),
        "B4": Matrix([[1, 0], [a, b]]),
        "B5": diag(1, u),
    }
    for block, matrix in automorphisms.items():
        assert_symbolic_automorphism(INTEGRAL_TABLES[block], matrix)

    # B6 in primitive-idempotent coordinates and B7 in char != 2.
    b6 = table(E, ZERO, ZERO, F)
    assert_symbolic_automorphism(b6, Matrix([[0, 1], [1, 0]]))
    b7 = [[E, F], [F, (d, 0)]]
    assert_symbolic_automorphism(b7, diag(1, -1))

    # Imperfect characteristic-two boundary.  Treat a as transcendental over
    # F2, so t^2=a is a genuine purely inseparable quadratic field extension.
    a2 = Symbol("a2")
    purely_inseparable_b7 = [[E, F], [F, (a2, 0)]]
    pi_delta2 = integer_delta(purely_inseparable_b7, ZERO, ZERO, 2)
    pi_delta3 = integer_delta(purely_inseparable_b7, ZERO, ZERO, 3)
    gf2a = GF(2).frac_field(a2)
    pi_rank2 = DomainMatrix.from_Matrix(pi_delta2).convert_to(gf2a).rank()
    pi_rank3 = DomainMatrix.from_Matrix(pi_delta3).convert_to(gf2a).rank()
    assert (pi_rank2, pi_rank3, 8 - pi_rank2 - pi_rank3) == (2, 6, 0)

    representatives = {
        "B1": Matrix([0, 0, 0, 0, 0, 0, 0, 1]),
        "B2": Matrix([0, 0, 0, 1, 0, 1, 0, 0]),
        "B5": Matrix([0, 0, 0, 0, 0, 0, 0, 1]),
    }
    weights: dict[str, str] = {}
    for block in ("B1", "B2", "B5"):
        matrix = automorphisms[block]
        pullback = kronecker_product(matrix.inv(), matrix.inv(), matrix.inv()).T
        transformed = (pullback * representatives[block]).applyfunc(simplify)
        if block in ("B1", "B5"):
            expected_weight = u ** -3
            assert (transformed - expected_weight * representatives[block]).applyfunc(simplify) == Matrix.zeros(8, 1)
            weights[block] = "u^-3"
        else:
            expected_weight = b ** -4
            difference = (transformed - expected_weight * representatives[block]).applyfunc(simplify)
            delta2 = integer_delta(INTEGRAL_TABLES[block], ZERO, ZERO, 2)
            # The discrepancy is (-2*a/b^5) times the yyy boundary.
            assert difference == (-2 * a / b**5) * delta2[:, 2]
            weights[block] = "b^-4 (the additive parameter acts trivially on HH3)"

    return {
        "k_point_automorphism_formulas_verified": sorted(automorphisms) + ["B6", "B7_char_not_2"],
        "HH3_generators": {
            "B1_(0,0)": "theta(f,f,f)=1",
            "B2_(0,0)": "theta(e,f,f)=theta(f,e,f)=1",
            "B5_(epsilon,epsilon)": "theta(f,f,f)=1",
        },
        "Aut_pullback_weights_before_z_scaling": weights,
        "purely_inseparable_char2_B7_audit": {
            "field": "GF(2)(a2)",
            "algebra": "GF(2)(a2)[t]/(t^2-a2)",
            "rank_delta2_zero_character": pi_rank2,
            "rank_delta3_zero_character": pi_rank3,
            "HH3_dimension": 8 - pi_rank2 - pi_rank3,
            "conceptual_reason": "for any unital B with zero left/right action, insertion of 1 contracts the nonunital bar cochain complex",
        },
        "scheme_level_boundary_observations_not_a_classification": {
            "B5_char2_Aut_R_points_contains": "f maps to r*e+u*f with r^2=0 and u a unit; this is alpha_2 semidirect Gm and reduces to u in k^times on field-valued points",
            "B5_character_scheme_warning": "the unit-character branch has a y^2=0 infinitesimal direction; the full Aut/character-scheme action and quotient are not classified here",
            "purely_inseparable_B7_Aut_R_points": "t maps to r+u*t, u a unit, r^2+a*(u^2-1)=0",
            "purely_inseparable_B7_character_functor": "pairs (q,iota) with q^2=q and iota:L->qR unital; represented by Spec(k) disjoint_union Spec(L)",
            "purely_inseparable_B7_full_scheme_quotient": "not classified",
        },
    }


def inv_mod(value: int, p: int) -> int:
    if value % p == 0:
        raise ZeroDivisionError
    return pow(value, p - 2, p)


def add_vector(left: Vector, right: Vector, p: int) -> Vector:
    return ((left[0] + right[0]) % p, (left[1] + right[1]) % p)


def scale_vector(scalar: int, vector: Vector, p: int) -> Vector:
    return (scalar * vector[0] % p, scalar * vector[1] % p)


def multiply_vectors(
    multiplication: list[list[Vector]], left: Vector, right: Vector, p: int
) -> Vector:
    output = (0, 0)
    for i in range(2):
        for j in range(2):
            output = add_vector(
                output,
                scale_vector(left[i] * right[j] % p, multiplication[i][j], p),
                p,
            )
    return output


def apply_matrix(matrix: Matrix2, vector: Vector, p: int) -> Vector:
    a, b, c, d = matrix
    return ((a * vector[0] + b * vector[1]) % p, (c * vector[0] + d * vector[1]) % p)


def determinant(matrix: Matrix2, p: int) -> int:
    a, b, c, d = matrix
    return (a * d - b * c) % p


def gl2(p: int) -> list[Matrix2]:
    return [matrix for matrix in itertools.product(range(p), repeat=4) if determinant(matrix, p)]


def is_automorphism(multiplication: list[list[Vector]], matrix: Matrix2, p: int) -> bool:
    basis = (E, F)
    return all(
        apply_matrix(matrix, multiplication[i][j], p)
        == multiply_vectors(
            multiplication,
            apply_matrix(matrix, basis[i], p),
            apply_matrix(matrix, basis[j], p),
            p,
        )
        for i in range(2)
        for j in range(2)
    )


def character_value(character: Vector, vector: Vector, p: int) -> int:
    return (character[0] * vector[0] + character[1] * vector[1]) % p


def field_characters(multiplication: list[list[Vector]], p: int) -> list[Vector]:
    return [
        character
        for character in itertools.product(range(p), repeat=2)
        if all(
            character_value(character, multiplication[i][j], p)
            == character[i] * character[j] % p
            for i in range(2)
            for j in range(2)
        )
    ]


def transport_character(character: Vector, matrix: Matrix2, p: int) -> Vector:
    # chi o g; replacing g by g^-1 leaves orbit and stabilizer sizes unchanged.
    a, b, c, d = matrix
    return ((character[0] * a + character[1] * c) % p, (character[0] * b + character[1] * d) % p)


def pair_orbits(
    characters: list[Vector], automorphisms: list[Matrix2], p: int
) -> list[list[tuple[Vector, Vector]]]:
    unseen = set(itertools.product(characters, repeat=2))
    output: list[list[tuple[Vector, Vector]]] = []
    while unseen:
        seed = min(unseen)
        orbit = {
            (transport_character(seed[0], matrix, p), transport_character(seed[1], matrix, p))
            for matrix in automorphisms
        }
        assert orbit <= unseen
        unseen -= orbit
        output.append(sorted(orbit))
    return output


def modular_delta(
    multiplication: list[list[Vector]], left: Vector, right: Vector, degree: int, p: int
) -> list[list[int]]:
    source_words = list(itertools.product(range(2), repeat=degree))
    source_index = {word: index for index, word in enumerate(source_words)}
    target_words = list(itertools.product(range(2), repeat=degree + 1))
    output = [[0] * len(source_words) for _ in target_words]
    for row, word in enumerate(target_words):
        output[row][source_index[word[1:]]] = (output[row][source_index[word[1:]]] + left[word[0]]) % p
        for position in range(degree):
            sign = -1 if (position + 1) % 2 else 1
            for basis_index, coefficient in enumerate(multiplication[word[position]][word[position + 1]]):
                if coefficient:
                    shortened = word[:position] + (basis_index,) + word[position + 2 :]
                    column = source_index[shortened]
                    output[row][column] = (output[row][column] + sign * coefficient) % p
        output[row][source_index[word[:-1]]] = (
            output[row][source_index[word[:-1]]] + (-1) ** (degree + 1) * right[word[-1]]
        ) % p
    return output


def rank_mod(matrix: Sequence[Sequence[int]], p: int) -> int:
    work = [[entry % p for entry in row] for row in matrix]
    rank = 0
    width = len(work[0]) if work else 0
    for column in range(width):
        pivot = next((row for row in range(rank, len(work)) if work[row][column]), None)
        if pivot is None:
            continue
        work[rank], work[pivot] = work[pivot], work[rank]
        inverse = inv_mod(work[rank][column], p)
        for row in range(rank + 1, len(work)):
            if not work[row][column]:
                continue
            factor = work[row][column] * inverse % p
            for next_column in range(column, width):
                work[row][next_column] = (
                    work[row][next_column] - factor * work[rank][next_column]
                ) % p
        rank += 1
    return rank


def hh3_dimension(
    multiplication: list[list[Vector]], pair: tuple[Vector, Vector], p: int
) -> tuple[int, int, int]:
    delta2 = modular_delta(multiplication, pair[0], pair[1], 2, p)
    delta3 = modular_delta(multiplication, pair[0], pair[1], 3, p)
    rank2 = rank_mod(delta2, p)
    rank3 = rank_mod(delta3, p)
    return 8 - rank2 - rank3, rank2, rank3


def nonsquare(p: int) -> int:
    assert p % 2
    return next(value for value in range(2, p) if pow(value, (p - 1) // 2, p) == p - 1)


def finite_tables(p: int) -> dict[str, list[list[Vector]]]:
    if p == 2:
        # B7 = F4 in basis (1,t), t^2=t+1.
        b7_ff = (1, 1)
    else:
        b7_ff = (nonsquare(p), 0)
    return {
        "B1": table(E, ZERO, ZERO, ZERO),
        "B2": table(ZERO, ZERO, ZERO, E),
        "B3": table(E, F, ZERO, ZERO),
        "B4": table(E, ZERO, F, ZERO),
        "B5": table(E, F, F, ZERO),
        "B6": table(E, ZERO, ZERO, F),
        "B7": table(E, F, F, b7_ff),
    }


def finite_field_certificate(p: int) -> dict[str, object]:
    matrices = gl2(p)
    assert len(matrices) == p * (p - 1) ** 2 * (p + 1)
    expected_characters = [2, 1, 2, 2, 2, 3, 1]
    expected_aut = [p - 1, p * (p - 1), p * (p - 1), p * (p - 1), p - 1, 2, 2]
    expected_pair_orbits = [4, 1, 4, 4, 4, 5, 1]
    expected_contributions = [5, 2, 4, 4, 5, 5, 1]
    blocks = []
    for block_index, (block, multiplication) in enumerate(finite_tables(p).items()):
        characters = field_characters(multiplication, p)
        automorphisms = [matrix for matrix in matrices if is_automorphism(multiplication, matrix, p)]
        orbits = pair_orbits(characters, automorphisms, p)
        assert len(characters) == expected_characters[block_index]
        assert len(automorphisms) == expected_aut[block_index]
        assert len(orbits) == expected_pair_orbits[block_index]
        orbit_records = []
        contribution = 0
        for orbit in orbits:
            calculations = {hh3_dimension(multiplication, pair, p) for pair in orbit}
            assert len(calculations) == 1
            dimension, rank2, rank3 = calculations.pop()
            assert dimension in (0, 1)
            representative = orbit[0]
            pair_stabilizer = sum(
                (
                    transport_character(representative[0], matrix, p),
                    transport_character(representative[1], matrix, p),
                )
                == representative
                for matrix in automorphisms
            )
            assert pair_stabilizer * len(orbit) == len(automorphisms)
            contribution += 1 + dimension
            stabilizers = {
                "zero_HH_class_under_Aut_x_Gm": pair_stabilizer * (p - 1),
            }
            if dimension:
                stabilizers["nonzero_HH_class_under_Aut_x_Gm"] = pair_stabilizer
            orbit_records.append(
                {
                    "representative": [list(representative[0]), list(representative[1])],
                    "pair_orbit_size": len(orbit),
                    "pair_stabilizer_order": pair_stabilizer,
                    "rank_delta2": rank2,
                    "rank_delta3": rank3,
                    "HH3_dimension": dimension,
                    "full_stabilizer_orders": stabilizers,
                }
            )
        assert contribution == expected_contributions[block_index]
        blocks.append(
            {
                "block": block,
                "character_count": len(characters),
                "Aut_order": len(automorphisms),
                "ordered_pair_orbit_count": len(orbits),
                "strict_DG_orbit_contribution": contribution,
                "pair_orbits": orbit_records,
            }
        )
    vector = [record["strict_DG_orbit_contribution"] for record in blocks]
    return {"p": p, "blocks": blocks, "contribution_vector": vector, "total": sum(vector)}


def block_summary() -> list[dict[str, object]]:
    return [
        {
            "block": "B1",
            "normal_form": "e^2=e; all other products zero",
            "Aut_k_points": "g_u(e)=e, g_u(f)=u f; u in k^times",
            "characters": ["0", "epsilon"],
            "ordered_pair_orbits": 4,
            "nonzero_HH3": "(0,0), dimension 1, weight s*u^-3",
            "strict_orbits": 5,
        },
        {
            "block": "B2",
            "normal_form": "f^2=e; all other products zero",
            "Aut_k_points": "g_(a,b)(e)=b^2 e, g_(a,b)(f)=a e+b f; a in k, b in k^times",
            "characters": ["0"],
            "ordered_pair_orbits": 1,
            "nonzero_HH3": "(0,0), dimension 1, weight s*b^-4",
            "strict_orbits": 2,
        },
        {
            "block": "B3",
            "normal_form": "e^2=e, ef=f",
            "Aut_k_points": "g_(a,b)(e)=e+a f, g_(a,b)(f)=b f",
            "characters": ["0", "epsilon"],
            "ordered_pair_orbits": 4,
            "nonzero_HH3": "none",
            "strict_orbits": 4,
        },
        {
            "block": "B4",
            "normal_form": "e^2=e, fe=f",
            "Aut_k_points": "g_(a,b)(e)=e+a f, g_(a,b)(f)=b f",
            "characters": ["0", "epsilon"],
            "ordered_pair_orbits": 4,
            "nonzero_HH3": "none",
            "strict_orbits": 4,
        },
        {
            "block": "B5",
            "normal_form": "e is a unit, f^2=0",
            "Aut_k_points": "g_u(e)=e, g_u(f)=u f; in char 2 the full Aut scheme has additional alpha_2-valued points",
            "characters": ["0", "epsilon"],
            "ordered_pair_orbits": 4,
            "nonzero_HH3": "(epsilon,epsilon), dimension 1, weight s*u^-3",
            "strict_orbits": 5,
        },
        {
            "block": "B6",
            "normal_form": "k x k in primitive idempotents e,f",
            "Aut_k_points": "C2 swaps e and f",
            "characters": ["0", "pi_e", "pi_f"],
            "ordered_pair_orbits": 5,
            "nonzero_HH3": "none",
            "strict_orbits": 5,
        },
        {
            "block": "B7(L)",
            "normal_form": "a quadratic field extension L/k",
            "Aut_k_points": "C2 if separable, trivial if purely inseparable; the full purely inseparable Aut scheme is not classified here",
            "characters": ["0"],
            "ordered_pair_orbits": 1,
            "nonzero_HH3": "none (including the purely inseparable case)",
            "strict_orbits": "1 for each k-isomorphism class of L",
        },
    ]


def build_certificate() -> dict[str, object]:
    smith = smith_certificate()
    symbolic = symbolic_certificate()
    finite = [finite_field_certificate(p) for p in PRIMES]
    assert all(record["total"] == 26 for record in finite)
    return {
        "schema_version": "1.0.0",
        "material_passport": {
            "origin_skill": "academic-research-suite/experiment-agent",
            "origin_mode": "validate",
            "origin_date": "2026-08-26",
            "verification_status": "VERIFIED",
            "reproducibility_verdict": "REPRODUCIBLE",
        },
        "scope": "strict k-rational minimal (1,1,2) DG orbit sets and k-rational stabilizer groups over nonzero two-dimensional associative algebra blocks",
        "action_convention": "(g,s).(chiL,chiR,[t])=(chiL o g^-1,chiR o g^-1,[s*t o (g^-1)^tensor3]); s is inverse to the literal z-rescaling if that convention is used",
        "blocks": block_summary(),
        "integral_Smith_certificate": smith,
        "symbolic_certificate": symbolic,
        "finite_prime_field_audits": finite,
        "global_result": {
            "fixed_six_contribution_B1_to_B6": 25,
            "B7_contribution": "one per k-isomorphism class of quadratic field extensions L/k",
            "all_nonzero_blocks": "25 + cardinality(QExt_2(k))",
            "finite_field_specialization": "QExt_2(F_q) has one element, hence 26",
        },
        "coproduct_interface": {
            "proof": {
                "baseline": "one decomposable (0,0,0) class for each algebra block: 6 + cardinality(QExt_2(k))",
                "B1_extra": "B1 splits into its idempotent and zero ideals; all four nonbaseline classes remain supported in one factor and are decomposable",
                "B6_extra": "among the four nonbaseline split-etale pair orbits, three have both nonzero supports in one primitive ideal and are decomposable; the cross-support orbit connects the two ideals and is indecomposable",
                "other_blocks": "B2,B3,B4,B5 and every B7(L) are indecomposable algebras, so splitting degree-one generators is impossible; separating z requires the baseline data",
                "sum": "(6 + cardinality(QExt_2(k))) + 4 + 3 = 13 + cardinality(QExt_2(k))",
            },
            "decomposable_by_block": {
                "B1": "all 5",
                "B2": "only (0,0,0): 1 of 2",
                "B3": "only (0,0,0): 1 of 4",
                "B4": "only (0,0,0): 1 of 4",
                "B5": "only (0,0,0): 1 of 5",
                "B6": "4 of 5; only the cross-support pair orbit (pi_e,pi_f)/(pi_f,pi_e) is indecomposable",
                "B7(L)": "its unique baseline class, for every concrete quadratic field L/k",
            },
            "all_nonzero_blocks_decomposable": "13 + cardinality(QExt_2(k))",
            "all_nonzero_blocks_indecomposable": 12,
        },
        "small_characteristic_boundary": {
            "char_3": "Smith ranks and orbit counts do not change; u^3 is inseparable as a morphism, but the independent z-scaling still makes the nonzero HH line one orbit",
            "char_2": "use primitive idempotents for B6; on k-points B5 still has Aut=k^times but its full Aut scheme contains alpha_2 semidirect Gm; B7 includes separable Artin-Schreier and purely inseparable quadratic fields; a purely inseparable B7 has trivial Aut(k), one character k-point, and HH3=0, while its full Aut/character schemes are not classified here",
        },
        "moduli_scope": {
            "strict_isomorphism_set": "uses k-points modulo H_B(k), and a one-dimensional HH fiber has two orbits: zero and nonzero",
            "stabilizers": "only stabilizer subgroups of H_B(k) on k-rational points are claimed",
            "affine_GIT": "A1//Gm is one point, so it collapses those two orbit strata",
            "not_classified": "full Aut schemes, full character schemes, quotient stacks, nonreduced moduli, and derived enhancements",
        },
    }


def check_manifest() -> None:
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    for filename, record in manifest["files"].items():
        path = ROOT / filename
        assert path.stat().st_size == record["bytes"], filename
        assert sha256_file(path) == record["sha256"], filename


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    certificate = build_certificate()
    rendered = json.dumps(certificate, ensure_ascii=False, indent=2) + "\n"
    if args.json:
        print(rendered, end="")
        return
    if args.check:
        assert CERTIFICATE.read_text(encoding="utf-8") == rendered
        check_manifest()
        print("INFINITE NONZERO-BLOCK CHECK PASS")
        return
    print(
        json.dumps(
            {
                "Smith_records": len(certificate["integral_Smith_certificate"]),
                "symbolic": certificate["symbolic_certificate"],
                "finite_prime_totals": [
                    {"p": row["p"], "vector": row["contribution_vector"], "total": row["total"]}
                    for row in certificate["finite_prime_field_audits"]
                ],
                "global": certificate["global_result"],
            },
            ensure_ascii=False,
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
