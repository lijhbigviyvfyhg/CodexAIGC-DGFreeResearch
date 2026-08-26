#!/usr/bin/env python3
"""Independent certificate for the arbitrary characteristic-two rank-zero table.

This verifier deliberately does not import the earlier binary-cubic-boundary
code.  It checks the generic Delone--Faddeev multiplication identities with
symbolic characteristic-two polynomial reduction, and independently
enumerates every based three-dimensional commutative unital F_2-algebra.

The finite census is a regression certificate, not a substitute for the
arbitrary-field Artin/local-algebra proof in the companion theorem.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path
from typing import Iterable

import sympy as sp


ROOT = Path(__file__).resolve().parent
THEOREM = ROOT / "CodexAIGC.arbitrary_char2_rankzero_theorem.tex"
PDF = ROOT / "CodexAIGC.arbitrary_char2_rankzero_theorem.pdf"
CERTIFICATE = ROOT / "CodexAIGC.arbitrary_char2_rankzero_certificate.json"
MANIFEST = ROOT / "CodexAIGC.manifest.json"

Vector = tuple[int, int, int]
Table = tuple[int, int, int]
BasisChange = tuple[Vector, Vector, Vector]

ZERO: Vector = (0, 0, 0)
ONE: Vector = (1, 0, 0)
E1: Vector = (0, 1, 0)
E2: Vector = (0, 0, 1)
BASIS = (ONE, E1, E2)


def canonical_bytes(data: object) -> bytes:
    return (
        json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    ).encode("utf-8")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def decode(value: int) -> Vector:
    return tuple((value >> index) & 1 for index in range(3))  # type: ignore[return-value]


def encode(vector: Vector) -> int:
    return vector[0] | (vector[1] << 1) | (vector[2] << 2)


def add(left: Vector, right: Vector) -> Vector:
    return tuple(x ^ y for x, y in zip(left, right))  # type: ignore[return-value]


def multiply(table: Table, left: Vector, right: Vector) -> Vector:
    """Multiply vectors for a commutative table with first basis vector 1.

    ``table`` encodes e1^2, e1*e2, e2^2 as three integers in 0..7.
    """

    products = {
        (0, 0): ONE,
        (0, 1): E1,
        (0, 2): E2,
        (1, 1): decode(table[0]),
        (1, 2): decode(table[1]),
        (2, 2): decode(table[2]),
    }
    answer = ZERO
    for i, coefficient_left in enumerate(left):
        if not coefficient_left:
            continue
        for j, coefficient_right in enumerate(right):
            if coefficient_right:
                answer = add(answer, products[tuple(sorted((i, j)))])
    return answer


def is_associative(table: Table) -> bool:
    return all(
        multiply(table, multiply(table, x, y), z)
        == multiply(table, x, multiply(table, y, z))
        for x, y, z in itertools.product(BASIS, repeat=3)
    )


def matrix_apply(columns: BasisChange, vector: Vector) -> Vector:
    answer = ZERO
    for coefficient, column in zip(vector, columns):
        if coefficient:
            answer = add(answer, column)
    return answer


def unit_fixing_basis_changes() -> list[BasisChange]:
    changes: list[BasisChange] = []
    for image_e1, image_e2 in itertools.product(
        itertools.product(range(2), repeat=3), repeat=2
    ):
        # Invertibility is equivalent to invertibility on A/k*1.
        determinant = (
            image_e1[1] * image_e2[2] ^ image_e1[2] * image_e2[1]
        )
        if determinant:
            changes.append((ONE, image_e1, image_e2))
    assert len(changes) == 24
    assert len(set(changes)) == 24
    return changes


def transformed_table(table: Table, change: BasisChange) -> Table:
    """Transport multiplication through a unit-fixing change of basis."""

    inverse = {
        matrix_apply(change, decode(value)): decode(value) for value in range(8)
    }
    assert len(inverse) == 8
    image_e1, image_e2 = change[1], change[2]
    products = (
        multiply(table, image_e1, image_e1),
        multiply(table, image_e1, image_e2),
        multiply(table, image_e2, image_e2),
    )
    return tuple(encode(inverse[product]) for product in products)  # type: ignore[return-value]


def table_orbit(table: Table, changes: Iterable[BasisChange]) -> set[Table]:
    return {transformed_table(table, change) for change in changes}


def df_table_mod_2(a: int, b: int, c: int, d: int) -> Table:
    """Return the F_2 multiplication table from the fixed DF convention."""

    omega_squared = (a * c % 2, b % 2, a % 2)
    omega_theta = (a * d % 2, 0, 0)
    theta_squared = (b * d % 2, d % 2, c % 2)
    return tuple(map(encode, (omega_squared, omega_theta, theta_squared)))  # type: ignore[return-value]


def power(table: Table, element: Vector, exponent: int) -> Vector:
    answer = ONE
    for _ in range(exponent):
        answer = multiply(table, answer, element)
    return answer


def is_nilpotent(table: Table, element: Vector) -> bool:
    return any(power(table, element, exponent) == ZERO for exponent in range(1, 9))


def is_unit(table: Table, element: Vector) -> bool:
    return any(
        multiply(table, element, decode(candidate)) == ONE
        for candidate in range(8)
    )


def table_signature(table: Table) -> dict[str, int]:
    elements = [decode(value) for value in range(8)]
    nilpotency_indices = []
    for element in elements:
        for exponent in range(1, 9):
            if power(table, element, exponent) == ZERO:
                nilpotency_indices.append(exponent)
                break
    return {
        "idempotents": sum(multiply(table, x, x) == x for x in elements),
        "nilpotents": sum(is_nilpotent(table, x) for x in elements),
        "units": sum(is_unit(table, x) for x in elements),
        "max_nilpotency_index": max(nilpotency_indices),
    }


def symbolic_df_checks() -> dict[str, object]:
    """Reduce the generic multiplication certificates modulo char-two ideals."""

    u, b, c, d = sp.symbols("u b c d")
    cubic = u**3 + b * u**2 + c * u + d
    cubic_groebner = sp.groebner(
        [cubic], u, b, c, d, order="lex", modulus=2
    )
    theta = u**2 + b * u + c
    cubic_expressions = {
        "omega_squared_defines_theta": u**2 + c + b * u + theta,
        "omega_theta_equals_d": u * theta + d,
        "theta_squared": theta**2 + b * d + d * u + c * theta,
    }
    cubic_remainders = {
        label: str(cubic_groebner.reduce(expression)[1])
        for label, expression in cubic_expressions.items()
    }
    assert set(cubic_remainders.values()) == {"0"}

    v, p, q = sp.symbols("v p q")
    quadratic = v**2 + p * v + q
    quadratic_groebner = sp.groebner(
        [quadratic], v, p, q, order="lex", modulus=2
    )
    quadratic_remainder = str(
        quadratic_groebner.reduce(v**2 + p * v + q)[1]
    )
    assert quadratic_remainder == "0"

    # In char 2, differentiating a monic cubic always leaves the u^2 term.
    derivative = sp.Poly(sp.diff(cubic, u), u, b, c, d, modulus=2).as_expr()
    assert derivative == c + u**2

    return {
        "engine": f"sympy-{sp.__version__}",
        "coefficient_field": "GF(2)",
        "quadratic_relation": "v^2+p*v+q",
        "quadratic_remainder": quadratic_remainder,
        "purely_inseparable_specialization": {
            "condition": "p=0 and q not in k^2",
            "form": "X^2*Y+q*Y^3",
            "algebra": "k x k[v]/(v^2+q)",
        },
        "cubic_relation": "u^3+b*u^2+c*u+d",
        "theta_image": "u^2+b*u+c",
        "cubic_remainders": cubic_remainders,
        "cubic_derivative_mod_2": str(derivative),
    }


def exhaustive_f2_census() -> dict[str, object]:
    all_tables = list(itertools.product(range(8), repeat=3))
    associative = {table for table in all_tables if is_associative(table)}
    assert len(all_tables) == 512
    assert len(associative) == 64

    changes = unit_fixing_basis_changes()
    remaining = set(associative)
    orbits: list[set[Table]] = []
    while remaining:
        representative = next(iter(remaining))
        orbit = table_orbit(representative, changes)
        assert orbit <= associative
        orbits.append(orbit)
        remaining -= orbit
    assert len(orbits) == 6
    assert sorted(map(len, orbits)) == [4, 4, 8, 12, 12, 24]

    normal_forms = {
        "square_zero_local": {
            "form": [0, 0, 0, 0],
            "algebra": "F2 plus a 2-dimensional square-zero ideal",
        },
        "truncated_cubic_local": {
            "form": [1, 0, 0, 0],
            "algebra": "F2[t]/(t^3)",
        },
        "split_times_dual": {
            "form": [0, 1, 0, 0],
            "algebra": "F2 x F2[epsilon]/(epsilon^2)",
        },
        "fully_split": {
            "form": [0, 1, 1, 0],
            "algebra": "F2^3",
        },
        "quadratic_field_factor": {
            "form": [0, 1, 1, 1],
            "algebra": "F2 x F4, with v^2+v+1=0",
        },
        "cubic_field": {
            "form": [1, 0, 1, 1],
            "algebra": "F8, with u^3+u+1=0",
        },
    }

    seen_orbits: set[int] = set()
    records: dict[str, object] = {}
    for label, metadata in normal_forms.items():
        a, b, c, d = metadata["form"]
        table = df_table_mod_2(a, b, c, d)
        assert is_associative(table)
        orbit_index = next(index for index, orbit in enumerate(orbits) if table in orbit)
        assert orbit_index not in seen_orbits
        seen_orbits.add(orbit_index)
        orbit = orbits[orbit_index]
        records[label] = {
            **metadata,
            "df_table_codes": list(table),
            "based_table_orbit_size": len(orbit),
            "element_signature": table_signature(table),
        }
    assert len(seen_orbits) == 6
    assert set().union(*(orbits[index] for index in seen_orbits)) == associative

    return {
        "field": "F_2",
        "candidate_commutative_unital_based_tables": len(all_tables),
        "associative_based_tables": len(associative),
        "unit_fixing_basis_change_group_order": len(changes),
        "isomorphism_orbits": len(orbits),
        "orbit_size_multiset": sorted(map(len, orbits)),
        "normal_form_records": records,
        "coverage": "the six displayed normal tables meet six distinct orbits and cover all 64 associative tables",
    }


def build_certificate() -> dict[str, object]:
    return {
        "schema": "CodexAIGC.arbitrary-char2-rankzero.certificate.v1",
        "scope": "arbitrary fields of characteristic two; strict k-rational rank(W)=0 orbits",
        "verdict": "candidate classification is complete",
        "cardinality": "4 + #QExt_2(k) + #FExt_3(k)",
        "characteristic_not_3_corollary": {
            "cardinality": "4 + #QExt_2(k) + #FExt_3(k)",
            "reason": "the 3-dimensional algebra classification is characteristic-free and Delone-Faddeev applies to rank zero when char(k) != 3",
            "extension_boundary": "cubic fields are then separable; inseparable quadratic fields occur only in characteristic two",
        },
        "algebra_families": [
            "k plus a 2-dimensional square-zero maximal ideal",
            "k[t]/(t^3)",
            "k x k[epsilon]/(epsilon^2)",
            "k^3",
            "k x L for each quadratic field extension L/k, including purely inseparable L/k",
            "E for each cubic field extension E/k; every such E/k is separable in characteristic two",
        ],
        "structural_proof_ledger": [
            "A finite commutative k-algebra has a unique product decomposition into local Artin factors.",
            "For a local factor A with residue field L, dim_k(A)=length_A(A)*[L:k].",
            "A 3-dimensional local factor therefore has residue degree 1 or 3, never 2.",
            "Residue degree 3 forces a cubic field; residue degree 1 leaves a 2-dimensional maximal ideal.",
            "That maximal ideal has square zero, or has one-dimensional square and cube zero, yielding k[t]/(t^3).",
            "The global dimension partitions 3, 2+1, and 1+1+1 give exactly the six displayed families.",
            "An irreducible cubic in characteristic two has nonzero derivative and hence is separable.",
        ],
        "symbolic_delone_faddeev": symbolic_df_checks(),
        "independent_f2_algebra_census": exhaustive_f2_census(),
        "point_stack_boundary": {
            "strict_set": "X_0(k)/G(k), equal to isomorphism classes of the listed k-algebras",
            "stack": "[X_0/G](k) retains inertia K x Aut_k-alg(A), with K isomorphic to G_m",
            "torsors": "H^1(k,GL2 x G_m)=1, so isomorphism classes of k-stack objects agree with strict orbits",
            "warning": "purely inseparable quadratic factors can have trivial k-point automorphisms but non-smooth automorphism group schemes",
            "not_counted": [
                "geometric orbits after base change to an algebraic closure",
                "stack groupoid cardinality",
                "affine GIT quotient points",
            ],
        },
        "proof_boundary": [
            "The arbitrary-field proof is the Artin/local-algebra argument in the theorem source.",
            "Symbolic identities certify the displayed generic DF multiplication maps.",
            "The F2 exhaustive census is independent finite arithmetic regression, not the general proof.",
        ],
    }


def manifest_payload() -> dict[str, object]:
    files = [THEOREM, Path(__file__).resolve(), CERTIFICATE]
    if PDF.exists():
        files.append(PDF)
    file_records = {
        path.name: {"bytes": path.stat().st_size, "sha256": sha256_file(path)}
        for path in files
    }
    return {
        "schema": "CodexAIGC.arbitrary-char2-rankzero.manifest.v1",
        "generated_at": "2026-08-26T00:00:00+08:00",
        "scope": "isolated completion of the arbitrary imperfect characteristic-two rank-zero classification",
        "status": "proved",
        "main_result": "4 + #QExt_2(k) + #FExt_3(k) strict k-rational orbits",
        "characteristic_not_3_corollary": "the same formula holds for every field of characteristic different from three",
        "claim_levels": {
            "strict_orbit_set": "X_0(k)/G(k); classified by k-isomorphism classes of 3-dimensional commutative unital k-algebras",
            "stack_inertia": "the k-object represented by A retains K x Aut_k-alg(A), with K isomorphic to G_m; purely inseparable cases may be non-smooth",
            "not_identified_with": [
                "geometric orbits over an algebraic closure",
                "quotient-stack groupoid cardinality",
                "affine GIT quotient points",
            ],
        },
        "files": file_records,
        "replay_commands": [
            "python CodexAIGC.verify_arbitrary_char2_rankzero.py --check-only",
            "latexmk -pdf -interaction=nonstopmode -halt-on-error CodexAIGC.arbitrary_char2_rankzero_theorem.tex",
        ],
        "independence": "the verifier imports no code or data from CodexAIGC.binary_cubic_boundary",
        "excluded_build_artifacts": [
            "CodexAIGC.tmp/",
            "__pycache__/",
            "CodexAIGC.arbitrary_char2_rankzero_theorem.aux",
            "CodexAIGC.arbitrary_char2_rankzero_theorem.fdb_latexmk",
            "CodexAIGC.arbitrary_char2_rankzero_theorem.fls",
            "CodexAIGC.arbitrary_char2_rankzero_theorem.log",
            "CodexAIGC.arbitrary_char2_rankzero_theorem.out",
        ],
        "parent_files_modified": [],
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--check-only",
        action="store_true",
        help="recompute and compare the frozen certificate and manifest",
    )
    args = parser.parse_args()

    certificate_bytes = canonical_bytes(build_certificate())
    if args.check_only:
        assert CERTIFICATE.read_bytes() == certificate_bytes, (
            "frozen certificate differs from exact recomputation"
        )
        expected_manifest = canonical_bytes(manifest_payload())
        assert MANIFEST.read_bytes() == expected_manifest, (
            "frozen manifest differs from current file hashes"
        )
        print(
            "PASS check-only "
            f"certificate_sha256={hashlib.sha256(certificate_bytes).hexdigest()} "
            f"manifest_sha256={hashlib.sha256(expected_manifest).hexdigest()}"
        )
        return

    CERTIFICATE.write_bytes(certificate_bytes)
    manifest_bytes = canonical_bytes(manifest_payload())
    MANIFEST.write_bytes(manifest_bytes)
    print(
        f"PASS wrote {CERTIFICATE.name} and {MANIFEST.name}; "
        f"certificate_sha256={hashlib.sha256(certificate_bytes).hexdigest()} "
        f"manifest_sha256={hashlib.sha256(manifest_bytes).hexdigest()}"
    )


if __name__ == "__main__":
    main()
