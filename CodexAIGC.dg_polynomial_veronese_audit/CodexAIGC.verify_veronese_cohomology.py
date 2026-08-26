#!/usr/bin/env python3
"""Independent finite-degree audit of arXiv:1711.01156v1, Proposition 5.1.

For the nontrivial normal form d(x_i)=x_1*x_i, this program constructs the
graded differential on commutative monomials over several prime fields and
checks that cohomology is the second Veronese ring in x_2,...,x_n rather
than a polynomial ring on all quadratic monomials.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path
from typing import Iterable, Sequence


ROOT = Path(__file__).resolve().parent
CERT = ROOT / "CodexAIGC.veronese_cohomology_certificate.json"
MANIFEST = ROOT / "CodexAIGC.manifest.json"
HASHED = (
    "CodexAIGC.verify_veronese_cohomology.py",
    "CodexAIGC.veronese_correction.zh-CN.md",
    "CodexAIGC.veronese_cohomology_certificate.json",
)


def compositions(total: int, parts: int) -> list[tuple[int, ...]]:
    if parts == 0:
        return [()] if total == 0 else []
    if parts == 1:
        return [(total,)]
    ans = []
    for first in range(total + 1):
        for rest in compositions(total - first, parts - 1):
            ans.append((first,) + rest)
    return ans


def leibniz_coefficient(degree: int, p: int) -> int:
    """Coefficient sum 1-1+... after commuting each Leibniz term to x_1*f."""
    return sum(1 if j % 2 == 0 else -1 for j in range(degree)) % p


def differential_matrix(n: int, degree: int, p: int) -> list[list[int]]:
    """Matrix A^degree -> A^(degree+1) in monomial bases."""
    source = compositions(degree, n)
    target = compositions(degree + 1, n)
    target_index = {monomial: i for i, monomial in enumerate(target)}
    matrix = [[0] * len(source) for _ in target]
    coefficient = leibniz_coefficient(degree, p)
    if coefficient == 0:
        return matrix
    for column, exponent in enumerate(source):
        image = (exponent[0] + 1,) + exponent[1:]
        matrix[target_index[image]][column] = coefficient
    return matrix


def composition_is_zero(
    left: Sequence[Sequence[int]], right: Sequence[Sequence[int]], p: int
) -> bool:
    """Check left*right=0, with zero-map short circuits for the large matrices."""
    left_nonzero = any(any(value % p for value in row) for row in left)
    right_nonzero = any(any(value % p for value in row) for row in right)
    if not left_nonzero or not right_nonzero:
        return True
    left_rows = len(left)
    middle = len(right)
    right_cols = len(right[0]) if right else 0
    if left and len(left[0]) != middle:
        raise AssertionError("matrix composition dimension mismatch")
    for i in range(left_rows):
        for j in range(right_cols):
            if sum(left[i][k] * right[k][j] for k in range(middle)) % p:
                return False
    return True


def rank_mod(matrix: Sequence[Sequence[int]], p: int) -> int:
    if not matrix:
        return 0
    a = [[x % p for x in row] for row in matrix]
    rows = len(a)
    cols = len(a[0]) if rows else 0
    rank = 0
    for col in range(cols):
        pivot = next((r for r in range(rank, rows) if a[r][col]), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        inv = pow(a[rank][col], p - 2, p)
        a[rank] = [x * inv % p for x in a[rank]]
        for r in range(rows):
            if r != rank and a[r][col]:
                factor = a[r][col]
                a[r] = [(x - factor * y) % p for x, y in zip(a[r], a[rank])]
        rank += 1
        if rank == rows:
            break
    return rank


def expected_veronese_dimension(n: int, degree: int) -> int:
    if degree % 2:
        return 0
    if degree == 0:
        return 1
    variables = n - 1
    if variables == 0:
        return 0
    return math.comb(variables + degree - 1, degree)


def cohomology_dimension_by_matrices(n: int, degree: int, p: int) -> int:
    dim_current = len(compositions(degree, n))
    rank_out = rank_mod(differential_matrix(n, degree, p), p)
    rank_in = 0 if degree == 0 else rank_mod(differential_matrix(n, degree - 1, p), p)
    return dim_current - rank_out - rank_in


def hilbert_numerator_second_veronese(variables: int) -> list[int]:
    """Numerator h(t) for sum_q dim S_(2q)t^q = h(t)/(1-t)^m."""
    if variables == 0:
        return [1]
    coefficients = []
    for degree in range(variables + 2):
        value = 0
        for i in range(degree + 1):
            q = degree - i
            hilbert = math.comb(variables + 2 * q - 1, 2 * q)
            value += (-1) ** i * math.comb(variables, i) * hilbert
        coefficients.append(value)
    while len(coefficients) > 1 and coefficients[-1] == 0:
        coefficients.pop()
    return coefficients


def verify_complexes() -> dict[str, object]:
    primes = (2, 3, 5)
    max_n = 6
    max_degree = 10
    checks = 0
    tables: dict[str, object] = {}
    for p in primes:
        p_table = {}
        for n in range(1, max_n + 1):
            dims = []
            for degree in range(max_degree + 1):
                d0 = differential_matrix(n, degree, p)
                d1 = differential_matrix(n, degree + 1, p)
                if leibniz_coefficient(degree, p) != degree % 2:
                    raise AssertionError("alternating Leibniz coefficient mismatch")
                if not composition_is_zero(d1, d0, p):
                    raise AssertionError("successive differential composition is nonzero")
                observed = cohomology_dimension_by_matrices(n, degree, p)
                expected = expected_veronese_dimension(n, degree)
                if observed != expected:
                    raise AssertionError((p, n, degree, observed, expected))
                dims.append(observed)
                checks += 1
            p_table[str(n)] = dims
        tables[str(p)] = p_table
    return {
        "prime_fields": list(primes),
        "n_range": [1, max_n],
        "degree_range": [0, max_degree],
        "dimension_checks": checks,
        "cohomology_dimensions": tables,
    }


def verify_free_polynomial_mismatch() -> dict[str, object]:
    exponent_sum = lambda u, v: tuple(a + b for a, b in zip(u, v))
    a, b, c = (2, 0), (1, 1), (0, 2)
    if exponent_sum(a, c) != exponent_sum(b, b):
        raise AssertionError("minimal Veronese relation failed")
    rows = []
    for variables in range(1, 8):
        quadratic_generators = math.comb(variables + 1, 2)
        free_degree_two = math.comb(quadratic_generators + 1, 2)
        actual_degree_four = math.comb(variables + 3, 4)
        mismatch = free_degree_two - actual_degree_four
        if variables == 1 and mismatch != 0:
            raise AssertionError("one-variable Veronese is polynomial")
        if variables >= 2 and mismatch <= 0:
            raise AssertionError("expected relations among quadratic generators")
        h_vector = hilbert_numerator_second_veronese(variables)
        symmetric = h_vector == list(reversed(h_vector))
        expected_symmetric = variables == 1 or variables % 2 == 0
        if symmetric != expected_symmetric:
            raise AssertionError((variables, h_vector, symmetric))
        rows.append(
            {
                "variables_m": variables,
                "quadratic_generators": quadratic_generators,
                "free_degree_two_dimension": free_degree_two,
                "actual_degree_four_dimension": actual_degree_four,
                "number_of_independent_quadratic_relations": mismatch,
                "embedding_dimension_at_vertex": quadratic_generators,
                "krull_dimension": variables,
                "vertex_regular": quadratic_generators == variables,
                "h_vector": h_vector,
                "h_vector_symmetric": symmetric,
            }
        )
    return {
        "rows": rows,
        "minimal_counterexample": {
            "paper_generator_count_n": 3,
            "veronese_variables_m": 2,
            "presentation": "k[a,b,c]/(a*c-b^2)",
            "relation": "[x2^2][x3^2]=[x2*x3]^2",
            "relation_checked_by_exponent_addition": True,
        },
        "gorenstein_pattern": "m=1 or m even; equivalently n=2 or n odd, with n=1 as the zero-variable low-dimensional exception",
    }


def build_certificate() -> dict[str, object]:
    return {
        "schema_version": "1.0.0",
        "target": "arXiv:1711.01156v1 Proposition 5.1 and downstream claims",
        "normal_form": "d(x_i)=x_1*x_i for every i",
        "derived_rule": "d(f)=x_1*f in odd total degree and 0 in even total degree",
        "correct_cohomology": "H(A)=k[x_2,...,x_n]^(2), the second Veronese subring",
        "matrix_checks": verify_complexes(),
        "polynomial_mismatch_and_h_vectors": verify_free_polynomial_mismatch(),
        "conclusion_boundary": {
            "prose_proof_supported_by_finite_regression": [
                "Proposition 5.1 is non-polynomial for n>=3",
                "the vertex is singular, hence not homologically smooth, for nontrivial n>=3",
                "the second Veronese is Gorenstein for n=1, n=2, or odd n, and not for even n>=4",
            ],
            "not_formalized_here": [
                "the general multiplicative ring isomorphism H(A)=k[x_2,...,x_n]^(2)",
                "the general formality quasi-isomorphism",
                "the singularity-to-homological-smoothness implication and its quasi-isomorphism invariance",
                "the canonical-module proof of the Gorenstein criterion",
                "general bimodule chain maps in Theorems 6.2 and 6.4",
                "derived Morita invariance machinery",
            ],
        },
        "status": "PASS",
    }


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_manifest() -> None:
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    expected_metadata = {
        "schema_version": "1.0.0",
        "scope": "independent cohomology and downstream-boundary audit of arXiv:1711.01156v1 Proposition 5.1",
        "replay_command": "python CodexAIGC.verify_veronese_cohomology.py",
        "check_command": "python CodexAIGC.verify_veronese_cohomology.py --check-only",
        "verification": {
            "prime_fields": [2, 3, 5],
            "generator_counts": [1, 6],
            "cohomological_degrees": [0, 10],
            "dimension_checks": 198,
            "status": "PASS",
        },
        "boundary": "The executable certificate is finite regression only; the general ring isomorphism, formality, smoothness, canonical-module criterion, and the bimodule chain maps in Theorems 6.2 and 6.4 are prose mathematics rather than formalized here.",
    }
    for key, value in expected_metadata.items():
        if manifest.get(key) != value:
            raise AssertionError(f"manifest metadata mismatch: {key}")
    if set(manifest["files"]) != set(HASHED):
        raise AssertionError("manifest file set mismatch")
    for name in HASHED:
        path = ROOT / name
        info = manifest["files"][name]
        if path.stat().st_size != info["bytes"] or sha256(path) != info["sha256"]:
            raise AssertionError(f"manifest mismatch: {name}")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    certificate = build_certificate()
    rendered = json.dumps(certificate, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    if args.check_only:
        if CERT.read_text(encoding="utf-8") != rendered:
            raise AssertionError("frozen certificate differs from recomputation")
        check_manifest()
        print("PASS: Veronese certificate and manifest agree")
    else:
        CERT.write_text(rendered, encoding="utf-8", newline="\n")
        print(f"PASS: wrote {CERT.name}")


if __name__ == "__main__":
    main()
