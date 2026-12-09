#!/usr/bin/env python3
"""Exact verifier for zero-product (1,1,2) diagonal tensor quotients.

The acting group is GL_2(k) x k^*, with (g,s) sending a binary
3-tensor T to s*g^{tensor 3}T.  In every characteristic, the two wedge
contractions form a matrix W.  On det(W) != 0, the normalized tensor

    N(T) = det(W) * (W^{-1})^{tensor 3} T

is the unique representative with W=I and is a complete invariant.
Over char(k) != 3 the eight tensor coordinates additionally split
equivariantly into a binary cubic f and two copies of V tensor det(V),
and the same quotient has the symmetric-cubic coordinates

    F(T) = det(W) * Sym^3(W^{-1}) f(T)

The program also checks a generic rank-one normal form in char(k) != 3.

This program uses only the Python standard library.  It checks the
integral coordinate determinant, exact reconstruction, covariance,
normalization/converse over several prime fields, and complete F_2/F_3
enumerations of the rank-two open set.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import random
from fractions import Fraction
from pathlib import Path
from typing import Iterable, Sequence


ROOT = Path(__file__).resolve().parent
CERTIFICATE = ROOT / "CodexAIGC.infinite_zero_block_certificate.json"
MANIFEST = ROOT / "CodexAIGC.manifest.json"
HASHED_FILES = (
    "CodexAIGC.verify_infinite_zero_block.py",
    "CodexAIGC.infinite_zero_block_theorem.zh-CN.md",
    "CodexAIGC.infinite_zero_block_certificate.json",
)


def determinant_fraction(matrix: Sequence[Sequence[int]]) -> Fraction:
    a = [[Fraction(x) for x in row] for row in matrix]
    n = len(a)
    det = Fraction(1)
    for col in range(n):
        pivot = next((r for r in range(col, n) if a[r][col]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != col:
            a[col], a[pivot] = a[pivot], a[col]
            det = -det
        value = a[col][col]
        det *= value
        a[col] = [x / value for x in a[col]]
        for r in range(col + 1, n):
            factor = a[r][col]
            if factor:
                a[r] = [x - factor * y for x, y in zip(a[r], a[col])]
    return det


def integral_coordinate_matrix() -> list[list[int]]:
    """Rows are (f000, 3f001, a0, b0, 3f011, a1, b1, f111)."""
    m = [[0] * 8 for _ in range(8)]
    m[0][0] = 1
    for j in (1, 2, 4):
        m[1][j] = 1
    m[2][1], m[2][2] = 1, -1
    m[3][1], m[3][4] = 1, -1
    for j in (3, 5, 6):
        m[4][j] = 1
    m[5][5], m[5][6] = 1, -1
    m[6][3], m[6][6] = 1, -1
    m[7][7] = 1
    return m


def decompose_fraction(t: Sequence[Fraction]) -> tuple[tuple[Fraction, ...], tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]]:
    third = Fraction(1, 3)
    f = (
        t[0],
        third * (t[1] + t[2] + t[4]),
        third * (t[3] + t[5] + t[6]),
        t[7],
    )
    a = (t[1] - t[2], t[5] - t[6])
    b = (t[1] - t[4], t[3] - t[6])
    return f, ((a[0], b[0]), (a[1], b[1]))


def reconstruct_fraction(
    f: Sequence[Fraction],
    w: Sequence[Sequence[Fraction]],
) -> tuple[Fraction, ...]:
    a0, b0 = w[0]
    a1, b1 = w[1]
    third = Fraction(1, 3)
    return (
        f[0],
        f[1] + third * (a0 + b0),
        f[1] + third * (-2 * a0 + b0),
        f[2] + third * (-a1 + 2 * b1),
        f[1] + third * (a0 - 2 * b0),
        f[2] + third * (2 * a1 - b1),
        f[2] - third * (a1 + b1),
        f[3],
    )


def mod_inv(x: int, p: int) -> int:
    x %= p
    if x == 0:
        raise ZeroDivisionError("zero has no inverse")
    return pow(x, p - 2, p)


def mat_det(g: Sequence[Sequence[int]], p: int) -> int:
    return (g[0][0] * g[1][1] - g[0][1] * g[1][0]) % p


def mat_inv(g: Sequence[Sequence[int]], p: int) -> tuple[tuple[int, int], tuple[int, int]]:
    d_inv = mod_inv(mat_det(g, p), p)
    return (
        ((g[1][1] * d_inv) % p, (-g[0][1] * d_inv) % p),
        ((-g[1][0] * d_inv) % p, (g[0][0] * d_inv) % p),
    )


def mat_mul(
    a: Sequence[Sequence[int]], b: Sequence[Sequence[int]], p: int
) -> tuple[tuple[int, int], tuple[int, int]]:
    return tuple(
        tuple(sum(a[i][k] * b[k][j] for k in range(2)) % p for j in range(2))
        for i in range(2)
    )  # type: ignore[return-value]


def all_gl2(p: int) -> list[tuple[tuple[int, int], tuple[int, int]]]:
    ans = []
    for entries in itertools.product(range(p), repeat=4):
        g = ((entries[0], entries[1]), (entries[2], entries[3]))
        if mat_det(g, p):
            ans.append(g)
    return ans


def tensor_index(i: int, j: int, k: int) -> int:
    return 4 * i + 2 * j + k


def transform_tensor(
    t: Sequence[int], g: Sequence[Sequence[int]], scale: int, p: int
) -> tuple[int, ...]:
    out = []
    for a, b, c in itertools.product(range(2), repeat=3):
        value = 0
        for i, j, k in itertools.product(range(2), repeat=3):
            value += (
                g[a][i]
                * g[b][j]
                * g[c][k]
                * t[tensor_index(i, j, k)]
            )
        out.append(scale * value % p)
    return tuple(out)


def sym_full(f: Sequence[int]) -> tuple[int, ...]:
    return tuple(f[i + j + k] for i, j, k in itertools.product(range(2), repeat=3))


def act_symmetric(
    f: Sequence[int], g: Sequence[Sequence[int]], scale: int, p: int
) -> tuple[int, int, int, int]:
    transformed = transform_tensor(sym_full(f), g, scale, p)
    # A transformed symmetric tensor is determined by 000,001,011,111.
    return transformed[0], transformed[1], transformed[3], transformed[7]


def contraction_matrix(
    t: Sequence[int], p: int
) -> tuple[tuple[int, int], tuple[int, int]]:
    """The two wedge contractions; valid in every characteristic."""
    a = ((t[1] - t[2]) % p, (t[5] - t[6]) % p)
    b = ((t[1] - t[4]) % p, (t[3] - t[6]) % p)
    return (a[0], b[0]), (a[1], b[1])


def decompose_mod(
    t: Sequence[int], p: int
) -> tuple[tuple[int, int, int, int], tuple[tuple[int, int], tuple[int, int]]]:
    third = mod_inv(3, p)
    f = (
        t[0] % p,
        (t[1] + t[2] + t[4]) * third % p,
        (t[3] + t[5] + t[6]) * third % p,
        t[7] % p,
    )
    return f, contraction_matrix(t, p)


def reconstruct_mod(
    f: Sequence[int], w: Sequence[Sequence[int]], p: int
) -> tuple[int, ...]:
    third = mod_inv(3, p)
    a0, b0 = w[0]
    a1, b1 = w[1]
    return tuple(
        x % p
        for x in (
            f[0],
            f[1] + third * (a0 + b0),
            f[1] + third * (-2 * a0 + b0),
            f[2] + third * (-a1 + 2 * b1),
            f[1] + third * (a0 - 2 * b0),
            f[2] + third * (2 * a1 - b1),
            f[2] - third * (a1 + b1),
            f[3],
        )
    )


def normalized_cubic(t: Sequence[int], p: int) -> tuple[int, int, int, int]:
    f, w = decompose_mod(t, p)
    d = mat_det(w, p)
    if d == 0:
        raise ValueError("normalization is defined only for det(W) != 0")
    return act_symmetric(f, mat_inv(w, p), d, p)


def tensor_from_normal_form(
    normal: Sequence[int], w: Sequence[Sequence[int]], p: int
) -> tuple[int, ...]:
    d = mat_det(w, p)
    if d == 0:
        raise ValueError("W must be invertible")
    f = act_symmetric(normal, w, mod_inv(d, p), p)
    return reconstruct_mod(f, w, p)


def universal_slice_tensor(coords: Sequence[int], p: int) -> tuple[int, ...]:
    """The unique tensor in W^{-1}(I_2) with four coordinates (A,P,Q,D)."""
    a0, middle_left, middle_right, d0 = (x % p for x in coords)
    return (
        a0,
        middle_left,
        (middle_left - 1) % p,
        (middle_right + 1) % p,
        middle_left,
        middle_right,
        middle_right,
        d0,
    )


def universal_normalized_tensor(t: Sequence[int], p: int) -> tuple[int, ...]:
    """N_T=det(W_T)*(W_T^{-1})^(tensor 3)T, valid in all chars."""
    w = contraction_matrix(t, p)
    d = mat_det(w, p)
    if d == 0:
        raise ValueError("universal normalization requires det(W) != 0")
    return transform_tensor(t, mat_inv(w, p), d, p)


def tensor_from_universal_slice(
    normal: Sequence[int], w: Sequence[Sequence[int]], p: int
) -> tuple[int, ...]:
    """Inverse to universal normalization: rho(W)N=det(W)^-1 W^⊗3 N."""
    d = mat_det(w, p)
    if d == 0:
        raise ValueError("W must be invertible")
    if contraction_matrix(normal, p) != ((1, 0), (0, 1)):
        raise ValueError("normal tensor must lie in the slice W=I")
    return transform_tensor(normal, w, mod_inv(d, p), p)


def parabolic_action(
    f: Sequence[int], translation: int, dilation: int, p: int
) -> tuple[int, int, int, int]:
    """Action of h=[[1,a],[0,b]] through det(h)^-1 Sym^3(h)."""
    if dilation % p == 0:
        raise ValueError("parabolic dilation must be nonzero")
    a = translation % p
    b = dilation % p
    h = ((1, a), (0, b))
    return act_symmetric(f, h, mod_inv(b, p), p)


def rank_one_generic_invariants(
    f: Sequence[int], p: int
) -> tuple[int, int, int]:
    """Return (I,J,K) on E*K != 0 for f=(A,B,C,E)."""
    a0, b0, c0, e0 = (x % p for x in f)
    if e0 == 0:
        raise ValueError("generic rank-one slice requires E != 0")
    inv_e = mod_inv(e0, p)
    invariant_i = (b0 - c0 * c0 * inv_e) % p
    semi_k = (
        a0
        - 3 * b0 * c0 * inv_e
        + 2 * c0 * c0 * c0 * inv_e * inv_e
    ) % p
    if semi_k == 0:
        raise ValueError("generic rank-one slice requires K != 0")
    invariant_j = semi_k * semi_k * e0 % p
    return invariant_i, invariant_j, semi_k


def verify_rank_one_generic(p: int, trials: int) -> dict[str, int]:
    rng = random.Random(0xB0A0D000 + p)
    accepted = 0
    action_formula_checks = 0
    invariant_checks = 0
    normal_form_checks = 0
    chart_transition_checks = 0
    while accepted < trials:
        f = tuple(rng.randrange(p) for _ in range(4))
        if f[3] == 0:
            continue
        try:
            invariant_i, invariant_j, semi_k = rank_one_generic_invariants(f, p)
        except ValueError:
            continue
        translation = rng.randrange(p)
        dilation = rng.randrange(1, p)
        transformed = parabolic_action(f, translation, dilation, p)
        a0, b0, c0, e0 = f
        expected = (
            (
                a0
                + 3 * translation * b0
                + 3 * translation * translation * c0
                + translation**3 * e0
            )
            * mod_inv(dilation, p)
            % p,
            (b0 + 2 * translation * c0 + translation * translation * e0) % p,
            dilation * (c0 + translation * e0) % p,
            dilation * dilation * e0 % p,
        )
        if transformed != expected:
            raise AssertionError(f"mod-{p} parabolic coordinate formula failed")
        action_formula_checks += 1
        transformed_invariants = rank_one_generic_invariants(transformed, p)
        if transformed_invariants[:2] != (invariant_i, invariant_j):
            raise AssertionError(f"mod-{p} rank-one invariants failed")
        invariant_checks += 1

        kill_c = -c0 * mod_inv(e0, p) % p
        normal = parabolic_action(f, kill_c, semi_k, p)
        if normal != (1, invariant_i, 0, invariant_j):
            raise AssertionError(f"mod-{p} rank-one normal form failed")
        normal_form_checks += 1

        row_t = rng.randrange(1, p)
        inv_t = mod_inv(row_t, p)
        chart_change = ((inv_t, 0), (0, 1))
        second_chart_f = act_symmetric(f, chart_change, row_t, p)
        second_i, second_j, second_k = rank_one_generic_invariants(
            second_chart_f, p
        )
        if second_i != invariant_i * inv_t % p:
            raise AssertionError(f"mod-{p} rank-one I chart transition failed")
        if second_k != semi_k * inv_t * inv_t % p:
            raise AssertionError(f"mod-{p} rank-one K chart transition failed")
        if second_j != invariant_j * inv_t * inv_t * inv_t % p:
            raise AssertionError(f"mod-{p} rank-one J chart transition failed")
        chart_transition_checks += 1
        accepted += 1
    return {
        "generic_trials": accepted,
        "action_formula_checks": action_formula_checks,
        "invariant_checks": invariant_checks,
        "normal_form_checks": normal_form_checks,
        "chart_transition_checks": chart_transition_checks,
    }


def verify_exact_linear_algebra() -> dict[str, object]:
    matrix = integral_coordinate_matrix()
    det = determinant_fraction(matrix)
    if det != 9:
        raise AssertionError(f"unexpected coordinate determinant {det}")
    basis_roundtrips = 0
    for j in range(8):
        t = tuple(Fraction(int(i == j)) for i in range(8))
        f, w = decompose_fraction(t)
        if reconstruct_fraction(f, w) != t:
            raise AssertionError(f"rational reconstruction failed on basis {j}")
        basis_roundtrips += 1
    return {
        "integral_coordinate_order": [
            "f000",
            "3f001",
            "a0",
            "b0",
            "3f011",
            "a1",
            "b1",
            "f111",
        ],
        "integral_coordinate_determinant": int(det),
        "basis_roundtrips": basis_roundtrips,
        "invertible_characteristics": "char(k) != 3",
    }


def random_invertible_matrix(rng: random.Random, p: int):
    while True:
        g = ((rng.randrange(p), rng.randrange(p)), (rng.randrange(p), rng.randrange(p)))
        if mat_det(g, p):
            return g


def verify_universal_rank_two_prime(p: int, trials: int) -> dict[str, int]:
    """Check the W=I slice theorem without dividing by 3."""
    rng = random.Random(0xA11C0000 + p)
    covariance_checks = 0
    invariant_checks = 0
    converse_checks = 0
    slice_checks = 0
    for _ in range(trials):
        coords = tuple(rng.randrange(p) for _ in range(4))
        normal = universal_slice_tensor(coords, p)
        if contraction_matrix(normal, p) != ((1, 0), (0, 1)):
            raise AssertionError(f"mod-{p} universal slice equation failed")
        slice_checks += 1

        w1 = random_invertible_matrix(rng, p)
        t1 = tensor_from_universal_slice(normal, w1, p)
        if contraction_matrix(t1, p) != w1:
            raise AssertionError(f"mod-{p} universal inverse has wrong W")
        if universal_normalized_tensor(t1, p) != normal:
            raise AssertionError(f"mod-{p} universal normalization failed")

        h = random_invertible_matrix(rng, p)
        transformed = transform_tensor(t1, h, mod_inv(mat_det(h, p), p), p)
        expected_w = mat_mul(h, w1, p)
        if contraction_matrix(transformed, p) != expected_w:
            raise AssertionError(f"mod-{p} effective-H covariance failed")
        covariance_checks += 1
        if universal_normalized_tensor(transformed, p) != normal:
            raise AssertionError(f"mod-{p} universal invariant failed")
        invariant_checks += 1

        w2 = random_invertible_matrix(rng, p)
        t2 = tensor_from_universal_slice(normal, w2, p)
        h12 = mat_mul(w2, mat_inv(w1, p), p)
        mapped = transform_tensor(t1, h12, mod_inv(mat_det(h12, p), p), p)
        if mapped != t2:
            raise AssertionError(f"mod-{p} universal converse failed")
        converse_checks += 1
    return {
        "trials": trials,
        "slice_checks": slice_checks,
        "covariance_checks": covariance_checks,
        "invariant_checks": invariant_checks,
        "converse_checks": converse_checks,
    }


def verify_complete_rank_two_field(p: int) -> dict[str, object]:
    """Complete prime-field check; used for F2 and the formerly excluded F3."""
    gl = all_gl2(p)
    tensors = [tuple(t) for t in itertools.product(range(p), repeat=8)]
    dense = [t for t in tensors if mat_det(contraction_matrix(t, p), p)]
    fibers: dict[tuple[int, ...], set[tuple[int, ...]]] = {}
    for t in dense:
        fibers.setdefault(universal_normalized_tensor(t, p), set()).add(t)
    expected_orbits = p**4
    expected_fiber = len(gl)
    if len(dense) != expected_orbits * expected_fiber:
        raise AssertionError(f"unexpected F{p} dense-open tensor count")
    if len(fibers) != expected_orbits or set(map(len, fibers.values())) != {expected_fiber}:
        raise AssertionError(f"unexpected F{p} universal-normalization fibers")
    expected_normals = {
        universal_slice_tensor(coords, p)
        for coords in itertools.product(range(p), repeat=4)
    }
    if set(fibers) != expected_normals:
        raise AssertionError(f"F{p} universal slice is not exhausted")
    seen: set[tuple[int, ...]] = set()
    for normal, fiber in fibers.items():
        representative = min(fiber)
        orbit = {
            transform_tensor(representative, h, mod_inv(mat_det(h, p), p), p)
            for h in gl
        }
        if orbit != fiber or universal_normalized_tensor(representative, p) != normal:
            raise AssertionError(f"F{p} universal fiber is not exactly one orbit")
        seen.update(orbit)
    if seen != set(dense):
        raise AssertionError(f"F{p} dense-open orbit union mismatch")
    return {
        "all_tensors": len(tensors),
        "effective_gl2_order": len(gl),
        "dense_open_tensors": len(dense),
        "dense_open_orbits": len(fibers),
        "orbit_size": expected_fiber,
        "slice_points": len(expected_normals),
        "status": "PASS",
    }


def verify_prime_field(p: int, trials: int) -> dict[str, int]:
    if p == 3:
        raise ValueError("the splitting deliberately excludes characteristic 3")
    rng = random.Random(0xC0DE000 + p)
    covariance_checks = 0
    normalization_checks = 0
    converse_checks = 0
    reconstruction_checks = 0
    for _ in range(trials):
        t = tuple(rng.randrange(p) for _ in range(8))
        f, w = decompose_mod(t, p)
        if reconstruct_mod(f, w, p) != t:
            raise AssertionError(f"mod-{p} reconstruction failed")
        reconstruction_checks += 1

        g = random_invertible_matrix(rng, p)
        scale = rng.randrange(1, p)
        transformed = transform_tensor(t, g, scale, p)
        f2, w2 = decompose_mod(transformed, p)
        expected_f = act_symmetric(f, g, scale, p)
        detg = mat_det(g, p)
        expected_w = tuple(
            tuple(scale * detg * sum(g[i][k] * w[k][j] for k in range(2)) % p for j in range(2))
            for i in range(2)
        )
        if f2 != expected_f or w2 != expected_w:
            raise AssertionError(f"mod-{p} covariance failed")
        covariance_checks += 1
        if mat_det(w, p):
            if normalized_cubic(transformed, p) != normalized_cubic(t, p):
                raise AssertionError(f"mod-{p} normalized invariant failed")
            normalization_checks += 1

        normal = tuple(rng.randrange(p) for _ in range(4))
        w1 = random_invertible_matrix(rng, p)
        w2c = random_invertible_matrix(rng, p)
        t1 = tensor_from_normal_form(normal, w1, p)
        t2 = tensor_from_normal_form(normal, w2c, p)
        g12 = mat_mul(w2c, mat_inv(w1, p), p)
        scale12 = mat_det(w1, p) * mod_inv(mat_det(w2c, p), p) % p
        if transform_tensor(t1, g12, scale12, p) != t2:
            raise AssertionError(f"mod-{p} converse orbit reconstruction failed")
        if normalized_cubic(t1, p) != normal or normalized_cubic(t2, p) != normal:
            raise AssertionError(f"mod-{p} normal-form section failed")
        converse_checks += 1
    return {
        "trials": trials,
        "reconstruction_checks": reconstruction_checks,
        "covariance_checks": covariance_checks,
        "normalization_checks": normalization_checks,
        "converse_checks": converse_checks,
    }


def verify_f2_complete() -> dict[str, object]:
    p = 2
    gl = all_gl2(p)
    tensors = [tuple(t) for t in itertools.product(range(p), repeat=8)]
    dense = [t for t in tensors if mat_det(decompose_mod(t, p)[1], p)]
    if len(gl) != 6 or len(dense) != 96:
        raise AssertionError("unexpected F2 GL2/dense-open count")

    fibers: dict[tuple[int, ...], set[tuple[int, ...]]] = {}
    for t in dense:
        fibers.setdefault(normalized_cubic(t, p), set()).add(t)
    if len(fibers) != 16 or set(map(len, fibers.values())) != {6}:
        raise AssertionError("the F2 invariant does not have 16 fibers of size 6")

    orbit_checks = 0
    seen: set[tuple[int, ...]] = set()
    for invariant, fiber in fibers.items():
        representative = min(fiber)
        orbit = {transform_tensor(representative, g, 1, p) for g in gl}
        if orbit != fiber:
            raise AssertionError(f"F2 fiber {invariant} is not exactly one orbit")
        seen.update(orbit)
        orbit_checks += len(gl)
    if seen != set(dense):
        raise AssertionError("F2 dense-open orbit union mismatch")

    rank_strata: dict[str, object] = {}
    total_orbits = 0
    for rank in (0, 1, 2):
        stratum = set()
        for t in tensors:
            w = decompose_mod(t, p)[1]
            actual_rank = 0 if w == ((0, 0), (0, 0)) else (2 if mat_det(w, p) else 1)
            if actual_rank == rank:
                stratum.add(t)
        stratum_seen: set[tuple[int, ...]] = set()
        orbit_sizes: list[int] = []
        for representative in sorted(stratum):
            if representative in stratum_seen:
                continue
            orbit = {transform_tensor(representative, g, 1, p) for g in gl}
            if not orbit <= stratum:
                raise AssertionError("rank stratum is not group-stable")
            stratum_seen.update(orbit)
            orbit_sizes.append(len(orbit))
        if stratum_seen != stratum:
            raise AssertionError("rank-stratum orbit union mismatch")
        histogram = {
            str(size): orbit_sizes.count(size) for size in sorted(set(orbit_sizes))
        }
        rank_strata[str(rank)] = {
            "tensors": len(stratum),
            "orbits": len(orbit_sizes),
            "orbit_size_histogram": histogram,
        }
        total_orbits += len(orbit_sizes)
    expected_strata = {
        "0": {"tensors": 16, "orbits": 6},
        "1": {"tensors": 144, "orbits": 30},
        "2": {"tensors": 96, "orbits": 16},
    }
    for rank, expected in expected_strata.items():
        observed = rank_strata[rank]
        if any(observed[key] != value for key, value in expected.items()):
            raise AssertionError(f"unexpected F2 rank-{rank} stratum")
    if total_orbits != 52:
        raise AssertionError("F2 rank-stratum orbit total must recover 52")
    return {
        "all_tensors": len(tensors),
        "gl2_order": len(gl),
        "dense_open_tensors": len(dense),
        "dense_open_orbits": len(fibers),
        "fiber_sizes": {"6": len(fibers)},
        "orbit_action_checks": orbit_checks,
        "rank_strata": rank_strata,
        "all_zero_block_orbits": total_orbits,
        "normal_forms": ["".join(map(str, key)) for key in sorted(fibers)],
    }


def build_certificate() -> dict[str, object]:
    splitting_primes = (2, 5, 7, 11)
    universal_primes = (2, 3, 5, 7, 11)
    prime_checks = {str(p): verify_prime_field(p, 400) for p in splitting_primes}
    universal_checks = {
        str(p): verify_universal_rank_two_prime(p, 400) for p in universal_primes
    }
    rank_one_checks = {
        str(p): verify_rank_one_generic(p, 400) for p in splitting_primes
    }
    return {
        "schema_version": "1.0.0",
        "claim": "the rank-two diagonal binary 3-tensor quotient is A4 in every characteristic; symmetric-cubic and generic rank-one coordinates are added in characteristic not 3",
        "action": "(g,s).T = s*g^(tensor 3)T",
        "dense_open": "det W_T != 0",
        "universal_complete_invariant": "N_T=det(W_T)*(W_T^{-1})^(tensor 3)T, the unique representative with W=I",
        "symmetric_complete_invariant_char_not_3": "F_T=det(W_T)*Sym^3(W_T^{-1})f_T",
        "quotient": "Omega/(GL2 x G_m) is the affine four-space W^{-1}(I), in every characteristic, on k-points and as a geometric quotient",
        "exact_linear_algebra": verify_exact_linear_algebra(),
        "char_not_3_splitting_checks": prime_checks,
        "all_characteristic_rank_two_checks": universal_checks,
        "complete_rank_two_enumerations": {
            "2": verify_complete_rank_two_field(2),
            "3": verify_complete_rank_two_field(3),
        },
        "rank_one_generic_checks": rank_one_checks,
        "f2_complete_enumeration": verify_f2_complete(),
        "boundary": {
            "rank_0_char_not_3": "binary cubic forms modulo GL2 and overall scale",
            "rank_1_generic_char_not_3": "on each row-line chart, E*K != 0 has unique cubic normal form (1,I,0,J), with J != 0",
            "rank_1_degenerate_or_char_3": "E*K=0 and the characteristic-three rank-zero/rank-one layers remain to be stratified",
        },
        "status": "PASS",
    }


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_manifest() -> None:
    if not MANIFEST.exists():
        raise FileNotFoundError(f"missing {MANIFEST.name}")
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    declared = manifest.get("files", {})
    if set(declared) != set(HASHED_FILES):
        raise AssertionError("manifest file set mismatch")
    for name in HASHED_FILES:
        path = ROOT / name
        info = declared[name]
        if not path.is_file():
            raise FileNotFoundError(name)
        if info["bytes"] != path.stat().st_size:
            raise AssertionError(f"byte-size mismatch for {name}")
        if info["sha256"] != sha256(path):
            raise AssertionError(f"SHA256 mismatch for {name}")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    computed = build_certificate()
    rendered = json.dumps(computed, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    if args.check_only:
        if not CERTIFICATE.exists():
            raise FileNotFoundError(CERTIFICATE)
        existing = CERTIFICATE.read_text(encoding="utf-8")
        if existing != rendered:
            raise AssertionError("frozen certificate differs from recomputation")
        check_manifest()
        print("PASS: certificate recomputation and manifest hashes agree")
    else:
        CERTIFICATE.write_text(rendered, encoding="utf-8", newline="\n")
        print(f"PASS: wrote {CERTIFICATE.name}")


if __name__ == "__main__":
    main()
