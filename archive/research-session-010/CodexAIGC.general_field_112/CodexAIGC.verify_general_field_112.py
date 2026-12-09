#!/usr/bin/env python3
"""Symbolic audit for weighted (1,1,2) DG tensor algebras over Z.

The identities are checked over Z, hence specialize to every field.  A second
unsigned expansion is compared modulo 2 to audit the characteristic-two
specialization.  This file is a verifier, not a classifier by enumeration.
"""

from __future__ import annotations

import hashlib
import json
from collections import defaultdict

import sympy as sp


X, Y, Z = 0, 1, 2
NAME = {X: "x", Y: "y", Z: "z"}
WEIGHT = {X: 1, Y: 1, Z: 2}


def clean(poly):
    out = {}
    for word, coeff in poly.items():
        value = sp.expand(coeff)
        if value != 0:
            out[tuple(word)] = value
    return out


def add(*polys):
    out = defaultdict(lambda: sp.Integer(0))
    for poly in polys:
        for word, coeff in poly.items():
            out[tuple(word)] += coeff
    return clean(out)


def scale(poly, scalar):
    return clean({word: scalar * coeff for word, coeff in poly.items()})


def outer(left, right):
    out = defaultdict(lambda: sp.Integer(0))
    for wl, cl in left.items():
        for wr, cr in right.items():
            out[wl + wr] += cl * cr
    return clean(out)


def derive(poly, generator_differentials, *, unsigned=False):
    """Extend d by the cohomological signed Leibniz rule."""
    out = defaultdict(lambda: sp.Integer(0))
    for word, coeff in poly.items():
        prefix_degree = 0
        for index, letter in enumerate(word):
            sign = 1 if unsigned or prefix_degree % 2 == 0 else -1
            for replacement, replacement_coeff in generator_differentials[letter].items():
                new_word = word[:index] + replacement + word[index + 1 :]
                out[new_word] += coeff * sign * replacement_coeff
            prefix_degree += WEIGHT[letter]
    return clean(out)


def apply_q_at_slot(tensor, slot, q):
    out = defaultdict(lambda: sp.Integer(0))
    for word, coeff in tensor.items():
        for replacement, replacement_coeff in q[word[slot]].items():
            new_word = word[:slot] + replacement + word[slot + 1 :]
            out[new_word] += coeff * replacement_coeff
    return clean(out)


def contract(tensor, slot, covector):
    out = defaultdict(lambda: sp.Integer(0))
    for word, coeff in tensor.items():
        out[word[:slot] + word[slot + 1 :]] += coeff * covector[word[slot]]
    return clean(out)


def q_of_vector(vector, q):
    out = defaultdict(lambda: sp.Integer(0))
    for (letter,), coeff in vector.items():
        for word, q_coeff in q[letter].items():
            out[word] += coeff * q_coeff
    return clean(out)


def vector_dot(covector, vector):
    return sp.expand(sum(covector[letter] * vector.get((letter,), 0) for letter in (X, Y)))


def embed_suffix_z(tensor):
    return {word + (Z,): coeff for word, coeff in tensor.items()}


def embed_prefix_z(tensor):
    return {(Z,) + word: coeff for word, coeff in tensor.items()}


def embed_middle_z(tensor):
    return {(word[0], Z, word[1]): coeff for word, coeff in tensor.items()}


def equal_poly(left, right):
    words = set(left) | set(right)
    return all(sp.expand(left.get(word, 0) - right.get(word, 0)) == 0 for word in words)


def polynomial_digest(named_polys):
    rows = []
    for label, poly in named_polys:
        for word in sorted(poly):
            rows.append(
                f"{label}:{''.join(NAME[i] for i in word)}:{sp.srepr(sp.expand(poly[word]))}"
            )
    return hashlib.sha256("\n".join(rows).encode("utf-8")).hexdigest()


# The 22 universal coefficients.
axx, axy, ayx, ayy = sp.symbols("a_xx a_xy a_yx a_yy")
bxx, bxy, byx, byy = sp.symbols("b_xx b_xy b_yx b_yy")
ellx, elly = sp.symbols("ell_x ell_y")
t_symbols = sp.symbols("t_xxx t_xxy t_xyx t_xyy t_yxx t_yxy t_yyx t_yyy")
Lx, Ly, Rx, Ry = sp.symbols("L_x L_y R_x R_y")

q = {
    X: {(X, X): axx, (X, Y): axy, (Y, X): ayx, (Y, Y): ayy},
    Y: {(X, X): bxx, (X, Y): bxy, (Y, X): byx, (Y, Y): byy},
}
ell = {X: ellx, Y: elly}
tau_words = [
    (X, X, X), (X, X, Y), (X, Y, X), (X, Y, Y),
    (Y, X, X), (Y, X, Y), (Y, Y, X), (Y, Y, Y),
]
tau = dict(zip(tau_words, t_symbols))
left_vector = {(X,): Lx, (Y,): Ly}
right_vector = {(X,): Rx, (Y,): Ry}

dx = add(q[X], {(Z,): ellx})
dy = add(q[Y], {(Z,): elly})
dz = add(
    tau,
    {(X, Z): Lx, (Y, Z): Ly, (Z, X): Rx, (Z, Y): Ry},
)
differentials = {X: dx, Y: dy, Z: dz}

direct_d2 = {
    X: derive(dx, differentials),
    Y: derive(dy, differentials),
    Z: derive(dz, differentials),
}


def expected_d2_u(letter):
    u3 = add(
        apply_q_at_slot(q[letter], 0, q),
        scale(apply_q_at_slot(q[letter], 1, q), -1),
        scale(tau, ell[letter]),
    )
    uz = add(
        scale(contract(q[letter], 1, ell), -1),
        scale(left_vector, ell[letter]),
    )
    zu = add(
        contract(q[letter], 0, ell),
        scale(right_vector, ell[letter]),
    )
    return add(u3, embed_suffix_z(uz), embed_prefix_z(zu))


u4 = add(
    apply_q_at_slot(tau, 0, q),
    scale(apply_q_at_slot(tau, 1, q), -1),
    apply_q_at_slot(tau, 2, q),
    scale(outer(left_vector, tau), -1),
    outer(tau, right_vector),
)
uuz = add(
    contract(tau, 2, ell),
    q_of_vector(left_vector, q),
    scale(outer(left_vector, left_vector), -1),
)
uzu = scale(contract(tau, 1, ell), -1)
zuu = add(
    contract(tau, 0, ell),
    q_of_vector(right_vector, q),
    outer(right_vector, right_vector),
)
zz = vector_dot(ell, left_vector) + vector_dot(ell, right_vector)
expected_d2_z = add(
    u4,
    embed_suffix_z(uuz),
    embed_middle_z(uzu),
    embed_prefix_z(zuu),
    {(Z, Z): zz},
)

assert equal_poly(direct_d2[X], expected_d2_u(X))
assert equal_poly(direct_d2[Y], expected_d2_u(Y))
assert equal_poly(direct_d2[Z], expected_d2_z)
assert (len(direct_d2[X]), len(direct_d2[Y]), len(direct_d2[Z])) == (12, 12, 29)

# Characteristic two: the signed and unsigned Leibniz expansions agree modulo 2.
all_symbols = [
    axx, axy, ayx, ayy, bxx, bxy, byx, byy, ellx, elly,
    *t_symbols, Lx, Ly, Rx, Ry,
]
unsigned_d2 = {
    X: derive(dx, differentials, unsigned=True),
    Y: derive(dy, differentials, unsigned=True),
    Z: derive(dz, differentials, unsigned=True),
}
for letter in (X, Y, Z):
    for word in set(direct_d2[letter]) | set(unsigned_d2[letter]):
        difference = sp.expand(direct_d2[letter].get(word, 0) - unsigned_d2[letter].get(word, 0))
        assert sp.Poly(difference, *all_symbols, modulus=2).is_zero

# Minimal layer: R=-chi_R makes the U^4 equation equal to -delta_Hochschild(tau).
chi_right = scale(right_vector, -1)
hoch_delta_3 = add(
    outer(left_vector, tau),
    scale(apply_q_at_slot(tau, 0, q), -1),
    apply_q_at_slot(tau, 1, q),
    scale(apply_q_at_slot(tau, 2, q), -1),
    outer(tau, chi_right),
)
assert equal_poly(u4, scale(hoch_delta_3, -1))

hxx, hxy, hyx, hyy = sp.symbols("h_xx h_xy h_yx h_yy")
h = {(X, X): hxx, (X, Y): hxy, (Y, X): hyx, (Y, Y): hyy}
gauge_increment = add(
    outer(left_vector, h),
    outer(h, right_vector),
    scale(apply_q_at_slot(h, 0, q), -1),
    apply_q_at_slot(h, 1, q),
)
hoch_delta_2 = add(
    outer(left_vector, h),
    scale(apply_q_at_slot(h, 0, q), -1),
    apply_q_at_slot(h, 1, q),
    scale(outer(h, chi_right), -1),
)
assert equal_poly(gauge_increment, hoch_delta_2)

# The right character condition is q(-R)=(-R) tensor (-R).
right_character_residual = add(
    q_of_vector(chi_right, q),
    scale(outer(chi_right, chi_right), -1),
)
minimal_right_equation = add(q_of_vector(right_vector, q), outer(right_vector, right_vector))
assert equal_poly(right_character_residual, scale(minimal_right_equation, -1))

# Rank-one normal form audit: dx=z, dz=0, dy=A*x^2+B*xy+C*yx+D*y^2.
A, B, C, D = sp.symbols("A B C D")
rank_dx = {(Z,): sp.Integer(1)}
rank_dy = {(X, X): A, (X, Y): B, (Y, X): C, (Y, Y): D}
rank_dz = {}
rank_differentials = {X: rank_dx, Y: rank_dy, Z: rank_dz}
rank_d2_y = derive(rank_dy, rank_differentials)
assert rank_d2_y[(Z, X)] == A
assert rank_d2_y[(X, Z)] == -A
assert rank_d2_y[(Z, Y)] == B
assert rank_d2_y[(Y, Z)] == -C
assert clean({word: coeff.subs({A: 0, B: 0, C: 0}) for word, coeff in rank_d2_y.items()}) == {}

# If W=mu*w, then dW=(lambda/mu)W^2; choose mu=lambda for lambda != 0.
lam, mu = sp.symbols("lambda mu", nonzero=True)
assert sp.simplify(mu * lam / mu**2 - lam / mu) == 0

result = {
    "status": "PASS",
    "base_ring_for_signed_audit": "Z",
    "universal_parameters": 22,
    "coefficient_equation_slots": {
        "d2x": len(direct_d2[X]),
        "d2y": len(direct_d2[Y]),
        "d2z": len(direct_d2[Z]),
        "total": sum(len(direct_d2[g]) for g in (X, Y, Z)),
    },
    "coordinate_free_formula_matches_direct_signed_expansion": True,
    "characteristic_two_unsigned_specialization_matches": True,
    "minimal_u4_equation_is_minus_hochschild_delta3": True,
    "quadratic_translation_is_hochschild_delta2": True,
    "right_character_is_minus_R_outside_characteristic_two": True,
    "rank_one_forces_A_B_C_zero": True,
    "rank_one_nonzero_lambda_normalizes_to_one": True,
    "equation_digest_sha256": polynomial_digest(
        [("d2x", direct_d2[X]), ("d2y", direct_d2[Y]), ("d2z", direct_d2[Z])]
    ),
}
print(json.dumps(result, ensure_ascii=False, indent=2, sort_keys=True))
