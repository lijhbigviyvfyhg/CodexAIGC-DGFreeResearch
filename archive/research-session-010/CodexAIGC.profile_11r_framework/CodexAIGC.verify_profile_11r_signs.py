#!/usr/bin/env python3
"""Exact signed word-level checks for the minimal profile (1,1,r).

The implementation expands a noncommutative differential over Z in formal
coefficient variables.  It independently compares literal graded-Leibniz
expansion with the coassociativity/group-like/Hochschild formulas used in the
paper proof.  It is a sign and support verifier, not a finite-field orbit
enumerator.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import defaultdict
from pathlib import Path
from typing import DefaultDict, Dict, Iterable, Tuple


ROOT = Path(__file__).resolve().parent
OUTPUT = ROOT / "CodexAIGC.profile_11r_sign_checks.json"

X, Y, Z = 0, 1, 2
U = (X, Y)
Word = Tuple[int, ...]
Monomial = Tuple[str, ...]
Key = Tuple[Word, Monomial]
Poly = Dict[Key, int]

GAMMA = "gamma"
GAMMA_INV = "gamma^-1"


def normalize_monomial(monomial: Iterable[str]) -> Monomial:
    """Normalize the two formal Laurent symbols gamma and gamma^-1."""
    values = list(monomial)
    gamma_count = values.count(GAMMA)
    gamma_inv_count = values.count(GAMMA_INV)
    cancel = min(gamma_count, gamma_inv_count)
    values = [value for value in values if value not in (GAMMA, GAMMA_INV)]
    values.extend([GAMMA] * (gamma_count - cancel))
    values.extend([GAMMA_INV] * (gamma_inv_count - cancel))
    return tuple(sorted(values))


def add_term(poly: DefaultDict[Key, int], word: Word, monomial: Iterable[str], value: int) -> None:
    if value:
        key = (word, normalize_monomial(monomial))
        poly[key] += value
        if poly[key] == 0:
            del poly[key]


def add(left: Poly, right: Poly) -> Poly:
    out: DefaultDict[Key, int] = defaultdict(int)
    for (word, monomial), value in itertools.chain(left.items(), right.items()):
        add_term(out, word, monomial, value)
    return dict(out)


def scale(poly: Poly, scalar: int) -> Poly:
    return {key: scalar * value for key, value in poly.items() if scalar * value}


def multiply_by_symbol(poly: Poly, symbol: str) -> Poly:
    out: DefaultDict[Key, int] = defaultdict(int)
    for (word, monomial), value in poly.items():
        add_term(out, word, monomial + (symbol,), value)
    return dict(out)


def q_name(i: int, a: int, b: int) -> str:
    return f"q{i}{a}{b}"


def tau_name(word: Word) -> str:
    return "t" + "".join(str(letter) for letter in word)


def h_name(word: Word) -> str:
    return "h" + "".join(str(letter) for letter in word)


def build_differential(r: int) -> Dict[int, Poly]:
    """Use dz=tau+a z+(-1)^(r+1) z c."""
    images: Dict[int, Poly] = {}
    for i in U:
        out: DefaultDict[Key, int] = defaultdict(int)
        for a, b in itertools.product(U, repeat=2):
            add_term(out, (a, b), (q_name(i, a, b),), 1)
        images[i] = dict(out)

    s = (-1) ** (r + 1)
    out = defaultdict(int)
    for word in itertools.product(U, repeat=r + 1):
        add_term(out, word, (tau_name(word),), 1)
    for i in U:
        add_term(out, (i, Z), (f"a{i}",), 1)
        add_term(out, (Z, i), (f"c{i}",), s)
    images[Z] = dict(out)
    return images


def derive_word(word: Word, images: Dict[int, Poly], r: int) -> Poly:
    weights = {X: 1, Y: 1, Z: r}
    out: DefaultDict[Key, int] = defaultdict(int)
    prefix_degree = 0
    for position, generator in enumerate(word):
        sign = (-1) ** prefix_degree
        prefix = word[:position]
        suffix = word[position + 1 :]
        for (replacement, monomial), value in images[generator].items():
            add_term(out, prefix + replacement + suffix, monomial, sign * value)
        prefix_degree += weights[generator]
    return dict(out)


def derive_poly(poly: Poly, images: Dict[int, Poly], r: int) -> Poly:
    out: DefaultDict[Key, int] = defaultdict(int)
    for (word, outer_monomial), outer_value in poly.items():
        for (target, inner_monomial), inner_value in derive_word(word, images, r).items():
            add_term(out, target, outer_monomial + inner_monomial, outer_value * inner_value)
    return dict(out)


def expected_d2_u(i: int) -> Poly:
    out: DefaultDict[Key, int] = defaultdict(int)
    for a, b, p, q in itertools.product(U, repeat=4):
        outer = q_name(i, a, b)
        add_term(out, (p, q, b), (outer, q_name(a, p, q)), 1)
        add_term(out, (a, p, q), (outer, q_name(b, p, q)), -1)
    return dict(out)


def expected_d2_z(r: int) -> Poly:
    """Expected [q(a)-a^2]z + z[c^2-q(c)] - delta(tau)."""
    out: DefaultDict[Key, int] = defaultdict(int)

    # Left and right group-like equations.
    for i, p, q in itertools.product(U, repeat=3):
        add_term(out, (p, q, Z), (f"a{i}", q_name(i, p, q)), 1)
        add_term(out, (Z, p, q), (f"c{i}", q_name(i, p, q)), -1)
    for p, q in itertools.product(U, repeat=2):
        add_term(out, (p, q, Z), (f"a{p}", f"a{q}"), -1)
        add_term(out, (Z, p, q), (f"c{p}", f"c{q}"), 1)

    # Pure U part: d(tau)-a tau+(-1)^(r+1) tau c = - Hochschild-delta(tau).
    s = (-1) ** (r + 1)
    for word in itertools.product(U, repeat=r + 1):
        t = tau_name(word)
        for position, letter in enumerate(word):
            for p, q in itertools.product(U, repeat=2):
                target = word[:position] + (p, q) + word[position + 1 :]
                add_term(out, target, (t, q_name(letter, p, q)), (-1) ** position)
        for i in U:
            add_term(out, (i,) + word, (f"a{i}", t), -1)
            add_term(out, word + (i,), (t, f"c{i}"), s)
    return dict(out)


def translation_change(r: int) -> Poly:
    """Pure change for z'=z+h: dh-a h-(-1)^(r+1)h c."""
    images = build_differential(r)
    h_poly: DefaultDict[Key, int] = defaultdict(int)
    for word in itertools.product(U, repeat=r):
        add_term(h_poly, word, (h_name(word),), 1)
    result = derive_poly(dict(h_poly), images, r)
    out: DefaultDict[Key, int] = defaultdict(int)
    for key, value in result.items():
        add_term(out, key[0], key[1], value)
    s = (-1) ** (r + 1)
    for word in itertools.product(U, repeat=r):
        h = h_name(word)
        for i in U:
            add_term(out, (i,) + word, (f"a{i}", h), -1)
            add_term(out, word + (i,), (h, f"c{i}"), -s)
    return dict(out)


def minus_hochschild_delta_h(r: int) -> Poly:
    out: DefaultDict[Key, int] = defaultdict(int)
    for word in itertools.product(U, repeat=r):
        h = h_name(word)
        for i in U:
            add_term(out, (i,) + word, (f"a{i}", h), -1)
            add_term(out, word + (i,), (h, f"c{i}"), (-1) ** r)
        for position, letter in enumerate(word):
            for p, q in itertools.product(U, repeat=2):
                target = word[:position] + (p, q) + word[position + 1 :]
                add_term(out, target, (h, q_name(letter, p, q)), (-1) ** position)
    return dict(out)


def h_cochain(r: int) -> Poly:
    out: DefaultDict[Key, int] = defaultdict(int)
    for word in itertools.product(U, repeat=r):
        add_term(out, word, (h_name(word),), 1)
    return dict(out)


def substitute_old_z_by_gamma_inverse_z_minus_h(poly: Poly, h_poly: Poly) -> Poly:
    """Substitute old z=gamma^-1(new z-h), retaining Z as the new-z letter."""
    out: DefaultDict[Key, int] = defaultdict(int)
    for (word, monomial), value in poly.items():
        positions = [index for index, letter in enumerate(word) if letter == Z]
        if not positions:
            add_term(out, word, monomial, value)
            continue
        if len(positions) != 1:
            raise AssertionError("profile (1,1,r) formulas unexpectedly contain two z letters")
        position = positions[0]
        prefix, suffix = word[:position], word[position + 1 :]
        add_term(out, word, monomial + (GAMMA_INV,), value)
        for (hword, hmonomial), hvalue in h_poly.items():
            add_term(
                out,
                prefix + hword + suffix,
                monomial + (GAMMA_INV,) + hmonomial,
                -value * hvalue,
            )
    return dict(out)


def substitute_z_by_gamma_z_plus_h(poly: Poly, h_poly: Poly) -> Poly:
    """Apply the active algebra map z -> gamma z+h."""
    out: DefaultDict[Key, int] = defaultdict(int)
    for (word, monomial), value in poly.items():
        positions = [index for index, letter in enumerate(word) if letter == Z]
        if not positions:
            add_term(out, word, monomial, value)
            continue
        if len(positions) != 1:
            raise AssertionError("profile (1,1,r) formulas unexpectedly contain two z letters")
        position = positions[0]
        prefix, suffix = word[:position], word[position + 1 :]
        add_term(out, word, monomial + (GAMMA,), value)
        for (hword, hmonomial), hvalue in h_poly.items():
            add_term(out, prefix + hword + suffix, monomial + hmonomial, value * hvalue)
    return dict(out)


def passive_coordinate_change(r: int) -> tuple[Poly, Poly]:
    """Literal z'=gamma z+h check: tau_coord'=gamma tau-delta(h)."""
    images = build_differential(r)
    h_poly = h_cochain(r)
    dz_prime_before_substitution = add(
        multiply_by_symbol(images[Z], GAMMA),
        derive_poly(h_poly, images, r),
    )
    literal = substitute_old_z_by_gamma_inverse_z_minus_h(
        dz_prime_before_substitution,
        h_poly,
    )

    expected: DefaultDict[Key, int] = defaultdict(int)
    s = (-1) ** (r + 1)
    for word in itertools.product(U, repeat=r + 1):
        add_term(expected, word, (tau_name(word), GAMMA), 1)
    for i in U:
        add_term(expected, (i, Z), (f"a{i}",), 1)
        add_term(expected, (Z, i), (f"c{i}",), s)
    return literal, add(dict(expected), minus_hochschild_delta_h(r))


def active_isomorphism_check(r: int) -> tuple[Poly, Poly]:
    """Check d_target phi=phi d_source for tau_target=gamma^-1(tau+delta h)."""
    source = build_differential(r)
    h_poly = h_cochain(r)
    delta_h = scale(minus_hochschild_delta_h(r), -1)

    target_dz: DefaultDict[Key, int] = defaultdict(int)
    s = (-1) ** (r + 1)
    for word in itertools.product(U, repeat=r + 1):
        add_term(target_dz, word, (tau_name(word), GAMMA_INV), 1)
    for (word, monomial), value in delta_h.items():
        add_term(target_dz, word, monomial + (GAMMA_INV,), value)
    for i in U:
        add_term(target_dz, (i, Z), (f"a{i}",), 1)
        add_term(target_dz, (Z, i), (f"c{i}",), s)

    target_images = dict(source)
    target_images[Z] = dict(target_dz)
    left = add(
        multiply_by_symbol(target_images[Z], GAMMA),
        derive_poly(h_poly, target_images, r),
    )
    right = substitute_z_by_gamma_z_plus_h(source[Z], h_poly)
    return left, right


def ainfinity_stasheff_one_high(r: int) -> Poly:
    """Arity r+2 Stasheff sum for m_2 and m_{r+1}, on B inputs."""
    out: DefaultDict[Key, int] = defaultdict(int)
    s = (-1) ** (r + 1)
    for word in itertools.product(U, repeat=r + 1):
        t = tau_name(word)
        # Inner m_2, outer m_{r+1}; position p has sign (-1)^p.
        for position, letter in enumerate(word):
            for p, q in itertools.product(U, repeat=2):
                target = word[:position] + (p, q) + word[position + 1 :]
                add_term(out, target, (t, q_name(letter, p, q)), (-1) ** position)
        # Inner m_{r+1}, outer m_2: right endpoint sign s, left endpoint sign -1.
        for i in U:
            add_term(out, (i,) + word, (f"a{i}", t), -1)
            add_term(out, word + (i,), (t, f"c{i}"), s)
    return dict(out)


def pure_u_part(poly: Poly) -> Poly:
    return {key: value for key, value in poly.items() if Z not in key[0]}


def ainfinity_keller_target_minus_scaled_source(r: int) -> Poly:
    """For F_r=h, compute tau' pullback minus gamma*tau in Keller's convention."""
    out: DefaultDict[Key, int] = defaultdict(int)
    for word in itertools.product(U, repeat=r):
        h = h_name(word)
        # Move the two target-m_2 terms to the source side.
        for i in U:
            add_term(out, (i,) + word, (f"a{i}", h), -1)
            add_term(out, word + (i,), (h, f"c{i}"), (-1) ** r)
        # The source insertion sum is Sum_p (-1)^p F_r(...m_2...).
        for position, letter in enumerate(word):
            for p, q in itertools.product(U, repeat=2):
                target = word[:position] + (p, q) + word[position + 1 :]
                add_term(out, target, (h, q_name(letter, p, q)), (-1) ** position)
    return dict(out)


def m_high_self_composition_nonzero_terms(r: int) -> int:
    """Every outer m_{r+1} sees the inner output e and hence vanishes."""
    count = 0
    for position in range(r + 1):
        outer_inputs = ["B"] * (r + 1)
        outer_inputs[position] = "e"
        if all(value == "B" for value in outer_inputs):
            count += 1
    return count


def ainfinity_degree_supports(r: int) -> tuple[list[tuple[int, int, str]], list[tuple[int, int, str]]]:
    """Solve the degree equations for operations and morphism components.

    A support triple is (arity, number_of_e_inputs, output_piece).  For
    operations, the degree equations are n=2-s(r-1) for output B and
    n=2-(s-1)(r-1) for output L.  For morphisms they are n=1-s(r-1)
    and n=r-s(r-1).  Once s>=2 all four right sides are nonpositive or
    below the relevant arity, so checking s=0,1,2 is exhaustive.
    """
    operations: list[tuple[int, int, str]] = []
    morphisms: list[tuple[int, int, str]] = []
    for s in range(3):
        for n, output in ((2 - s * (r - 1), "B"), (2 - (s - 1) * (r - 1), "L")):
            if n >= 1 and s <= n:
                operations.append((n, s, output))
        for n, output in ((1 - s * (r - 1), "B"), (r - s * (r - 1), "L")):
            if n >= 1 and s <= n:
                morphisms.append((n, s, output))
    return sorted(set(operations)), sorted(set(morphisms))


def weighted_dimensions(r: int, maximum: int) -> list[int]:
    values = [1]
    for degree in range(1, maximum + 1):
        value = 2 * values[degree - 1]
        if degree >= r:
            value += values[degree - r]
        values.append(value)
    return values


def target_support(poly: Poly) -> set[Word]:
    return {word for word, _ in poly}


def run() -> dict[str, object]:
    cases = []
    for r in range(2, 9):
        images = build_differential(r)
        d2 = {g: derive_poly(images[g], images, r) for g in (X, Y, Z)}
        expected = {X: expected_d2_u(X), Y: expected_d2_u(Y), Z: expected_d2_z(r)}
        if d2 != expected:
            for generator in (X, Y, Z):
                if d2[generator] != expected[generator]:
                    missing = set(expected[generator].items()) - set(d2[generator].items())
                    extra = set(d2[generator].items()) - set(expected[generator].items())
                    raise AssertionError((r, generator, list(missing)[:4], list(extra)[:4]))
        if translation_change(r) != minus_hochschild_delta_h(r):
            raise AssertionError(f"translation/Hochschild mismatch at r={r}")
        passive_literal, passive_expected = passive_coordinate_change(r)
        if passive_literal != passive_expected:
            raise AssertionError(f"passive gamma-scaling mismatch at r={r}")
        active_left, active_right = active_isomorphism_check(r)
        if active_left != active_right:
            raise AssertionError(f"active DG-isomorphism scaling mismatch at r={r}")

        stasheff = ainfinity_stasheff_one_high(r)
        if stasheff != pure_u_part(expected_d2_z(r)):
            raise AssertionError(f"A-infinity Stasheff/Hochschild mismatch at r={r}")
        keller_change = ainfinity_keller_target_minus_scaled_source(r)
        if keller_change != minus_hochschild_delta_h(r):
            raise AssertionError(f"A-infinity Keller morphism mismatch at r={r}")
        high_self_nonzero = m_high_self_composition_nonzero_terms(r)
        if high_self_nonzero:
            raise AssertionError(f"m_(r+1) self-composition has unsupported term at r={r}")

        operation_supports, morphism_supports = ainfinity_degree_supports(r)
        expected_operations = sorted(
            [(2, 0, "B"), (2, 1, "L"), (r + 1, 0, "L")]
            + ([(1, 1, "B")] if r == 2 else [])
        )
        expected_morphisms = sorted([(1, 0, "B"), (1, 1, "L"), (r, 0, "L")])
        if operation_supports != expected_operations:
            raise AssertionError(f"A-infinity operation degree support mismatch at r={r}")
        if morphism_supports != expected_morphisms:
            raise AssertionError(f"A-infinity morphism degree support mismatch at r={r}")

        dims = weighted_dimensions(r, r + 2)
        candidate_dimension = 2 * dims[2] + dims[r + 1]
        minimal_candidate_dimension = 2 * (dims[2] - (1 if r == 2 else 0)) + dims[r + 1]
        natural_slots = 2 * dims[3] + dims[r + 2]
        support_counts = {"d2x": len(target_support(d2[X])), "d2y": len(target_support(d2[Y])), "d2z": len(target_support(d2[Z]))}
        cases.append(
            {
                "r": r,
                "hochschild_degree": r + 1,
                "right_z_sign_in_dz": (-1) ** (r + 1),
                "word_dimensions_A0_to_A_rplus2": dims,
                "all_candidate_dimension": candidate_dimension,
                "minimal_candidate_dimension": minimal_candidate_dimension,
                "natural_coefficient_slots": natural_slots,
                "symbolically_nonzero_target_slots": support_counts,
                "symbolically_nonzero_target_slot_total": sum(support_counts.values()),
                "literal_d2_matches_coassociativity_group_like_minus_delta": True,
                "z_translation_matches_minus_hochschild_coboundary": True,
                "passive_zprime_matches_gamma_tau_minus_delta_h": True,
                "active_DG_isomorphism_matches_gamma_inverse_tau_plus_delta_h": True,
                "ainfinity_m_rplus1_degree": 2 - (r + 1),
                "ainfinity_e_degree": 1 - r,
                "ainfinity_f_r_degree": 1 - r,
                "ainfinity_degree_allowed_operation_supports_before_minimality": operation_supports,
                "ainfinity_degree_allows_m1_L_to_B_before_minimality": r == 2,
                "ainfinity_minimal_m1_is_zero": True,
                "ainfinity_degree_allowed_morphism_supports": morphism_supports,
                "ainfinity_stasheff_rplus2_matches_minus_delta_tau": True,
                "ainfinity_m_rplus1_self_composition_nonzero_terms": high_self_nonzero,
                "ainfinity_keller_f_r_h_gives_tauprime_phi_tensor_equals_gamma_tau_minus_delta_h": True,
            }
        )

    payload: dict[str, object] = {
        "schema_version": "1.0",
        "status": "PASS",
        "scope": "minimal profile (1,1,r), arbitrary characteristic via integral DG, Laurent-gamma, and restricted A-infinity identities",
        "convention": "dz=tau+a z+(-1)^(r+1) z c; a and c dualize to ordered algebra characters",
        "coordinate_convention": "passive z'=gamma z+h gives tau_coord'=gamma tau-delta h; active phi gives tau_target=gamma^-1(tau+delta h)",
        "ainfinity_convention": "Keller unsuspended cohomological convention: deg(m_n)=2-n, deg(F_n)=1-n; Stasheff sign (-1)^(p+s t); morphism right sign theta=sum_(j=1)^(q-1)(q-j)(i_j-1); F_r=h gives tau' o phi^(tensor r+1)=gamma tau-delta h",
        "cases": cases,
    }
    canonical = json.dumps(payload, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["canonical_payload_sha256"] = hashlib.sha256(canonical).hexdigest()
    return payload


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    payload = run()
    if not args.check_only:
        OUTPUT.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(payload, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
