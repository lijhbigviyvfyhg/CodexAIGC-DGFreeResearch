#!/usr/bin/env python3
"""Standard-library verifier for the degenerate rank-one zero-product block.

The fixed-row stabilizer is

    P = {[[1,a],[0,b]] : a in k, b in k^*}

and acts on symmetric-tensor coordinates (A,B,C,E) by the formulas in
the accompanying theorem.  This verifier checks the orbit invariants,
normal forms, stabilizers on finite-field points, chart transitions, and
the characteristic-dependent closure equations.  It uses no third-party
packages.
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
CERTIFICATE = ROOT / "CodexAIGC.rank1_boundary_certificate.json"
MANIFEST = ROOT / "CodexAIGC.manifest.json"
HASHED_FILES = (
    "CodexAIGC.verify_rank1_boundary.py",
    "CodexAIGC.rank1_boundary_theorem.zh-CN.md",
    "CodexAIGC.rank1_boundary_certificate.json",
)


Form = tuple[int, int, int, int]


def inv(x: int, p: int) -> int:
    x %= p
    if x == 0:
        raise ZeroDivisionError("zero has no inverse")
    return pow(x, p - 2, p)


def act(form: Sequence[int], a: int, b: int, p: int) -> Form:
    """Apply h(a,b) with tensor coordinates, reduced modulo p."""
    if b % p == 0:
        raise ValueError("b must be invertible")
    A, B, C, E = (x % p for x in form)
    aa = a % p
    bb = b % p
    return (
        inv(bb, p)
        * (A + 3 * aa * B + 3 * aa * aa * C + aa**3 * E)
        % p,
        (B + 2 * aa * C + aa * aa * E) % p,
        bb * (C + aa * E) % p,
        bb * bb * E % p,
    )


def compose_after(a1: int, b1: int, a2: int, b2: int, p: int) -> tuple[int, int]:
    """Parameters for h(a2,b2) h(a1,b1), matching two successive acts."""
    return ((a1 + a2 * b1) % p, b1 * b2 % p)


def p_group(p: int) -> list[tuple[int, int]]:
    return [(a, b) for a in range(p) for b in range(1, p)]


def orbit(form: Form, p: int) -> set[Form]:
    return {act(form, a, b, p) for a, b in p_group(p)}


def e_invariants(form: Sequence[int], p: int) -> tuple[int, int, int, int]:
    A, B, C, E = (x % p for x in form)
    if E == 0:
        raise ValueError("E must be nonzero")
    ei = inv(E, p)
    q = C * ei % p
    I = (B - C * C * ei) % p
    K = (A - 3 * B * C * ei + 2 * C**3 * ei * ei) % p
    J = K * K * E % p
    return q, I, K, J


def relative_r(form: Sequence[int], p: int) -> int:
    A, B, C, E = (x % p for x in form)
    return (A * E * E - 3 * B * C * E + 2 * C**3) % p


def char2_saturation_s(form: Sequence[int]) -> int:
    A, B, C, E = (x % 2 for x in form)
    return (A * E + B * C) % 2


def odd_h(form: Sequence[int], p: int) -> int:
    A, B, C, E = (x % p for x in form)
    if p == 2 or p == 3 or E != 0:
        raise ValueError("odd H requires p != 2,3 and E=0")
    return (A * C - 3 * inv(4, p) * B * B) % p


def square_class(form_value: int, p: int) -> frozenset[int]:
    if form_value % p == 0:
        raise ValueError("square class is only used for nonzero values")
    return frozenset(form_value * b * b % p for b in range(1, p))


def square_representative(form_value: int, p: int) -> int:
    return min(square_class(form_value, p))


def as_image(B: int, p: int) -> frozenset[int]:
    if p != 2:
        raise ValueError("this finite exhaustive AS check is for F_2")
    return frozenset((u * u + B * u) % p for u in range(p))


def as_representative(delta: int, B: int, p: int) -> int:
    image = as_image(B, p)
    return min((delta + value) % p for value in image)


def classify(form: Form, p: int) -> tuple[object, ...]:
    A, B, C, E = (x % p for x in form)
    if E:
        _, I, K, J = e_invariants(form, p)
        if K:
            return ("generic", I, J)
        return ("K0", I, square_representative(E, p))
    if C:
        if p == 2:
            return ("C-char2", B, as_representative(A * C % p, B, p))
        return ("C-odd", odd_h(form, p))
    if B:
        return ("B", B)
    if A:
        return ("A",)
    return ("zero",)


def normal_form(form: Form, p: int) -> Form:
    A, B, C, E = (x % p for x in form)
    if E:
        q, I, K, J = e_invariants(form, p)
        first = act(form, -q, 1, p)
        if first != (K, I, 0, E):
            raise AssertionError("E-chart translation did not produce (K,I,0,E)")
        if K:
            result = act(first, 0, K, p)
            expected = (1, I, 0, J)
        else:
            eps = square_representative(E, p)
            b = next(x for x in range(1, p) if x * x * E % p == eps)
            result = act(first, 0, b, p)
            expected = (0, I, 0, eps)
        if result != expected:
            raise AssertionError("E-chart normal form failed")
        return result
    if C:
        if p == 2:
            delta = A * C % p
            rep = as_representative(delta, B, p)
            u = next(
                x for x in range(p)
                if (delta + x * B + x * x) % p == rep
            )
            result = act(form, u * inv(C, p), inv(C, p), p)
            expected = (rep, B, 1, 0)
        else:
            H = odd_h(form, p)
            result = act(form, -B * inv(2 * C, p), inv(C, p), p)
            expected = (H, 0, 1, 0)
        if result != expected:
            raise AssertionError("C-chart normal form failed")
        return result
    if B:
        result = act(form, -A * inv(3 * B, p), 1, p)
        expected = (0, B, 0, 0)
        if result != expected:
            raise AssertionError("B-stratum normal form failed")
        return result
    if A:
        result = act(form, 0, A, p)
        if result != (1, 0, 0, 0):
            raise AssertionError("A-stratum normal form failed")
        return result
    return (0, 0, 0, 0)


def chart_transform(form: Sequence[int], t: int, p: int) -> Form:
    """Transition induced by h=diag(t^{-1},1) on an overlap t != 0."""
    ti = inv(t, p)
    A, B, C, E = (x % p for x in form)
    return (A * ti * ti % p, B * ti % p, C, E * t % p)


def verify_action_and_formulas(p: int, trials: int) -> dict[str, int]:
    rng = random.Random(0xB0A0D000 + p)
    action_law = 0
    e_laws = 0
    closure_laws = 0
    chart_laws = 0
    normal_checks = 0
    for _ in range(trials):
        form = tuple(rng.randrange(p) for _ in range(4))
        a1, b1 = rng.randrange(p), rng.randrange(1, p)
        a2, b2 = rng.randrange(p), rng.randrange(1, p)
        total_a, total_b = compose_after(a1, b1, a2, b2, p)
        if act(act(form, a1, b1, p), a2, b2, p) != act(
            form, total_a, total_b, p
        ):
            raise AssertionError(f"mod-{p} action law failed")
        action_law += 1

        moved = act(form, a1, b1, p)
        if relative_r(moved, p) != pow(b1, 3, p) * relative_r(form, p) % p:
            raise AssertionError(f"mod-{p} relative R law failed")
        if p == 2:
            if char2_saturation_s(moved) != b1 * char2_saturation_s(form) % 2:
                raise AssertionError("char-2 saturated closure equation failed")
        closure_laws += 1

        if form[3] % p:
            q, I, K, J = e_invariants(form, p)
            q2, I2, K2, J2 = e_invariants(moved, p)
            expected_q = (q + a1) * inv(b1, p) % p
            if (q2, I2, K2, J2) != (
                expected_q,
                I,
                K * inv(b1, p) % p,
                J,
            ):
                raise AssertionError(f"mod-{p} E-chart invariant law failed")
            e_laws += 1

        if p != 2 and form[3] % p == 0 and form[2] % p:
            if odd_h(moved, p) != odd_h(form, p):
                raise AssertionError(f"mod-{p} H invariance failed")

        if any(form):
            normal_form(form, p)
            normal_checks += 1

        if p > 2:
            t = rng.randrange(1, p)
        else:
            t = 1
        other = chart_transform(form, t, p)
        ti = inv(t, p)
        if form[3] % p:
            _, I0, K0, J0 = e_invariants(form, p)
            _, I1, K1, J1 = e_invariants(other, p)
            if (I1, K1, J1) != (
                ti * I0 % p,
                ti * ti * K0 % p,
                ti**3 * J0 % p,
            ):
                raise AssertionError(f"mod-{p} E-chart overlap failed")
        elif form[2] % p:
            if p == 2:
                B0, d0 = form[1] % p, form[0] * form[2] % p
                B1, d1 = other[1], other[0] * other[2] % p
                if (B1, d1) != (ti * B0 % p, ti * ti * d0 % p):
                    raise AssertionError("char-2 AS chart transition failed")
                lhs = {
                    ti * ti * value % p
                    for value in as_image(B0, p)
                }
                rhs = as_image(B1, p)
                if lhs != rhs:
                    raise AssertionError("char-2 AS coset transition failed")
            else:
                if odd_h(other, p) != ti * ti * odd_h(form, p) % p:
                    raise AssertionError(f"mod-{p} H chart transition failed")
        elif form[1] % p:
            if other[1] != ti * form[1] % p:
                raise AssertionError(f"mod-{p} B chart transition failed")
        chart_laws += 1
    return {
        "trials": trials,
        "action_law_checks": action_law,
        "E_chart_law_checks": e_laws,
        "relative_closure_checks": closure_laws,
        "normal_form_checks": normal_checks,
        "row_chart_transition_checks": chart_laws,
    }


def verify_fraction_identities(trials: int) -> dict[str, int]:
    """Exact characteristic-zero regression with Fraction arithmetic."""
    rng = random.Random(0xF12AC710)
    invariant_checks = 0
    normal_checks = 0
    for _ in range(trials):
        A, B, C = (Fraction(rng.randint(-30, 30)) for _ in range(3))
        E = Fraction(rng.choice([x for x in range(-12, 13) if x]))
        a = Fraction(rng.randint(-10, 10))
        b = Fraction(rng.choice([x for x in range(-10, 11) if x]))
        moved = (
            (A + 3 * a * B + 3 * a * a * C + a**3 * E) / b,
            B + 2 * a * C + a * a * E,
            b * (C + a * E),
            b * b * E,
        )

        def invariants(values: Sequence[Fraction]):
            xA, xB, xC, xE = values
            q = xC / xE
            I = xB - xC * xC / xE
            K = xA - 3 * xB * xC / xE + 2 * xC**3 / xE**2
            return q, I, K, K * K * xE

        q0, I0, K0, J0 = invariants((A, B, C, E))
        q1, I1, K1, J1 = invariants(moved)
        if (q1, I1, K1, J1) != ((q0 + a) / b, I0, K0 / b, J0):
            raise AssertionError("exact E-chart identity failed")
        invariant_checks += 1

        # E=0, C!=0 odd-characteristic slice.
        C0 = Fraction(rng.choice([x for x in range(-12, 13) if x]))
        A0, B0 = Fraction(rng.randint(-30, 30)), Fraction(rng.randint(-30, 30))
        aa = -B0 / (2 * C0)
        bb = 1 / C0
        result = (
            (A0 + 3 * aa * B0 + 3 * aa * aa * C0) / bb,
            B0 + 2 * aa * C0,
            bb * C0,
            Fraction(0),
        )
        H = A0 * C0 - Fraction(3, 4) * B0 * B0
        if result != (H, Fraction(0), Fraction(1), Fraction(0)):
            raise AssertionError("exact odd C-stratum normal form failed")
        normal_checks += 1
    return {
        "trials": trials,
        "E_chart_invariant_checks": invariant_checks,
        "odd_C_stratum_normal_form_checks": normal_checks,
    }


def stratum_name(key: tuple[object, ...]) -> str:
    return str(key[0])


def verify_complete_field(p: int) -> dict[str, object]:
    if p not in (2, 5):
        raise ValueError("complete exhaustive checks are frozen for F2 and F5")
    forms = [tuple(x) for x in itertools.product(range(p), repeat=4)]
    unseen = set(forms)
    records: list[dict[str, object]] = []
    key_to_orbit: dict[tuple[object, ...], set[Form]] = {}
    while unseen:
        representative = min(unseen)
        current = orbit(representative, p)
        unseen.difference_update(current)
        keys = {classify(value, p) for value in current}
        if len(keys) != 1:
            raise AssertionError(f"F{p} classifier is not orbit-invariant")
        key = next(iter(keys))
        if key in key_to_orbit:
            raise AssertionError(f"F{p} classifier identifies distinct rational orbits")
        key_to_orbit[key] = current
        normal = normal_form(representative, p)
        if normal not in current or classify(normal, p) != key:
            raise AssertionError(f"F{p} normal form does not represent its orbit")
        records.append(
            {
                "key": repr(key),
                "stratum": stratum_name(key),
                "orbit_size": len(current),
                "stabilizer_k_points": len(p_group(p)) // len(current),
            }
        )

    fibers: dict[tuple[object, ...], set[Form]] = {}
    for form in forms:
        fibers.setdefault(classify(form, p), set()).add(form)
    if fibers != key_to_orbit:
        raise AssertionError(f"F{p} classifier fibers are not exactly the orbits")

    counts: dict[str, int] = {}
    stabilizers: dict[str, dict[str, int]] = {}
    for item in records:
        name = str(item["stratum"])
        counts[name] = counts.get(name, 0) + 1
        size = str(item["stabilizer_k_points"])
        stabilizers.setdefault(name, {})[size] = stabilizers.setdefault(name, {}).get(size, 0) + 1

    expected = (
        {
            "generic": 2,
            "K0": 2,
            "C-char2": 3,
            "B": 1,
            "A": 1,
            "zero": 1,
        }
        if p == 2
        else {
            "generic": 20,
            "K0": 10,
            "C-odd": 5,
            "B": 4,
            "A": 1,
            "zero": 1,
        }
    )
    if counts != expected:
        raise AssertionError(f"unexpected F{p} orbit strata: {counts}")

    degenerate = sum(value for name, value in counts.items() if name != "generic")
    expected_degenerate = 8 if p == 2 else 21
    if degenerate != expected_degenerate:
        raise AssertionError(f"unexpected F{p} degenerate orbit total")

    return {
        "field": f"F_{p}",
        "forms": len(forms),
        "P_k_points": len(p_group(p)),
        "all_P_orbits": len(records),
        "degenerate_boundary_orbits": degenerate,
        "orbit_counts_by_stratum": counts,
        "stabilizer_k_point_histograms": stabilizers,
        "classifier_fibers_equal_orbits": True,
        "normal_forms_checked": len(records),
    }


def verify_closure_boundaries() -> dict[str, object]:
    odd_results: dict[str, object] = {}
    for p in (5, 7, 11):
        e0_r0 = {
            form
            for form in itertools.product(range(p), repeat=4)
            if form[3] == 0 and relative_r(form, p) == 0
        }
        e0_c0 = {
            form
            for form in itertools.product(range(p), repeat=4)
            if form[3] == 0 and form[2] == 0
        }
        if e0_r0 != e0_c0:
            raise AssertionError(f"F{p} odd closure boundary mismatch")
        odd_results[str(p)] = {
            "E0_points_on_R0": len(e0_r0),
            "equals_C0_points": True,
        }

    p = 2
    e0_s0 = {
        form
        for form in itertools.product(range(p), repeat=4)
        if form[3] == 0 and char2_saturation_s(form) == 0
    }
    e0_bc0 = {
        form
        for form in itertools.product(range(p), repeat=4)
        if form[3] == 0 and form[1] * form[2] % p == 0
    }
    if e0_s0 != e0_bc0:
        raise AssertionError("F2 saturated closure boundary mismatch")
    return {
        "odd_characteristic": odd_results,
        "characteristic_2": {
            "saturated_equation": "S=A*E+B*C",
            "E0_points_on_S0": len(e0_s0),
            "equals_BC0_points": True,
            "warning": "R=E*S in characteristic 2, so V(R) has an extraneous E=0 component",
        },
    }


def build_certificate() -> dict[str, object]:
    return {
        "schema_version": "1.0.0",
        "scope": "char(k) != 3, fixed rank-one row direction, degenerate union E=0 or (E!=0 and K=0)",
        "fixed_row_action": {
            "group": "P={(a,b): a in k, b in k^*}",
            "formula": [
                "A'=b^-1(A+3aB+3a^2C+a^3E)",
                "B'=B+2aC+a^2E",
                "C'=b(C+aE)",
                "E'=b^2E",
            ],
        },
        "exact_fraction_checks": verify_fraction_identities(300),
        "prime_field_formula_checks": {
            str(p): verify_action_and_formulas(p, 1200) for p in (2, 5, 7, 11)
        },
        "complete_orbit_enumerations": {
            "2": verify_complete_field(2),
            "5": verify_complete_field(5),
        },
        "closure_boundary_checks": verify_closure_boundaries(),
        "k_point_vs_geometric_quotient": {
            "E_nonzero_K_zero": "k-orbits have the extra class E in k^*/(k^*)^2; coarse geometric quotient retains only I",
            "char2_E_zero_C_nonzero": "k-orbits have delta in k/{u^2+B*u}; coarse geometric quotient retains only B",
            "odd_E_zero_C_nonzero": "H=A*C-(3/4)B^2 classifies both k-orbits and geometric fibers",
        },
        "stabilizer_group_schemes": {
            "E_nonzero_K_zero": "mu_2 (nonreduced in characteristic 2)",
            "odd_E_zero_C_nonzero": "trivial",
            "char2_E_zero_C_nonzero": "ker(u^2+B*u): Z/2 for B!=0 and alpha_2 for B=0",
            "E_C_zero_B_nonzero": "G_m",
            "E_C_B_zero_A_nonzero": "G_a",
            "zero_form": "P",
        },
        "status": "PASS",
    }


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_manifest() -> None:
    if not MANIFEST.is_file():
        raise FileNotFoundError(MANIFEST.name)
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    declared = manifest.get("files", {})
    if set(declared) != set(HASHED_FILES):
        raise AssertionError("manifest file set mismatch")
    for name in HASHED_FILES:
        path = ROOT / name
        if not path.is_file():
            raise FileNotFoundError(name)
        info = declared[name]
        if info["bytes"] != path.stat().st_size:
            raise AssertionError(f"byte-size mismatch for {name}")
        if info["sha256"] != sha256(path):
            raise AssertionError(f"SHA256 mismatch for {name}")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--dump-certificate", action="store_true")
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    computed = build_certificate()
    rendered = json.dumps(computed, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    if args.dump_certificate:
        print(rendered, end="")
        return
    if not CERTIFICATE.is_file():
        raise FileNotFoundError(CERTIFICATE.name)
    if CERTIFICATE.read_text(encoding="utf-8") != rendered:
        raise AssertionError("frozen certificate differs from recomputation")
    if args.check_only:
        check_manifest()
    print("PASS: rank-one boundary certificate recomputation agrees")


if __name__ == "__main__":
    main()
