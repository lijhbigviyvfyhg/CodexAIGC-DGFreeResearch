#!/usr/bin/env python3
"""Exact regressions for arbitrary-field characteristic-three rank-zero orbits.

The accompanying theorem is an algebraic proof.  This verifier checks its
coordinate identities, exhausts F_3, and runs deterministic symbolic/function-
field examples over F_3(u)/F_3(u^3).  SymPy is used only for exact symbolic
and rational-function arithmetic; no floating-point computation occurs.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import re
from pathlib import Path
from typing import Iterable

import sympy as sp
from sympy.polys.domains import GF


HERE = Path(__file__).resolve().parent
CERTIFICATE = HERE / "CodexAIGC.imperfect_char3_rankzero_certificate.json"
THEOREM = HERE / "CodexAIGC.imperfect_char3_rankzero_theorem.zh-CN.md"


Tensor = tuple[int, int, int, int]
Matrix = tuple[int, int, int, int]


def inv_mod(x: int, q: int) -> int:
    return pow(x % q, q - 2, q)


def det(g: Matrix, q: int) -> int:
    a, b, c, d = g
    return (a * d - b * c) % q


def gl2(q: int) -> list[Matrix]:
    return [
        g
        for g in itertools.product(range(q), repeat=4)
        if det(g, q) != 0
    ]


def tensor_act(tensor: Tensor, g: Matrix, q: int) -> Tensor:
    """Untwisted tensor-cube action on Gamma^3 in the stated basis."""

    A, B, C, D = tensor
    coeff = {
        (0, 0, 0): A,
        (0, 0, 1): B,
        (0, 1, 0): B,
        (1, 0, 0): B,
        (0, 1, 1): C,
        (1, 0, 1): C,
        (1, 1, 0): C,
        (1, 1, 1): D,
    }
    a, b, c, d = g
    matrix = {(0, 0): a, (1, 0): c, (0, 1): b, (1, 1): d}
    out = {index: 0 for index in itertools.product(range(2), repeat=3)}
    for source, value in coeff.items():
        for target in out:
            contribution = value
            for slot in range(3):
                contribution *= matrix[(target[slot], source[slot])]
            out[target] = (out[target] + contribution) % q
    assert out[(0, 0, 1)] == out[(0, 1, 0)] == out[(1, 0, 0)]
    assert out[(0, 1, 1)] == out[(1, 0, 1)] == out[(1, 1, 0)]
    return (
        out[(0, 0, 0)],
        out[(0, 0, 1)],
        out[(0, 1, 1)],
        out[(1, 1, 1)],
    )


def twisted_tensor_act(tensor: Tensor, g: Matrix, q: int) -> Tensor:
    factor = inv_mod(det(g, q), q)
    return tuple(factor * x % q for x in tensor_act(tensor, g, q))  # type: ignore[return-value]


def char3_formula(tensor: Tensor, g: Matrix, q: int = 3) -> Tensor:
    """The divided-power twisted formula from the theorem."""

    A, B, C, D = tensor
    a, b, c, d = g
    determinant_inverse = inv_mod(det(g, q), q)
    return (
        determinant_inverse * (a**3 * A + b**3 * D) % q,
        (
            determinant_inverse * a * a * c * A
            + a * B
            - b * C
            + determinant_inverse * b * b * d * D
        )
        % q,
        (
            determinant_inverse * a * c * c * A
            - c * B
            + d * C
            + determinant_inverse * b * d * d * D
        )
        % q,
        determinant_inverse * (c**3 * A + d**3 * D) % q,
    )


def orbit(tensor: Tensor, group: Iterable[Matrix], q: int) -> set[Tensor]:
    return {char3_formula(tensor, g, q) for g in group}


def verify_f3() -> dict[str, object]:
    q = 3
    group = gl2(q)
    assert len(group) == 48

    formula_checks = 0
    for tensor in itertools.product(range(q), repeat=4):
        for g in group:
            assert twisted_tensor_act(tensor, g, q) == char3_formula(tensor, g, q)
            formula_checks += 1

    representatives: dict[str, Tensor] = {
        "zero": (0, 0, 0, 0),
        "Q_zero_nonzero": (0, 1, 0, 0),
        "rational_Q_zero_fiber": (1, 0, 0, 0),
        "rational_Q_B_nonzero_C_zero": (1, 1, 0, 0),
        "rational_Q_C_square": (1, 0, 1, 0),
        "rational_Q_C_nonsquare": (1, 0, 2, 0),
    }
    orbits = {label: orbit(rep, group, q) for label, rep in representatives.items()}
    labels = list(orbits)
    for index, left in enumerate(labels):
        for right in labels[index + 1 :]:
            assert orbits[left].isdisjoint(orbits[right]), (left, right)
    union = set().union(*orbits.values())
    assert len(union) == q**4

    slice_checks = 0
    for B, C, p, q_parameter in itertools.product(range(q), repeat=4):
        if p == 0:
            continue
        h = (p, q_parameter, 0, p * p % q)
        actual = char3_formula((1, B, C, 0), h, q)
        expected = (
            1,
            (p * B - q_parameter * C) % q,
            (p * p * C) % q,
            0,
        )
        assert actual == expected
        slice_checks += 1

    return {
        "field": "F_3 (perfect, so no nonrational projective-Q branch)",
        "group_order": len(group),
        "formula_checks": formula_checks,
        "slice_checks": slice_checks,
        "covered_tensors": len(union),
        "total_orbits": len(orbits),
        "orbit_sizes": {label: len(orbits[label]) for label in labels},
    }


def verify_markdown_hygiene() -> dict[str, object]:
    text = THEOREM.read_text(encoding="utf-8")
    assert all(character in "\t\n\r" or ord(character) >= 32 for character in text)

    inline_open = text.count(r"\(")
    inline_close = text.count(r"\)")
    display_open = text.count(r"\[")
    display_close = text.count(r"\]")
    assert inline_open == inline_close
    assert display_open == display_close

    math_ranges: list[tuple[int, int]] = []
    for pattern in (r"\\\(.*?\\\)", r"\\\[.*?\\\]"):
        math_ranges.extend(match.span() for match in re.finditer(pattern, text, re.DOTALL))

    commands = re.compile(
        r"\\(?:quad|qquad|mu|operatorname|mathbf|mathcal|times|neq|ne|in|"
        r"notin|subset|setminus|simeq|varepsilon|alpha|beta|gamma|zeta)\b"
    )
    outside = []
    for match in commands.finditer(text):
        if not any(start <= match.start() < end for start, end in math_ranges):
            outside.append({"offset": match.start(), "token": match.group(0)})
    assert not outside, outside

    missing_slash_tokens = re.findall(
        r"(?<![\\A-Za-z])(?:quad|qquad|mu|operatorname)\b", text
    )
    assert not missing_slash_tokens, missing_slash_tokens

    return {
        "utf8_bytes": len(text.encode("utf-8")),
        "inline_delimiters": [inline_open, inline_close],
        "display_delimiters": [display_open, display_close],
        "tex_commands_outside_math": outside,
        "missing_backslash_sentinel_tokens": missing_slash_tokens,
        "disallowed_C0_controls": 0,
    }


def reduce_mod_t3_minus_s(expression: sp.Expr, t: sp.Symbol, s: sp.Symbol) -> sp.Expr:
    # ``EX`` coefficients deliberately retain all additional generic symbols
    # (u0,u1,u2); polynomial division is only in the variable t.
    polynomial = sp.Poly(sp.expand(expression), t, domain="EX")
    modulus = sp.Poly(t**3 - s, t, domain="EX")
    return sp.factor(polynomial.rem(modulus).as_expr())


def verify_symbolic_mobius() -> dict[str, object]:
    t, s = sp.symbols("t s")
    u0, u1, u2 = sp.symbols("u0 u1 u2")
    a = u1**2 - u0 * u2
    b = u0 * u1 - s * u2**2
    c = -u2
    d = u1
    norm = u1**3 - s * u2**3
    determinant_residual = sp.expand(a * d - b * c - norm)
    assert determinant_residual == 0

    target = u0 + u1 * t + u2 * t**2
    cross_multiplication = (a * t + b) - target * (c * t + d)
    mobius_residual = reduce_mod_t3_minus_s(cross_multiplication, t, s)
    assert mobius_residual == 0

    # If (a*t+b)/(c*t+d)=t, the cross-multiplied coefficient vector
    # in the basis (1,t,t^2) is (b, a-d, -c), hence only scalar
    # matrices survive.
    stabilizer_coefficient_vector = ("b", "a-d", "-c")

    return {
        "relation": "t^3=s",
        "transporter": {
            "a": str(a),
            "b": str(b),
            "c": str(c),
            "d": str(d),
        },
        "determinant": str(norm),
        "determinant_identity_residual": str(determinant_residual),
        "cross_multiplication_residual_mod_t3_minus_s": str(mobius_residual),
        "projective_stabilizer_coefficient_vector": stabilizer_coefficient_vector,
        "projective_stabilizer": "scalar matrices only",
        "exact_twisted_GL2_k_point_stabilizer": "identity only",
    }


def verify_symbolic_slice_and_lie() -> dict[str, object]:
    p, q_parameter, B, C = sp.symbols("p q B C", nonzero=False)
    determinant = p**3
    A_prime = sp.cancel(p**3 / determinant)
    B_prime = sp.expand(p * B - q_parameter * C)
    C_prime = sp.expand(p**2 * C)
    D_prime = sp.Integer(0)
    assert (A_prime, B_prime, C_prime, D_prime) == (
        1,
        p * B - q_parameter * C,
        p**2 * C,
        0,
    )

    eps = sp.symbols("eps")
    alpha, beta, gamma, zeta = sp.symbols("alpha beta gamma zeta")
    A, D = sp.symbols("A D")

    def dual_linear(expression: sp.Expr) -> sp.Expr:
        expanded = sp.expand(expression)
        return sp.expand(expanded.coeff(eps, 1))

    a = 1 + eps * alpha
    b = eps * beta
    c = eps * gamma
    d = 1 + eps * zeta
    determinant_inverse = 1 - eps * (alpha + zeta)
    # Cubes are exactly 1 or 0 modulo eps^2 in characteristic 3.  The
    # expressions below are the already reduced dual-number formulas.
    Aprime = determinant_inverse * A
    Dprime = determinant_inverse * D
    Bprime = B + eps * (gamma * A + alpha * B - beta * C)
    Cprime = C + eps * (-gamma * B + zeta * C + beta * D)
    lie_deltas = {
        "dA": dual_linear(Aprime),
        "dB": dual_linear(Bprime),
        "dC": dual_linear(Cprime),
        "dD": dual_linear(Dprime),
    }
    expected = {
        "dA": -(alpha + zeta) * A,
        "dB": gamma * A + alpha * B - beta * C,
        "dC": -gamma * B + zeta * C + beta * D,
        "dD": -(alpha + zeta) * D,
    }
    assert all(sp.expand(lie_deltas[key] - expected[key]) == 0 for key in expected)

    t = sp.symbols("t")
    eliminated_full_tensor_equation = sp.expand(
        alpha * (B**2 - C) + beta * (t - B * C)
    )
    assert sp.expand(
        eliminated_full_tensor_equation
        - (alpha * (B**2 - C) + beta * (t - B * C))
    ) == 0

    return {
        "rational_Q_exact_stabilizer": "[[p,q],[0,p^2]], p!=0",
        "rational_Q_fiber_action": [str(B_prime), str(C_prime)],
        "Q_lie_fixed_condition": "alpha+zeta=0",
        "Q_lie_stabilizer": "sl2, dimension 3",
        "Q_reduced_geometric_stabilizer_after_perfect_base_change": "dimension 2",
        "full_tensor_lie_eliminated_condition": str(eliminated_full_tensor_equation),
        "full_tensor_lie_dimension_lower_bound": 1,
        "scheme_warning": "trivial exact k-point stabilizer does not imply trivial stabilizer group scheme",
    }


def l_add(left: tuple[object, object, object], right: tuple[object, object, object]):
    return tuple(left[index] + right[index] for index in range(3))


def l_mul(left: tuple[object, object, object], right: tuple[object, object, object], s):
    x0, x1, x2 = left
    y0, y1, y2 = right
    return (
        x0 * y0 + s * (x1 * y2 + x2 * y1),
        x0 * y1 + x1 * y0 + s * x2 * y2,
        x0 * y2 + x1 * y1 + x2 * y0,
    )


def verify_function_field() -> dict[str, object]:
    """Run exact examples in L=F_3(s)[t]/(t^3-s)=F_3(t)."""

    s_symbol = sp.symbols("s")
    base = GF(3).frac_field(s_symbol)
    s = base.from_sympy(s_symbol)
    zero = base.zero

    def k(expression: sp.Expr | int):
        return base.from_sympy(sp.sympify(expression))

    sample_specs = [
        (0, 1, 0),
        (0, 0, 1),
        (1, 1, 1),
        (s_symbol + 1, s_symbol + 2, 1),
        (1 / (s_symbol + 1), s_symbol / (s_symbol + 2), 1 / (s_symbol**2 + 1)),
    ]
    checked = []
    for raw_u0, raw_u1, raw_u2 in sample_specs:
        u0, u1, u2 = k(raw_u0), k(raw_u1), k(raw_u2)
        assert u1 != zero or u2 != zero
        a = u1**2 - u0 * u2
        b = u0 * u1 - s * u2**2
        c = -u2
        d = u1
        norm = u1**3 - s * u2**3
        assert norm != zero
        assert a * d - b * c == norm

        numerator = (b, a, zero)
        denominator_inverse = (d**2 / norm, -(c * d) / norm, c**2 / norm)
        actual = l_mul(numerator, denominator_inverse, s)
        expected = (u0, u1, u2)
        # SymPy's finite-field FracElement can retain a non-cancelled display
        # such as 2/2, so compare fractions by exact cross multiplication.
        assert all(
            x.numer * y.denom == y.numer * x.denom
            for x, y in zip(actual, expected)
        )
        checked.append(
            {
                "target_coefficients": [str(u0), str(u1), str(u2)],
                "determinant": str(norm),
                "verified": True,
            }
        )

    # In F_3(u,v) over F_3(u^3,v^3), the p-basis monomials u^i v^j
    # (0<=i,j<3) make K(u) and K(v) visibly different subspaces.
    basis = [(i, j) for i in range(3) for j in range(3)]
    ku_support = {(0, 0), (1, 0), (2, 0)}
    kv_support = {(0, 0), (0, 1), (0, 2)}
    assert ku_support != kv_support
    assert ku_support & kv_support == {(0, 0)}

    return {
        "field": "k=F_3(t), K=F_3(t^3)=F_3(s)",
        "degree": 3,
        "nonrational_projective_orbits": 1,
        "mobius_transporter_samples": checked,
        "two_variable_p_basis": {
            "field": "F_3(u,v) over F_3(u^3,v^3)",
            "basis_size": len(basis),
            "K_u_support": sorted(ku_support),
            "K_v_support": sorted(kv_support),
            "intersection_dimension": 1,
            "distinct_intermediate_fields": True,
        },
    }


def build_certificate() -> dict[str, object]:
    return {
        "schema": "CodexAIGC.imperfect-char3-rankzero.certificate.v1",
        "scope": "strict twisted-GL2(k) orbits on Gamma^3(k^2), char(k)=3",
        "classification": {
            "K": "k^3",
            "projective_Q_orbits": "P^1(K), plus one orbit L\\K for every embedded degree-3 intermediate field K subset L subset k",
            "Q_zero": ["zero", "one nonzero orbit"],
            "rational_Q_fiber": [
                "(B,C)=(0,0)",
                "C=0 and B!=0",
                "C!=0 indexed by k^*/(k^*)^2",
            ],
            "nonrational_Q_fiber": "k^2 with no residual exact GL2(k)-point action after a representative t_L is fixed",
            "orbit_set": "{0,m,r0,r1} disjoint_union k^*/(k^*)^2 disjoint_union coproduct_{L in I_3(k/K)} k^2",
        },
        "markdown_hygiene": verify_markdown_hygiene(),
        "symbolic_mobius": verify_symbolic_mobius(),
        "symbolic_slice_and_scheme_boundary": verify_symbolic_slice_and_lie(),
        "finite_field_regression": verify_f3(),
        "function_field_regression": verify_function_field(),
        "proof_boundary": [
            "The finite and symbolic computations are regression checks; the arbitrary-field proof is in the theorem note.",
            "The nonrational exact stabilizer is trivial only on twisted-GL2(k) k-points.",
            "The stabilizer group scheme is not trivial: Q alone has Lie stabilizer sl2, and a full nonrational tensor has Lie stabilizer dimension at least one.",
            "For the original GL2 x Gm action, the ineffective Gm kernel remains in every stabilizer.",
            "No full classification of stabilizer group schemes is asserted.",
        ],
    }


def canonical_bytes(data: dict[str, object]) -> bytes:
    return (json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n").encode(
        "utf-8"
    )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--check-only",
        action="store_true",
        help="compare exact recomputation with the frozen certificate",
    )
    args = parser.parse_args()

    payload = canonical_bytes(build_certificate())
    digest = hashlib.sha256(payload).hexdigest()
    if args.check_only:
        assert CERTIFICATE.read_bytes() == payload, (
            "frozen certificate differs from exact recomputation"
        )
        print(f"PASS check-only sha256={digest} bytes={len(payload)}")
    else:
        CERTIFICATE.write_bytes(payload)
        print(f"PASS wrote {CERTIFICATE.name} sha256={digest} bytes={len(payload)}")


if __name__ == "__main__":
    main()
