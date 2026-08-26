#!/usr/bin/env python3
"""Primary certificate builder for small-characteristic rank-zero inertia.

This verifier checks the rigidified linear kernel, the full quadratic-
translation semidirect kernel, characteristic-three stabilizer equations and
Lie formulas, and finite-field stabilizer counts.
It deliberately treats finite arithmetic as regression evidence rather than
as a substitute for the functor-of-points proofs in the theorem note.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parent
PARENT = ROOT.parent
THEOREM = ROOT / "CodexAIGC.smallchar_rankzero_inertia_theorem.zh-CN.md"
INDEPENDENT = ROOT / "CodexAIGC.verify_smallchar_rankzero_inertia_independent.py"
CERTIFICATE = ROOT / "CodexAIGC.smallchar_rankzero_inertia_certificate.json"
MANIFEST = ROOT / "CodexAIGC.manifest.json"

SOURCE_INPUTS = [
    PARENT
    / "CodexAIGC.binary_cubic_boundary"
    / "CodexAIGC.binary_cubic_boundary_theorem.zh-CN.md",
    PARENT
    / "CodexAIGC.binary_cubic_boundary"
    / "CodexAIGC.binary_cubic_boundary_certificate.json",
    PARENT
    / "CodexAIGC.arbitrary_char2_rankzero"
    / "CodexAIGC.arbitrary_char2_rankzero_theorem.tex",
    PARENT
    / "CodexAIGC.arbitrary_char2_rankzero"
    / "CodexAIGC.arbitrary_char2_rankzero_certificate.json",
    PARENT
    / "CodexAIGC.imperfect_char3_rankzero"
    / "CodexAIGC.imperfect_char3_rankzero_theorem.zh-CN.md",
    PARENT
    / "CodexAIGC.imperfect_char3_rankzero"
    / "CodexAIGC.imperfect_char3_rankzero_certificate.json",
]

Tensor = tuple[int, int, int, int]
Matrix = tuple[int, int, int, int]


def canonical_bytes(data: object) -> bytes:
    return (
        json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    ).encode("utf-8")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_full_group_layers() -> dict[str, object]:
    scalar, determinant = sp.symbols("s Delta", nonzero=True)
    determinant_of_image = scalar**2 * determinant**3
    tensor_scalar = sp.cancel(
        (scalar * determinant) ** 3 / determinant_of_image
    )
    assert tensor_scalar == scalar
    kernel_parameter = sp.symbols("t", nonzero=True)
    kernel_on_cubic = sp.cancel(
        kernel_parameter ** (-3) * kernel_parameter**3
    )
    kernel_on_quadratic_translations = sp.cancel(
        kernel_parameter ** (-3) * kernel_parameter**2
    )
    assert kernel_on_cubic == 1
    assert kernel_on_quadratic_translations == 1 / kernel_parameter
    return {
        "effective_group": "H=GL(V) with det(h)^(-1)*h^(tensor 3)",
        "rigidified_linear_group": "G0=GL(V) x G_m",
        "full_dg_group": "G_tilde=T2 semidirect G0",
        "translation_group": "T2=V^(tensor 2)=G_a^4",
        "translation_action": "(P,s).h=s*P^(tensor 2)*h",
        "linear_effective_map": "Phi0(P,s)=s*det(P)*P",
        "determinant_of_image": "s^2*det(P)^3",
        "pullback_scalar": str(tensor_scalar),
        "linear_kernel": "K={(t*I_2,t^(-3))}, isomorphic to G_m",
        "linear_section": "M -> (M,det(M)^(-1))",
        "linear_inertia": "Stab_G0(T)=K direct-product Stab_H(T)",
        "kernel_action_on_X": str(kernel_on_cubic),
        "K_weight_on_T2": -1,
        "K_action_on_T2": str(kernel_on_quadratic_translations),
        "full_effective_map": "G_tilde -> G0 -> H",
        "full_kernel": "N=T2 semidirect K",
        "full_kernel_is_central": False,
        "full_inertia": "Stab_G_tilde(T)=T2 semidirect (K direct-product Stab_H(T))",
        "strict_orbits_unchanged": True,
        "stack_morphism": "[X/G_tilde] -> [X/H]",
        "stack_structure": (
            "relative B(N)-gerbe with H-twisted band; not a constant "
            "classifying-stack decomposition"
        ),
        "moduli_obstruction": {
            "inertia_at_every_point_contains": "T2=G_a^4",
            "full_affine_good_in_any_characteristic": False,
            "full_semistable_good_in_any_characteristic": False,
            "good_reason": (
                "the geometric reduced identity component of every full "
                "stabilizer has nonzero normal unipotent radical T2, so the "
                "linearly-reductive affine group scheme classification "
                "excludes it"
            ),
            "full_affine_adequate": False,
            "adequate_reason": (
                "zero section makes B(G_tilde) a retract; G_tilde has "
                "nonzero unipotent radical T2 and is not geometrically "
                "reductive"
            ),
        },
    }


def char2_inertia_table() -> dict[str, object]:
    return {
        "square_zero_local": {
            "form": "0",
            "group_scheme": "GL2",
            "geometric_reduction": "GL2",
            "lie_dimension": 4,
            "smooth": True,
        },
        "truncated_cubic_local": {
            "form": "X^3",
            "group_scheme": "t -> s*t+u*t^2, s invertible",
            "geometric_reduction": "itself",
            "lie_dimension": 2,
            "smooth": True,
        },
        "split_times_dual": {
            "form": "X^2*Y",
            "group_scheme": "Spec k[r,s,s^-1]/(r^2)",
            "composition": "(r,s)*(r',s')=(r'+s'*r,s*s')",
            "hopf": {
                "Delta(r)": "r tensor s + 1 tensor r",
                "Delta(s)": "s tensor s",
                "antipode(r)": "-s^-1*r",
                "antipode(s)": "s^-1",
            },
            "geometric_reduction": "G_m",
            "lie_dimension": 2,
            "dimension": 1,
            "smooth": False,
            "geometrically_nonreduced": True,
        },
        "fully_split": {
            "form": "X^2*Y+X*Y^2",
            "group_scheme": "constant finite etale S3",
            "geometric_reduction": "S3",
            "lie_dimension": 0,
            "smooth": True,
        },
        "quadratic_field_factor": {
            "form": "X^2*Y+p*X*Y^2+q*Y^3",
            "separable": {
                "group_scheme": "rank-6 finite etale k-form of S3",
                "strict_k_point_stabilizer": "Aut_k(L)=C2",
                "geometric_points": 6,
                "lie_dimension": 0,
                "smooth": True,
                "warning": (
                    "C2 describes only k-points; after a splitting-field "
                    "base change k x L becomes three split factors"
                ),
            },
            "purely_inseparable": (
                "u -> r+s*u with r^2+q*(s+1)^2=0 and s invertible"
            ),
            "purely_inseparable_composition": (
                "(r,s)*(r',s')=(r'+s'*r,s*s')"
            ),
            "purely_inseparable_hopf": (
                "Delta(r)=r tensor s+1 tensor r; Delta(s)=s tensor s"
            ),
            "purely_inseparable_geometric_reduction": "G_m",
            "purely_inseparable_lie_dimension": 2,
            "purely_inseparable_smooth": False,
        },
        "cubic_field": {
            "form": "X^3+b*X^2*Y+c*X*Y^2+d*Y^3",
            "group_scheme": "finite etale k-form of S3",
            "separability": (
                "automatic in characteristic two because a monic cubic "
                "has nonzero derivative"
            ),
            "geometric_points": 6,
            "lie_dimension": 0,
            "smooth": True,
            "warning": "k-points may be trivial for a non-Galois cubic field",
        },
    }


def verify_char2_purely_inseparable_hopf() -> dict[str, object]:
    r1, s1, r2, s2, q = sp.symbols("r1 s1 r2 s2 q")
    first_relation = r1**2 + q * (s1 + 1) ** 2
    second_relation = r2**2 + q * (s2 + 1) ** 2
    composed_r = r2 + s2 * r1
    composed_s = s1 * s2
    composed_relation = sp.expand(
        composed_r**2 + q * (composed_s + 1) ** 2
    )
    groebner = sp.groebner(
        [first_relation, second_relation],
        r1,
        r2,
        s1,
        s2,
        q,
        order="lex",
        modulus=2,
    )
    residual = groebner.reduce(composed_relation)[1]
    assert residual == 0
    return {
        "composition": "(r,s)*(r',s')=(r'+s'*r,s*s')",
        "hopf_ideal_residual_mod_2": str(residual),
        "identity_local_equation": "r^2+q*sigma^2",
        "lie_dimension": 2,
    }


def gf4_add(left: int, right: int) -> int:
    """Add in F_2[alpha]/(alpha^2+alpha+1), encoded by two bits."""
    return left ^ right


def gf4_mul(left: int, right: int) -> int:
    """Multiply two-bit polynomial representatives and reduce alpha^2."""
    left_constant, left_alpha = left & 1, (left >> 1) & 1
    right_constant, right_alpha = right & 1, (right >> 1) & 1
    constant = left_constant & right_constant
    alpha = (left_constant & right_alpha) ^ (left_alpha & right_constant)
    alpha_squared = left_alpha & right_alpha
    return (constant ^ alpha_squared) | ((alpha ^ alpha_squared) << 1)


def gf4_inverse(value: int) -> int:
    assert value != 0
    # F_4^times has order three, so value^(-1)=value^2.
    return gf4_mul(value, value)


def gf4_determinant(matrix: Matrix) -> int:
    x, y, z, w = matrix
    return gf4_add(gf4_mul(x, w), gf4_mul(y, z))


def polynomial_mul_gf4(left: list[int], right: list[int]) -> list[int]:
    result = [0] * (len(left) + len(right) - 1)
    for left_degree, left_coefficient in enumerate(left):
        for right_degree, right_coefficient in enumerate(right):
            result[left_degree + right_degree] = gf4_add(
                result[left_degree + right_degree],
                gf4_mul(left_coefficient, right_coefficient),
            )
    return result


def polynomial_power_gf4(polynomial: list[int], exponent: int) -> list[int]:
    result = [1]
    for _ in range(exponent):
        result = polynomial_mul_gf4(result, polynomial)
    return result


def char2_binary_cubic_action_gf4(tensor: Tensor, matrix: Matrix) -> Tensor:
    """Twisted GL2 action, with coefficients indexed by the Y-degree."""
    x, y, z, w = matrix
    determinant_inverse = gf4_inverse(gf4_determinant(matrix))
    first_linear_form = [x, z]
    second_linear_form = [y, w]
    result = [0, 0, 0, 0]
    for y_degree, coefficient in enumerate(tensor):
        term = polynomial_mul_gf4(
            polynomial_power_gf4(first_linear_form, 3 - y_degree),
            polynomial_power_gf4(second_linear_form, y_degree),
        )
        for degree, term_coefficient in enumerate(term):
            result[degree] = gf4_add(
                result[degree], gf4_mul(coefficient, term_coefficient)
            )
    return tuple(
        gf4_mul(determinant_inverse, coefficient) for coefficient in result
    )  # type: ignore[return-value]


def verify_char2_f4_base_change() -> dict[str, object]:
    """Count actual twisted stabilizers over F2 and its splitting field F4."""
    groups = {
        "F_2": [
            matrix
            for matrix in itertools.product(range(2), repeat=4)
            if gf4_determinant(matrix) != 0
        ],
        "F_4": [
            matrix
            for matrix in itertools.product(range(4), repeat=4)
            if gf4_determinant(matrix) != 0
        ],
    }
    assert len(groups["F_2"]) == 6
    assert len(groups["F_4"]) == 180
    forms = {
        "fully_split": (0, 1, 1, 0),
        "quadratic_field_factor_F4": (0, 1, 1, 1),
        "cubic_field_F8": (1, 0, 1, 1),
    }
    counts = {
        field: {
            label: sum(
                char2_binary_cubic_action_gf4(tensor, matrix) == tensor
                for matrix in group
            )
            for label, tensor in forms.items()
        }
        for field, group in groups.items()
    }
    assert counts == {
        "F_2": {
            "fully_split": 6,
            "quadratic_field_factor_F4": 2,
            "cubic_field_F8": 3,
        },
        "F_4": {
            "fully_split": 6,
            "quadratic_field_factor_F4": 6,
            "cubic_field_F8": 3,
        },
    }
    return {
        "method": "direct twisted binary-cubic action; no algebra-table code",
        "field_model": "F_4=F_2[alpha]/(alpha^2+alpha+1)",
        "GL2_orders": {field: len(group) for field, group in groups.items()},
        "stabilizer_counts": counts,
        "interpretation": (
            "the quadratic-factor strict stabilizer has 2 F2-points but "
            "the rank-6 etale S3-form splits to 6 F4-points"
        ),
    }


def det_mod(matrix: Matrix, modulus: int) -> int:
    a, b, c, d = matrix
    return (a * d - b * c) % modulus


def gl2(modulus: int) -> list[Matrix]:
    return [
        matrix
        for matrix in itertools.product(range(modulus), repeat=4)
        if det_mod(matrix, modulus)
    ]


def char3_action(tensor: Tensor, matrix: Matrix) -> Tensor:
    modulus = 3
    A, B, C, D = tensor
    x, y, z, w = matrix
    delta = det_mod(matrix, modulus)
    inv_delta = pow(delta, -1, modulus)
    return (
        inv_delta * (x**3 * A + y**3 * D) % modulus,
        (
            inv_delta * x**2 * z * A
            + x * B
            - y * C
            + inv_delta * y**2 * w * D
        )
        % modulus,
        (
            inv_delta * x * z**2 * A
            - z * B
            + w * C
            + inv_delta * y * w**2 * D
        )
        % modulus,
        inv_delta * (z**3 * A + w**3 * D) % modulus,
    )


def verify_f3_stabilizer_counts() -> dict[str, object]:
    group = gl2(3)
    assert len(group) == 48
    forms = {
        "zero": (0, 0, 0, 0),
        "Q_zero_nonzero": (0, 1, 0, 0),
        "r0": (1, 0, 0, 0),
        "r1": (1, 1, 0, 0),
        "r_squareclass": (1, 0, 1, 0),
    }
    counts = {
        label: sum(char3_action(tensor, matrix) == tensor for matrix in group)
        for label, tensor in forms.items()
    }
    assert counts == {
        "zero": 48,
        "Q_zero_nonzero": 6,
        "r0": 6,
        "r1": 3,
        "r_squareclass": 2,
    }
    return {"field": "F_3", "group_order": len(group), "stabilizers": counts}


def verify_char3_symbolics() -> dict[str, object]:
    x, z, kappa = sp.symbols("x z kappa", nonzero=True)
    y = z / (kappa * x)
    w = 1 - z**2 / (kappa * x**2)
    delta = sp.cancel(x * w - y * z)
    relation = z**2 - kappa * x**2 * (x**2 - 1)

    determinant_residual = sp.factor(
        sp.cancel(delta - x**3) * kappa * x
    )
    determinant_mod_3 = sp.Poly(
        sp.expand(determinant_residual - relation),
        x,
        z,
        kappa,
        modulus=3,
    ).as_expr()
    assert determinant_mod_3 == 0

    declared_delta = x**3
    stabilizer_residuals = {
        "A": sp.cancel(x**3 - declared_delta),
        "B": sp.cancel(x**2 * z - y * kappa * declared_delta),
        "C": sp.cancel(x * z**2 + declared_delta * kappa * (w - 1)),
        "D": z**3,
    }
    assert stabilizer_residuals["A"] == 0
    assert stabilizer_residuals["B"] == 0
    assert stabilizer_residuals["C"] == 0
    assert stabilizer_residuals["D"] == z**3

    alpha, beta, gamma, zeta, B, C, D = sp.symbols(
        "alpha beta gamma zeta B C D"
    )
    gamma_solution = -alpha * B + beta * C
    eliminated = sp.expand(
        -gamma_solution * B - alpha * C + beta * D
    )
    expected = sp.expand(alpha * (B**2 - C) + beta * (D - B * C))
    assert sp.expand(eliminated - expected) == 0

    tau = sp.symbols("tau")
    transformed_B = B - tau
    transformed_C = C + tau * B + tau**2
    # If transformed_C vanished, tau would satisfy a polynomial of degree 2.
    assert sp.Poly(transformed_C, tau).degree() == 2

    return {
        "universal_equations": [
            "x^3*A+y^3*D-delta*A",
            "x^2*z*A+delta*(x*B-y*C-B)+y^2*w*D",
            "x*z^2*A+delta*(-z*B+w*C-C)+y*w^2*D",
            "z^3*A+w^3*D-delta*D",
        ],
        "r_kappa_coordinate_ring": (
            "k[x,x^-1,z]/(z^3,z^2-kappa*x^2*(x^2-1))"
        ),
        "r_kappa_matrix": [
            ["x", "z/(kappa*x)"],
            ["z", "1-z^2/(kappa*x^2)"],
        ],
        "r_kappa_determinant_residual_multiple": str(
            determinant_residual
        ),
        "r_kappa_rank": 6,
        "r_kappa_rank_reason": (
            "(x^2-1)*z=(x^2-1)^2=0; two Hensel branches of length 3"
        ),
        "r_kappa_geometric_reduction": "mu_2",
        "r_kappa_lie_dimension": 1,
        "full_tensor_lie_equations": [
            "zeta=-alpha",
            "gamma+alpha*B-beta*C=0",
            "-gamma*B-alpha*C+beta*D=0",
        ],
        "full_tensor_lie_elimination": str(expected),
        "nonrational_lie_dimension": 1,
        "nonrational_geometric_reduction": "mu_2",
        "nonrational_rank": 6,
        "nonrational_rank_reason": (
            "finite flat rank 6 after k(tau), hence by fpqc descent over k"
        ),
        "nonrational_geometric_transform": [
            "B -> B-tau",
            "C -> C+tau*B+tau^2",
            "D -> 0",
            "tau^3=t",
        ],
    }


def char3_normal_form_table() -> dict[str, object]:
    return {
        "zero": {
            "normal_form": [0, 0, 0, 0],
            "group_scheme": "GL2",
            "lie_dimension": 4,
            "smooth": True,
        },
        "Q_zero_nonzero": {
            "normal_form": [0, 1, 0, 0],
            "group_scheme": "[[1,y],[0,w]], w invertible",
            "lie_dimension": 2,
            "smooth": True,
        },
        "r0": {
            "normal_form": [1, 0, 0, 0],
            "group_scheme": "[[x,y],[0,x^2]], x invertible",
            "lie_dimension": 2,
            "smooth": True,
        },
        "r1": {
            "normal_form": [1, 1, 0, 0],
            "group_scheme": "[[1,y],[0,1]]",
            "lie_dimension": 1,
            "smooth": True,
        },
        "r_kappa": {
            "normal_form": "[1,0,kappa,0], kappa nonzero",
            "group_scheme": "S_kappa, finite flat rank 6",
            "lie_dimension": 1,
            "geometric_reduction": "mu_2",
            "smooth": False,
            "geometrically_nonreduced": True,
        },
        "nonrational_Q": {
            "normal_form": "[1,B,C,t], t not in k^3",
            "group_scheme": "the four universal stabilizer equations",
            "k_point_stabilizer": "identity",
            "lie_dimension": 1,
            "geometric_reduction": "mu_2",
            "rank": 6,
            "smooth": False,
            "geometrically_nonreduced": True,
        },
    }


def verify_markdown() -> dict[str, object]:
    raw = THEOREM.read_bytes()
    text = raw.decode("utf-8", errors="strict")
    assert text.count("\\[") == text.count("\\]")
    assert text.count("\\(") == text.count("\\)")
    assert text.count("\\begin{pmatrix}") == text.count("\\end{pmatrix}")
    assert "\x00" not in text
    assert "\ufffd" not in text
    assert "\t" not in text
    assert text.endswith("\n")
    assert "**COMPLETE：**" in text
    assert "**OPEN：**" in text
    assert "### P1 更正声明" in text
    assert "\\boxed{\\widetilde G=T_2\\rtimes G_0" in text
    assert "t^{-1}h" in text
    assert "relative \\(BN\\)-gerbe" in text
    assert "\\mathbb G_a^4" in text
    assert "R_u\\!\\left" in text
    assert "linearly-reductive affine group scheme 的分类" in text
    assert "full affine" in text and "adequate" in text
    assert (
        "\\begin{pmatrix}\n"
        "x & z/(\\kappa x)\\\\\n"
        "z & 1-z^2/(\\kappa x^2)\n"
        "\\end{pmatrix}"
    ) in text
    fence_lines = [
        line.strip()
        for line in text.splitlines()
        if line.strip().startswith("```") or line.strip().startswith("~~~")
    ]
    assert len(fence_lines) % 2 == 0
    table_separators = sum(
        line.startswith("|---") for line in text.splitlines()
    )
    assert table_separators >= 3
    trailing_space_lines = sum(
        line.endswith(" ") for line in text.splitlines()
    )
    assert trailing_space_lines == 0
    c0_controls = sum(
        ord(character) < 32 and character not in "\n\r\t"
        for character in text
    )
    assert c0_controls == 0
    return {
        "utf8_strict_decode": True,
        "utf8_bytes": len(raw),
        "replacement_characters": text.count("\ufffd"),
        "display_delimiters": [text.count("\\["), text.count("\\]")],
        "inline_delimiters": [text.count("\\("), text.count("\\)")],
        "pmatrix_environments": [
            text.count("\\begin{pmatrix}"),
            text.count("\\end{pmatrix}"),
        ],
        "gfm_fence_lines": len(fence_lines),
        "gfm_table_separators": table_separators,
        "tabs": text.count("\t"),
        "trailing_space_lines": trailing_space_lines,
        "disallowed_C0_controls": c0_controls,
        "final_newline": text.endswith("\n"),
    }


def build_certificate() -> dict[str, object]:
    return {
        "schema": "CodexAIGC.smallchar-rankzero-inertia.certificate.v2",
        "generated_at": "2026-08-26T10:05:59+08:00",
        "revision": {
            "severity": "P1",
            "reason": (
                "the former artifact rigidified away quadratic translations "
                "and therefore understated full DG inertia"
            ),
            "prior_sha256": {
                "theorem": "41dbae52dd6a7424dad323a512e038d41cb1fe11f3331bbd93e298bceffc3239",
                "primary_verifier": "3028d2ade539c3e46c900d2318f391189aca9937b151105ccee7a65fd7b45a76",
                "independent_verifier": "ff893b1c6f83d89caa39cc9475827f49c65f4c819af14bedb18ec67c85f99171",
                "certificate": "69eead017359eeb693493e8fb197c65c81215929d962617f88754d131297f445",
                "manifest": "144cb4da9239137d2616fdfaba703f318f7ee50e5f126269d53429f3a9b7ea04",
            },
            "post_audit_clarification": {
                "severity": "P3",
                "reason": (
                    "make the full-stabilizer non-good proof invoke its "
                    "normal unipotent radical and the linearly-reductive "
                    "affine group scheme classification explicitly"
                ),
            },
        },
        "scope": (
            "profile (1,1,2) minimal zero-product rank(W)=0 effective, "
            "rigidified-linear, and full-DG inertia in characteristics "
            "two and three"
        ),
        "status": "COMPLETE within the stated equation-level boundary",
        "group_layers": verify_full_group_layers(),
        "characteristic_two": {
            "classification": char2_inertia_table(),
            "purely_inseparable_hopf_check": (
                verify_char2_purely_inseparable_hopf()
            ),
            "finite_field_base_change_regression": (
                verify_char2_f4_base_change()
            ),
        },
        "characteristic_three": {
            "normal_forms": char3_normal_form_table(),
            "symbolic": verify_char3_symbolics(),
            "finite_field_k_point_regression": verify_f3_stabilizer_counts(),
            "warning": (
                "the r_kappa and nonrational stabilizers are nonreduced; "
                "their k-point stabilizers do not determine the group scheme"
            ),
        },
        "markdown_hygiene": verify_markdown(),
        "complete_boundary": [
            "effective H, rigidified G0, and full T2 semidirect G0 layers",
            "linear kernel K and full kernel N=T2 semidirect K",
            "relative B(N)-gerbe description with nontrivial band",
            "all six characteristic-two effective inertia group schemes",
            "universal characteristic-three stabilizer equations",
            "Lie algebra and geometric reduction for every strict normal form",
            "full affine and semistable non-good obstruction",
            "full affine non-adequate obstruction",
        ],
        "open_boundary": [
            (
                "isomorphism classification of all imperfect-characteristic-3 "
                "descent forms as (B,C,t) varies"
            ),
            "coarse-space construction for the effective quotient stack",
            "adequate-moduli status of every full semistable open substack",
        ],
        "independence": (
            "the companion independent verifier imports neither this module "
            "nor any parent implementation"
        ),
        "independent_regression_contract": {
            "full_group_layers": verify_full_group_layers(),
            "char3_dual_ring_counts": {
                "zero": 3888,
                "Q_zero_nonzero": 54,
                "r0": 54,
                "r1": 9,
                "r_squareclass": 6,
            },
            "char2_field_counts": {
                "square_zero_local": 6,
                "truncated_cubic_local": 2,
                "split_times_dual": 1,
                "fully_split": 6,
                "quadratic_field_factor_F4": 2,
                "cubic_field_F8": 3,
            },
            "char2_dual_ring_counts": {
                "square_zero_local": 96,
                "truncated_cubic_local": 8,
                "split_times_dual": 4,
                "fully_split": 6,
                "quadratic_field_factor_F4": 2,
                "cubic_field_F8": 3,
            },
            "char2_F4_base_change_counts": {
                "fully_split": 6,
                "quadratic_field_factor_F4": 6,
                "cubic_field_F8": 3,
            },
        },
    }


def manifest_payload() -> dict[str, object]:
    output_files = [THEOREM, Path(__file__).resolve(), INDEPENDENT, CERTIFICATE]
    return {
        "schema": "CodexAIGC.smallchar-rankzero-inertia.manifest.v2",
        "generated_at": "2026-08-26T10:05:59+08:00",
        "revision": {
            "severity": "P1",
            "reason": (
                "restore the quadratic-translation subgroup in the full "
                "DG automorphism group"
            ),
            "prior_manifest_sha256": (
                "144cb4da9239137d2616fdfaba703f318f7ee50e5f126269d53429f3a9b7ea04"
            ),
            "post_audit_clarification": {
                "severity": "P3",
                "reason": (
                    "replace the abbreviated G_a^4 stabilizer argument by "
                    "the normal-unipotent-radical classification argument"
                ),
            },
        },
        "status": "frozen-corrected",
        "scope": (
            "isolated P1-corrected theorem for effective, rigidified-linear, "
            "and full-DG rank-zero inertia in small characteristics"
        ),
        "files": {
            path.name: {
                "bytes": path.stat().st_size,
                "sha256": sha256_file(path),
            }
            for path in output_files
        },
        "source_inputs": {
            str(path.relative_to(PARENT)).replace("\\", "/"): {
                "bytes": path.stat().st_size,
                "sha256": sha256_file(path),
            }
            for path in SOURCE_INPUTS
        },
        "replay_commands": [
            "python -B CodexAIGC.verify_smallchar_rankzero_inertia.py --check-only",
            (
                "python -B "
                "CodexAIGC.verify_smallchar_rankzero_inertia_independent.py "
                "--check-only"
            ),
        ],
        "excluded_local_artifacts": ["__pycache__/"],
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
        assert CERTIFICATE.read_bytes() == certificate_bytes
        manifest_bytes = canonical_bytes(manifest_payload())
        assert MANIFEST.read_bytes() == manifest_bytes
        print(
            "PASS primary check-only "
            f"certificate_sha256={hashlib.sha256(certificate_bytes).hexdigest()} "
            f"manifest_sha256={hashlib.sha256(manifest_bytes).hexdigest()}"
        )
        return

    CERTIFICATE.write_bytes(certificate_bytes)
    manifest_bytes = canonical_bytes(manifest_payload())
    MANIFEST.write_bytes(manifest_bytes)
    print(
        "PASS primary wrote frozen artifacts "
        f"certificate_sha256={hashlib.sha256(certificate_bytes).hexdigest()} "
        f"manifest_sha256={hashlib.sha256(manifest_bytes).hexdigest()}"
    )


if __name__ == "__main__":
    main()
