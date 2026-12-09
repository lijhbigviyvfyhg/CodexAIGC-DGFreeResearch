#!/usr/bin/env python3
"""Independent finite-local-ring regression for the inertia theorem.

This file imports neither the primary verifier nor parent project code.  It
enumerates actual points over F_p[e]/(e^2), so infinitesimal stabilizers are
tested directly instead of being guessed from field-valued points.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import itertools
import json
from pathlib import Path
from typing import Iterable


ROOT = Path(__file__).resolve().parent
CERTIFICATE = ROOT / "CodexAIGC.smallchar_rankzero_inertia_certificate.json"

RingElement = tuple[int, int]
RingMatrix = tuple[RingElement, RingElement, RingElement, RingElement]
Vector = tuple[RingElement, RingElement, RingElement]
Table = tuple[Vector, Vector, Vector]
F4Vector = tuple[int, int, int]
F4Table = tuple[F4Vector, F4Vector, F4Vector]


def canonical_bytes(data: object) -> bytes:
    return (
        json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    ).encode("utf-8")


def radd(left: RingElement, right: RingElement, p: int) -> RingElement:
    return ((left[0] + right[0]) % p, (left[1] + right[1]) % p)


def rneg(value: RingElement, p: int) -> RingElement:
    return ((-value[0]) % p, (-value[1]) % p)


def rsub(left: RingElement, right: RingElement, p: int) -> RingElement:
    return radd(left, rneg(right, p), p)


def rmul(left: RingElement, right: RingElement, p: int) -> RingElement:
    return (
        left[0] * right[0] % p,
        (left[0] * right[1] + left[1] * right[0]) % p,
    )


def rpow(value: RingElement, exponent: int, p: int) -> RingElement:
    answer = (1, 0)
    for _ in range(exponent):
        answer = rmul(answer, value, p)
    return answer


def runit(value: RingElement) -> bool:
    return value[0] != 0


def rinv(value: RingElement, p: int) -> RingElement:
    assert runit(value)
    inverse_constant = pow(value[0], -1, p)
    return (
        inverse_constant,
        (-value[1] * inverse_constant * inverse_constant) % p,
    )


def elements(p: int, dual: bool) -> list[RingElement]:
    return [
        (constant, infinitesimal)
        for constant in range(p)
        for infinitesimal in (range(p) if dual else (0,))
    ]


def matrix_det(matrix: RingMatrix, p: int) -> RingElement:
    x, y, z, w = matrix
    return rsub(rmul(x, w, p), rmul(y, z, p), p)


def gl2_over_ring(p: int, dual: bool) -> list[RingMatrix]:
    ring = elements(p, dual)
    return [
        matrix
        for matrix in itertools.product(ring, repeat=4)
        if runit(matrix_det(matrix, p))
    ]


def rsum(values: Iterable[RingElement], p: int) -> RingElement:
    answer = (0, 0)
    for value in values:
        answer = radd(answer, value, p)
    return answer


def char3_action(tensor: tuple[RingElement, ...], matrix: RingMatrix):
    p = 3
    A, B, C, D = tensor
    x, y, z, w = matrix
    delta_inverse = rinv(matrix_det(matrix, p), p)
    Aprime = rmul(
        delta_inverse,
        radd(rmul(rpow(x, 3, p), A, p), rmul(rpow(y, 3, p), D, p), p),
        p,
    )
    Bprime = rsum(
        [
            rmul(
                delta_inverse,
                rmul(rmul(rpow(x, 2, p), z, p), A, p),
                p,
            ),
            rmul(x, B, p),
            rneg(rmul(y, C, p), p),
            rmul(
                delta_inverse,
                rmul(rmul(rpow(y, 2, p), w, p), D, p),
                p,
            ),
        ],
        p,
    )
    Cprime = rsum(
        [
            rmul(
                delta_inverse,
                rmul(rmul(x, rpow(z, 2, p), p), A, p),
                p,
            ),
            rneg(rmul(z, B, p), p),
            rmul(w, C, p),
            rmul(
                delta_inverse,
                rmul(rmul(y, rpow(w, 2, p), p), D, p),
                p,
            ),
        ],
        p,
    )
    Dprime = rmul(
        delta_inverse,
        radd(rmul(rpow(z, 3, p), A, p), rmul(rpow(w, 3, p), D, p), p),
        p,
    )
    return (Aprime, Bprime, Cprime, Dprime)


def lift_tensor(values: tuple[int, int, int, int], p: int):
    return tuple((value % p, 0) for value in values)


def independent_char3_dual_counts() -> dict[str, object]:
    group = gl2_over_ring(3, True)
    assert len(group) == 3888
    forms = {
        "zero": (0, 0, 0, 0),
        "Q_zero_nonzero": (0, 1, 0, 0),
        "r0": (1, 0, 0, 0),
        "r1": (1, 1, 0, 0),
        "r_squareclass": (1, 0, 1, 0),
    }
    counts = {}
    for label, values in forms.items():
        tensor = lift_tensor(values, 3)
        counts[label] = sum(
            char3_action(tensor, matrix) == tensor for matrix in group
        )
    expected = {
        "zero": 3888,
        "Q_zero_nonzero": 54,
        "r0": 54,
        "r1": 9,
        "r_squareclass": 6,
    }
    assert counts == expected
    return {
        "ring": "F_3[e]/(e^2)",
        "GL2_order": len(group),
        "stabilizer_counts": counts,
        "interpretation": {
            "zero": "48 field points times 3^4 tangent lifts",
            "Q_zero_nonzero": "6 field points times 3^2 tangent lifts",
            "r0": "6 field points times 3^2 tangent lifts",
            "r1": "3 field points times 3 tangent lifts",
            "r_squareclass": (
                "2 field points times 3 tangent lifts; non-smooth finite rank 6"
            ),
        },
    }


def vadd(left: Vector, right: Vector, p: int) -> Vector:
    return tuple(radd(a, b, p) for a, b in zip(left, right))  # type: ignore[return-value]


def vscale(scalar: RingElement, vector: Vector, p: int) -> Vector:
    return tuple(rmul(scalar, entry, p) for entry in vector)  # type: ignore[return-value]


def table_from_form(form: tuple[int, int, int, int]) -> Table:
    a, b, c, d = form

    def lift(vector: tuple[int, int, int]) -> Vector:
        return tuple((entry % 2, 0) for entry in vector)  # type: ignore[return-value]

    return (
        lift((a * c, b, a)),
        lift((a * d, 0, 0)),
        lift((b * d, d, c)),
    )


def algebra_mul(table: Table, left: Vector, right: Vector, p: int) -> Vector:
    one: Vector = ((1, 0), (0, 0), (0, 0))
    e1: Vector = ((0, 0), (1, 0), (0, 0))
    e2: Vector = ((0, 0), (0, 0), (1, 0))
    products = {
        (0, 0): one,
        (0, 1): e1,
        (0, 2): e2,
        (1, 1): table[0],
        (1, 2): table[1],
        (2, 2): table[2],
    }
    answer: Vector = ((0, 0), (0, 0), (0, 0))
    for i, coefficient_left in enumerate(left):
        for j, coefficient_right in enumerate(right):
            scalar = rmul(coefficient_left, coefficient_right, p)
            answer = vadd(
                answer,
                vscale(scalar, products[tuple(sorted((i, j)))], p),
                p,
            )
    return answer


def apply_unital_map(vector: Vector, image_e1: Vector, image_e2: Vector) -> Vector:
    p = 2
    one: Vector = ((1, 0), (0, 0), (0, 0))
    return vadd(
        vscale(vector[0], one, p),
        vadd(
            vscale(vector[1], image_e1, p),
            vscale(vector[2], image_e2, p),
            p,
        ),
        p,
    )


def count_algebra_automorphisms(
    form: tuple[int, int, int, int], dual: bool
) -> int:
    p = 2
    ring = elements(p, dual)
    vectors = list(itertools.product(ring, repeat=3))
    table = table_from_form(form)
    count = 0
    for image_e1, image_e2 in itertools.product(vectors, repeat=2):
        determinant = rsub(
            rmul(image_e1[1], image_e2[2], p),
            rmul(image_e1[2], image_e2[1], p),
            p,
        )
        if not runit(determinant):
            continue
        valid = True
        for source_product, left, right in (
            (table[0], image_e1, image_e1),
            (table[1], image_e1, image_e2),
            (table[2], image_e2, image_e2),
        ):
            if algebra_mul(table, left, right, p) != apply_unital_map(
                source_product, image_e1, image_e2
            ):
                valid = False
                break
        if valid:
            count += 1
    return count


def independent_char2_algebra_counts() -> dict[str, object]:
    forms = {
        "square_zero_local": (0, 0, 0, 0),
        "truncated_cubic_local": (1, 0, 0, 0),
        "split_times_dual": (0, 1, 0, 0),
        "fully_split": (0, 1, 1, 0),
        "quadratic_field_factor_F4": (0, 1, 1, 1),
        "cubic_field_F8": (1, 0, 1, 1),
    }
    field_counts = {
        label: count_algebra_automorphisms(form, False)
        for label, form in forms.items()
    }
    dual_counts = {
        label: count_algebra_automorphisms(form, True)
        for label, form in forms.items()
    }
    assert field_counts == {
        "square_zero_local": 6,
        "truncated_cubic_local": 2,
        "split_times_dual": 1,
        "fully_split": 6,
        "quadratic_field_factor_F4": 2,
        "cubic_field_F8": 3,
    }
    assert dual_counts == {
        "square_zero_local": 96,
        "truncated_cubic_local": 8,
        "split_times_dual": 4,
        "fully_split": 6,
        "quadratic_field_factor_F4": 2,
        "cubic_field_F8": 3,
    }
    return {
        "field": "F_2",
        "dual_ring": "F_2[e]/(e^2)",
        "field_point_automorphism_counts": field_counts,
        "dual_ring_automorphism_counts": dual_counts,
        "nonreduced_witness": (
            "split_times_dual has 1 field point but 4 dual-ring points"
        ),
    }


def f4_add(left: int, right: int) -> int:
    """Addition in F_2[alpha]/(alpha^2+alpha+1)."""
    return left ^ right


def f4_mul(left: int, right: int) -> int:
    left_constant, left_alpha = left & 1, (left >> 1) & 1
    right_constant, right_alpha = right & 1, (right >> 1) & 1
    constant = left_constant & right_constant
    alpha = (left_constant & right_alpha) ^ (left_alpha & right_constant)
    alpha_squared = left_alpha & right_alpha
    return (constant ^ alpha_squared) | ((alpha ^ alpha_squared) << 1)


def f4_vector_add(left: F4Vector, right: F4Vector) -> F4Vector:
    return tuple(f4_add(a, b) for a, b in zip(left, right))  # type: ignore[return-value]


def f4_vector_scale(scalar: int, vector: F4Vector) -> F4Vector:
    return tuple(f4_mul(scalar, entry) for entry in vector)  # type: ignore[return-value]


def f4_table_from_form(form: tuple[int, int, int, int]) -> F4Table:
    a, b, c, d = form
    return (
        (f4_mul(a, c), b, a),
        (f4_mul(a, d), 0, 0),
        (f4_mul(b, d), d, c),
    )


def f4_algebra_mul(
    table: F4Table, left: F4Vector, right: F4Vector
) -> F4Vector:
    one: F4Vector = (1, 0, 0)
    e1: F4Vector = (0, 1, 0)
    e2: F4Vector = (0, 0, 1)
    products = {
        (0, 0): one,
        (0, 1): e1,
        (0, 2): e2,
        (1, 1): table[0],
        (1, 2): table[1],
        (2, 2): table[2],
    }
    answer: F4Vector = (0, 0, 0)
    for left_index, left_coefficient in enumerate(left):
        for right_index, right_coefficient in enumerate(right):
            answer = f4_vector_add(
                answer,
                f4_vector_scale(
                    f4_mul(left_coefficient, right_coefficient),
                    products[tuple(sorted((left_index, right_index)))],
                ),
            )
    return answer


def f4_apply_unital_map(
    vector: F4Vector, image_e1: F4Vector, image_e2: F4Vector
) -> F4Vector:
    return f4_vector_add(
        (vector[0], 0, 0),
        f4_vector_add(
            f4_vector_scale(vector[1], image_e1),
            f4_vector_scale(vector[2], image_e2),
        ),
    )


def count_f4_algebra_automorphisms(
    form: tuple[int, int, int, int]
) -> int:
    """Enumerate the full unital algebra automorphism functor over F4."""
    vectors: list[F4Vector] = list(itertools.product(range(4), repeat=3))
    table = f4_table_from_form(form)
    count = 0
    for image_e1, image_e2 in itertools.product(vectors, repeat=2):
        quotient_determinant = f4_add(
            f4_mul(image_e1[1], image_e2[2]),
            f4_mul(image_e1[2], image_e2[1]),
        )
        if quotient_determinant == 0:
            continue
        if all(
            f4_algebra_mul(table, left, right)
            == f4_apply_unital_map(source_product, image_e1, image_e2)
            for source_product, left, right in (
                (table[0], image_e1, image_e1),
                (table[1], image_e1, image_e2),
                (table[2], image_e2, image_e2),
            )
        ):
            count += 1
    return count


def independent_char2_f4_base_change() -> dict[str, object]:
    forms = {
        "fully_split": (0, 1, 1, 0),
        "quadratic_field_factor_F4": (0, 1, 1, 1),
        "cubic_field_F8": (1, 0, 1, 1),
    }
    counts = {
        label: count_f4_algebra_automorphisms(form)
        for label, form in forms.items()
    }
    expected = {
        "fully_split": 6,
        "quadratic_field_factor_F4": 6,
        "cubic_field_F8": 3,
    }
    assert counts == expected
    return {
        "field": "F_4=F_2[alpha]/(alpha^2+alpha+1)",
        "method": "direct unital cubic-algebra automorphism enumeration",
        "automorphism_counts": counts,
        "interpretation": (
            "F2 x F4 splits into F4^3, while F8 tensor F4 is the "
            "degree-three field F64"
        ),
    }


def independent_full_group_layers() -> dict[str, object]:
    """Freeze the three group layers without importing the primary checker."""
    kernel_cubic_weight = -3 + 3
    kernel_translation_weight = -3 + 2
    assert kernel_cubic_weight == 0
    assert kernel_translation_weight == -1
    return {
        "effective_group": "H=GL(V) with det(h)^(-1)*h^(tensor 3)",
        "rigidified_linear_group": "G0=GL(V) x G_m",
        "full_dg_group": "G_tilde=T2 semidirect G0",
        "translation_group": "T2=V^(tensor 2)=G_a^4",
        "translation_action": "(P,s).h=s*P^(tensor 2)*h",
        "linear_effective_map": "Phi0(P,s)=s*det(P)*P",
        "determinant_of_image": "s^2*det(P)^3",
        "pullback_scalar": "s",
        "linear_kernel": "K={(t*I_2,t^(-3))}, isomorphic to G_m",
        "linear_section": "M -> (M,det(M)^(-1))",
        "linear_inertia": "Stab_G0(T)=K direct-product Stab_H(T)",
        "kernel_action_on_X": "1",
        "K_weight_on_T2": kernel_translation_weight,
        "K_action_on_T2": "1/t",
        "full_effective_map": "G_tilde -> G0 -> H",
        "full_kernel": "N=T2 semidirect K",
        "full_kernel_is_central": False,
        "full_inertia": (
            "Stab_G_tilde(T)=T2 semidirect "
            "(K direct-product Stab_H(T))"
        ),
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


def recursively_contains_key(value: object, forbidden: str) -> bool:
    if isinstance(value, dict):
        return forbidden in value or any(
            recursively_contains_key(child, forbidden)
            for child in value.values()
        )
    if isinstance(value, list):
        return any(recursively_contains_key(child, forbidden) for child in value)
    return False


def build_independent_result() -> dict[str, object]:
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    imported_modules: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imported_modules.extend(alias.name for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            imported_modules.append(node.module or "")
    assert not any(
        "CodexAIGC" in module
        or "smallchar_rankzero_inertia" in module
        or "binary_cubic_boundary" in module
        or "imperfect_char3_rankzero" in module
        for module in imported_modules
    )
    return {
        "schema": "CodexAIGC.smallchar-rankzero-inertia.independent.v2",
        "imports_primary_or_parent_code": False,
        "source_ast_imports": sorted(imported_modules),
        "full_group_layers": independent_full_group_layers(),
        "characteristic_three_dual_ring": independent_char3_dual_counts(),
        "characteristic_two_algebra_functors": independent_char2_algebra_counts(),
        "characteristic_two_F4_base_change": (
            independent_char2_f4_base_change()
        ),
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    result = build_independent_result()
    if args.check_only:
        frozen = json.loads(CERTIFICATE.read_text(encoding="utf-8"))
        assert frozen["schema"] == (
            "CodexAIGC.smallchar-rankzero-inertia.certificate.v2"
        )
        assert frozen["revision"]["severity"] == "P1"
        assert frozen["group_layers"] == result["full_group_layers"]
        assert frozen["group_layers"]["K_weight_on_T2"] == -1
        assert frozen["group_layers"]["full_kernel"] == "N=T2 semidirect K"
        assert frozen["group_layers"]["full_kernel_is_central"] is False
        assert frozen["group_layers"]["strict_orbits_unchanged"] is True
        assert frozen["group_layers"]["moduli_obstruction"] == {
            "adequate_reason": (
                "zero section makes B(G_tilde) a retract; G_tilde has "
                "nonzero unipotent radical T2 and is not geometrically "
                "reductive"
            ),
            "full_affine_adequate": False,
            "full_affine_good_in_any_characteristic": False,
            "full_semistable_good_in_any_characteristic": False,
            "good_reason": (
                "the geometric reduced identity component of every full "
                "stabilizer has nonzero normal unipotent radical T2, so the "
                "linearly-reductive affine group scheme classification "
                "excludes it"
            ),
            "inertia_at_every_point_contains": "T2=G_a^4",
        }
        assert not recursively_contains_key(frozen, "original_group_inertia")
        assert not recursively_contains_key(frozen, "stack_product")
        assert frozen["characteristic_three"]["symbolic"][
            "r_kappa_matrix"
        ] == [
            ["x", "z/(kappa*x)"],
            ["z", "1-z^2/(kappa*x^2)"],
        ]
        assert frozen["characteristic_three"]["normal_forms"]["r_kappa"][
            "smooth"
        ] is False
        assert frozen["characteristic_two"]["classification"][
            "split_times_dual"
        ]["smooth"] is False
        separable_quadratic = frozen["characteristic_two"][
            "classification"
        ]["quadratic_field_factor"]["separable"]
        assert separable_quadratic["group_scheme"] == (
            "rank-6 finite etale k-form of S3"
        )
        assert separable_quadratic["strict_k_point_stabilizer"] == (
            "Aut_k(L)=C2"
        )
        assert separable_quadratic["geometric_points"] == 6
        contract = frozen["independent_regression_contract"]
        assert contract["full_group_layers"] == result["full_group_layers"]
        assert (
            result["characteristic_three_dual_ring"]["stabilizer_counts"]
            == contract["char3_dual_ring_counts"]
        )
        assert (
            result["characteristic_two_algebra_functors"][
                "field_point_automorphism_counts"
            ]
            == contract["char2_field_counts"]
        )
        assert (
            result["characteristic_two_algebra_functors"][
                "dual_ring_automorphism_counts"
            ]
            == contract["char2_dual_ring_counts"]
        )
        assert (
            result["characteristic_two_F4_base_change"][
                "automorphism_counts"
            ]
            == contract["char2_F4_base_change_counts"]
        )
    digest = hashlib.sha256(canonical_bytes(result)).hexdigest()
    print(
        "PASS independent finite-local-ring regression "
        f"result_sha256={digest}"
    )
    print(json.dumps(result, ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
