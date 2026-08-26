#!/usr/bin/env python3
"""Exact finite-field regression for the rank-zero binary-cubic boundary.

Only the Python standard library is used.  The program checks:

* in every tested characteristic, the pullback from the twisted GL2 action
  on Gamma^3 through Phi(g,s) = s det(g) g;
* only away from characteristic 3, the further identification with the
  twisted action on ordinary binary cubic forms;
* the six Delone--Faddeev orbit types over F_2, F_5, and F_7;
* the distinct divided-power behavior in characteristic 3; and
* the characteristic-3 filtration and slice formulas.

The finite-field checks are regression certificates for the formulas in the
accompanying theorem note.  The general-field statements in that note are
proved algebraically and do not rely on finite sampling.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
CERTIFICATE = HERE / "CodexAIGC.binary_cubic_boundary_certificate.json"


def inv_mod(x: int, q: int) -> int:
    return pow(x % q, q - 2, q)


def det(g: tuple[int, int, int, int], q: int) -> int:
    a, b, c, d = g
    return (a * d - b * c) % q


def gl2(q: int) -> list[tuple[int, int, int, int]]:
    return [
        g
        for g in itertools.product(range(q), repeat=4)
        if det(g, q) != 0
    ]


def tensor_act(
    tensor: tuple[int, int, int, int],
    g: tuple[int, int, int, int],
    q: int,
) -> tuple[int, int, int, int]:
    """Act on a symmetric tensor in Gamma^3(k^2).

    Coordinates are (A,B,C,D), meaning

      A*000 + B*(001+010+100) + C*(011+101+110) + D*111.

    The matrix convention is
      e0 -> a e0 + c e1,  e1 -> b e0 + d e1
    for g=(a,b,c,d).
    """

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


def scale_tensor(
    tensor: tuple[int, int, int, int], scalar: int, q: int
) -> tuple[int, int, int, int]:
    return tuple((scalar * x) % q for x in tensor)


def twisted_tensor_act(
    tensor: tuple[int, int, int, int],
    g: tuple[int, int, int, int],
    q: int,
) -> tuple[int, int, int, int]:
    """Twisted GL2 action on Gamma^3, valid in every characteristic."""

    return scale_tensor(tensor_act(tensor, g, q), inv_mod(det(g, q), q), q)


def tensor_to_polynomial(
    tensor: tuple[int, int, int, int], q: int
) -> tuple[int, int, int, int]:
    """Canonical Gamma^3 -> Sym^3 quotient, an isomorphism iff q != 3."""

    assert q != 3
    A, B, C, D = tensor
    return A % q, (3 * B) % q, (3 * C) % q, D % q


def polynomial_to_tensor(
    polynomial: tuple[int, int, int, int], q: int
) -> tuple[int, int, int, int]:
    assert q != 3
    a, b, c, d = polynomial
    one_third = inv_mod(3, q)
    return a % q, (one_third * b) % q, (one_third * c) % q, d % q


def poly_mul(
    left: list[int], right: list[int], q: int
) -> list[int]:
    """Multiply homogeneous binary polynomials encoded by X-exponent."""

    out = [0] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            out[i + j] = (out[i + j] + x * y) % q
    return out


def polynomial_act(
    polynomial: tuple[int, int, int, int],
    g: tuple[int, int, int, int],
    q: int,
) -> tuple[int, int, int, int]:
    """Untwisted substitution f(X,Y) -> f(aX+cY,bX+dY)."""

    a, b, c, d = g
    # Lists are indexed by the exponent of X.
    first = [c % q, a % q]
    second = [d % q, b % q]
    total = [0, 0, 0, 0]
    # Input tuple is (X^3, X^2Y, XY^2, Y^3).
    for x_power, coefficient in zip((3, 2, 1, 0), polynomial):
        term = [1]
        for _ in range(x_power):
            term = poly_mul(term, first, q)
        for _ in range(3 - x_power):
            term = poly_mul(term, second, q)
        for degree, value in enumerate(term):
            total[degree] = (total[degree] + coefficient * value) % q
    return total[3], total[2], total[1], total[0]


def twisted_polynomial_act(
    polynomial: tuple[int, int, int, int],
    g: tuple[int, int, int, int],
    q: int,
) -> tuple[int, int, int, int]:
    factor = inv_mod(det(g, q), q)
    return tuple((factor * x) % q for x in polynomial_act(polynomial, g, q))


def phi(
    g: tuple[int, int, int, int], scalar: int, q: int
) -> tuple[int, int, int, int]:
    """Phi(g,s)=s*det(g)*g, the quotient map to twisted GL2 on Gamma^3."""

    factor = scalar * det(g, q) % q
    return tuple(factor * x % q for x in g)


def verify_phi_tensor(q: int) -> int:
    """Check the all-characteristic pullback identity on Gamma^3."""

    group = gl2(q)
    tensors = itertools.product(range(q), repeat=4)
    if q <= 3:
        sample = list(tensors)
        matrices = group
    else:
        sample = list(itertools.islice(tensors, 0, min(q**4, 128)))
        matrices = group[: min(len(group), 80)]
    checked = 0
    for tensor in sample:
        for g in matrices:
            for scalar in range(1, q):
                lhs = scale_tensor(tensor_act(tensor, g, q), scalar, q)
                rhs = twisted_tensor_act(tensor, phi(g, scalar, q), q)
                assert lhs == rhs, (q, tensor, g, scalar, lhs, rhs)
                checked += 1
    return checked


def orbit(
    tensor: tuple[int, int, int, int],
    group: list[tuple[int, int, int, int]],
    q: int,
) -> set[tuple[int, int, int, int]]:
    return {
        scale_tensor(tensor_act(tensor, g, q), scalar, q)
        for g in group
        for scalar in range(1, q)
    }


def is_irreducible_monic_cubic(
    polynomial: tuple[int, int, int, int], q: int
) -> bool:
    a, b, c, d = polynomial
    assert a == 1
    return all((x**3 + b * x**2 + c * x + d) % q != 0 for x in range(q))


def find_irreducible_cubic(q: int) -> tuple[int, int, int, int]:
    for b, c, d in itertools.product(range(q), repeat=3):
        polynomial = (1, b, c, d)
        if is_irreducible_monic_cubic(polynomial, q):
            return polynomial
    raise AssertionError(f"no irreducible cubic over F_{q}")


def find_nonsquare(q: int) -> int:
    squares = {x * x % q for x in range(1, q)}
    return next(x for x in range(1, q) if x not in squares)


def binary_cubic_representatives(q: int) -> dict[str, tuple[int, int, int, int]]:
    assert q != 3
    polynomials: dict[str, tuple[int, int, int, int]] = {
        "zero_square_zero_algebra": (0, 0, 0, 0),
        "triple_root_k_t_mod_t3": (1, 0, 0, 0),
        "double_plus_simple_k_times_dual_numbers": (0, 1, 0, 0),
        "three_rational_roots_k3": (0, 1, -1 % q, 0),
    }
    if q == 2:
        polynomials["linear_times_irreducible_quadratic"] = (0, 1, 1, 1)
    else:
        nonsquare = find_nonsquare(q)
        polynomials["linear_times_irreducible_quadratic"] = (
            0,
            1,
            0,
            -nonsquare % q,
        )
    polynomials["irreducible_cubic_field"] = find_irreducible_cubic(q)
    return {
        label: polynomial_to_tensor(polynomial, q)
        for label, polynomial in polynomials.items()
    }


def verify_phi(q: int) -> int:
    assert q != 3
    group = gl2(q)
    checked = 0
    tensors = itertools.product(range(q), repeat=4)
    # Exhaustive for q=2; a deterministic bounded grid for larger fields.
    if q == 2:
        sample = list(tensors)
        matrices = group
    else:
        sample = list(itertools.islice(tensors, 0, min(q**4, 256)))
        matrices = group[: min(len(group), 160)]
    for tensor in sample:
        polynomial = tensor_to_polynomial(tensor, q)
        for g in matrices:
            for scalar in range(1, q):
                lhs = tensor_to_polynomial(
                    scale_tensor(tensor_act(tensor, g, q), scalar, q), q
                )
                rhs = twisted_polynomial_act(polynomial, phi(g, scalar, q), q)
                assert lhs == rhs, (q, tensor, g, scalar, lhs, rhs)
                checked += 1
    return checked


def verify_delone_faddeev_finite_field(q: int) -> dict[str, object]:
    group = gl2(q)
    representatives = binary_cubic_representatives(q)
    orbits = {label: orbit(rep, group, q) for label, rep in representatives.items()}
    labels = list(orbits)
    for i, left in enumerate(labels):
        for right in labels[i + 1 :]:
            assert orbits[left].isdisjoint(orbits[right]), (q, left, right)
    union = set().union(*orbits.values())
    assert len(union) == q**4

    gl_size = (q**2 - 1) * (q**2 - q)
    automorphism_orders = {
        "zero_square_zero_algebra": gl_size,
        "triple_root_k_t_mod_t3": q * (q - 1),
        "double_plus_simple_k_times_dual_numbers": q - 1,
        "three_rational_roots_k3": 6,
        "linear_times_irreducible_quadratic": 2,
        "irreducible_cubic_field": 3,
    }
    for label, aut_order in automorphism_orders.items():
        assert len(orbits[label]) == gl_size // aut_order, (
            q,
            label,
            len(orbits[label]),
            gl_size // aut_order,
        )
    return {
        "field": f"F_{q}",
        "total_orbits": len(orbits),
        "covered_tensors": len(union),
        "orbit_sizes": {label: len(orbits[label]) for label in labels},
        "twisted_stabilizer_orders": automorphism_orders,
    }


def char3_formula(
    tensor: tuple[int, int, int, int],
    g: tuple[int, int, int, int],
    q: int = 3,
) -> tuple[int, int, int, int]:
    A, B, C, D = tensor
    a, b, c, d = g
    determinant = det(g, q)
    return (
        (a**3 * A + b**3 * D) % q,
        (a * a * c * A + determinant * (a * B - b * C) + b * b * d * D)
        % q,
        (a * c * c * A + determinant * (-c * B + d * C) + b * d * d * D)
        % q,
        (c**3 * A + d**3 * D) % q,
    )


def verify_char3() -> dict[str, object]:
    q = 3
    group = gl2(q)
    formula_checks = 0
    for tensor in itertools.product(range(q), repeat=4):
        for g in group:
            assert tensor_act(tensor, g, q) == char3_formula(tensor, g, q)
            formula_checks += 1

    representatives = {
        "zero": (0, 0, 0, 0),
        "Q_zero_nonzero_kernel": (0, 1, 0, 0),
        "Q_nonzero_B0_C0": (1, 0, 0, 0),
        "Q_nonzero_B1_C0": (1, 1, 0, 0),
        "Q_nonzero_C_square": (1, 0, 1, 0),
        "Q_nonzero_C_nonsquare": (1, 0, 2, 0),
    }
    orbits = {label: orbit(rep, group, q) for label, rep in representatives.items()}
    labels = list(orbits)
    for i, left in enumerate(labels):
        for right in labels[i + 1 :]:
            assert orbits[left].isdisjoint(orbits[right]), (left, right)
    union = set().union(*orbits.values())
    assert len(union) == q**4
    assert len(orbits) == 6

    # Check the residual Borel slice formula after A=1,D=0 and c=0:
    # (B,C) -> (t(B-uC), t^2 C), t=d/a and u=b/a.
    slice_checks = 0
    for B, C, a, b, d in itertools.product(range(q), repeat=5):
        if a == 0 or d == 0:
            continue
        g = (a, b, 0, d)
        transformed = char3_formula((1, B, C, 0), g, q)
        inverse_A = inv_mod(transformed[0], q)
        normalized = tuple(inverse_A * x % q for x in transformed)
        t = d * inv_mod(a, q) % q
        u = b * inv_mod(a, q) % q
        predicted = (1, t * (B - u * C) % q, t * t * C % q, 0)
        assert normalized == predicted
        slice_checks += 1

    return {
        "field": "F_3",
        "representation": "Gamma^3, not ordinary binary cubics",
        "formula_checks": formula_checks,
        "slice_checks": slice_checks,
        "total_orbits": len(orbits),
        "covered_tensors": len(union),
        "orbit_sizes": {label: len(orbits[label]) for label in labels},
    }


# F_9 = F_3[u]/(u^2+1), encoded as a+3b for a,b in {0,1,2}.
def f9_add(x: int, y: int) -> int:
    return ((x % 3 + y % 3) % 3) + 3 * (((x // 3) + (y // 3)) % 3)


def f9_neg(x: int) -> int:
    return ((-x % 3) % 3) + 3 * ((-(x // 3) % 3) % 3)


def f9_sub(x: int, y: int) -> int:
    return f9_add(x, f9_neg(y))


def f9_mul(x: int, y: int) -> int:
    a, b = x % 3, x // 3
    c, d = y % 3, y // 3
    return ((a * c + 2 * b * d) % 3) + 3 * ((a * d + b * c) % 3)


def f9_pow(x: int, exponent: int) -> int:
    answer = 1
    base = x
    while exponent:
        if exponent & 1:
            answer = f9_mul(answer, base)
        base = f9_mul(base, base)
        exponent >>= 1
    return answer


def f9_inv(x: int) -> int:
    assert x != 0
    return f9_pow(x, 7)


def f9_det(g: tuple[int, int, int, int]) -> int:
    a, b, c, d = g
    return f9_sub(f9_mul(a, d), f9_mul(b, c))


def f9_gl2() -> list[tuple[int, int, int, int]]:
    return [
        g
        for g in itertools.product(range(9), repeat=4)
        if f9_det(g) != 0
    ]


def f9_char3_formula(
    tensor: tuple[int, int, int, int],
    g: tuple[int, int, int, int],
) -> tuple[int, int, int, int]:
    A, B, C, D = tensor
    a, b, c, d = g
    determinant = f9_det(g)
    first = f9_add(f9_mul(f9_pow(a, 3), A), f9_mul(f9_pow(b, 3), D))
    second = f9_add(
        f9_add(
            f9_mul(f9_mul(a, a), f9_mul(c, A)),
            f9_mul(
                determinant,
                f9_sub(f9_mul(a, B), f9_mul(b, C)),
            ),
        ),
        f9_mul(f9_mul(b, b), f9_mul(d, D)),
    )
    third = f9_add(
        f9_add(
            f9_mul(a, f9_mul(c, f9_mul(c, A))),
            f9_mul(
                determinant,
                f9_add(f9_mul(f9_neg(c), B), f9_mul(d, C)),
            ),
        ),
        f9_mul(b, f9_mul(d, f9_mul(d, D))),
    )
    fourth = f9_add(f9_mul(f9_pow(c, 3), A), f9_mul(f9_pow(d, 3), D))
    return first, second, third, fourth


def f9_scale(
    tensor: tuple[int, int, int, int], scalar: int
) -> tuple[int, int, int, int]:
    return tuple(f9_mul(scalar, x) for x in tensor)


def f9_orbit(
    tensor: tuple[int, int, int, int],
    group: list[tuple[int, int, int, int]],
) -> set[tuple[int, int, int, int]]:
    return {
        f9_scale(f9_char3_formula(tensor, g), scalar)
        for g in group
        for scalar in range(1, 9)
    }


def verify_char3_f9() -> dict[str, object]:
    group = f9_gl2()
    assert len(group) == (9**2 - 1) * (9**2 - 9)
    squares = {f9_mul(x, x) for x in range(1, 9)}
    nonsquare = next(x for x in range(1, 9) if x not in squares)
    representatives = {
        "zero": (0, 0, 0, 0),
        "Q_zero_nonzero_kernel": (0, 1, 0, 0),
        "Q_nonzero_B0_C0": (1, 0, 0, 0),
        "Q_nonzero_B1_C0": (1, 1, 0, 0),
        "Q_nonzero_C_square": (1, 0, 1, 0),
        "Q_nonzero_C_nonsquare": (1, 0, nonsquare, 0),
    }
    orbits = {label: f9_orbit(rep, group) for label, rep in representatives.items()}
    labels = list(orbits)
    for i, left in enumerate(labels):
        for right in labels[i + 1 :]:
            assert orbits[left].isdisjoint(orbits[right]), (left, right)
    union = set().union(*orbits.values())
    assert len(union) == 9**4

    # Exhaustively verify the residual perfect-field slice formula over F_9.
    slice_checks = 0
    for B, C, a, b, d in itertools.product(range(9), repeat=5):
        if a == 0 or d == 0:
            continue
        transformed = f9_char3_formula((1, B, C, 0), (a, b, 0, d))
        normalized = f9_scale(transformed, f9_inv(transformed[0]))
        t = f9_mul(d, f9_inv(a))
        u = f9_mul(b, f9_inv(a))
        predicted = (
            1,
            f9_mul(t, f9_sub(B, f9_mul(u, C))),
            f9_mul(f9_mul(t, t), C),
            0,
        )
        assert normalized == predicted
        slice_checks += 1

    return {
        "field": "F_9=F_3[u]/(u^2+1)",
        "field_encoding": "a+3b represents a+b*u",
        "nonsquare_representative": nonsquare,
        "slice_checks": slice_checks,
        "total_orbits": len(orbits),
        "covered_tensors": len(union),
        "orbit_sizes": {label: len(orbits[label]) for label in labels},
    }


def build_certificate() -> dict[str, object]:
    phi_tensor_checks = {str(q): verify_phi_tensor(q) for q in (2, 3, 5)}
    phi_binary_checks = {str(q): verify_phi(q) for q in (2, 5, 7)}
    finite = {
        str(q): verify_delone_faddeev_finite_field(q) for q in (2, 5, 7)
    }
    char3 = verify_char3()
    char3_f9 = verify_char3_f9()
    return {
        "schema": "CodexAIGC.binary-cubic-boundary.certificate.v1",
        "action_convention": {
            "tensor_group": "G=GL2 x Gm acts by (g,s).T=s*g^(tensor 3)T",
            "all_characteristics_twisted_tensor_group": "GL2 acts on Gamma^3 by M.star_Gamma.T=det(M)^(-1)*M^(tensor 3)T",
            "quotient_homomorphism": "Phi(g,s)=s*det(g)*g",
            "kernel": "{(t I_2,t^(-3)):t nonzero}",
            "binary_cubic_identification": "only if char != 3, Gamma^3 -> Sym^3 identifies star_Gamma with M.star.f=det(M)^(-1)*Sym^3(M)f",
            "characteristic_3_boundary": "Gamma^3 -> Sym^3 is not an isomorphism; no ordinary-binary-cubic quotient identification is asserted",
        },
        "phi_tensor_identity_checks_all_characteristics": phi_tensor_checks,
        "phi_binary_cubic_identity_checks_char_not_3": phi_binary_checks,
        "finite_field_delone_faddeev": finite,
        "characteristic_3_divided_power": {
            "prime_field": char3,
            "quadratic_extension": char3_f9,
        },
        "proof_boundary": [
            "Finite-field enumeration is a regression check, not the proof over a general field.",
            "The Phi pullback is checked on Gamma^3 in characteristic 3; the binary-cubic identification is deliberately not used there.",
            "The characteristic-3 perfect-field normal forms use Frobenius surjectivity.",
            "No claim is made here for a uniform explicit orbit table over imperfect characteristic-3 fields.",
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
        help="compare the recomputed certificate with the frozen file",
    )
    args = parser.parse_args()

    data = build_certificate()
    payload = canonical_bytes(data)
    digest = hashlib.sha256(payload).hexdigest()
    if args.check_only:
        frozen = CERTIFICATE.read_bytes()
        assert frozen == payload, "frozen certificate differs from exact recomputation"
        print(f"PASS check-only sha256={digest} bytes={len(payload)}")
    else:
        CERTIFICATE.write_bytes(payload)
        print(f"PASS wrote {CERTIFICATE.name} sha256={digest} bytes={len(payload)}")


if __name__ == "__main__":
    main()
