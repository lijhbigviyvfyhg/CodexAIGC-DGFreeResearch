#!/usr/bin/env python3
"""Exact certificates for reducing arXiv:1805.02001v1, Section 4.

Convention.  If d(x_k)=sum_ij M^k_ij x_i x_j and (e1,e2) is the
dual basis, then e_i e_j=sum_k M^k_ij e_k.  A 2x2 matrix P below has
as its columns the new basis (x, theta), expressed in (e1,e2).

The script uses exact SymPy arithmetic.  It verifies associativity, every
discrete change of basis, the exceptional st=1 family, and the generic
family modulo its discriminant equations.  It writes a machine-readable
JSON certificate next to this file.
"""

from __future__ import annotations

import json
from pathlib import Path

import sympy as sp


ZERO = sp.Integer(0)
ONE = sp.Integer(1)


def table_from_matrices(m1: sp.Matrix, m2: sp.Matrix):
    """Return C[i][j] as a 2x1 column in the old basis."""
    return [[sp.Matrix([m1[i, j], m2[i, j]]) for j in range(2)] for i in range(2)]


def mul(c, u: sp.Matrix, v: sp.Matrix) -> sp.Matrix:
    out = sp.zeros(2, 1)
    for i in range(2):
        for j in range(2):
            out += u[i] * v[j] * c[i][j]
    return sp.simplify(out)


def change_table(c, p: sp.Matrix):
    """Multiplication in the basis whose old-coordinate columns are P."""
    pinv = sp.simplify(p.inv())
    return [
        [sp.simplify(pinv * mul(c, p[:, i], p[:, j])) for j in range(2)]
        for i in range(2)
    ]


def flatten(c):
    return sp.Matrix.hstack(c[0][0], c[0][1], c[1][0], c[1][1])


def table_equal(c, d) -> bool:
    return all(
        all(sp.simplify(c[i][j][k] - d[i][j][k]) == 0 for k in range(2))
        for i in range(2)
        for j in range(2)
    )


def assert_associative(c):
    basis = [sp.Matrix([1, 0]), sp.Matrix([0, 1])]
    for a in basis:
        for b in basis:
            for z in basis:
                defect = sp.simplify(mul(c, mul(c, a, b), z) - mul(c, a, mul(c, b, z)))
                assert defect == sp.zeros(2, 1), defect


def assert_isomorphism(c_source, c_target, f: sp.Matrix):
    """Verify F(ab)=F(a)F(b) on basis pairs."""
    assert sp.simplify(f.det()) != 0
    basis = [sp.Matrix([1, 0]), sp.Matrix([0, 1])]
    for a in basis:
        for b in basis:
            defect = sp.simplify(
                f * mul(c_source, a, b) - mul(c_target, f * a, f * b)
            )
            assert defect == sp.zeros(2, 1), defect


def annihilator_dimension(c, side: str) -> int:
    """Dimension over the fraction field, for a numeric table."""
    a, b = sp.symbols("a b")
    u = sp.Matrix([a, b])
    basis = [sp.Matrix([1, 0]), sp.Matrix([0, 1])]
    columns = []
    for v in basis:
        value = mul(c, u, v) if side == "left" else mul(c, v, u)
        columns.extend([sp.expand(value[0]), sp.expand(value[1])])
    coefficient_matrix = sp.Matrix(
        [[expr.coeff(a), expr.coeff(b)] for expr in columns]
    )
    return 2 - coefficient_matrix.rank()


def is_commutative(c) -> bool:
    return sp.simplify(c[0][1] - c[1][0]) == sp.zeros(2, 1)


def has_unit(c) -> bool:
    a, b = sp.symbols("a b")
    u = sp.Matrix([a, b])
    basis = [sp.Matrix([1, 0]), sp.Matrix([0, 1])]
    equations = []
    for v in basis:
        equations.extend(list(mul(c, u, v) - v))
        equations.extend(list(mul(c, v, u) - v))
    return bool(sp.solve(equations, [a, b], dict=True))


def serial_matrix(m: sp.Matrix):
    return [[str(sp.factor(m[i, j])) for j in range(m.cols)] for i in range(m.rows)]


def serial_table(c):
    labels = ["e1e1", "e1e2", "e2e1", "e2e2"]
    entries = [c[0][0], c[0][1], c[1][0], c[1][1]]
    return {
        label: {"e1": str(sp.factor(v[0])), "e2": str(sp.factor(v[1]))}
        for label, v in zip(labels, entries)
    }


def canonical_tables():
    z = sp.Matrix([0, 0])
    x = sp.Matrix([1, 0])
    th = sp.Matrix([0, 1])
    return {
        "d0": [[z, z], [z, z]],
        "d1": [[x, z], [z, th]],
        "d2": [[z, z], [z, th]],
        "d3": [[z, x], [z, th]],
        "d4": [[z, z], [x, th]],
        "d5": [[z, x], [x, th]],
        "d6": [[z, z], [z, x]],
    }


def reduce_mod_one_variable(expr, relation, variable, coefficient_symbols):
    """Reduce a rational expression modulo a monic/nonzero relation in one variable."""
    expr = sp.cancel(expr)
    numerator, _ = sp.fraction(expr)
    domain = sp.QQ.frac_field(*coefficient_symbols)
    remainder = sp.rem(
        sp.Poly(numerator, variable, domain=domain),
        sp.Poly(relation, variable, domain=domain),
    )
    return sp.simplify(remainder.as_expr())


def assert_table_mod(c, d, relation, variable, coefficient_symbols):
    for i in range(2):
        for j in range(2):
            for k in range(2):
                remainder = reduce_mod_one_variable(
                    c[i][j][k] - d[i][j][k],
                    relation,
                    variable,
                    coefficient_symbols,
                )
                assert remainder == 0, (i, j, k, remainder)


def main():
    q = sp.Rational
    m = {
        "B0": (sp.zeros(2), sp.zeros(2)),
        "B1": (sp.Matrix([[1, 0], [0, 0]]), sp.Matrix([[0, 0], [1, 0]])),
        "B2": (sp.Matrix([[1, 0], [0, 0]]), sp.Matrix([[0, 1], [0, 0]])),
        "B3": (sp.Matrix([[1, 0], [0, 0]]), sp.Matrix([[0, 1], [1, 0]])),
        "B4": (sp.Matrix([[1, 0], [0, 0]]), sp.Matrix([[0, 0], [0, 1]])),
        "B5": (sp.Matrix([[1, 0], [0, 0]]), sp.zeros(2)),
        "B6": (sp.Matrix([[0, 0], [0, 1]]), sp.zeros(2)),
        "B7": (sp.Matrix([[0, 1], [1, 1]]), sp.Matrix([[0, 0], [0, 1]])),
        "B8": (sp.Matrix([[0, 0], [0, 1]]), sp.Matrix([[0, 0], [0, 1]])),
        "B9": (sp.Matrix([[1, 1], [1, 0]]), sp.Matrix([[0, 0], [0, 1]])),
        "B10": (sp.Matrix([[1, 0], [0, q(-1, 4)]]), sp.Matrix([[0, 1], [1, 1]])),
        "B11": (sp.eye(2), sp.Matrix([[0, 1], [1, 0]])),
    }
    targets = {
        "B0": "d0",
        "B1": "d3",
        "B2": "d4",
        "B3": "d5",
        "B4": "d1",
        "B5": "d2",
        "B6": "d6",
        "B7": "d5",
        "B8": "d2",
        "B9": "d1",
        "B10": "d5",
        "B11": "d1",
    }
    # Columns are (x, theta) in the paper's dual basis (e1,e2).
    transformations = {
        "B0": sp.eye(2),
        "B1": sp.Matrix([[0, 1], [1, 0]]),
        "B2": sp.Matrix([[0, 1], [1, 0]]),
        "B3": sp.Matrix([[0, 1], [1, 0]]),
        "B4": sp.eye(2),
        "B5": sp.Matrix([[0, 1], [1, 0]]),
        "B6": sp.eye(2),
        "B7": sp.Matrix([[1, -1], [0, 1]]),
        "B8": sp.Matrix([[1, 1], [0, 1]]),
        "B9": sp.Matrix([[1, -1], [0, 1]]),
        "B10": sp.Matrix([[q(-1, 2), 1], [1, 0]]),
        "B11": sp.Matrix([[q(1, 2), q(1, 2)], [q(1, 2), q(-1, 2)]]),
    }
    canonical = canonical_tables()

    records = []
    discrete_tables = {}
    for name in [f"B{i}" for i in range(12)]:
        c = table_from_matrices(*m[name])
        discrete_tables[name] = c
        assert_associative(c)
        p = transformations[name]
        assert p.det() != 0
        changed = change_table(c, p)
        assert table_equal(changed, canonical[targets[name]]), (name, changed)
        records.append(
            {
                "paper_label": name,
                "M1": serial_matrix(m[name][0]),
                "M2": serial_matrix(m[name][1]),
                "dual_multiplication": serial_table(c),
                "bodin_orbit": targets[name],
                "basis_change_columns_x_theta": serial_matrix(p),
                "invariants": {
                    "dim_A2": int(flatten(c).rank()),
                    "dim_left_annihilator": annihilator_dimension(c, "left"),
                    "dim_right_annihilator": annihilator_dimension(c, "right"),
                    "commutative": is_commutative(c),
                    "unital": has_unit(c),
                },
            }
        )

    duplicate_pairs = [
        ("B7", "B3"),
        ("B10", "B3"),
        ("B9", "B4"),
        ("B11", "B4"),
        ("B8", "B5"),
    ]
    direct_isomorphisms = []
    for source, target in duplicate_pairs:
        f = sp.simplify(transformations[target] * transformations[source].inv())
        assert_isomorphism(discrete_tables[source], discrete_tables[target], f)
        direct_isomorphisms.append(
            {"source": source, "target": target, "matrix": serial_matrix(f)}
        )

    # The two-parameter family.
    s = sp.symbols("s", nonzero=True)
    t = sp.symbols("t")
    r = sp.symbols("r", nonzero=True)
    a = 1 + s - s * t
    family = table_from_matrices(
        sp.Matrix([[a, 1], [1, 1 / s]]),
        sp.Matrix([[s, 1], [1, t]]),
    )
    assert_associative(family)
    delta = sp.factor(s * (t - 1) ** 2 + 4)
    discriminant = sp.factor(s * delta)
    tau = sp.factor(2 + s - s * t)
    unit = sp.Matrix([1, -s]) / (1 - s * t)

    # st=1, s != -1: d2.
    family_st1 = [[sp.simplify(v.subs(t, 1 / s)) for v in row] for row in family]
    p_st1 = sp.Matrix([[1, s / (s + 1) ** 2], [-s, s / (s + 1) ** 2]])
    assert sp.simplify(p_st1.det() - s / (s + 1)) == 0
    assert table_equal(change_table(family_st1, p_st1), canonical["d2"])

    # (s,t)=(-1,-1): d6.
    family_minus = [[sp.simplify(v.subs({s: -1, t: -1})) for v in row] for row in family]
    p_minus = sp.Matrix([[-1, 1], [-1, 0]])
    assert p_minus.det() == 1
    assert table_equal(change_table(family_minus, p_minus), canonical["d6"])

    # st != 1 and delta=0: d5.  x=e1-(tau/2)u, theta=u.
    e1 = sp.Matrix([1, 0])
    p_double = sp.Matrix.hstack(sp.simplify(e1 - tau * unit / 2), unit)
    assert sp.simplify(p_double.det() - s / (s * t - 1)) == 0
    changed_double = change_table(family, p_double)
    assert_table_mod(changed_double, canonical["d5"], delta, t, [s])

    # st != 1 and delta != 0: d1 after adjoining r with r^2=discriminant.
    lam_plus = (tau + r) / 2
    lam_minus = (tau - r) / 2
    p_plus = sp.simplify((e1 - lam_minus * unit) / r)
    p_minus_idem = sp.simplify((lam_plus * unit - e1) / r)
    p_split = sp.Matrix.hstack(p_plus, p_minus_idem)
    assert sp.simplify(p_split.det() - s / (r * (s * t - 1))) == 0
    changed_split = change_table(family, p_split)
    assert_table_mod(changed_split, canonical["d1"], r**2 - discriminant, r, [s, t])

    out = {
        "convention": "d(x_k)=sum_ij M^k_ij x_i x_j; e_i e_j=sum_k M^k_ij e_k; P columns are (x,theta) in (e1,e2)",
        "field_scope": {
            "paper": "algebraically closed, characteristic 0",
            "bodin": "complex numbers",
            "certificate": "exact rational identities; the generic split case adjoins sqrt(discriminant)",
        },
        "canonical_bodin_tables": {name: serial_table(c) for name, c in canonical.items()},
        "discrete_representatives": records,
        "duplicate_groups": {
            "d1": ["B4", "B9", "B11"],
            "d2": ["B5", "B8"],
            "d3": ["B1"],
            "d4": ["B2"],
            "d5": ["B3", "B7", "B10"],
            "d6": ["B6"],
            "d0": ["B0"],
        },
        "direct_duplicate_isomorphisms": direct_isomorphisms,
        "parameter_family": {
            "dual_multiplication": serial_table(family),
            "unit_when_st_ne_1": [str(sp.factor(v)) for v in unit],
            "tau_L_e1": str(tau),
            "det_L_e1": str(1 - s * t),
            "discriminant": str(discriminant),
            "reduced_discriminant_delta": str(delta),
            "strata": [
                {"condition": "s*t=1 and s!=-1", "orbit": "d2", "basis_change": serial_matrix(p_st1), "basis_determinant": str(sp.factor(p_st1.det()))},
                {"condition": "s=t=-1", "orbit": "d6", "basis_change": serial_matrix(p_minus), "basis_determinant": str(p_minus.det())},
                {"condition": "s*t!=1 and delta=0", "orbit": "d5", "basis_change": serial_matrix(p_double), "basis_determinant": str(sp.factor(p_double.det()))},
                {
                    "condition": "s*t!=1 and delta!=0",
                    "orbit": "d1",
                    "basis_change_over_r2_equals_discriminant": serial_matrix(p_split),
                    "basis_determinant": str(sp.factor(p_split.det())),
                },
            ],
        },
        "checks": {
            "discrete_associativity": 12,
            "discrete_GL2_reductions": 12,
            "direct_duplicate_isomorphisms": len(direct_isomorphisms),
            "family_associativity": True,
            "family_strata_symbolically_verified": 4,
        },
    }
    output = Path(__file__).with_name("CodexAIGC.section4_reduction.json")
    output.write_text(json.dumps(out, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(out["checks"], indent=2))
    print(f"wrote {output}")


if __name__ == "__main__":
    main()
