#!/usr/bin/env python3
"""Exact Burnside formula for diagonal binary third-order tensors.

For a two-dimensional vector space U over F_q this script counts the orbits,
including zero, of U^{tensor 3} under GL(U) x F_q^times.  It uses only the
four rational conjugacy types in GL_2(F_q); it never enumerates q^8 tensors.
All arithmetic is exact integer/rational arithmetic.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path
from typing import Dict, List


ROOT = Path(__file__).resolve().parent
DATA_PATH = ROOT / "CodexAIGC.zero_block_burnside.json"
REPORT_PATH = ROOT / "CodexAIGC.zero_block_burnside_theorem.zh-CN.md"
MANIFEST_PATH = ROOT / "CodexAIGC.manifest.json"
VERIFY_PATH = ROOT / "CodexAIGC.verify_zero_block_direct.py"
NONZERO_VERIFY_PATH = ROOT / "CodexAIGC.verify_nonzero_blocks_universal.py"
DEFAULT_Q = (2, 3, 4, 5, 7, 8, 9, 11, 13)


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    divisor = 3
    while divisor * divisor <= n:
        if n % divisor == 0:
            return False
        divisor += 2
    return True


def prime_power_characteristic(q: int) -> int:
    """Return p when q=p^f; reject integers which are not prime powers."""

    if q < 2:
        raise ValueError("a finite field order must be at least 2")
    if is_prime(q):
        return q
    for p in range(2, int(q**0.5) + 1):
        if q % p or not is_prime(p):
            continue
        residue = q
        while residue % p == 0:
            residue //= p
        if residue == 1:
            return p
        raise ValueError(f"{q} is not a prime power")
    raise ValueError(f"{q} is not a prime power")


def final_polynomial(q: int, characteristic: int) -> int:
    if characteristic == 2:
        return q**4 + q**3 + 4 * q**2 + 3 * q + 6
    if characteristic == 3:
        return q**4 + q**3 + 4 * q**2 + 4 * q + 6
    return q**4 + q**3 + 4 * q**2 + 4 * q + 7


def final_branch(characteristic: int) -> str:
    if characteristic == 2:
        return "char_2__q4+q3+4q2+3q+6"
    if characteristic == 3:
        return "char_3__q4+q3+4q2+4q+6"
    return "char_not_2_or_3__q4+q3+4q2+4q+7"


def class_sum_record(q: int) -> Dict[str, object]:
    p = prime_power_characteristic(q)
    gl_order = q * (q - 1) ** 2 * (q + 1)
    acting_order = gl_order * (q - 1)
    histogram: Counter[int] = Counter()

    # Scalar matrices aI.
    scalar_classes = q - 1
    scalar_class_size = 1
    scalar_elements = scalar_classes
    histogram[8] += scalar_elements
    histogram[0] += scalar_elements * (q - 2)
    scalar_sum = scalar_elements * (q**8 + q - 2)

    # Nonsemisimple matrices aJ_2(1).  The fixed dimension of J_2(1)^tensor3
    # is 4 in characteristic 2 and 3 in every odd characteristic.
    jordan_classes = q - 1
    jordan_class_size = q**2 - 1
    jordan_elements = jordan_classes * jordan_class_size
    kappa = 4 if p == 2 else 3
    histogram[kappa] += jordan_elements
    histogram[0] += jordan_elements * (q - 2)
    jordan_sum = jordan_elements * (q**kappa + q - 2)

    # Split semisimple matrices with distinct eigenvalues a, ar.  Ordered
    # (a,r) parametrizations count each conjugacy class twice.
    split_class_size = q * (q + 1)
    ratio_order_2_count = 1 if q % 2 else 0
    ratio_order_3_count = 2 if (q - 1) % 3 == 0 else 0
    ratio_generic_count = q - 2 - ratio_order_2_count - ratio_order_3_count
    assert ratio_generic_count >= 0

    split_order_2_classes = (q - 1) * ratio_order_2_count // 2
    split_order_3_classes = (q - 1) * ratio_order_3_count // 2
    split_generic_classes = (q - 1) * ratio_generic_count // 2
    split_order_2_elements = split_order_2_classes * split_class_size
    split_order_3_elements = split_order_3_classes * split_class_size
    split_generic_elements = split_generic_classes * split_class_size

    histogram[4] += 2 * split_order_2_elements
    histogram[0] += (q - 3) * split_order_2_elements
    histogram[2] += split_order_3_elements
    histogram[3] += 2 * split_order_3_elements
    histogram[0] += (q - 4) * split_order_3_elements
    histogram[1] += 2 * split_generic_elements
    histogram[3] += 2 * split_generic_elements
    histogram[0] += (q - 5) * split_generic_elements

    f_order_2 = 2 * q**4 + q - 3
    f_order_3 = 2 * q**3 + q**2 + q - 4
    f_generic = 2 * q**3 + 3 * q - 5
    split_sum = (
        split_order_2_elements * f_order_2
        + split_order_3_elements * f_order_3
        + split_generic_elements * f_generic
    )

    # Irreducible semisimple classes.  The eigenvalue ratio lies in the
    # norm-one group of order q+1.  Exactly q-1 classes are special when
    # that ratio has order 3, i.e. when 3 divides q+1.
    irreducible_classes = q * (q - 1) // 2
    irreducible_special_classes = q - 1 if (q + 1) % 3 == 0 else 0
    irreducible_generic_classes = irreducible_classes - irreducible_special_classes
    irreducible_class_size = q * (q - 1)
    irreducible_special_elements = irreducible_special_classes * irreducible_class_size
    irreducible_generic_elements = irreducible_generic_classes * irreducible_class_size
    histogram[2] += irreducible_special_elements
    histogram[0] += (q - 2) * irreducible_special_elements
    histogram[0] += (q - 1) * irreducible_generic_elements
    irreducible_sum = (
        irreducible_special_elements * (q**2 + q - 2)
        + irreducible_generic_elements * (q - 1)
    )

    fixed_sum = scalar_sum + jordan_sum + split_sum + irreducible_sum
    orbit_count, remainder = divmod(fixed_sum, acting_order)
    assert remainder == 0
    assert orbit_count == final_polynomial(q, p)
    assert sum(histogram.values()) == acting_order
    assert sum(count * q**nullity for nullity, count in histogram.items()) == fixed_sum

    total_classes = scalar_classes + jordan_classes + (
        split_order_2_classes + split_order_3_classes + split_generic_classes
    ) + irreducible_classes
    total_elements = scalar_elements + jordan_elements + (
        split_order_2_elements + split_order_3_elements + split_generic_elements
    ) + irreducible_special_elements + irreducible_generic_elements
    assert total_classes == q**2 - 1
    assert total_elements == gl_order

    return {
        "q": q,
        "characteristic": p,
        "q_mod_6": q % 6,
        "formula_branch": final_branch(p),
        "GL2_order": gl_order,
        "acting_group_order": acting_order,
        "GL2_conjugacy_class_count": total_classes,
        "Burnside_fixed_point_sum": fixed_sum,
        "orbit_count_including_zero": orbit_count,
        "nonzero_projective_orbit_count": orbit_count - 1,
        "fixed_kernel_nullity_histogram": {
            str(key): histogram[key] for key in sorted(histogram) if histogram[key]
        },
        "contribution_fixed_point_sums": {
            "scalar": scalar_sum,
            "jordan": jordan_sum,
            "split_semisimple": split_sum,
            "irreducible_semisimple": irreducible_sum,
        },
        "conjugacy_type_data": {
            "scalar": {
                "class_count": scalar_classes,
                "class_size": scalar_class_size,
                "lambda_sum_per_element": q**8 + q - 2,
            },
            "jordan": {
                "class_count": jordan_classes,
                "class_size": jordan_class_size,
                "tensor_cube_fixed_dimension": kappa,
                "lambda_sum_per_element": q**kappa + q - 2,
            },
            "split_semisimple": {
                "class_size": split_class_size,
                "ratio_order_2": {
                    "ratio_count": ratio_order_2_count,
                    "class_count": split_order_2_classes,
                    "element_count": split_order_2_elements,
                    "lambda_sum_per_element": f_order_2,
                },
                "ratio_order_3": {
                    "ratio_count": ratio_order_3_count,
                    "class_count": split_order_3_classes,
                    "element_count": split_order_3_elements,
                    "lambda_sum_per_element": f_order_3,
                },
                "ratio_order_greater_than_3": {
                    "ratio_count": ratio_generic_count,
                    "class_count": split_generic_classes,
                    "element_count": split_generic_elements,
                    "lambda_sum_per_element": f_generic,
                },
            },
            "irreducible_semisimple": {
                "class_size": irreducible_class_size,
                "total_class_count": irreducible_classes,
                "order_3_ratio_class_count": irreducible_special_classes,
                "generic_class_count": irreducible_generic_classes,
                "special_lambda_sum_per_element": q**2 + q - 2,
                "generic_lambda_sum_per_element": q - 1,
            },
        },
    }


def formal_fixed_sum(q: int, kappa: int, ratio2: int, ratio3: int, irreducible_special: int) -> Fraction:
    """Class-sum polynomial evaluated with a prescribed formal branch."""

    qf = Fraction(q)
    scalar = (qf - 1) * (qf**8 + qf - 2)
    jordan = (qf - 1) * (qf**2 - 1) * (qf**kappa + qf - 2)
    f2 = 2 * qf**4 + qf - 3
    f3 = 2 * qf**3 + qf**2 + qf - 4
    fg = 2 * qf**3 + 3 * qf - 5
    split = qf * (qf + 1) * (qf - 1) / 2 * (
        ratio2 * f2 + ratio3 * f3 + (qf - 2 - ratio2 - ratio3) * fg
    )
    total_irreducible_classes = qf * (qf - 1) / 2
    special = Fraction(irreducible_special)
    irreducible = qf * (qf - 1) * (
        special * (qf**2 + qf - 2)
        + (total_irreducible_classes - special) * (qf - 1)
    )
    return scalar + jordan + split + irreducible


def symbolic_identity_certificate() -> Dict[str, object]:
    """Certify all formal branch simplifications by exact interpolation.

    Both sides have degree at most 9.  Equality at ten distinct integer
    points therefore proves the polynomial identity in Q[q].
    """

    branches = [
        ("char2_q_mod3_1", 4, 0, 2, lambda q: 0, lambda q: q**4 + q**3 + 4*q**2 + 3*q + 6),
        ("char2_q_mod3_2", 4, 0, 0, lambda q: q - 1, lambda q: q**4 + q**3 + 4*q**2 + 3*q + 6),
        ("odd_q_mod3_0", 3, 1, 0, lambda q: 0, lambda q: q**4 + q**3 + 4*q**2 + 4*q + 6),
        ("odd_q_mod3_1", 3, 1, 2, lambda q: 0, lambda q: q**4 + q**3 + 4*q**2 + 4*q + 7),
        ("odd_q_mod3_2", 3, 1, 0, lambda q: q - 1, lambda q: q**4 + q**3 + 4*q**2 + 4*q + 7),
    ]
    points = list(range(2, 12))
    records: List[Dict[str, object]] = []
    for name, kappa, ratio2, ratio3, special_fn, polynomial_fn in branches:
        for q in points:
            denominator = Fraction(q * (q - 1) ** 3 * (q + 1))
            left = formal_fixed_sum(q, kappa, ratio2, ratio3, special_fn(q))
            right = denominator * polynomial_fn(q)
            assert left == right, (name, q, left, right)
        records.append({
            "branch": name,
            "degree_bound": 9,
            "distinct_exact_evaluation_points": points,
            "identity_verified": True,
        })
    return {
        "method": "degree <= 9 polynomial identity checked at 10 distinct rational-integer points",
        "branches": records,
    }


def universal_smith_certificate() -> List[Dict[str, object]]:
    """Frozen integral bar ranks; the independent verifier recomputes SNF."""

    zero = [0, 0]
    epsilon = [1, 0]
    tables = {
        "B1": [(zero, zero, 2, 5, 1), (zero, epsilon, 3, 5, 0), (epsilon, zero, 3, 5, 0), (epsilon, epsilon, 2, 6, 0)],
        "B2": [(zero, zero, 2, 5, 1)],
        "B3": [(zero, zero, 2, 6, 0), (zero, epsilon, 3, 5, 0), (epsilon, zero, 4, 4, 0), (epsilon, epsilon, 2, 6, 0)],
        "B4": [(zero, zero, 2, 6, 0), (zero, epsilon, 4, 4, 0), (epsilon, zero, 3, 5, 0), (epsilon, epsilon, 2, 6, 0)],
        "B5": [(zero, zero, 2, 6, 0), (zero, epsilon, 3, 5, 0), (epsilon, zero, 3, 5, 0), (epsilon, epsilon, 2, 5, 1)],
    }
    output = []
    for block, rows in tables.items():
        for left, right, rank2, rank3, hh3 in rows:
            output.append({
                "block": block,
                "left_character": left,
                "right_character": right,
                "rank_delta2": rank2,
                "rank_delta3": rank3,
                "HH3_dimension_every_field": hh3,
                "all_nonzero_Smith_factors_are_1": True,
            })
    return output


def universal_nonzero_blocks() -> List[Dict[str, object]]:
    return [
        {
            "block": "B1_idempotent_plus_annihilator",
            "multiplication": "e^2=e; ef=fe=f^2=0",
            "characters": ["0", "epsilon(e)=1, epsilon(f)=0"],
            "Aut_order_over_Fq": "q-1",
            "ordered_character_pair_orbits": 4,
            "nonzero_HH3_pair_orbits": ["(0,0), dimension 1"],
            "minimal_DG_contribution": 5,
        },
        {
            "block": "B2_nilpotent_square",
            "multiplication": "f^2=e; all other products zero",
            "characters": ["0"],
            "Aut_order_over_Fq": "q(q-1)",
            "ordered_character_pair_orbits": 1,
            "nonzero_HH3_pair_orbits": ["(0,0), dimension 1"],
            "minimal_DG_contribution": 2,
        },
        {
            "block": "B3_left_unital",
            "multiplication": "e^2=e, ef=f; fe=f^2=0",
            "characters": ["0", "epsilon"],
            "Aut_order_over_Fq": "q(q-1)",
            "ordered_character_pair_orbits": 4,
            "nonzero_HH3_pair_orbits": [],
            "minimal_DG_contribution": 4,
        },
        {
            "block": "B4_right_unital",
            "multiplication": "e^2=e, fe=f; ef=f^2=0",
            "characters": ["0", "epsilon"],
            "Aut_order_over_Fq": "q(q-1)",
            "ordered_character_pair_orbits": 4,
            "nonzero_HH3_pair_orbits": [],
            "minimal_DG_contribution": 4,
        },
        {
            "block": "B5_dual_numbers",
            "multiplication": "e=1, f^2=0",
            "characters": ["0", "epsilon"],
            "Aut_order_over_Fq": "q-1",
            "ordered_character_pair_orbits": 4,
            "nonzero_HH3_pair_orbits": ["(epsilon,epsilon), dimension 1"],
            "minimal_DG_contribution": 5,
        },
        {
            "block": "B6_split_etale",
            "multiplication": "F_q x F_q",
            "characters": ["0", "pi_1", "pi_2"],
            "Aut_order_over_Fq": "2",
            "ordered_character_pair_orbits": 5,
            "nonzero_HH3_pair_orbits": [],
            "minimal_DG_contribution": 5,
        },
        {
            "block": "B7_quadratic_field",
            "multiplication": "F_(q^2) as a two-dimensional F_q-algebra",
            "characters": ["0"],
            "Aut_order_over_Fq": "2",
            "ordered_character_pair_orbits": 1,
            "nonzero_HH3_pair_orbits": [],
            "minimal_DG_contribution": 1,
        },
    ]


def expected_finite_field_audit(q: int) -> Dict[str, object]:
    models = {
        4: {"p": 2, "degree": 2, "modulus_low_to_high": [1, 1, 1]},
        8: {"p": 2, "degree": 3, "modulus_low_to_high": [1, 1, 0, 1]},
        9: {"p": 3, "degree": 2, "modulus_low_to_high": [1, 0, 1]},
        11: {"p": 11, "degree": 1, "modulus_low_to_high": [0, 1]},
        13: {"p": 13, "degree": 1, "modulus_low_to_high": [0, 1]},
    }
    block_specs = [
        ("B1_idempotent_plus_annihilator", 2, q - 1, 4, [1, 0, 0, 0], 5),
        ("B2_nilpotent_square", 1, q * (q - 1), 1, [1], 2),
        ("B3_left_unital", 2, q * (q - 1), 4, [0, 0, 0, 0], 4),
        ("B4_right_unital", 2, q * (q - 1), 4, [0, 0, 0, 0], 4),
        ("B5_dual_numbers", 2, q - 1, 4, [0, 0, 0, 1], 5),
        ("B6_split_etale", 3, 2, 5, [0, 0, 0, 0, 0], 5),
        ("B7_quadratic_field", 1, 2, 1, [0], 1),
    ]
    blocks = [
        {
            "block": block,
            "character_count": character_count,
            "Aut_order": aut_order,
            "ordered_character_pair_orbit_count": pair_orbits,
            "HH3_dimensions_by_pair_orbit": hh_dimensions,
            "minimal_DG_contribution": contribution,
        }
        for block, character_count, aut_order, pair_orbits, hh_dimensions, contribution in block_specs
    ]
    contributions = [block["minimal_DG_contribution"] for block in blocks]
    return {
        "q": q,
        "field_model": models[q],
        "blocks": blocks,
        "nonzero_block_contributions": contributions,
        "nonzero_block_total": sum(contributions),
    }


def full_count_record(q: int) -> Dict[str, object]:
    p = prime_power_characteristic(q)
    zero = final_polynomial(q, p)
    return {
        "q": q,
        "characteristic": p,
        "zero_block": zero,
        "seven_nonzero_blocks": 26,
        "minimal_DG_classes": zero + 26,
        "nonminimal_DG_classes": 2,
        "all_strict_DG_classes": zero + 28,
    }


def build_data() -> Dict[str, object]:
    values = [class_sum_record(q) for q in DEFAULT_Q]
    lookup = {item["q"]: item["orbit_count_including_zero"] for item in values}
    assert {q: lookup[q] for q in (2, 3, 5, 7)} == {2: 52, 3: 162, 5: 877, 7: 2975}
    assert lookup[11] == 16507 and lookup[13] == 31493
    return {
        "schema_version": "1.0.0",
        "object": {
            "field": "F_q, q any prime power",
            "space": "U^tensor3 with dim(U)=2",
            "group": "GL(U) x F_q^times",
            "action": "(g,c).tau = c * g^tensor3(tau); replacing c by c^-1 gives the same orbit relation",
            "zero_tensor_included": True,
            "DG_zero_block": "dx=dy=0, dz=tau; z-translations act trivially, so strict DG classes equal these tensor orbits",
        },
        "theorem": {
            "PORC_modulus": 6,
            "q_mod_6_2_or_4__characteristic_2": "q^4+q^3+4q^2+3q+6",
            "q_mod_6_3__characteristic_3": "q^4+q^3+4q^2+4q+6",
            "q_mod_6_1_or_5__characteristic_not_2_or_3": "q^4+q^3+4q^2+4q+7",
            "counts_zero": True,
            "nonzero_projective_count": "the displayed polynomial minus 1",
        },
        "burnside_class_sum_formula": {
            "denominator": "|GL2(F_q)|*(q-1)=q*(q-1)^3*(q+1)",
            "scalar": "(q-1)*(q^8+q-2)",
            "jordan": "(q-1)*(q^2-1)*(q^kappa+q-2), kappa=4 in char 2 and 3 otherwise",
            "split": "q*(q+1)*(q-1)/2 * [n2*F2+n3*F3+(q-2-n2-n3)*Fg]",
            "split_parameters": {
                "n2": "1 if 2|(q-1), else 0",
                "n3": "2 if 3|(q-1), else 0",
                "F2": "2q^4+q-3",
                "F3": "2q^3+q^2+q-4",
                "Fg": "2q^3+3q-5",
            },
            "irreducible": "q*(q-1)*[C3*(q^2+q-2)+(q*(q-1)/2-C3)*(q-1)]",
            "irreducible_parameter": "C3=q-1 if 3|(q+1), else 0",
        },
        "symbolic_simplification_certificate": symbolic_identity_certificate(),
        "values": values,
        "requested_values": {
            "q2": lookup[2],
            "q3": lookup[3],
            "q5": lookup[5],
            "q7": lookup[7],
            "q11": lookup[11],
            "q13": lookup[13],
        },
        "full_classification": {
            "theorem": {
                "nonzero_algebra_blocks_over_every_finite_field": 7,
                "nonzero_block_contributions": [5, 2, 4, 4, 5, 5, 1],
                "nonzero_block_total": 26,
                "nonminimal_classes_over_every_field": 2,
                "minimal_classes": "N(q)+26",
                "all_strict_DG_classes": "N(q)+28",
                "char_2_all_classes": "q^4+q^3+4q^2+3q+34",
                "char_3_all_classes": "q^4+q^3+4q^2+4q+34",
                "char_not_2_or_3_all_classes": "q^4+q^3+4q^2+4q+35",
            },
            "two_dimensional_algebra_classification_scope": "over every finite field: zero plus four nonunital/non-two-sided-unital forms and three unital quadratic forms (dual, split etale, quadratic field)",
            "universal_nonzero_blocks": universal_nonzero_blocks(),
            "universal_bar_Smith_certificate": universal_smith_certificate(),
            "finite_field_audits": [expected_finite_field_audit(q) for q in (4, 8, 9, 11, 13)],
            "counts": [full_count_record(q) for q in DEFAULT_Q],
            "proof_boundary": {
                "minimal_structure_quotient": "uses the frozen general-field theorem (B,chi_L,chi_R,[tau])/(Aut(B) x F_q^times)",
                "nonminimal_completeness": "uses the frozen general-field rank-one theorem giving exactly two classes",
                "nonzero_block_HH3": "integral Smith normal forms have only unit nonzero invariant factors, so no characteristic rank drop",
                "separable_blocks": "external unitizations of F_q x F_q and F_(q^2) are separable, so HH^n=0 for n>0 and every bimodule",
            },
        },
        "scope_and_boundary": {
            "closed_formula_scope": "all finite fields F_q, q a prime power",
            "tensor_enumeration_used": False,
            "main_algorithm": "four GL2 rational conjugacy types plus exact Burnside fixed-space dimensions",
            "independent_check": "one script scans every (g,c) for prime q=2,3,5,7,11,13 and row-reduces the explicit 8x8 tensor-cube matrix; a second recomputes integral Smith forms and genuine GF(4),GF(8),GF(9),GF(11),GF(13) block data",
            "independent_extension_field_scan": "implemented for nonzero blocks over GF(4), GF(8), GF(9); zero-block extension-field counts use the all-finite-field conjugacy-class proof",
        },
    }


def markdown_report(data: Dict[str, object]) -> str:
    requested = data["requested_values"]
    full_counts = {row["q"]: row for row in data["full_classification"]["counts"]}
    lines = [
        "# `(1,1,2)` 分类：零块 Burnside 与一般有限域闭式",
        "",
        "## 定义",
        "",
        "令 `U` 是二维 `F_q`-向量空间，`W=U^tensor3`。群",
        "",
        "```text",
        "G_q = GL(U) x F_q^times",
        "(g,c) . tau = c g^tensor3(tau)",
        "```",
        "",
        "对 `W` 作用；把 `c` 换成 `c^-1` 不改变轨道关系。下文轨道数包含零张量。非零轨道等价于 `GL(U)` 在 `P(W)` 上的轨道，因此只需把总数减一即可得到射影轨道数。",
        "",
        "在 `(1,1,2)` DG 分类的零乘法块中，`dx=dy=0, dz=tau`。此时 `z -> z+h` 不改变 `tau`，所以这里的张量轨道正是该块的严格 DG 同构类。",
        "",
        "## 定理（精确 PORC 公式）",
        "",
        "对任意素数幂 `q`，含零轨道数 `N(q)` 为",
        "",
        "```text",
        "char(F_q)=2:      N(q)=q^4+q^3+4q^2+3q+6;",
        "char(F_q)=3:      N(q)=q^4+q^3+4q^2+4q+6;",
        "char(F_q) != 2,3: N(q)=q^4+q^3+4q^2+4q+7.",
        "```",
        "",
        "对有限域阶而言，这就是模 `6` 的 PORC 表达：余数 `2,4`、`3`、`1,5` 分别对应以上三行。",
        "",
        "核对与新数据：",
        "",
        f"| q | 2 | 3 | 5 | 7 | 11 | 13 |",
        "|---:|---:|---:|---:|---:|---:|---:|",
        f"| N(q) | {requested['q2']} | {requested['q3']} | {requested['q5']} | {requested['q7']} | {requested['q11']} | {requested['q13']} |",
        "",
        "因此新计算为 `N(11)=16507`、`N(13)=31493`；全过程没有遍历 `q^8` 个张量。",
        "",
        "## 推论：整个 `(1,1,2)` 严格 DG 分类的闭式",
        "",
        "在已经冻结的一般域结构商定理下，七个非零二维代数块在**每个**有限域上的贡献恒为",
        "",
        "```text",
        "5, 2, 4, 4, 5, 5, 1;  sum=26.",
        "```",
        "",
        "一般域 rank-one 定理另给恰好两个 nonminimal 类。因此",
        "",
        "```text",
        "minimal classes = N(q)+26,",
        "all strict DG classes = N(q)+28.",
        "```",
        "",
        "也就是总类数",
        "",
        "```text",
        "char(F_q)=2:      q^4+q^3+4q^2+3q+34;",
        "char(F_q)=3:      q^4+q^3+4q^2+4q+34;",
        "char(F_q) != 2,3: q^4+q^3+4q^2+4q+35.",
        "```",
        "",
        "扩域和新增素域的数值审计为：",
        "",
        "| q | 零块 N(q) | 非零块 | minimal | nonminimal | 总类数 |",
        "|---:|---:|---:|---:|---:|---:|",
        *[
            f"| {q} | {full_counts[q]['zero_block']} | 26 | {full_counts[q]['minimal_DG_classes']} | 2 | {full_counts[q]['all_strict_DG_classes']} |"
            for q in (4, 8, 9, 11, 13)
        ],
        "",
        "### 为什么非零块恒为 26",
        "",
        "任意有限域上的二维结合代数恰有八类。零乘法之外，四个非两侧有幺正规形与三个有幺二次正规形如下：",
        "",
        "| 块 | 正规形 | characters | `Aut` 阶 | `HH^3` 非零 pair | 贡献 |",
        "|---|---|---:|---:|---|---:|",
        "| B1 | `e^2=e`，其余零 | 2 | `q-1` | `(0,0)`, dim 1 | **5** |",
        "| B2 | `f^2=e`，其余零 | 1 | `q(q-1)` | `(0,0)`, dim 1 | **2** |",
        "| B3 | `e^2=e, ef=f` | 2 | `q(q-1)` | 无 | **4** |",
        "| B4 | `e^2=e, fe=f` | 2 | `q(q-1)` | 无 | **4** |",
        "| B5 | dual numbers | 2 | `q-1` | `(epsilon,epsilon)`, dim 1 | **5** |",
        "| B6 | `F_q x F_q` | 3 | `2` | 无 | **5** |",
        "| B7 | `F_(q^2)` | 1 | `2` | 无 | **1** |",
        "",
        "二维代数列表可直接证明：若有左单位或右单位但无双侧单位，结合律分别化到 B3、B4；若有非零幂等元但无单侧单位，化到 B1。若无非零幂等元，则每个元素都幂零——否则有限的单生成乘法半群含非零幂等元；有限维 nil 代数包含于 unitization 的 Jacobson radical，因而整体幂零。二维非零情形于是有 `A^2=F_q e, A A^2=A^2 A=0`，化到 B2。双侧有幺时，二维代数由一个元素生成，故是二次交换代数；有限域完美，二次多项式只有重根、分裂互异根、不可约三型，即 B5、B6、B7。再加零代数正好八类。",
        "",
        "对 B1--B5，整数 bar 矩阵 `delta_2,delta_3` 的 Smith 标准形中每个非零因子都是 `1`，所以任何特征都不发生秩下降。JSON 保存全部 17 个 ordered character pair 的秩证书；只有表中三处 `HH^3` 为一维。总体 `F_q^times` 标度使每个一维 `HH^3` 只有零/非零两轨道。B6、B7 是 separable 代数，其 external unitization 仍 separable，故任意双模系数的正次 Hochschild 上同调为零；B6 的三个 characters 在交换两因子的自同构下给五个有序 pair 轨道，B7 只有零 character。",
        "",
        "特征二时不能用 `f^2=e` 表示 split quadratic block（它会退化）；独立扩域程序改用 `f^2=f` 表示 `F_q x F_q`，并用 `f^2+f+a=0, Tr(a)=1` 表示二次域。它在 `GF(4),GF(8),GF(9)` 上真正枚举了 characters、Aut、bar ranks 与 pair 轨道，仍得到同一贡献序列。F2 旧包中最后两个块的编号交换，正是正规形顺序问题，而非贡献变化。",
        "",
        "## 共轭型 Burnside 求和",
        "",
        "Burnside 分母为",
        "",
        "```text",
        "|G_q| = |GL2(F_q)|(q-1) = q(q-1)^3(q+1).",
        "```",
        "",
        "对每个 `g` 与 `c`，固定点数是 `q^nu`，其中 `nu=dim ker(c g^tensor3-I)`。`GL2(F_q)` 的四种有理共轭型给出：",
        "",
        "| 类型 | 共轭类数 | 每类大小 |",
        "|---|---:|---:|",
        "| 标量 `aI` | `q-1` | `1` |",
        "| Jordan `aJ_2(1)` | `q-1` | `q^2-1` |",
        "| 分裂半单、两特征值不同 | `(q-1)(q-2)/2` | `q(q+1)` |",
        "| 不可约二次半单 | `q(q-1)/2` | `q(q-1)` |",
        "",
        "类数之和为 `q^2-1`，元素数之和为 `|GL2(F_q)|`。各型的标量固定点和如下。",
        "",
        "1. **标量型 `aI`。** 共 `q-1` 个元素；恰有一个 `c` 给出 `nu=8`，贡献 `(q-1)(q^8+q-2)`。",
        "2. **Jordan 型 `aJ_2(1)`。** 共 `(q-1)(q^2-1)` 个元素。`J_2(1)^tensor3` 的不动空间维数在特征 `2` 为 `4`，在奇特征为 `3`；贡献 `(q-1)(q^2-1)(q^kappa+q-2)`。",
        "",
        "   这个小特征差异可直接审计。写 `J=I+N`，以子集 `S subset {1,2,3}` 标记 tensor basis，则",
        "",
        "```text",
        "(J^tensor3-I)v_S = sum_{empty != T subset S} v_(S\\T).",
        "```",
        "",
        "   核方程先给满集系数为零，再给三个二元子集系数满足 `a12+a13=a12+a23=a13+a23=0`。奇特征下三者全零；特征二下三者相等，多出一维。最后空集方程再给一个线性关系，故总维数分别为 `3` 与 `4`。",
        "3. **分裂半单型。** 写特征值为 `a,ar`。张量立方权重及重数为 `1,r,r^2,r^3` 与 `1,3,3,1`。若 `ord(r)=2,3,>3`，对全部标量 `c` 的固定点和分别是",
        "",
        "```text",
        "F2=2q^4+q-3,  F3=2q^3+q^2+q-4,  Fg=2q^3+3q-5.",
        "```",
        "",
        "   `F_q^times` 中阶 `2`、阶 `3` 元数分别为 `n2` 与 `n3`，于是本型贡献",
        "",
        "```text",
        "q(q+1)(q-1)/2 * [n2 F2+n3 F3+(q-2-n2-n3)Fg].",
        "```",
        "",
        "4. **不可约半单型。** 两特征值之比在阶 `q+1` 的 norm-one 群中。只有比值阶为 `3` 时，两个纯权重合并成一个二维固定空间；当 `3|(q+1)` 时这样的共轭类恰有 `q-1` 个。令该数为 `C3`，贡献",
        "",
        "```text",
        "q(q-1)[C3(q^2+q-2)+(q(q-1)/2-C3)(q-1)].",
        "```",
        "",
        "   特殊类数 `q-1` 也不是经验输入：映射 `alpha -> alpha^(q-1)` 从 `F_(q^2)^times` 满射到阶 `q+1` 的 norm-one 群，每根纤维有 `q-1` 个元素。两个阶三比值共给 `2(q-1)` 个 `alpha`，再除 Frobenius 二元轨道，得到 `q-1` 个不可约共轭类。",
        "",
        "四项相加并除以 Burnside 分母，展开即得到定理中的三段多项式。JSON 还保存每个 `q` 的四类贡献与完整核维数直方图。",
        "",
        "## 特征与模小整数现象",
        "",
        "- 特征 `2` 的异常首先来自 `dim ker(J_2(1)^tensor3-I)=4`，而奇特征为 `3`；同时 `F_q^times` 没有阶二元。",
        "- `q mod 3` 决定阶三碰撞出现在分裂型 (`q=1 mod 3`) 还是不可约型 (`q=-1 mod 3`)；两部分相加后修正恰好抵消。因此最终多项式在特征不为 `2,3` 时不再区分 `q=1` 与 `q=-1 mod 3`。",
        "- 特征 `3` 时两个位置都没有非平凡阶三元，最终常数项比其他奇特征少 `1`。",
        "",
        "## 与二元三阶张量和 marked extension 的关系",
        "",
        "这是二元三阶张量的**对角**换基问题：同一个 `g in GL2` 同时作用于三个 tensor legs，并另除总体尺度。它不同于通常的 `GL2^3` 的 `2x2x2` 张量等价，也不同于只看对称子空间的二元三次型。",
        "",
        "当特征不为 `2,3` 时，有 `GL2`-模分解",
        "",
        "```text",
        "U^tensor3 = Sym^3(U) direct_sum (U tensor det U)^direct_sum2.",
        "```",
        "",
        "所以 binary cubics 是其中四维对称块，另有两个 mixed-symmetry 二维块；由于三块由同一个 `GL2` 同时作用，轨道数不能拆成三个独立轨道数之积。特征 `2,3` 时 `F_q[S_3]` 不半单，以上投影分裂不能直接使用，这与公式中的小特征修正一致。",
        "",
        "从同调观点，零代数 `B=U*` 的非幺 bar 微分为零，所以每个 `tau in Hom(B^tensor3,F_q)` 都是 `HH^3` 类。在三维标记向量空间 `B direct_sum F_q epsilon` 上，它可看作取值于标记线的三元扩张数据；采用适当 suspension/次数约定时，也就是只含 `m_3=tau` 的 skeletal marked `A_infinity` 数据。它不是普通三维结合代数的乘法分类：后者需要二元乘法与结合律，普通一阶代数扩张也通常由二阶数据控制。",
        "",
        "## 复现与证书边界",
        "",
        "```powershell",
        "python .\\CodexAIGC.zero_block_burnside.py --check",
        "python .\\CodexAIGC.verify_zero_block_direct.py",
        "python .\\CodexAIGC.verify_nonzero_blocks_universal.py",
        "python .\\CodexAIGC.zero_block_burnside.py --q 17 19 25",
        "```",
        "",
        "- 主脚本只做共轭类求和，并用十个精确取值点验证每个次数不超过 `9` 的形式多项式恒等式。",
        "- 第一独立脚本不导入主脚本；对素域 `q=2,3,5,7,11,13` 穷举全部 `(g,c)`，直接构造 `8x8` 的 `c g^tensor3-I` 并行消元。",
        "- 第二独立脚本重新构造整数 bar 矩阵并算 Smith 标准形；它还自行实现 `GF(4),GF(8),GF(9)` 多项式基算术，对 `q=4,8,9,11,13` 枚举七块的 characters、Aut 与 ordered pair 轨道。",
        "- 零块扩域数值依赖已经证明的全有限域共轭类公式；没有实现逐元素 `GL2(GF(4/8/9))` 的 `8x8` 扫描，也没有枚举任何 `q^8` 张量。",
        "",
    ]
    return "\n".join(lines)


def serialized_outputs(data: Dict[str, object]) -> Dict[Path, str]:
    return {
        DATA_PATH: json.dumps(data, ensure_ascii=False, indent=2) + "\n",
        REPORT_PATH: markdown_report(data) + "\n",
    }


def write_outputs(data: Dict[str, object]) -> None:
    for path, content in serialized_outputs(data).items():
        path.write_text(content, encoding="utf-8", newline="\n")
    files = [Path(__file__).resolve(), VERIFY_PATH, NONZERO_VERIFY_PATH, DATA_PATH, REPORT_PATH]
    assert all(path.exists() for path in files)
    manifest = {
        "schema_version": "1.0.0",
        "replay_command": "python CodexAIGC.zero_block_burnside.py",
        "check_command": "python CodexAIGC.zero_block_burnside.py --check",
        "independent_check_command": "python CodexAIGC.verify_zero_block_direct.py",
        "universal_nonzero_check_command": "python CodexAIGC.verify_nonzero_blocks_universal.py",
        "files": {
            path.name: {"bytes": path.stat().st_size, "sha256": sha256_file(path)}
            for path in files
        },
    }
    MANIFEST_PATH.write_text(
        json.dumps(manifest, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
        newline="\n",
    )


def check_outputs(data: Dict[str, object]) -> None:
    for path, expected in serialized_outputs(data).items():
        assert path.exists(), path
        assert path.read_text(encoding="utf-8") == expected, f"frozen mismatch: {path.name}"
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    for filename, record in manifest["files"].items():
        path = ROOT / filename
        assert path.stat().st_size == record["bytes"], filename
        assert sha256_file(path) == record["sha256"], filename
    print("CHECK PASS: general zero-block Burnside formula and frozen hashes agree")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--q", nargs="+", type=int, help="print exact records for additional prime powers")
    args = parser.parse_args()
    if args.q:
        print(json.dumps([class_sum_record(q) for q in args.q], ensure_ascii=False, indent=2))
        return
    data = build_data()
    if args.check:
        check_outputs(data)
    else:
        write_outputs(data)
        print(json.dumps({
            "zero_block_requested_values": data["requested_values"],
            "full_classification_counts": data["full_classification"]["counts"],
        }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
