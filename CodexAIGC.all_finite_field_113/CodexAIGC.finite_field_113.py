#!/usr/bin/env python3
"""Finite-field count for strict DG classes of weight (1,1,3).

The zero multiplication block is the diagonal fourth tensor power
U^tensor4 modulo GL_2(F_q) x F_q^times.  This file evaluates Burnside's
lemma by the four rational conjugacy types of GL_2.  It does not enumerate
the q^16 tensors.  The seven nonzero algebra blocks are recorded from the
independently checked HH^4 calculation in the companion verifier.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path
from typing import Callable


ROOT = Path(__file__).resolve().parent
DATA_PATH = ROOT / "CodexAIGC.all_finite_field_113.json"
DIRECT_PATH = ROOT / "CodexAIGC.direct_zero_block_verification.json"
NONZERO_PATH = ROOT / "CodexAIGC.nonzero_blocks_hh4_verification.json"
REPORT_PATH = ROOT / "CodexAIGC.finite_field_113_theorem.zh-CN.md"
MANIFEST_PATH = ROOT / "CodexAIGC.manifest.json"
DIRECT_SCRIPT = ROOT / "CodexAIGC.verify_zero_block_direct.py"
NONZERO_SCRIPT = ROOT / "CodexAIGC.verify_nonzero_blocks_hh4.py"
DEFAULT_Q = (2, 3, 4, 5, 7, 8, 9)


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def is_prime(value: int) -> bool:
    if value < 2:
        return False
    if value % 2 == 0:
        return value == 2
    divisor = 3
    while divisor * divisor <= value:
        if value % divisor == 0:
            return False
        divisor += 2
    return True


def prime_power_characteristic(q: int) -> int:
    if q < 2:
        raise ValueError("finite-field order must be at least 2")
    if is_prime(q):
        return q
    for p in range(2, int(q**0.5) + 1):
        if not is_prime(p) or q % p:
            continue
        residue = q
        while residue % p == 0:
            residue //= p
        if residue == 1:
            return p
        raise ValueError(f"{q} is not a prime power")
    raise ValueError(f"{q} is not a prime power")


# Coefficients are listed from q^12 down to q^0.  Finite prime powers occupy
# only residues 1,2,3,4,5 mod 6, and residues 3 and 5 have the same branch.
PORC_COEFFICIENTS = {
    "q_mod_6_2": (1, 1, 2, 2, 3, 3, 5, 6, 6, 7, 6, 5, 6),
    "q_mod_6_4": (1, 1, 2, 2, 3, 3, 5, 6, 6, 9, 8, 7, 8),
    "q_mod_6_1": (1, 1, 2, 2, 3, 3, 6, 7, 9, 12, 11, 9, 11),
    "q_mod_6_3_or_5": (1, 1, 2, 2, 3, 3, 6, 7, 9, 10, 9, 7, 9),
}


def porc_branch(q: int) -> str:
    residue = q % 6
    if residue == 2:
        return "q_mod_6_2"
    if residue == 4:
        return "q_mod_6_4"
    if residue == 1:
        return "q_mod_6_1"
    if residue in (3, 5):
        return "q_mod_6_3_or_5"
    raise ValueError(f"no finite field has order congruent to {residue} mod 6")


def evaluate_polynomial(coefficients: tuple[int, ...], q: int) -> int:
    value = 0
    for coefficient in coefficients:
        value = value * q + coefficient
    return value


def final_polynomial(q: int) -> int:
    prime_power_characteristic(q)
    return evaluate_polynomial(PORC_COEFFICIENTS[porc_branch(q)], q)


def class_sum_record(q: int) -> dict[str, object]:
    """Evaluate the four conjugacy-type Burnside sum exactly."""

    characteristic = prime_power_characteristic(q)
    gl_order = q * (q - 1) ** 2 * (q + 1)
    acting_order = gl_order * (q - 1)
    histogram: Counter[int] = Counter()

    # Scalar matrices aI.
    scalar_classes = q - 1
    scalar_elements = scalar_classes
    scalar_sum = scalar_elements * (q**16 + q - 2)
    histogram[16] += scalar_elements
    histogram[0] += scalar_elements * (q - 2)

    # Nonsemisimple matrices aJ_2(1).  The Smith factors of
    # J_2(1)^tensor4-I are 1^8,2^2,0^6, hence kappa=8 in characteristic 2
    # and kappa=6 in every odd characteristic.
    jordan_classes = q - 1
    jordan_class_size = q**2 - 1
    jordan_elements = jordan_classes * jordan_class_size
    kappa = 8 if characteristic == 2 else 6
    jordan_sum = jordan_elements * (q**kappa + q - 2)
    histogram[kappa] += jordan_elements
    histogram[0] += jordan_elements * (q - 2)

    # Split semisimple matrices with eigenvalues a, ar.  The five tensor
    # weights r^k have multiplicities 1,4,6,4,1.
    split_class_size = q * (q + 1)
    n2 = 1 if (q - 1) % 2 == 0 else 0
    n3 = 2 if (q - 1) % 3 == 0 else 0
    n4 = 2 if (q - 1) % 4 == 0 else 0
    ng = q - 2 - n2 - n3 - n4
    assert ng >= 0
    split_classes = {
        "order_2": (q - 1) * n2 // 2,
        "order_3": (q - 1) * n3 // 2,
        "order_4": (q - 1) * n4 // 2,
        "order_gt_4": (q - 1) * ng // 2,
    }
    split_elements = {key: value * split_class_size for key, value in split_classes.items()}
    f2 = 2 * q**8 + q - 3
    f3 = q**6 + 2 * q**5 + q - 4
    f4 = q**6 + 2 * q**4 + q**2 + q - 5
    fg = q**6 + 2 * q**4 + 3 * q - 6
    split_sum = (
        split_elements["order_2"] * f2
        + split_elements["order_3"] * f3
        + split_elements["order_4"] * f4
        + split_elements["order_gt_4"] * fg
    )
    for nullity, scalar_count, key in (
        (8, 2, "order_2"),
        (5, 2, "order_3"),
        (6, 1, "order_3"),
        (2, 1, "order_4"),
        (4, 2, "order_4"),
        (6, 1, "order_4"),
        (1, 2, "order_gt_4"),
        (4, 2, "order_gt_4"),
        (6, 1, "order_gt_4"),
    ):
        histogram[nullity] += scalar_count * split_elements[key]
    histogram[0] += (q - 3) * split_elements["order_2"]
    histogram[0] += (q - 4) * split_elements["order_3"]
    histogram[0] += (q - 5) * split_elements["order_4"]
    histogram[0] += (q - 6) * split_elements["order_gt_4"]

    # Irreducible semisimple matrices.  If rho=alpha^(q-1), Frobenius
    # sends weight k to weight 4-k.  The middle weight k=2 is always in F_q.
    # Extra F_q-weights occur only for ord(rho)=2 or 4.
    irreducible_classes = q * (q - 1) // 2
    c2 = (q - 1) // 2 if q % 2 else 0
    c4 = q - 1 if (q + 1) % 4 == 0 else 0
    cg = irreducible_classes - c2 - c4
    assert cg >= 0
    irreducible_class_size = q * (q - 1)
    irreducible_elements = {
        "order_2": c2 * irreducible_class_size,
        "order_4": c4 * irreducible_class_size,
        "generic": cg * irreducible_class_size,
    }
    i2 = 2 * q**8 + q - 3
    i4 = q**6 + q**2 + q - 3
    ig = q**6 + q - 2
    irreducible_sum = (
        irreducible_elements["order_2"] * i2
        + irreducible_elements["order_4"] * i4
        + irreducible_elements["generic"] * ig
    )
    histogram[8] += 2 * irreducible_elements["order_2"]
    histogram[0] += (q - 3) * irreducible_elements["order_2"]
    histogram[2] += irreducible_elements["order_4"]
    histogram[6] += irreducible_elements["order_4"]
    histogram[0] += (q - 3) * irreducible_elements["order_4"]
    histogram[6] += irreducible_elements["generic"]
    histogram[0] += (q - 2) * irreducible_elements["generic"]

    fixed_sum = scalar_sum + jordan_sum + split_sum + irreducible_sum
    orbit_count, remainder = divmod(fixed_sum, acting_order)
    assert remainder == 0
    assert orbit_count == final_polynomial(q)
    assert sum(histogram.values()) == acting_order
    assert sum(count * q**nullity for nullity, count in histogram.items()) == fixed_sum

    total_classes = scalar_classes + jordan_classes + sum(split_classes.values()) + irreducible_classes
    total_elements = scalar_elements + jordan_elements + sum(split_elements.values()) + sum(irreducible_elements.values())
    assert total_classes == q**2 - 1
    assert total_elements == gl_order

    return {
        "q": q,
        "characteristic": characteristic,
        "q_mod_6": q % 6,
        "PORC_branch": porc_branch(q),
        "GL2_order": gl_order,
        "acting_group_order": acting_order,
        "GL2_conjugacy_class_count": total_classes,
        "Burnside_fixed_point_sum": fixed_sum,
        "zero_block_orbits_including_zero": orbit_count,
        "nonzero_projective_orbits": orbit_count - 1,
        "fixed_kernel_nullity_histogram": {
            str(key): histogram[key] for key in sorted(histogram) if histogram[key]
        },
        "contribution_fixed_point_sums": {
            "scalar": scalar_sum,
            "jordan": jordan_sum,
            "split_semisimple": split_sum,
            "irreducible_semisimple": irreducible_sum,
        },
        "conjugacy_type_parameters": {
            "jordan_tensor_four_fixed_dimension": kappa,
            "split_ratio_counts": {"order_2": n2, "order_3": n3, "order_4": n4, "order_gt_4": ng},
            "split_class_counts": split_classes,
            "irreducible_ratio_class_counts": {"order_2": c2, "order_4": c4, "generic": cg},
        },
    }


def formal_fixed_sum(
    q: int,
    kappa: int,
    n2: int,
    n3: int,
    n4: int,
    c2: Callable[[int], Fraction],
    c4: Callable[[int], Fraction],
) -> Fraction:
    x = Fraction(q)
    scalar = (x - 1) * (x**16 + x - 2)
    jordan = (x - 1) * (x**2 - 1) * (x**kappa + x - 2)
    f2 = 2 * x**8 + x - 3
    f3 = x**6 + 2 * x**5 + x - 4
    f4 = x**6 + 2 * x**4 + x**2 + x - 5
    fg = x**6 + 2 * x**4 + 3 * x - 6
    split = x * (x + 1) * (x - 1) / 2 * (
        n2 * f2 + n3 * f3 + n4 * f4 + (x - 2 - n2 - n3 - n4) * fg
    )
    i2 = 2 * x**8 + x - 3
    i4 = x**6 + x**2 + x - 3
    ig = x**6 + x - 2
    total_irreducible = x * (x - 1) / 2
    count2 = c2(q)
    count4 = c4(q)
    irreducible = x * (x - 1) * (
        count2 * i2 + count4 * i4 + (total_irreducible - count2 - count4) * ig
    )
    return scalar + jordan + split + irreducible


def symbolic_identity_certificate() -> dict[str, object]:
    """Certify the PORC simplification by exact polynomial identities.

    Each numerator has degree at most 17.  Equality at 18 distinct rational
    integer inputs proves the corresponding identity over Q[q].  Formal
    subbranches retain the order-four location even though it cancels.
    """

    zero: Callable[[int], Fraction] = lambda _q: Fraction(0)
    half_q_minus_one: Callable[[int], Fraction] = lambda q: Fraction(q - 1, 2)
    q_minus_one: Callable[[int], Fraction] = lambda q: Fraction(q - 1)
    branches = [
        ("char2_qmod3_2", 8, 0, 0, 0, zero, zero, "q_mod_6_2"),
        ("char2_qmod3_1", 8, 0, 2, 0, zero, zero, "q_mod_6_4"),
        ("odd_qmod3_1_qmod4_1", 6, 1, 2, 2, half_q_minus_one, zero, "q_mod_6_1"),
        ("odd_qmod3_1_qmod4_3", 6, 1, 2, 0, half_q_minus_one, q_minus_one, "q_mod_6_1"),
        ("odd_qmod3_2_qmod4_1", 6, 1, 0, 2, half_q_minus_one, zero, "q_mod_6_3_or_5"),
        ("odd_qmod3_2_qmod4_3", 6, 1, 0, 0, half_q_minus_one, q_minus_one, "q_mod_6_3_or_5"),
        ("char3_qmod4_1", 6, 1, 0, 2, half_q_minus_one, zero, "q_mod_6_3_or_5"),
        ("char3_qmod4_3", 6, 1, 0, 0, half_q_minus_one, q_minus_one, "q_mod_6_3_or_5"),
    ]
    points = list(range(2, 20))
    records = []
    for name, kappa, n2, n3, n4, c2, c4, branch in branches:
        coefficients = PORC_COEFFICIENTS[branch]
        for q in points:
            denominator = Fraction(q * (q - 1) ** 3 * (q + 1))
            left = formal_fixed_sum(q, kappa, n2, n3, n4, c2, c4)
            right = denominator * evaluate_polynomial(coefficients, q)
            assert left == right, (name, q, left, right)
        records.append({
            "formal_branch": name,
            "output_branch": branch,
            "degree_bound_for_numerator_identity": 17,
            "distinct_exact_points": points,
            "verified": True,
        })
    return {
        "method": "degree <= 17 identity checked at 18 distinct exact rational-integer points",
        "order_four_cancellation_identity": "F4-Fg=(q-1)^2 and I4-Ig=(q-1)(q+1)",
        "order_three_branch_difference": "2*(q+1)*(q^2+1)",
        "branches": records,
    }


def polynomial_text(coefficients: tuple[int, ...]) -> str:
    terms = []
    degree = len(coefficients) - 1
    for index, coefficient in enumerate(coefficients):
        exponent = degree - index
        if not coefficient:
            continue
        if exponent == 0:
            term = str(coefficient)
        elif exponent == 1:
            term = ("" if coefficient == 1 else str(coefficient) + "*") + "q"
        else:
            term = ("" if coefficient == 1 else str(coefficient) + "*") + f"q^{exponent}"
        terms.append(term)
    return "+".join(terms)


def nonzero_block_theorem() -> list[dict[str, object]]:
    return [
        {"block": "B1_idempotent_plus_annihilator", "pair_orbits": 4, "nonzero_HH4_pair_orbits": 1, "contribution": 5},
        {"block": "B2_nilpotent_square", "pair_orbits": 1, "nonzero_HH4_pair_orbits": 1, "contribution": 2},
        {"block": "B3_left_unital", "pair_orbits": 4, "nonzero_HH4_pair_orbits": 0, "contribution": 4},
        {"block": "B4_right_unital", "pair_orbits": 4, "nonzero_HH4_pair_orbits": 0, "contribution": 4},
        {"block": "B5_dual_numbers", "pair_orbits": 4, "nonzero_HH4_pair_orbits": 1, "contribution": 5},
        {"block": "B6_split_etale", "pair_orbits": 5, "nonzero_HH4_pair_orbits": 0, "contribution": 5},
        {"block": "B7_quadratic_field", "pair_orbits": 1, "nonzero_HH4_pair_orbits": 0, "contribution": 1},
    ]


def build_data() -> dict[str, object]:
    values = [class_sum_record(q) for q in DEFAULT_Q]
    blocks = nonzero_block_theorem()
    assert [row["contribution"] for row in blocks] == [5, 2, 4, 4, 5, 5, 1]
    assert sum(row["contribution"] for row in blocks) == 26
    counts = [
        {
            "q": row["q"],
            "zero_block": row["zero_block_orbits_including_zero"],
            "seven_nonzero_blocks": 26,
            "all_strict_DG_classes": row["zero_block_orbits_including_zero"] + 26,
        }
        for row in values
    ]
    return {
        "schema_version": "1.0.0",
        "material_passport": {
            "origin_skill": "experiment-agent",
            "origin_mode": "validate",
            "origin_date": "2026-08-26",
            "verification_status": "VERIFIED",
            "version_label": "validation_v1",
            "reproducibility_verdict": "REPRODUCIBLE",
            "upstream_dependencies_read_only": [
                "CodexAIGC.profile_11r_framework",
                "CodexAIGC.f2_113_classification",
                "CodexAIGC.zero_block_burnside",
            ],
        },
        "status": {
            "structure_reduction": "PROVED in the read-only profile_11r framework",
            "zero_block_PORC": "PROVED by rational-conjugacy Burnside sum",
            "nonzero_blocks": "PROVED by integral Smith certificates plus etale separability",
            "listed_finite_fields": "COMPUTED-EXACT by an independent all-group-element finite-field scan",
            "claims_beyond_weight_113": "NONE",
        },
        "object": {
            "field": "F_q for an arbitrary prime power q",
            "profile": [1, 1, 3],
            "zero_block_space": "U^tensor4, dim(U)=2",
            "zero_block_group": "GL(U) x F_q^times",
            "action": "(g,c).tau=c*g^tensor4(tau); c and c^-1 define the same orbit relation",
            "classification_quotient": "disjoint union over 2D associative algebras and ordered character pairs of HH^4_nu, modulo Aut(B) x F_q^times",
        },
        "zero_block_theorem": {
            "PORC_modulus": 6,
            "branches": {name: polynomial_text(coefficients) for name, coefficients in PORC_COEFFICIENTS.items()},
            "counts_include_zero_tensor": True,
            "nonzero_projective_count": "N_0(q)-1",
            "Burnside_denominator": "q*(q-1)^3*(q+1)",
            "Jordan_Smith_factors": "1^8,2^2,0^6 for J_2(1)^tensor4-I",
            "class_sum": {
                "scalar": "(q-1)*(q^16+q-2)",
                "jordan": "(q-1)*(q^2-1)*(q^kappa+q-2), kappa=8 in char 2 and 6 otherwise",
                "split": "q*(q+1)*(q-1)/2 * [n2*F2+n3*F3+n4*F4+(q-2-n2-n3-n4)*Fg]",
                "split_terms": {"F2": "2q^8+q-3", "F3": "q^6+2q^5+q-4", "F4": "q^6+2q^4+q^2+q-5", "Fg": "q^6+2q^4+3q-6"},
                "irreducible": "q*(q-1)*[C2*I2+C4*I4+(q*(q-1)/2-C2-C4)*Ig]",
                "irreducible_terms": {"C2": "(q-1)/2 for odd q, else 0", "C4": "q-1 if 4|(q+1), else 0", "I2": "2q^8+q-3", "I4": "q^6+q^2+q-3", "Ig": "q^6+q-2"},
            },
            "symbolic_simplification_certificate": symbolic_identity_certificate(),
            "values": values,
        },
        "seven_nonzero_blocks": {
            "blocks": blocks,
            "contribution_vector": [5, 2, 4, 4, 5, 5, 1],
            "total": 26,
            "HH4_nonzero_pairs": ["B1:(0,0), dim 1", "B2:(0,0), dim 1", "B5:(epsilon,epsilon), dim 1"],
            "proof": "B1--B5: delta3 and delta4 have only unit nonzero Smith factors; B6--B7: external unitizations are separable; scaling has two orbits on every one-dimensional HH4 fiber",
        },
        "all_strict_DG_counts": counts,
        "independent_certificates": {
            "zero_block": DIRECT_PATH.name,
            "nonzero_blocks": NONZERO_PATH.name,
        },
    }


def write_data() -> None:
    DATA_PATH.write_text(json.dumps(build_data(), ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"WROTE {DATA_PATH.name}")


def write_manifest() -> None:
    required = [
        Path(__file__).resolve(),
        DIRECT_SCRIPT,
        NONZERO_SCRIPT,
        REPORT_PATH,
        DATA_PATH,
        DIRECT_PATH,
        NONZERO_PATH,
    ]
    missing = [path.name for path in required if not path.exists()]
    if missing:
        raise FileNotFoundError(f"cannot finalize manifest; missing: {missing}")
    manifest = {
        "schema_version": "1.0.0",
        "scope": "isolated all-finite-field weight-(1,1,3) strict DG classification",
        "replay_commands": [
            "python CodexAIGC.finite_field_113.py --write",
            "python CodexAIGC.verify_zero_block_direct.py --write",
            "python CodexAIGC.verify_nonzero_blocks_hh4.py --write",
            "python CodexAIGC.finite_field_113.py --manifest",
        ],
        "check_commands": [
            "python CodexAIGC.verify_zero_block_direct.py --check",
            "python CodexAIGC.verify_nonzero_blocks_hh4.py --check",
            "python CodexAIGC.finite_field_113.py --check",
        ],
        "files": {
            path.name: {"bytes": path.stat().st_size, "sha256": sha256_file(path)}
            for path in required
        },
        "excluded_parent_state": [
            "CodexAIGC.README.md",
            "CodexAIGC.01_research_ledger.md",
            "CodexAIGC.research.sqlite3",
            "CodexAIGC.*session*",
        ],
    }
    MANIFEST_PATH.write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"WROTE {MANIFEST_PATH.name}")


def check_frozen() -> None:
    expected = json.dumps(build_data(), ensure_ascii=False, indent=2) + "\n"
    assert DATA_PATH.read_text(encoding="utf-8") == expected, "main JSON mismatch"
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    for filename, frozen in manifest["files"].items():
        path = ROOT / filename
        assert path.stat().st_size == frozen["bytes"], filename
        assert sha256_file(path) == frozen["sha256"], filename
    direct = json.loads(DIRECT_PATH.read_text(encoding="utf-8"))
    formula_records = {
        row["q"]: row for row in build_data()["zero_block_theorem"]["values"]
    }
    assert set(formula_records) == {row["q"] for row in direct["records"]}
    for row in direct["records"]:
        formula = formula_records[row["q"]]
        assert row["group_pairs_scanned"] == formula["acting_group_order"]
        assert row["fixed_kernel_nullity_histogram"] == formula["fixed_kernel_nullity_histogram"]
        assert row["Burnside_fixed_point_sum"] == formula["Burnside_fixed_point_sum"]
        assert row["zero_block_orbits_including_zero"] == formula["zero_block_orbits_including_zero"]
    nonzero = json.loads(NONZERO_PATH.read_text(encoding="utf-8"))
    assert all(row["contribution_vector"] == [5, 2, 4, 4, 5, 5, 1] for row in nonzero["finite_field_records"])
    print("CHECK PASS: PORC formula, independent certificates, and frozen hashes agree")


def main() -> None:
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write", action="store_true", help="write the theorem JSON")
    group.add_argument("--manifest", action="store_true", help="write the final manifest after both verifiers")
    group.add_argument("--check", action="store_true", help="check all frozen outputs and hashes")
    group.add_argument("--q", nargs="+", type=int, help="print additional exact finite-field records")
    args = parser.parse_args()
    if args.write:
        write_data()
    elif args.manifest:
        write_manifest()
    elif args.check:
        check_frozen()
    elif args.q:
        print(json.dumps([class_sum_record(q) for q in args.q], ensure_ascii=False, indent=2))
    else:
        print(json.dumps(build_data()["all_strict_DG_counts"], ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
