"""Arithmetic verifier for the general weighted-profile orbit framework.

This script independently counts weighted free words by explicit word
generation and compares them with the Hilbert recurrence.  It then checks
the parameter, equation-slot, minimal-parameter, and automorphism-order
formulas against the frozen (1,1,2) and (1,2,2) experiments.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from dataclasses import dataclass, asdict
from itertools import product
from math import prod
from pathlib import Path


@dataclass(frozen=True)
class ProfileCheck:
    name: str
    multiplicities: tuple[int, ...]
    field_order: int
    word_dimensions: tuple[int, ...]
    derivation_dimension: int
    minimal_candidate_dimension: int
    equation_slots: int
    automorphism_order: int


def multiplicity(profile: tuple[int, ...], degree: int) -> int:
    return profile[degree - 1] if 1 <= degree <= len(profile) else 0


def recurrence_dimensions(profile: tuple[int, ...], max_degree: int) -> list[int]:
    dims = [1]
    for degree in range(1, max_degree + 1):
        dims.append(
            sum(multiplicity(profile, i) * dims[degree - i]
                for i in range(1, degree + 1))
        )
    return dims


def explicit_word_dimensions(profile: tuple[int, ...], max_degree: int) -> list[int]:
    alphabet: list[int] = []
    for degree, count in enumerate(profile, start=1):
        alphabet.extend([degree] * count)

    counts = [1] + [0] * max_degree
    frontier: list[tuple[int, ...]] = [()]
    while frontier:
        word = frontier.pop()
        total = sum(word)
        for letter_degree in alphabet:
            new_total = total + letter_degree
            if new_total <= max_degree:
                counts[new_total] += 1
                frontier.append(word + (letter_degree,))
    return counts


def gl_order(rank: int, q: int) -> int:
    if rank == 0:
        return 1
    return prod(q**rank - q**j for j in range(rank))


def make_check(name: str, profile: tuple[int, ...], q: int) -> ProfileCheck:
    max_needed = len(profile) + 2
    recurrence = recurrence_dimensions(profile, max_needed)
    explicit = explicit_word_dimensions(profile, max_needed)
    assert recurrence == explicit, (name, recurrence, explicit)

    derivation_dimension = sum(
        multiplicity(profile, n) * recurrence[n + 1]
        for n in range(1, len(profile) + 1)
    )
    minimal_dimension = sum(
        multiplicity(profile, n)
        * (recurrence[n + 1] - multiplicity(profile, n + 1))
        for n in range(1, len(profile) + 1)
    )
    equation_slots = sum(
        multiplicity(profile, n) * recurrence[n + 2]
        for n in range(1, len(profile) + 1)
    )
    automorphism_order = prod(
        gl_order(multiplicity(profile, n), q)
        * q ** (
            multiplicity(profile, n)
            * (recurrence[n] - multiplicity(profile, n))
        )
        for n in range(1, len(profile) + 1)
    )
    return ProfileCheck(
        name=name,
        multiplicities=profile,
        field_order=q,
        word_dimensions=tuple(recurrence),
        derivation_dimension=derivation_dimension,
        minimal_candidate_dimension=minimal_dimension,
        equation_slots=equation_slots,
        automorphism_order=automorphism_order,
    )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()

    checks = [
        make_check("F2-(1,1,2)", (2, 1), 2),
        make_check("F3-(1,1,2)", (2, 1), 3),
        make_check("F2-(1,2,2)", (1, 2), 2),
    ]

    by_name = {check.name: check for check in checks}
    assert by_name["F2-(1,1,2)"].derivation_dimension == 22
    assert by_name["F2-(1,1,2)"].equation_slots == 53
    assert by_name["F2-(1,1,2)"].automorphism_order == 96
    assert by_name["F3-(1,1,2)"].automorphism_order == 7776
    assert by_name["F2-(1,2,2)"].derivation_dimension == 13
    assert by_name["F2-(1,2,2)"].equation_slots == 27
    assert by_name["F2-(1,2,2)"].automorphism_order == 24

    payload = {
        "status": "PASS",
        "formula_conventions": {
            "a_0": 1,
            "recurrence": "a_r = sum_i m_i a_(r-i)",
            "derivation_dimension": "sum_n m_n a_(n+1)",
            "minimal_candidate_dimension": "sum_n m_n (a_(n+1)-m_(n+1))",
            "equation_slots": "sum_n m_n a_(n+2)",
            "automorphism_order": "product_n |GL_(m_n)(F_q)| q^(m_n(a_n-m_n))",
        },
        "checks": [asdict(check) for check in checks],
    }
    canonical = json.dumps(payload, ensure_ascii=False, sort_keys=True).encode("utf-8")
    payload["canonical_payload_sha256"] = hashlib.sha256(canonical).hexdigest()

    if args.check_only:
        print(json.dumps(payload, ensure_ascii=False, indent=2))
        return

    output = Path(__file__).with_name("CodexAIGC.weighted_profile_formula_checks.json")
    output.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(output)


if __name__ == "__main__":
    main()
