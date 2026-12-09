"""Executable certificate for the isolated Q005 affine/projective boundary.

This script checks polynomial identities as group-scheme identities (not merely
on finite-field rational points), performs low-degree modular invariant-space
regressions, and runs F2/F3 projective orbit censuses.  It also maintains only
the isolated literature-database snapshot in this directory.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import re
import sqlite3
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parent
LIT = ROOT / "CodexAIGC.literature"
THEOREM = ROOT / "CodexAIGC.q005_affine_moduli_theorem.zh-CN.md"
NOTES = ROOT / "CodexAIGC.q005_literature_notes.zh-CN.md"
CERT = ROOT / "CodexAIGC.q005_affine_moduli_certificate.json"
MANIFEST = ROOT / "CodexAIGC.manifest.json"
DB = LIT / "CodexAIGC.research_snapshot.sqlite3"

GOOD_PDF = LIT / "CodexAIGC.Alper_good_moduli_0804.2242v3.pdf"
GOOD_TXT = LIT / "CodexAIGC.Alper_good_moduli_0804.2242v3.txt"
ADEQ_PDF = LIT / "CodexAIGC.Alper_adequate_moduli_1005.2398v3.pdf"
ADEQ_TXT = LIT / "CodexAIGC.Alper_adequate_moduli_1005.2398v3.txt"
AOV_PDF = LIT / "CodexAIGC.AOV_tame_stacks_math.0703310v1.pdf"
AOV_TXT = LIT / "CodexAIGC.AOV_tame_stacks_math.0703310v1.txt"
CORR_PDF = LIT / "CodexAIGC.AOV_corrigendum_10.5802_aif.2869.pdf"
CORR_TXT = LIT / "CodexAIGC.AOV_corrigendum_10.5802_aif.2869.raw.txt"

GOOD_CLEAN = LIT / "CodexAIGC.Alper_good_moduli_0804.2242v3.clean.txt"
ADEQ_CLEAN = LIT / "CodexAIGC.Alper_adequate_moduli_1005.2398v3.clean.txt"
AOV_CLEAN = LIT / "CodexAIGC.AOV_tame_stacks_math.0703310v1.clean.txt"
CORR_CLEAN = LIT / "CodexAIGC.AOV_corrigendum_10.5802_aif.2869.clean.txt"

RAW_CLEAN_PAIRS = (
    (GOOD_TXT, GOOD_CLEAN),
    (ADEQ_TXT, ADEQ_CLEAN),
    (AOV_TXT, AOV_CLEAN),
    (CORR_TXT, CORR_CLEAN),
)


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def cleaned_extracted_text(raw: Path) -> str:
    """Return a UTF-8 search copy while preserving the raw extraction on disk."""
    text = raw.read_text(encoding="utf-8")
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    text = text.replace("\f", "\n").replace("\t", "    ")
    return "".join(character for character in text if character == "\n" or ord(character) >= 32)


def prepare_or_check_clean_texts(check_only: bool) -> dict[str, object]:
    report: dict[str, object] = {}
    for raw, clean in RAW_CLEAN_PAIRS:
        expected = cleaned_extracted_text(raw)
        if check_only:
            assert clean.read_text(encoding="utf-8") == expected, clean
        else:
            clean.write_text(expected, encoding="utf-8", newline="\n")

        raw_text = raw.read_text(encoding="utf-8")
        bad = [character for character in raw_text if ord(character) < 32 and character not in "\n\r\t"]
        clean_text = clean.read_text(encoding="utf-8")
        assert not any(ord(character) < 32 and character != "\n" for character in clean_text)
        assert "\t" not in clean_text and "\r" not in clean_text
        report[raw.name] = {
            "raw_bytes": raw.stat().st_size,
            "raw_sha256": sha256(raw),
            "removed_or_normalized_C0_count": len(bad),
            "removed_or_normalized_C0_codepoints": sorted(
                {f"U+{ord(character):04X}" for character in bad}
            ),
            "clean_file": clean.name,
            "clean_bytes": clean.stat().st_size,
            "clean_sha256": sha256(clean),
        }
    return report


def text_quality_checks() -> dict[str, object]:
    checked = (THEOREM, NOTES, Path(__file__).resolve(), GOOD_CLEAN, ADEQ_CLEAN, AOV_CLEAN, CORR_CLEAN)
    for path in checked:
        text = path.read_text(encoding="utf-8")
        assert "\t" not in text, path
        assert not any(ord(character) < 32 and character not in "\n" for character in text), path

    tex_report = {}
    for path in (THEOREM, NOTES):
        text = path.read_text(encoding="utf-8")
        inline_open = text.count(r"\(")
        inline_close = text.count(r"\)")
        display_open = text.count(r"\[")
        display_close = text.count(r"\]")
        fence_markers = text.count(chr(96) * 3)
        assert inline_open == inline_close and inline_open > 0, path
        assert display_open == display_close, path
        assert fence_markers % 2 == 0, path
        assert not re.search(r"(?<!\\)(operatorname|mathbb|mathcal|widetilde|Gamma|Delta|mu)\{", text), path
        tex_report[path.name] = {
            "inline_open_close": [inline_open, inline_close],
            "display_open_close": [display_open, display_close],
            "fence_markers": fence_markers,
        }
    return {
        "utf8_strict": True,
        "tabs_in_checked_texts": 0,
        "bad_C0_in_checked_texts": 0,
        "tex": tex_report,
    }


def polynomial_identities() -> dict[str, object]:
    A, B, C, D, a, b, c, d = sp.symbols("A B C D a b c d")
    delta = a * d - b * c

    # Characteristic two: ordinary binary cubics equal divided cubics.
    An2 = a**3 * A + a**2 * b * B + a * b**2 * C + b**3 * D
    Bn2 = a**2 * c * A + a**2 * d * B + b**2 * c * C + b**2 * d * D
    Cn2 = a * c**2 * A + b * c**2 * B + a * d**2 * C + b * d**2 * D
    Dn2 = c**3 * A + c**2 * d * B + c * d**2 * C + d**3 * D
    char2_numerator = sp.Poly(
        sp.expand(An2 * Dn2 + Bn2 * Cn2 - delta**3 * (A * D + B * C)),
        A,
        B,
        C,
        D,
        a,
        b,
        c,
        d,
        modulus=2,
    )
    assert char2_numerator.is_zero

    # Characteristic three: divided-power twisted coordinates.  Coordinates
    # of h star T have the displayed numerators divided by delta.
    An3 = a**3 * A + b**3 * D
    Bn3 = a**2 * c * A + delta * (a * B - b * C) + b**2 * d * D
    Cn3 = a * c**2 * A + delta * (-c * B + d * C) + b * d**2 * D
    Dn3 = c**3 * A + d**3 * D

    def F(xA, xB, xC, xD):
        return xA * xC**3 + xB**3 * xD + xA**2 * xD**2

    char3_numerator = sp.Poly(
        sp.expand(F(An3, Bn3, Cn3, Dn3) - delta**6 * F(A, B, C, D)),
        A,
        B,
        C,
        D,
        a,
        b,
        c,
        d,
        modulus=3,
    )
    assert char3_numerator.is_zero

    return {
        "char2": {
            "generator": "J=AD+BC",
            "identity": "J(h star T)=det(h) J(T)",
            "cleared_denominator_identity": "J(numerators)=det(h)^3 J(T)",
            "symbolic_zero": True,
        },
        "char3": {
            "generator": "F=AC^3+B^3D+A^2D^2",
            "identity": "F(h star T)=det(h)^2 F(T)",
            "cleared_denominator_identity": "F(numerators)=det(h)^6 F(T)",
            "symbolic_zero": True,
        },
    }


def compositions(total: int):
    for i in range(total + 1):
        for j in range(total - i + 1):
            for k in range(total - i - j + 1):
                yield i, j, k, total - i - j - k


def sparse_rank(rows: list[dict[int, int]], p: int) -> int:
    pivots: dict[int, dict[int, int]] = {}
    for source in rows:
        row = {j: value % p for j, value in source.items() if value % p}
        while row:
            pivot = min(row)
            if pivot not in pivots:
                inverse = pow(row[pivot], -1, p)
                pivots[pivot] = {
                    j: value * inverse % p for j, value in row.items() if value % p
                }
                break
            coefficient = row[pivot]
            old = pivots[pivot]
            keys = set(row) | set(old)
            row = {
                j: (row.get(j, 0) - coefficient * old.get(j, 0)) % p
                for j in keys
            }
            row = {j: value for j, value in row.items() if value}
    return len(pivots)


def invariant_dimensions(characteristic: int, maximum_degree: int) -> dict[str, int]:
    A, B, C, D, u = sp.symbols("A B C D u")
    variables = (A, B, C, D)
    weights = (3, 1, -1, -3)

    if characteristic == 2:
        upper = (
            A + u * B + u**2 * C + u**3 * D,
            B + u**2 * D,
            C + u * D,
            D,
        )
        lower = (
            A,
            u * A + B,
            u**2 * A + C,
            u**3 * A + u**2 * B + u * C + D,
        )
    elif characteristic == 3:
        upper = (
            A + u**3 * D,
            B - u * C + u**2 * D,
            C + u * D,
            D,
        )
        lower = (
            A,
            u * A + B,
            u**2 * A - u * B + C,
            u**3 * A + D,
        )
    else:
        raise ValueError(characteristic)

    answer: dict[str, int] = {}
    for degree in range(maximum_degree + 1):
        basis = [
            exponent
            for exponent in compositions(degree)
            if sum(x * weight for x, weight in zip(exponent, weights)) == 0
        ]
        equations: dict[tuple[int, tuple[int, ...]], dict[int, int]] = {}
        for column, exponent in enumerate(basis):
            monomial = sp.prod(
                variable**power for variable, power in zip(variables, exponent)
            )
            for side, forms in enumerate((upper, lower)):
                transformed = monomial.subs(dict(zip(variables, forms)), simultaneous=True)
                difference = sp.Poly(
                    sp.expand(transformed - monomial),
                    A,
                    B,
                    C,
                    D,
                    u,
                    modulus=characteristic,
                )
                for key, coefficient in difference.terms():
                    # U+ and U- are different equalizer equations even when
                    # their monomial keys coincide.
                    equations.setdefault((side, key), {})[column] = (
                        int(coefficient) % characteristic
                    )
        nullity = len(basis) - sparse_rank(list(equations.values()), characteristic)
        answer[str(degree)] = nullity

    expected = {
        str(degree): (
            1
            if (
                degree % (2 if characteristic == 2 else 4) == 0
            )
            else 0
        )
        for degree in range(maximum_degree + 1)
    }
    assert answer == expected, (characteristic, answer, expected)
    return answer


def matrices(p: int):
    for a, b, c, d in itertools.product(range(p), repeat=4):
        det = (a * d - b * c) % p
        if det:
            yield a, b, c, d, det


def action(vector: tuple[int, int, int, int], matrix, p: int):
    A, B, C, D = vector
    a, b, c, d, det = matrix
    inv = pow(det, -1, p)
    if p == 2:
        values = (
            a**3 * A + a**2 * b * B + a * b**2 * C + b**3 * D,
            a**2 * c * A + a**2 * d * B + b**2 * c * C + b**2 * d * D,
            a * c**2 * A + b * c**2 * B + a * d**2 * C + b * d**2 * D,
            c**3 * A + c**2 * d * B + c * d**2 * C + d**3 * D,
        )
    elif p == 3:
        values = (
            a**3 * A + b**3 * D,
            a**2 * c * A + det * (a * B - b * C) + b**2 * d * D,
            a * c**2 * A + det * (-c * B + d * C) + b * d**2 * D,
            c**3 * A + d**3 * D,
        )
    else:
        raise ValueError(p)
    return tuple(inv * value % p for value in values)


def normalize_projective(vector: tuple[int, ...], p: int):
    for value in vector:
        if value % p:
            inverse = pow(value % p, -1, p)
            return tuple(inverse * coordinate % p for coordinate in vector)
    raise ValueError("zero has no projective normalization")


def projective_census(p: int) -> dict[str, object]:
    points = {
        normalize_projective(vector, p)
        for vector in itertools.product(range(p), repeat=4)
        if any(vector)
    }
    group = list(matrices(p))
    remaining = set(points)
    orbits = []
    while remaining:
        representative = min(remaining)
        orbit = {
            normalize_projective(action(representative, matrix, p), p)
            for matrix in group
        }
        orbits.append((representative, orbit))
        remaining -= orbit

    if p == 2:
        invariant = lambda v: (v[0] * v[3] + v[1] * v[2]) % 2
        expected = {
            "projective_points": 15,
            "orbits": 5,
            "orbit_sizes": [1, 2, 3, 3, 6],
            "semistable_points": 6,
            "semistable_orbits": 3,
            "semistable_orbit_sizes": [1, 2, 3],
        }
    elif p == 3:
        invariant = lambda v: (
            v[0] * v[2] ** 3 + v[1] ** 3 * v[3] + v[0] ** 2 * v[3] ** 2
        ) % 3
        expected = {
            "projective_points": 40,
            "orbits": 5,
            "orbit_sizes": [4, 4, 8, 12, 12],
            "semistable_points": 24,
            "semistable_orbits": 2,
            "semistable_orbit_sizes": [12, 12],
        }
    else:
        raise ValueError(p)

    stable_orbits = [(rep, orbit) for rep, orbit in orbits if invariant(rep)]
    result = {
        "projective_points": len(points),
        "group_order_GL2": len(group),
        "orbits": len(orbits),
        "orbit_sizes": sorted(len(orbit) for _, orbit in orbits),
        "semistable_points": sum(1 for point in points if invariant(point)),
        "semistable_orbits": len(stable_orbits),
        "semistable_orbit_sizes": sorted(len(orbit) for _, orbit in stable_orbits),
        "representatives": [list(rep) for rep, _ in sorted(orbits)],
        "semistable_representatives": [list(rep) for rep, _ in sorted(stable_orbits)],
    }
    for key, value in expected.items():
        assert result[key] == value, (p, key, result[key], value)
    return result


PAPERS = [
    {
        "title": "Good moduli spaces for Artin stacks",
        "status": "already_read",
        "authors": json.dumps(["Jarod Alper"]),
        "arxiv_id": "0804.2242v3",
        "year_or_version_date": "2009-10-19",
        "subject_area": "algebraic geometry; moduli; invariant theory",
        "source_url": "https://doi.org/10.5802/aif.2833",
        "local_path": "CodexAIGC.literature/CodexAIGC.Alper_good_moduli_0804.2242v3.pdf",
        "download_attempts": "success on 2026-08-26",
        "found_from": "Q005 primary-source search",
        "cited_by_read_papers": "[]",
        "related": "Definition 4.1; Theorem 4.16; Theorem 6.6; Definition 12.1; Theorem 12.15; Theorem 13.2. Example 12.4 is not used for an all-positive-characteristic GL2 claim.",
    },
    {
        "title": "Adequate moduli spaces and geometrically reductive group schemes",
        "status": "already_read",
        "authors": json.dumps(["Jarod Alper"]),
        "arxiv_id": "1005.2398v3",
        "year_or_version_date": "2026-03-22",
        "subject_area": "algebraic geometry; adequate moduli; geometric reductivity",
        "source_url": "https://doi.org/10.14231/AG-2014-022",
        "local_path": "CodexAIGC.literature/CodexAIGC.Alper_adequate_moduli_1005.2398v3.pdf",
        "download_attempts": "success on 2026-08-26",
        "found_from": "Q005 primary-source search",
        "cited_by_read_papers": "[]",
        "related": "Definition 5.1.1; Theorems 5.3.1, 7.2.1, 9.1.4, 9.4.1 and 9.7.6; Section 9.1 states the Nagata classification over fields.",
    },
    {
        "title": "Tame stacks in positive characteristic",
        "status": "already_read",
        "authors": json.dumps(["Dan Abramovich", "Martin Olsson", "Angelo Vistoli"]),
        "arxiv_id": "math/0703310v1",
        "year_or_version_date": "2007-03-11",
        "subject_area": "algebraic geometry; tame stacks; finite group schemes",
        "source_url": "https://doi.org/10.5802/aif.2378",
        "local_path": "CodexAIGC.literature/CodexAIGC.AOV_tame_stacks_math.0703310v1.pdf",
        "download_attempts": "success on 2026-08-26",
        "found_from": "Q005 characteristic-three stabilizer search",
        "cited_by_read_papers": "[]",
        "related": "Definition 2.9, Proposition 2.10 and Theorem 2.19 classify finite flat linearly reductive group schemes via locally well-split geometric fibers; relevant PDF pages 9-14.",
    },
    {
        "title": "Corrigendum to Tame stacks in positive characteristic",
        "status": "already_read",
        "authors": json.dumps(["Dan Abramovich", "Martin Olsson", "Angelo Vistoli"]),
        "arxiv_id": "",
        "year_or_version_date": "2014",
        "subject_area": "algebraic geometry; tame stacks; corrigendum",
        "source_url": "https://doi.org/10.5802/aif.2869",
        "local_path": "CodexAIGC.literature/CodexAIGC.AOV_corrigendum_10.5802_aif.2869.pdf",
        "download_attempts": "official Numdam PDF success on 2026-08-26",
        "found_from": "Q005 primary-source correction audit",
        "cited_by_read_papers": "[]",
        "related": "Discards the Lie-algebra second proof of Lemma 2.14 and replaces one paragraph in Proposition 3.6; does not change Definition 2.9, Proposition 2.10 or Theorem 2.19 used by Q005.",
    },
]


def update_or_check_database(check_only: bool) -> dict[str, object]:
    connection = sqlite3.connect(DB)
    columns = [
        "title",
        "status",
        "authors",
        "arxiv_id",
        "year_or_version_date",
        "subject_area",
        "source_url",
        "local_path",
        "download_attempts",
        "found_from",
        "cited_by_read_papers",
        "related",
    ]
    if not check_only:
        for paper in PAPERS:
            existing = connection.execute(
                f"SELECT {','.join(columns[1:])} FROM papers WHERE title=?",
                (paper["title"],),
            ).fetchone()
            desired = tuple(paper[column] for column in columns[1:])
            if existing is not None and existing != desired:
                assignments = ",".join(f"{column}=?" for column in columns[1:])
                connection.execute(
                    f"UPDATE papers SET {assignments} WHERE title=?",
                    desired + (paper["title"],),
                )
            elif existing is None:
                placeholders = ",".join("?" for _ in columns)
                connection.execute(
                    f"INSERT INTO papers ({','.join(columns)}) VALUES ({placeholders})",
                    tuple(paper[column] for column in columns),
                )
        connection.commit()

    q005_titles = tuple(paper["title"] for paper in PAPERS)
    placeholders = ",".join("?" for _ in q005_titles)
    rows = connection.execute(
        "SELECT title,status,arxiv_id,local_path,related,source_url FROM papers "
        f"WHERE title IN ({placeholders}) ORDER BY title",
        q005_titles,
    ).fetchall()
    total = connection.execute("SELECT COUNT(*) FROM papers").fetchone()[0]
    foreign_keys = connection.execute("PRAGMA foreign_key_check").fetchall()
    integrity = connection.execute("PRAGMA integrity_check").fetchall()
    connection.close()
    assert len(rows) == 4
    assert all(row[1] == "already_read" and row[3] and row[4] and row[5] for row in rows)
    assert foreign_keys == []
    assert integrity == [("ok",)]
    return {
        "snapshot_paper_count": total,
        "q005_paper_count": len(rows),
        "q005_titles": [row[0] for row in rows],
        "q005_arxiv_ids": sorted(row[2] for row in rows if row[2]),
        "foreign_key_check": "empty",
        "integrity_check": "ok",
    }


def build_certificate(
    database: dict[str, object],
    extracted_texts: dict[str, object],
    text_quality: dict[str, object],
) -> dict[str, object]:
    required = [
        THEOREM,
        NOTES,
        GOOD_PDF,
        GOOD_TXT,
        GOOD_CLEAN,
        ADEQ_PDF,
        ADEQ_TXT,
        ADEQ_CLEAN,
        AOV_PDF,
        AOV_TXT,
        AOV_CLEAN,
        CORR_PDF,
        CORR_TXT,
        CORR_CLEAN,
        DB,
    ]
    for path in required:
        assert path.exists() and path.stat().st_size > 0, path

    return {
        "schema": "CodexAIGC.q005-affine-moduli.certificate.v2",
        "scope": "rank-zero X=Gamma^3(k^2): effective, translation-rigidified, and full-DG affine/projective quotients",
        "theorems": {
            "effective_scalar_weight": "rho(t I_2) acts on X with weight +1",
            "affine_invariants": "k[X]^GL2_twisted = k over every field, by G_m-comodule grading",
            "linear_rigidification": "G0=GL2 x Gm maps split-surjectively to H=GL2_twisted with central kernel K={(tI,t^-3)}; [X/G0]=[X/H] x B(K)",
            "full_dg_group": "Gtilde=W semidirect G0 with W=(V tensor 2,+)=Ga^4 and (P,s).h=s P^(tensor 2)h",
            "full_dg_gerbe": "N=W semidirect K acts trivially; 1->N->Gtilde->H->1 is split and [X/Gtilde] is the relative BN-gerbe over [X/H], not a product with BGa4",
            "rigidified_good": "the H and G0 affine quotients are good iff char(k)=0",
            "rigidified_adequate": "the H and G0 affine quotients are adequate in every characteristic",
            "full_dg_moduli": "the full-DG affine and semistable stacks are never good or adequate: the geometric reduced identity components of their stabilizers have the normal unipotent radical W=Ga4 and are nonreductive",
            "coarse": "effective, rigidified, and full-DG stacks have no locally separated coarse moduli space; unrestricted non-locally-separated targets are not excluded",
            "projectivization": "[X^times/GL2] = [P(X)/PGL2]",
            "projective_git": "Proj of the relevant SL2 invariant ring is Spec(k)",
        },
        "small_characteristic_invariants": polynomial_identities(),
        "invariant_space_regression": {
            "method": "exact torus weight zero plus polynomial U+ and U- group-scheme identities",
            "char2_degrees_0_to_12": invariant_dimensions(2, 12),
            "char3_degrees_0_to_16": invariant_dimensions(3, 16),
            "boundary": "finite-degree regression supports but does not replace the determinant-adjusted homogeneous generic-fiber plus faithfully-flat ideal-contraction/equalizer-descent proof of the full invariant rings",
        },
        "finite_projective_regression": {
            "F2": projective_census(2),
            "F3_divided": projective_census(3),
            "boundary": "rational projective orbits can split although the geometric GIT quotient is one point",
        },
        "semistable_stack": {
            "homogeneous_space": "fppf sheaf D_+(invariant)=PGL2/S, hence [D_+/PGL2]=B(S)",
            "effective_char_not_2_or_3": "geometrically B(S3), good when char does not divide 6",
            "effective_char2": "geometrically B(S3), adequate but not good",
            "effective_char3": "geometrically B(S_1), with S_1=mu_3 semidirect mu_2 locally well-split and linearly reductive; good",
            "char3_tangent": "at kappa=1 the tangent generator M=[[0,1],[1,0]] has M^2=I and M^[3]=M",
            "linear_rigidified": "the G0 stack has the additional central BK factor and the same good/adequate status",
            "full_dg": "the preimage stabilizer has geometric reduced identity component containing the normal unipotent radical W=Ga4; by Theorems 9.4.1 and 9.7.6 the full stack is neither good nor adequate in any characteristic",
        },
        "literature": {
            "database": database,
            "files": {
                path.name: {"bytes": path.stat().st_size, "sha256": sha256(path)}
                for path in (GOOD_PDF, ADEQ_PDF, AOV_PDF, CORR_PDF)
            },
            "raw_and_clean_extracted_texts": extracted_texts,
            "primary_source_sections": {
                "0804.2242v3": ["Definition 4.1", "Theorem 4.16", "Theorem 6.6", "Definition 12.1", "Theorem 12.15", "Theorem 13.2"],
                "1005.2398v3": ["Definition 5.1.1", "Theorem 5.3.1", "Theorem 7.2.1", "Section 9.1 (Nagata classification)", "Theorem 9.1.4", "Theorem 9.4.1", "Theorem 9.7.6"],
                "math/0703310v1": ["Definition 2.9", "Proposition 2.10", "Theorem 2.19"],
                "doi:10.5802/aif.2869": ["discarded Lie-algebra second proof of Lemma 2.14", "replacement paragraph in Proposition 3.6", "no change to Definition 2.9, Proposition 2.10, or Theorem 2.19"],
            },
        },
        "quality_assurance": text_quality,
        "limitations": [
            "No unrestricted non-locally-separated coarse-moduli nonexistence theorem is claimed.",
            "No global adequate/good gluing of all unstable projective strata is claimed.",
            "The finite-degree invariant regressions are certificates, not proofs of the all-degree invariant-ring theorem.",
            "Proj being one point records the GIT base only; it does not erase stack inertia or arithmetic splitting of strict rational orbits.",
        ],
    }


def file_record(path: Path) -> dict[str, object]:
    return {"bytes": path.stat().st_size, "sha256": sha256(path)}


def build_manifest() -> dict[str, object]:
    files = [
        THEOREM,
        NOTES,
        Path(__file__).resolve(),
        CERT,
        DB,
        GOOD_PDF,
        GOOD_TXT,
        GOOD_CLEAN,
        ADEQ_PDF,
        ADEQ_TXT,
        ADEQ_CLEAN,
        AOV_PDF,
        AOV_TXT,
        AOV_CLEAN,
        CORR_PDF,
        CORR_TXT,
        CORR_CLEAN,
    ]
    for path in files:
        resolved = path.resolve()
        assert resolved.is_relative_to(ROOT) and resolved.exists() and resolved.stat().st_size > 0
    return {
        "schema": "CodexAIGC.q005-affine-moduli.manifest.v2",
        "scope": "isolated Q005 effective/rigidified/full-DG affine/projective moduli theorem; root database untouched",
        "files": {str(path.relative_to(ROOT)).replace("\\", "/"): file_record(path) for path in files},
        "replay": [
            "python -B CodexAIGC.verify_q005_affine_moduli.py",
            "python -B CodexAIGC.verify_q005_affine_moduli.py --check-only",
        ],
    }


def write_json(path: Path, value: dict[str, object]):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()

    extracted_texts = prepare_or_check_clean_texts(args.check_only)
    database = update_or_check_database(args.check_only)
    text_quality = text_quality_checks()
    expected_certificate = build_certificate(database, extracted_texts, text_quality)
    if args.check_only:
        actual_certificate = json.loads(CERT.read_text(encoding="utf-8"))
        assert actual_certificate == expected_certificate
        expected_manifest = build_manifest()
        actual_manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
        assert actual_manifest == expected_manifest
        print("Q005 affine/projective certificate: CHECK OK")
        return

    write_json(CERT, expected_certificate)
    write_json(MANIFEST, build_manifest())
    print("Q005 affine/projective certificate: GENERATED")


if __name__ == "__main__":
    main()
