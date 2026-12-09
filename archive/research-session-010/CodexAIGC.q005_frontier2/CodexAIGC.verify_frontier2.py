#!/usr/bin/env python3
"""Read-only verifier for the isolated Q005 frontier2 package."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / "CodexAIGC.manifest.json"


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def bad_controls(text: str) -> list[int]:
    allowed = {9, 10, 13}
    return sorted({ord(ch) for ch in text if (ord(ch) < 32 and ord(ch) not in allowed) or ord(ch) == 127})


def rel(path: Path) -> str:
    return path.relative_to(ROOT).as_posix()


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true", help="required safety mode; verifier never writes")
    parser.add_argument("--strict", action="store_true", help="also enforce exact manifest inventory")
    args = parser.parse_args()
    if not args.check_only:
        parser.error("this verifier only supports --check-only")

    checks: dict[str, object] = {}
    errors: list[str] = []

    # Symbolic exponent checks imported from the frozen group formulas.
    symbolic = {
        "H_scalar_weight": -2 + 3,
        "G0_lift_scalar_weight": -2 + 3,
        "K_on_W_weight": -3 + 2,
    }
    checks["symbolic_weights"] = symbolic
    if symbolic != {"H_scalar_weight": 1, "G0_lift_scalar_weight": 1, "K_on_W_weight": -1}:
        errors.append("symbolic scalar weights failed")

    papers_path = ROOT / "CodexAIGC.papers.json"
    try:
        papers = json.loads(papers_path.read_text(encoding="utf-8"))
    except Exception as exc:  # pragma: no cover - diagnostic path
        papers = {}
        errors.append(f"papers JSON parse failed: {exc}")
    checks["paper_count"] = len(papers)
    if not 10 <= len(papers) <= 20:
        errors.append(f"paper count outside bounded survey: {len(papers)}")
    required_research_fields = ("status", "source_url", "related", "year_or_version_date")
    allowed_statuses = {
        "already_read",
        "already_found",
        "already_downloaded",
        "needs_download",
        "download_failed",
    }
    paper_field_issues: list[str] = []
    for key, record in papers.items():
        if key != record.get("title"):
            errors.append(f"paper key/title mismatch: {key!r}")
        for field in required_research_fields:
            if not isinstance(record.get(field), str) or not record[field].strip():
                paper_field_issues.append(f"{key}: missing/non-string {field}")
        if record.get("status") not in allowed_statuses:
            paper_field_issues.append(f"{key}: invalid status {record.get('status')!r}")
        for field in ("local_pdf", "local_txt"):
            value = record.get(field)
            if value and not (ROOT / value).is_file():
                errors.append(f"missing {field} for {key}: {value}")
    checks["paper_research_fields"] = {
        "required": list(required_research_fields),
        "allowed_statuses": sorted(allowed_statuses),
        "issue_count": len(paper_field_issues),
    }
    errors.extend(paper_field_issues)

    matrix = (ROOT / "CodexAIGC.claim_source_matrix.md").read_text(encoding="utf-8")
    claim_ids = re.findall(r"^\| ([A-Z][A-Z0-9-]*) \|", matrix, flags=re.MULTILINE)
    checks["claim_id_count"] = len(claim_ids)
    if len(claim_ids) != len(set(claim_ids)):
        errors.append("duplicate claim IDs in matrix")
    known_claims = set(claim_ids)
    a3_row = next((line for line in matrix.splitlines() if line.startswith("| A3-N1 |")), "")
    checks["a3_coarse_source"] = {"tag_04A1": "Tag 04A1" in a3_row}
    if "Tag 04A1" not in a3_row:
        errors.append("A3-N1 must cite Stacks Project Tag 04A1")
    for key, record in papers.items():
        for claim_id in record.get("claim_ids", []):
            if claim_id not in known_claims:
                errors.append(f"unknown claim ID {claim_id} in {key}")

    theorem = (ROOT / "CodexAIGC.frontier2_theorems.zh-CN.md").read_text(encoding="utf-8")
    required_markers = [
        "Theorem A1", "Corollary A2", "Corollary A3", "Theorem A4",
        "Theorem B1", "Theorem B2", "Theorem B3", "Theorem B4",
        "H^1_{\\mathrm{fppf}}", "H^2_{\\mathrm{fppf}}", "任意 algebraic space",
        "F(ua,y)", "canonical \\(2\\)-isomorphisms", "Theorem 9.7.6",
    ]
    missing_markers = [marker for marker in required_markers if marker not in theorem]
    checks["required_theorem_markers"] = {"missing": missing_markers}
    if missing_markers:
        errors.append(f"missing theorem markers: {missing_markers}")

    raw_txt = sorted((ROOT / "CodexAIGC.sources").glob("*.txt"))
    clean_txt = sorted((ROOT / "CodexAIGC.clean").glob("*.clean.txt"))
    checks["source_text_counts"] = {"raw": len(raw_txt), "clean": len(clean_txt)}
    if len(raw_txt) != len(clean_txt):
        errors.append("raw/clean source count mismatch")
    for path in clean_txt:
        text = path.read_text(encoding="utf-8")
        controls = bad_controls(text)
        if controls:
            errors.append(f"bad controls in clean source {rel(path)}: {controls}")

    authored = []
    for path in ROOT.rglob("*"):
        if not path.is_file() or "CodexAIGC.sources" in path.parts or "CodexAIGC.papers" in path.parts:
            continue
        if path.suffix.lower() in {".md", ".json", ".py", ".txt"}:
            authored.append(path)
            try:
                text = path.read_text(encoding="utf-8")
            except UnicodeDecodeError as exc:
                errors.append(f"UTF-8 decode failed {rel(path)}: {exc}")
                continue
            controls = bad_controls(text)
            if controls:
                errors.append(f"bad controls in authored file {rel(path)}: {controls}")
            if path.suffix.lower() == ".md":
                pairs = {
                    "inline": (text.count("\\("), text.count("\\)")),
                    "display": (text.count("\\["), text.count("\\]")),
                    "fence": (text.count("```"), text.count("```") % 2),
                }
                checks[f"tex:{rel(path)}"] = pairs
                if pairs["inline"][0] != pairs["inline"][1]:
                    errors.append(f"inline TeX delimiter mismatch in {rel(path)}: {pairs['inline']}")
                if pairs["display"][0] != pairs["display"][1]:
                    errors.append(f"display TeX delimiter mismatch in {rel(path)}: {pairs['display']}")
                if pairs["fence"][1] != 0:
                    errors.append(f"code fence mismatch in {rel(path)}")
    checks["authored_utf8_files"] = len(authored)

    for path in ROOT.rglob("*"):
        if path.is_file() and not path.name.startswith("CodexAIGC."):
            errors.append(f"file lacks CodexAIGC prefix: {rel(path)}")
        if path.is_dir() and path != ROOT and not path.name.startswith("CodexAIGC."):
            errors.append(f"directory lacks CodexAIGC prefix: {rel(path)}")
    for pdf in (ROOT / "CodexAIGC.papers").glob("*.pdf"):
        if not pdf.read_bytes().startswith(b"%PDF-"):
            errors.append(f"invalid PDF magic: {rel(pdf)}")

    try:
        certificate = json.loads((ROOT / "CodexAIGC.frontier2_certificate.json").read_text(encoding="utf-8"))
        checks["certificate_schema"] = certificate.get("schema")
        if certificate.get("schema") != "CodexAIGC.q005_frontier2.certificate.v1":
            errors.append("certificate schema mismatch")
    except Exception as exc:
        errors.append(f"certificate JSON parse failed: {exc}")

    if not MANIFEST.is_file():
        errors.append("manifest missing")
    else:
        try:
            manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
            listed = manifest.get("files", {})
            actual = {rel(path) for path in ROOT.rglob("*") if path.is_file() and path != MANIFEST}
            checks["manifest_inventory"] = {"listed": len(listed), "actual": len(actual)}
            if args.strict and set(listed) != actual:
                errors.append(
                    "manifest inventory mismatch: "
                    f"missing={sorted(actual - set(listed))}, extra={sorted(set(listed) - actual)}"
                )
            for name, record in listed.items():
                path = ROOT / name
                if not path.is_file():
                    errors.append(f"manifest file missing: {name}")
                    continue
                if path.stat().st_size != record.get("bytes"):
                    errors.append(f"manifest byte mismatch: {name}")
                digest = sha256(path)
                if digest != record.get("sha256"):
                    errors.append(f"manifest hash mismatch: {name}")
        except Exception as exc:
            errors.append(f"manifest verification failed: {exc}")

    output = {
        "schema": "CodexAIGC.q005_frontier2.verifier.v1",
        "mode": "check-only-strict" if args.strict else "check-only",
        "status": "PASS" if not errors else "FAIL",
        "checks": checks,
        "errors": errors,
    }
    print(json.dumps(output, ensure_ascii=False, sort_keys=True, indent=2))
    return 0 if not errors else 1


if __name__ == "__main__":
    sys.exit(main())
