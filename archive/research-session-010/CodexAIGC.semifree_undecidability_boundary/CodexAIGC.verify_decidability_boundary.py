from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import re
import tarfile
from pathlib import Path


ROOT = Path(__file__).resolve().parent
CERTIFICATE = ROOT / "CodexAIGC.certificate.json"
MANIFEST = ROOT / "CodexAIGC.manifest.json"

READ_PAPERS = {
    "2605.08122v1": 6,
    "2607.09667v3": 2,
    "1512.03570v1": 15,
}

EXPECTED_LAYOUT_ETX = {
    "2605.08122v1": 0,
    "2607.09667v3": 0,
    "1512.03570v1": 8,
}

GZIP_SINGLE_TEX = {
    "CodexAIGC.1612.04801v5.tar.gz",
    "CodexAIGC.1910.08455v4.tar.gz",
}

EXPECTED_COUNTS = {
    "found": 6,
    "downloaded": 5,
    "read": 3,
    "download_failed": 1,
    "queued_unread": 2,
}


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def strict_text(path: Path) -> str:
    data = path.read_bytes()
    text = data.decode("utf-8", errors="strict")
    for char in text:
        code = ord(char)
        if code < 32 and char not in "\n\r\t":
            raise AssertionError(f"forbidden control U+{code:04X} in {path.name}")
        if 0x7F <= code <= 0x9F:
            raise AssertionError(f"forbidden C1 control U+{code:04X} in {path.name}")
    if "\ufffd" in text:
        raise AssertionError(f"replacement character in {path.name}")
    return text


def raw_layout_text(path: Path) -> tuple[str, int]:
    """Decode a raw Poppler layout extraction and inventory its isolated controls.

    Form feed is the page separator emitted by ``pdftotext``.  Poppler also emits
    U+0003 at eight paragraph boundaries in the frozen 1512.03570v1 extraction.
    That artifact is permitted only here and is checked against an exact count;
    all authored text continues to go through ``strict_text``.
    """
    data = path.read_bytes()
    text = data.decode("utf-8", errors="strict")
    etx_count = 0
    for char in text:
        code = ord(char)
        if char == "\x03":
            etx_count += 1
            continue
        if code < 32 and char not in "\n\r\t\f":
            raise AssertionError(f"unexpected raw-layout control U+{code:04X} in {path.name}")
        if 0x7F <= code <= 0x9F:
            raise AssertionError(f"forbidden C1 control U+{code:04X} in {path.name}")
    if "\ufffd" in text:
        raise AssertionError(f"replacement character in {path.name}")
    return text, etx_count


def check_tex(text: str, name: str) -> None:
    if text.count(r"\(") != text.count(r"\)"):
        raise AssertionError(f"unbalanced inline TeX in {name}")
    standalone_open = len(re.findall(r"(?m)^\s*\\\[\s*$", text))
    standalone_close = len(re.findall(r"(?m)^\s*\\\]\s*$", text))
    if standalone_open != standalone_close:
        raise AssertionError(f"unbalanced display TeX in {name}")


def build_certificate() -> dict:
    papers_path = ROOT / "CodexAIGC.papers.json"
    papers_data = json.loads(strict_text(papers_path))
    papers = papers_data["papers"]
    titles = [entry["title"] for entry in papers]
    assert len(titles) == len(set(titles)) == 6
    assert papers_data["primary_key"] == "title"
    assert papers_data["survey_counts"] == EXPECTED_COUNTS

    statuses = {}
    for entry in papers:
        statuses[entry["status"]] = statuses.get(entry["status"], 0) + 1
        local_path = entry["local_path"]
        if local_path is not None:
            path = Path(local_path)
            assert path.is_file(), path
            assert ROOT in path.parents

    assert statuses == {
        "already_read": 3,
        "already_downloaded": 2,
        "download_failed": 1,
    }

    page_counts = {}
    layout_control_inventory = {}
    for arxiv_id, expected_pages in READ_PAPERS.items():
        summary = ROOT / f"CodexAIGC.{arxiv_id}.page_by_page.zh-CN.md"
        text = strict_text(summary)
        check_tex(text, summary.name)
        actual = len(re.findall(r"(?m)^## 第 \d+ 页$", text))
        assert actual == expected_pages, (arxiv_id, actual, expected_pages)
        page_counts[arxiv_id] = actual

        layout = ROOT / f"CodexAIGC.{arxiv_id}.layout.txt"
        layout_text, etx_count = raw_layout_text(layout)
        assert layout_text.count("\f") == expected_pages
        assert etx_count == EXPECTED_LAYOUT_ETX[arxiv_id]
        layout_control_inventory[arxiv_id] = {
            "form_feed_page_separators": layout_text.count("\f"),
            "raw_poppler_u0003": etx_count,
        }

    boundary_path = ROOT / "CodexAIGC.decidability_boundary.zh-CN.md"
    boundary = strict_text(boundary_path)
    check_tex(boundary, boundary_path.name)
    required_fragments = [
        "strict graded DG-isomorphism 是可判定的",
        "次数 \\(0\\) 生成元",
        "stable tame、quasi-isomorphism 或 derived Morita equivalence",
        "Anick 只能登记为高优先级文献缺口",
        "AI 辅助披露",
    ]
    for fragment in required_fragments:
        assert fragment in boundary, fragment

    markdown_files = sorted(ROOT.glob("CodexAIGC.*.md"))
    for path in markdown_files:
        text = strict_text(path)
        check_tex(text, path.name)
        assert "\t" not in text, path.name

    pdfs = sorted((ROOT / "CodexAIGC.papers").glob("CodexAIGC.*.pdf"))
    sources = sorted((ROOT / "CodexAIGC.sources").glob("CodexAIGC.*.tar.gz"))
    layouts = sorted(ROOT.glob("CodexAIGC.*.layout.txt"))
    assert len(pdfs) == 5
    assert len(sources) == 5
    assert len(layouts) == 3

    source_formats = {"tar_gzip": 0, "gzip_single_tex": 0}
    observed_single_tex = set()
    for path in sources:
        if tarfile.is_tarfile(path):
            with tarfile.open(path, mode="r:gz") as archive:
                assert archive.getnames()
            source_formats["tar_gzip"] += 1
            continue
        with gzip.open(path, mode="rb") as stream:
            source = stream.read()
        source.decode("utf-8", errors="strict")
        assert b"\\documentclass" in source
        source_formats["gzip_single_tex"] += 1
        observed_single_tex.add(path.name)
    assert source_formats == {"tar_gzip": 3, "gzip_single_tex": 2}
    assert observed_single_tex == GZIP_SINGLE_TEX

    return {
        "schema_version": 1,
        "verdict": "PASS",
        "page_summary_counts": page_counts,
        "raw_layout_control_inventory": layout_control_inventory,
        "survey_counts": EXPECTED_COUNTS,
        "status_counts": statuses,
        "download_inventory": {
            "pdf": len(pdfs),
            "source_files": len(sources),
            "source_file_formats": source_formats,
            "layout_texts_for_read_papers": len(layouts),
        },
        "mathematical_boundaries": {
            "general_semifree_stable_tame_quasi_morita_undecidable": True,
            "surveyed_2026_reductions_use_degree_zero_generators": True,
            "connected_nonnegative_quasi_morita_explicitly_open_in_2607_09667v3": True,
            "rivera_nonnegative_homological_not_identified_with_positive_cochain": True,
            "finite_field_positive_weight_strict_isomorphism_decidable_by_finite_enumeration": True,
            "stable_tame_not_identified_with_strict_isomorphism": True,
            "anick_full_text_not_read": True,
            "anick_official_page_has_no_abstract": True,
        },
    }


def payload_files() -> list[Path]:
    files = []
    for path in ROOT.rglob("*"):
        if not path.is_file():
            continue
        if path.name == MANIFEST.name:
            continue
        if "__pycache__" in path.parts or path.suffix == ".pyc":
            continue
        files.append(path)
    return sorted(files, key=lambda path: path.relative_to(ROOT).as_posix())


def build_manifest() -> dict:
    entries = []
    for path in payload_files():
        rel = path.relative_to(ROOT).as_posix()
        entries.append({
            "path": rel,
            "bytes": path.stat().st_size,
            "sha256": sha256(path),
        })
    return {
        "schema_version": 1,
        "package": "CodexAIGC.semifree_undecidability_boundary",
        "scope": "bounded literature audit of decidability boundaries",
        "entries": entries,
        "boundaries": [
            "Anick 1985 full text was not obtained or read",
            "the official Annals page for Anick 1985 contains metadata but no abstract; the theorem description remains secondary-source only",
            "1612.04801v5 and 1910.08455v4 were downloaded but not read page by page",
            "the 1612.04801v5 and 1910.08455v4 source downloads are gzip-compressed single TeX files despite their historical .tar.gz filenames",
            "no claim about connected quasi-isomorphism or derived Morita decidability is closed",
            "Rivera's connected nonnegative homological open problem is not identified with the project's positive cochain class",
            "the positive result concerns strict graded DG isomorphism over finite fields only",
            "raw pdftotext layouts are isolated artifacts; exact form-feed and U+0003 counts are verified separately from authored UTF-8 text",
        ],
    }


def verify_manifest() -> None:
    manifest = json.loads(strict_text(MANIFEST))
    expected_paths = {
        path.relative_to(ROOT).as_posix()
        for path in payload_files()
    }
    actual_paths = {entry["path"] for entry in manifest["entries"]}
    assert actual_paths == expected_paths
    for entry in manifest["entries"]:
        path = ROOT / entry["path"]
        assert path.is_file()
        assert path.stat().st_size == entry["bytes"]
        assert sha256(path) == entry["sha256"]


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()

    certificate = build_certificate()
    if args.check_only:
        frozen = json.loads(strict_text(CERTIFICATE))
        assert frozen == certificate
        verify_manifest()
        print("PASS: certificate, literature inventory, and manifest agree")
        return

    CERTIFICATE.write_text(
        json.dumps(certificate, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    MANIFEST.write_text(
        json.dumps(build_manifest(), ensure_ascii=False, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    print("PASS: generated certificate and manifest")


if __name__ == "__main__":
    main()
