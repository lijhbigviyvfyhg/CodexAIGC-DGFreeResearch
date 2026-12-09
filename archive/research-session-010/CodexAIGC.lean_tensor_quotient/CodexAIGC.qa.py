from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path


PACKAGE = Path(__file__).resolve().parent
MANIFEST = PACKAGE / "CodexAIGC.manifest.json"


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def read_utf8(path: Path) -> str:
    raw = path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise AssertionError(f"UTF-8 BOM is forbidden: {path.name}")
    text = raw.decode("utf-8", errors="strict")
    bad = [
        (index, ord(char))
        for index, char in enumerate(text)
        if (ord(char) < 32 and char != "\n") or ord(char) == 127
    ]
    if bad:
        raise AssertionError(f"control/TAB/CR characters in {path.name}: {bad[:5]}")
    return text


def check_markdown(path: Path, text: str) -> None:
    pairs = ((r"\(", r"\)"), (r"\[", r"\]"))
    for opening, closing in pairs:
        if text.count(opening) != text.count(closing):
            raise AssertionError(
                f"unbalanced TeX delimiters in {path.name}: "
                f"{opening}={text.count(opening)}, {closing}={text.count(closing)}"
            )
    if text.count("$$") % 2:
        raise AssertionError(f"unbalanced display TeX delimiter in {path.name}")

    lines = text.splitlines()
    index = 0
    while index < len(lines):
        if lines[index].startswith("|"):
            block: list[str] = []
            while index < len(lines) and lines[index].startswith("|"):
                block.append(lines[index])
                index += 1
            if len(block) >= 2 and re.fullmatch(r"\|(?:\s*:?-+:?\s*\|)+", block[1]):
                widths = [line.count("|") for line in block]
                if len(set(widths)) != 1:
                    raise AssertionError(
                        f"inconsistent GFM table column count in {path.name}: {widths}"
                    )
            continue
        index += 1


def main() -> int:
    manifest = json.loads(read_utf8(MANIFEST))
    assert manifest["package"] == "CodexAIGC.lean_tensor_quotient"
    assert manifest["toolchain"] == "leanprover/lean4:v4.31.0"
    assert manifest["mathlib"] is False

    listed: set[str] = set()
    for record in manifest["files"]:
        name = record["name"]
        assert name.startswith("CodexAIGC."), name
        assert name not in listed, name
        listed.add(name)
        path = (PACKAGE / name).resolve()
        assert path.parent == PACKAGE, name
        assert path.is_file(), name
        assert path.stat().st_size == record["bytes"], name
        assert sha256(path) == record["sha256"], name

    permanent = {
        path.name
        for path in PACKAGE.iterdir()
        if path.is_file()
        and path.name != MANIFEST.name
        and path.suffix.lower() in {".lean", ".md", ".ps1", ".py"}
    }
    assert permanent == listed, (sorted(permanent - listed), sorted(listed - permanent))

    for path in PACKAGE.iterdir():
        if path.is_file() and path.suffix.lower() != ".olean":
            assert path.name.startswith("CodexAIGC."), path.name
            text = read_utf8(path)
            if path.suffix.lower() == ".md":
                check_markdown(path, text)

    main_source = read_utf8(PACKAGE / "CodexAIGC.TensorQuotient.lean")
    forbidden = {
        "sorry/admit": r"\b(?:sorry|admit)\b",
        "custom axiom declaration": r"(?m)^\s*axiom\b",
        "unsafe declaration": r"(?m)^\s*unsafe\b",
        "explicit opaque declaration": r"(?m)^\s*opaque\b",
    }
    for label, pattern in forbidden.items():
        if re.search(pattern, main_source):
            raise AssertionError(f"{label} found in main Lean source")

    audit = read_utf8(PACKAGE / "CodexAIGC.TensorQuotientAudit.lean")
    for theorem in manifest["theorem_surface"]:
        if f"#check {theorem}" not in audit and f"#print axioms {theorem}" not in audit:
            raise AssertionError(f"theorem missing from audit client: {theorem}")

    dependency = manifest["dependency"]
    dependency_path = (PACKAGE / dependency["source_relative_path"]).resolve()
    dependency_manifest = (PACKAGE / dependency["manifest_relative_path"]).resolve()
    assert dependency_path.is_file(), dependency_path
    assert dependency_manifest.is_file(), dependency_manifest
    assert sha256(dependency_path) == dependency["source_sha256"]
    assert sha256(dependency_manifest) == dependency["manifest_sha256"]

    validation = manifest["validation"]
    assert validation["status"] == "PASS"
    assert validation["sorry"] == 0
    assert validation["admit"] == 0
    assert validation["custom_axiom_declarations"] == 0
    assert validation["unsafe_declarations"] == 0
    assert validation["explicit_opaque_declarations"] == 0

    print(
        "PASS: manifest hashes, dependency binding, UTF-8/control/TAB, "
        "Lean declaration hygiene, TeX delimiters, and GFM tables"
    )
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        raise
