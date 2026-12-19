#!/usr/bin/env python3
"""Fail-closed public-repository hygiene gate.

Scans the files Git tracks (and untracked files that are not gitignored) for:

* the previous repository name and internal-infrastructure strings
* overlay-network addresses in the carrier-grade NAT block and the related ULA prefix
* scratch, editor, and generated artifacts that should not be committed
* non-Lean files inside the ``QITFoundation/`` library tree

Denylist literals are assembled from fragments so this file does not contain
the contiguous strings it rejects. ``--self-test`` plants fixtures in a
temporary directory and also scans the real tree.
"""

from __future__ import annotations

import argparse
import contextlib
import io
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent

SKIP_WALK_DIRS = {".git", ".lake", "build", "__pycache__", ".venv", "venv", ".elan"}

SCRATCH_NAME_RE = re.compile(
    r"(^|[._-])(scratch|wip|tmp|untitled)([._-]|$)",
    re.IGNORECASE,
)
BAD_SUFFIXES = {".swp", ".swo", ".tmp", ".bak", ".orig", ".olean", ".pyc"}
BAD_BASENAMES = {".ds_store", "thumbs.db"}
GENERATED_PREFIXES = ("out/", ".lake/", "build/")


def _j(*parts: str) -> str:
    return "".join(parts)


def denylist_needles() -> list[str]:
    """Contiguous strings that must not appear in a public checkout."""
    base = [
        _j("foundation", "-ax"),
        _j("neo", "4j"),
        _j("Lean", "EDA"),
        _j("non", "locally"),
        _j("501", "(c)(3)"),
        _j("501", "c3"),
        _j("donor", " concept"),
        _j("tail", "scale"),
        _j("tail", "net"),
        _j(".ts", ".net"),
        _j("fd7a", ":115c"),
    ]
    expanded: list[str] = []
    for needle in base:
        expanded.append(needle)
        if "-" in needle:
            expanded.append(needle.replace("-", " "))
            expanded.append(needle.replace("-", ""))
    # Preserve order, drop duplicates.
    seen: set[str] = set()
    unique: list[str] = []
    for needle in expanded:
        key = needle.casefold()
        if key not in seen:
            seen.add(key)
            unique.append(needle)
    return unique


# Overlay-network CGNAT block: first octet 100, second octet 64 through 127.
# Octets may be zero-padded; values are compared as integers, so a leading zero
# does not hide an address in that block.
_IP4_RE = re.compile(r"\b100(?:\.(?:0*\d{1,3})){3}\b")


def iter_overlay_addresses(text: str):
    for match in _IP4_RE.finditer(text):
        try:
            octets = [int(part, 10) for part in match.group(0).split(".")]
        except ValueError:
            continue
        if len(octets) != 4 or any(octet > 255 for octet in octets):
            continue
        if 64 <= octets[1] <= 127:
            yield match


def _git_files(root: pathlib.Path) -> list[pathlib.Path] | None:
    """Tracked and untracked files, only when ``root`` is the git work tree."""
    try:
        top = subprocess.run(
            ["git", "-C", str(root), "rev-parse", "--show-toplevel"],
            check=False,
            capture_output=True,
            text=True,
        )
    except OSError:
        return None
    if top.returncode != 0:
        return None
    if pathlib.Path(top.stdout.strip()).resolve() != root.resolve():
        return None
    try:
        proc = subprocess.run(
            ["git", "-C", str(root), "ls-files", "-z", "--cached", "--others", "--exclude-standard"],
            check=False,
            capture_output=True,
        )
    except OSError:
        return None
    if proc.returncode != 0:
        return None
    paths: list[pathlib.Path] = []
    for raw in proc.stdout.split(b"\0"):
        if not raw:
            continue
        paths.append(root / raw.decode("utf-8", "surrogateescape"))
    return paths


def iter_files(root: pathlib.Path) -> list[pathlib.Path]:
    git_paths = _git_files(root)
    if git_paths is not None:
        return git_paths
    found: list[pathlib.Path] = []
    for path in root.rglob("*"):
        if not path.is_file():
            continue
        if any(part in SKIP_WALK_DIRS for part in path.relative_to(root).parts):
            continue
        found.append(path)
    return found


def _line_of(text: str, index: int) -> int:
    return text.count("\n", 0, index) + 1


def scan_path(root: pathlib.Path, path: pathlib.Path, needles: list[str]) -> list[str]:
    rel = path.relative_to(root).as_posix()
    findings: list[str] = []
    name = path.name
    if name.casefold() in BAD_BASENAMES or name.endswith("~"):
        findings.append(f"{rel}: scratch or editor artifact")
    if path.suffix.casefold() in BAD_SUFFIXES:
        findings.append(f"{rel}: generated or editor artifact ({path.suffix})")
    if SCRATCH_NAME_RE.search(name):
        findings.append(f"{rel}: scratch filename")
    for prefix in GENERATED_PREFIXES:
        if rel.startswith(prefix):
            findings.append(f"{rel}: generated path should stay untracked ({prefix[:-1]})")
    if rel.startswith("QITFoundation/") and path.suffix != ".lean":
        findings.append(f"{rel}: QITFoundation/ may contain only .lean sources")

    data = path.read_bytes()
    if b"\0" in data:
        findings.append(f"{rel}: binary file is not part of this source tree")
        return findings
    text = data.decode("utf-8", "replace")
    for needle in needles:
        for match in re.finditer(re.escape(needle), text, flags=re.IGNORECASE):
            findings.append(
                f"{rel}:{_line_of(text, match.start())}: forbidden public-repo string"
            )
            break
    for match in iter_overlay_addresses(text):
        findings.append(
            f"{rel}:{_line_of(text, match.start())}: overlay-network address"
        )
    return findings


def scan(root: pathlib.Path) -> list[str]:
    needles = denylist_needles()
    findings: list[str] = []
    for path in iter_files(root):
        if path.is_file():
            findings.extend(scan_path(root, path, needles))
    return findings


def _assert_source_has_no_needles() -> None:
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    folded = src.casefold()
    for needle in denylist_needles():
        if needle.casefold() in folded:
            raise AssertionError(
                "hygiene script source contains a contiguous denylist string"
            )
    for planted_ip in (
        ".".join(["100", "64", "0", "1"]),
        ".".join(["100", "064", "0", "1"]),
    ):
        if planted_ip in src:
            raise AssertionError("hygiene script source contains a planted overlay address")
    if any(iter_overlay_addresses(src)):
        raise AssertionError("hygiene script source matches an overlay-network address")


def _assert_hyphen_variants(needles: list[str]) -> None:
    folded = {needle.casefold() for needle in needles}
    hyphenated = [needle for needle in needles if "-" in needle]
    if not hyphenated:
        raise AssertionError("denylist lost its hyphenated needles")
    for needle in hyphenated:
        if needle.replace("-", " ").casefold() not in folded:
            raise AssertionError("hyphenated denylist needle is missing its spaced variant")
        if needle.replace("-", "").casefold() not in folded:
            raise AssertionError("hyphenated denylist needle is missing its compact variant")


def _expect_findings(label: str, root: pathlib.Path) -> None:
    found = scan(root)
    if not found:
        raise AssertionError(f"self-test fixture was not rejected: {label}")
    print(f"PASS (hygiene fixture rejected): {label}")


def _expect_clean(label: str, root: pathlib.Path) -> None:
    found = scan(root)
    if found:
        raise AssertionError(f"self-test fixture was rejected unexpectedly: {label}: {found}")
    print(f"PASS (hygiene fixture accepted): {label}")


def run_self_test() -> None:
    _assert_source_has_no_needles()
    needles = denylist_needles()
    _assert_hyphen_variants(needles)
    with tempfile.TemporaryDirectory(prefix="qit-hygiene-") as tmp:
        base = pathlib.Path(tmp)
        for index, needle in enumerate(needles):
            fixture = base / f"fixture-{index}"
            fixture.mkdir()
            (fixture / "note.md").write_text(f"prefix {needle} suffix\n", encoding="utf-8")
            _expect_findings(f"needle {index}", fixture)

        ip = ".".join(["100", "64", "0", "1"])
        ip_root = base / "ip"
        ip_root.mkdir()
        (ip_root / "hosts.txt").write_text(f"peer {ip} end\n", encoding="utf-8")
        _expect_findings("cgnat address", ip_root)

        padded = ".".join(["100", "064", "0", "1"])
        padded_root = base / "padded-ip"
        padded_root.mkdir()
        (padded_root / "hosts.txt").write_text(f"peer {padded} end\n", encoding="utf-8")
        _expect_findings("zero-padded cgnat address", padded_root)

        outside = ".".join(["100", "63", "1", "1"])
        padded_outside = ".".join(["100", "063", "0", "1"])
        above = ".".join(["100", "128", "0", "1"])
        clean = base / "clean"
        clean.mkdir()
        (clean / "numbers.md").write_text(
            f"scale {outside} and {padded_outside} and {above} and value 100.0 and 50.0, 100.0\n"
            "sorry is a Lean term discussed in documentation.\n",
            encoding="utf-8",
        )
        _expect_clean("floats and out-of-range addresses", clean)

        scratch = base / "scratch-name"
        scratch.mkdir()
        (scratch / "scratch.md").write_text("notes\n", encoding="utf-8")
        _expect_findings("scratch filename", scratch)

        lib = base / "lib"
        (lib / "QITFoundation").mkdir(parents=True)
        (lib / "QITFoundation" / "notes.md").write_text("hello\n", encoding="utf-8")
        _expect_findings("non-lean library file", lib)

        empty = base / "empty"
        empty.mkdir()
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            status_code = run_gate(empty)
        if status_code == 0 or "no files to scan" not in err.getvalue():
            raise AssertionError("empty hygiene root was accepted")
        print("PASS (hygiene fixture rejected): empty root")

    print("PASS (hygiene self-test fixtures)")


def run_gate(root: pathlib.Path) -> int:
    files = [path for path in iter_files(root) if path.is_file()]
    if not files:
        print(f"repo hygiene FAILED: no files to scan under {root}", file=sys.stderr)
        return 1
    findings = scan(root)
    if findings:
        print("repo hygiene FAILED:", file=sys.stderr)
        for item in findings:
            print(f"  {item}", file=sys.stderr)
        return 1
    print(f"repo hygiene passed ({len(files)} files scanned)")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=pathlib.Path, default=ROOT)
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run planted fixtures, then scan --root.",
    )
    args = parser.parse_args(argv)
    if args.self_test:
        run_self_test()
    return run_gate(args.root.resolve())


if __name__ == "__main__":
    raise SystemExit(main())
