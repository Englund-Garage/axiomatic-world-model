#!/usr/bin/env python3
"""Fast textual gate for proof holes in the QITFoundation library sources.

Masks comments and string literals, then rejects code tokens ``sorry``,
``admit``, ``native_decide``, and ``ofReduceBool``, and any ``axiom``
declaration. This is a precheck. ``scripts/AxiomAudit.lean`` remains the
kernel check: it sees elaborated declarations, including ones a text scan
cannot interpret.

``--self-test`` plants temporary modules and then scans the real tree.
"""

from __future__ import annotations

import argparse
import contextlib
import io
import pathlib
import re
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent

TOKEN_RE = re.compile(r"\b(sorry|admit|native_decide|ofReduceBool|sorryAx)\b")
# Attributes may sit on the declaration line (`@[simp] axiom`) or on preceding
# lines. Modifiers may follow the attributes.
AXIOM_RE = re.compile(
    r"(?m)^[ \t]*"
    r"(?:(?:@\[[^\]]*\]|@[A-Za-z_][A-Za-z0-9_'.]*)[ \t]*(?:\n[ \t]*)?)*"
    r"(?:(?:private|protected|unsafe|noncomputable|scoped|local|partial)[ \t]+)*"
    r"axiom\b"
)


def mask_non_code(text: str) -> str:
    """Replace comments and string literals with spaces, keeping newlines."""
    chars = list(text)
    n = len(chars)
    i = 0

    def blank(start: int, end: int) -> None:
        for k in range(start, end):
            if chars[k] != "\n":
                chars[k] = " "

    while i < n:
        c = chars[i]
        nxt = chars[i + 1] if i + 1 < n else ""
        if c == "-" and nxt == "-":
            j = i
            while j < n and chars[j] != "\n":
                j += 1
            blank(i, j)
            i = j
            continue
        if c == "/" and nxt == "-":
            depth = 1
            j = i + 2
            while j < n and depth:
                if j + 1 < n and chars[j] == "/" and chars[j + 1] == "-":
                    depth += 1
                    j += 2
                elif j + 1 < n and chars[j] == "-" and chars[j + 1] == "/":
                    depth -= 1
                    j += 2
                else:
                    j += 1
            blank(i, j)
            i = j
            continue
        if c == '"':
            j = i + 1
            while j < n:
                if chars[j] == "\\" and j + 1 < n:
                    j += 2
                    continue
                if chars[j] == '"':
                    j += 1
                    break
                j += 1
            blank(i, j)
            i = j
            continue
        i += 1
    return "".join(chars)


def lean_sources(root: pathlib.Path) -> list[pathlib.Path]:
    paths: list[pathlib.Path] = []
    entry = root / "QITFoundation.lean"
    if entry.is_file():
        paths.append(entry)
    lib = root / "QITFoundation"
    if lib.is_dir():
        paths.extend(sorted(lib.rglob("*.lean")))
    return paths


def scan_text(rel: str, text: str) -> list[str]:
    masked = mask_non_code(text)
    findings: list[str] = []
    for match in TOKEN_RE.finditer(masked):
        line = masked.count("\n", 0, match.start()) + 1
        findings.append(f"{rel}:{line}: forbidden proof token {match.group(1)}")
    for match in AXIOM_RE.finditer(masked):
        line = masked.count("\n", 0, match.start()) + 1
        findings.append(f"{rel}:{line}: axiom declaration")
    return findings


def scan(root: pathlib.Path) -> list[str]:
    findings: list[str] = []
    for path in lean_sources(root):
        text = path.read_text(encoding="utf-8", errors="replace")
        rel = path.relative_to(root).as_posix()
        findings.extend(scan_text(rel, text))
    return findings


def _write(root: pathlib.Path, name: str, body: str) -> None:
    path = root / "QITFoundation" / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(body, encoding="utf-8")


def run_self_test() -> None:
    cases = [
        ("sorry-term", "theorem planted : True := sorry\n", True),
        ("admit-term", "theorem planted : True := by admit\n", True),
        ("native-decide", "theorem planted : True := by native_decide\n", True),
        ("of-reduce-bool", "theorem planted : True := by exact Lean.ofReduceBool _\n", True),
        ("axiom-decl", "axiom planted : False\n", True),
        ("private-axiom", "private axiom planted : False\n", True),
        ("attribute-axiom", "@[simp]\naxiom planted : False\n", True),
        ("inline-attribute-axiom", "@[simp] axiom planted : False\n", True),
        (
            "inline-attributes-private-axiom",
            "@[simp] @[inline] private axiom planted : False\n",
            True,
        ),
        ("comment-sorry", "/- sorry admit native_decide axiom -/\ntheorem planted : True := trivial\n", False),
        ("line-comment", "-- sorry\ntheorem planted : True := trivial\n", False),
        ("string-sorry", 'theorem planted : True := trivial\n#eval "sorry"\n', False),
        (
            "nested-comment",
            "/- outer /- sorry -/ still -/\ntheorem planted : True := trivial\n",
            False,
        ),
    ]
    with tempfile.TemporaryDirectory(prefix="qit-surface-") as tmp:
        base = pathlib.Path(tmp)
        for label, body, should_fail in cases:
            fixture = base / label
            _write(fixture, "Planted.lean", body)
            found = scan(fixture)
            if should_fail and not found:
                raise AssertionError(f"self-test fixture was not rejected: {label}")
            if not should_fail and found:
                raise AssertionError(
                    f"self-test fixture was rejected unexpectedly: {label}: {found}"
                )
            status = "rejected" if should_fail else "accepted"
            print(f"PASS (proof-surface fixture {status}): {label}")
        empty = base / "empty-root"
        empty.mkdir()
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            status_code = gate(empty)
        if status_code == 0 or "no Lean sources" not in err.getvalue():
            raise AssertionError("empty proof-surface root was accepted")
        print("PASS (proof-surface fixture rejected): empty root")
    print("PASS (proof-surface self-test fixtures)")


def gate(root: pathlib.Path) -> int:
    sources = lean_sources(root)
    if not sources:
        print(
            f"proof surface scan FAILED: no Lean sources under {root}",
            file=sys.stderr,
        )
        return 1
    findings = scan(root)
    if findings:
        print("proof surface scan FAILED:", file=sys.stderr)
        for item in findings:
            print(f"  {item}", file=sys.stderr)
        return 1
    print(f"proof surface scan passed ({len(sources)} Lean files)")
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
    return gate(args.root.resolve())


if __name__ == "__main__":
    raise SystemExit(main())
