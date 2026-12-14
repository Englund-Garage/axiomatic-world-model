#!/usr/bin/env python3
"""Orphan-module and transitive-import gate for QITFoundation (mk_all equivalent).

Verifies that every `.lean` file under `QITFoundation/` is transitively imported
by `QITFoundation.lean`, and that no header `QITFoundation.*` import points to a
missing file. Parses only Lean module headers (ignoring comments and strings,
handling multi-line `import` and `import/- comment -/Module` syntax).
"""

from __future__ import annotations

import argparse
import collections
import pathlib
import sys

HEADER_MODIFIERS = {"public", "meta"}


def tokenize_lean_header(text: str) -> list[str]:
    """Tokenize Lean source preserving `«...»` guillemet components intact.

    Replaces line/block comments with token boundaries and collapses string literals
    to `""` so whitespace, dots, or `--` inside `«...»` are never split or stripped.
    """
    tokens: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if ch.isspace():
            i += 1
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if i + 1 < n and text[i] == "/" and text[i + 1] == "-":
                    depth += 1
                    i += 2
                elif i + 1 < n and text[i] == "-" and text[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            continue
        if ch == '"':
            i += 1
            while i < n:
                if text[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                if text[i] == '"':
                    i += 1
                    break
                i += 1
            tokens.append('""')
            continue

        start = i
        buf: list[str] = []
        while i < n:
            c = text[i]
            nx = text[i + 1] if i + 1 < n else ""
            if c == "«":
                buf.append(c)
                i += 1
                while i < n and text[i] != "»":
                    buf.append(text[i])
                    i += 1
                if i < n and text[i] == "»":
                    buf.append("»")
                    i += 1
                continue
            if c.isspace() or c == '"' or (c == "-" and nx == "-") or (c == "/" and nx == "-"):
                break
            buf.append(c)
            i += 1
        if i == start:
            buf.append(text[i])
            i += 1
        tokens.append("".join(buf))
    return tokens


def split_module_components(tok: str) -> list[str] | None:
    """Split a Lean module identifier into unquoted components, keeping `«...»` intact."""
    parts: list[str] = []
    cur: list[str] = []
    i = 0
    n = len(tok)
    if n == 0 or tok == '""':
        return None
    while i < n:
        c = tok[i]
        if c == "«":
            end = tok.find("»", i + 1)
            if end == -1:
                return None
            # Guillemet must wrap the component cleanly when starting at component boundary.
            cur.append(tok[i + 1 : end])
            i = end + 1
            continue
        if c == ".":
            if not cur:
                return None
            parts.append("".join(cur))
            cur = []
            i += 1
            continue
        cur.append(c)
        i += 1
    if not cur:
        return None
    parts.append("".join(cur))
    return parts


def _is_id_first(ch: str) -> bool:
    return ch.isalpha() or ch == "_"


def _is_id_rest(ch: str) -> bool:
    return ch.isalnum() or ch in {"_", "'", "!", "?"}


def _needs_lean_escape(part: str) -> bool:
    if not part or not _is_id_first(part[0]):
        return True
    return any(not _is_id_rest(ch) for ch in part[1:])


def format_module_name(parts: tuple[str, ...]) -> str:
    """Format module components identically to Lean 4's `Name.toString` escaping."""
    return ".".join(f"«{part}»" if _needs_lean_escape(part) else part for part in parts)


def path_to_module_parts(root: pathlib.Path, path: pathlib.Path) -> tuple[str, ...]:
    rel = path.relative_to(root)
    return (*rel.parent.parts, rel.stem)


def parts_to_path(root: pathlib.Path, parts: tuple[str, ...]) -> pathlib.Path:
    return root.joinpath(*parts[:-1], f"{parts[-1]}.lean")


def extract_imports(
    path: pathlib.Path, prefixes: frozenset[str] = frozenset({"QITFoundation"})
) -> list[tuple[str, ...]]:
    """Extract header imports whose top-level package is in `prefixes`."""
    tokens = tokenize_lean_header(path.read_text(encoding="utf-8"))
    imports: list[tuple[str, ...]] = []
    i = 0
    n = len(tokens)
    while i < n:
        tok = tokens[i]
        if tok in {"module", "prelude"}:
            i += 1
            continue
        j = i
        while j < n and tokens[j] in HEADER_MODIFIERS:
            j += 1
        if j < n and tokens[j] == "import":
            j += 1
            if j < n and tokens[j] == "all":
                j += 1
            if j >= n:
                break
            parts = split_module_components(tokens[j])
            if parts and parts[0] in prefixes:
                imports.append(tuple(parts))
            i = j + 1
            continue
        # First non-header token ends Lean's `Module.header`.
        break
    return imports


def extract_qit_imports(path: pathlib.Path) -> list[tuple[str, ...]]:
    """Extract `QITFoundation*` imports strictly from the Lean module header tokens."""
    return extract_imports(path, frozenset({"QITFoundation"}))


def extract_axqm_imports(path: pathlib.Path) -> list[tuple[str, ...]]:
    """Extract `AxQM*` and `ToMathlib*` imports strictly from the Lean module header tokens."""
    return extract_imports(path, frozenset({"AxQM", "ToMathlib"}))


def check_orphan_modules(root: pathlib.Path) -> tuple[bool, dict[str, object]]:
    entry_file = root / "QITFoundation.lean"
    lib_dir = root / "QITFoundation"
    if not entry_file.is_file():
        return False, {"error": f"Missing entry file: {entry_file}"}
    if not lib_dir.is_dir():
        return False, {"error": f"Missing library directory: {lib_dir}"}

    on_disk: dict[tuple[str, ...], pathlib.Path] = {
        path_to_module_parts(root, p): p
        for p in sorted(lib_dir.rglob("*.lean"))
        if not any(part.startswith(".") for part in p.relative_to(root).parts)
    }

    root_key = ("QITFoundation",)
    reachable: set[tuple[str, ...]] = set()
    missing_targets: list[tuple[str, str]] = []
    queue: collections.deque[tuple[tuple[str, ...], pathlib.Path]] = collections.deque(
        [(root_key, entry_file)]
    )
    visited_sources: set[tuple[str, ...]] = set()

    while queue:
        src_parts, src_path = queue.popleft()
        if src_parts in visited_sources:
            continue
        visited_sources.add(src_parts)
        for imp_parts in extract_qit_imports(src_path):
            if imp_parts == root_key:
                continue
            target = parts_to_path(root, imp_parts)
            if not target.is_file():
                missing_targets.append((format_module_name(src_parts), format_module_name(imp_parts)))
                continue
            if imp_parts not in reachable:
                reachable.add(imp_parts)
                queue.append((imp_parts, target))

    orphans = sorted(format_module_name(k) for k in (set(on_disk.keys()) - reachable))
    ok = (not orphans) and (not missing_targets)
    return ok, {
        "on_disk_count": len(on_disk),
        "reachable_count": len(reachable),
        "orphans": orphans,
        "missing_targets": missing_targets,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--root",
        type=pathlib.Path,
        default=pathlib.Path(__file__).resolve().parent.parent,
        help="Repository root containing QITFoundation.lean and QITFoundation/",
    )
    args = parser.parse_args(argv)
    ok, info = check_orphan_modules(args.root.resolve())
    if "error" in info:
        print(f"orphan-module check FAILED: {info['error']}", file=sys.stderr)
        return 1
    if ok:
        print(
            f"orphan-module check passed: {info['on_disk_count']} modules on disk, "
            f"{info['reachable_count']} transitively imported by QITFoundation.lean, 0 orphans."
        )
        return 0
    for src, imp in info["missing_targets"]:
        print(
            f"orphan-module check FAILED: {src} imports missing module {imp}",
            file=sys.stderr,
        )
    for mod in info["orphans"]:
        print(
            f"orphan-module check FAILED: {mod} is not transitively imported by QITFoundation.lean",
            file=sys.stderr,
        )
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
