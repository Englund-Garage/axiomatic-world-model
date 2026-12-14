#!/usr/bin/env python3
"""Validate structural, DAG, aux-exclusion, and reverse-BFS provenance invariants on QIT_DEP_GRAPH.json.

All checks raise explicit exceptions (never `assert`) so running under `python3 -O` or
`PYTHONOPTIMIZE=1` never weakens validation.
"""

from __future__ import annotations

import argparse
import collections
import json
import pathlib
import re
import sys


_SCRIPT_DIR = str(pathlib.Path(__file__).resolve().parent)
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)

from check_orphan_modules import (
    extract_axqm_imports,
    extract_qit_imports,
    format_module_name,
    path_to_module_parts,
)

DEFAULT_ROOT = pathlib.Path(__file__).resolve().parent.parent
VALID_EDGE_SCOPES = {"type", "value", "ctor", "induct", "recrule"}


class DepGraphValidationError(ValueError):
    pass


MATCH_AUX_RE = re.compile(r"^match_[0-9]+(?:_[0-9]+)*$")
EQ_AUX_RE = re.compile(r"^eq_(?:def|unfold|[0-9]+(?:_[0-9]+)*)$")
PROOF_AUX_RE = re.compile(r"(?:\.|^)_proof_[0-9]+(?:_[0-9]+)*(?:\.|$)")


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise DepGraphValidationError(msg)


def _load_disk_qit_imports(
    root: pathlib.Path,
) -> tuple[dict[str, list[str]], dict[str, list[str]]]:
    entry = root / "QITFoundation.lean"
    lib_dir = root / "QITFoundation"
    _require(entry.is_file() and lib_dir.is_dir(), f"Missing QITFoundation tree under {root}")
    disk_files = [
        entry,
        *[
            p
            for p in sorted(lib_dir.rglob("*.lean"))
            if not any(part.startswith(".") for part in p.relative_to(root).parts)
        ],
    ]
    qit_out: dict[str, list[str]] = {}
    axqm_out: dict[str, list[str]] = {}
    for p in disk_files:
        name = format_module_name(path_to_module_parts(root, p))
        qit_out[name] = sorted({format_module_name(imp) for imp in extract_qit_imports(p)})
        axqm_out[name] = sorted({format_module_name(imp) for imp in extract_axqm_imports(p)})
    return qit_out, axqm_out


def validate_dep_graph_data(
    d: dict,
    extra_roots: tuple[str, ...] = (),
    root: pathlib.Path | None = DEFAULT_ROOT,
    inventory: set[tuple[str, str]] | None = None,
) -> dict:
    s = d["summary"]
    _require(s["qit_module_count"] >= 270, f"qit_module_count too small: {s}")
    _require(s["axqm_module_count"] > 0 and s["module_edge_count"] > 0, f"missing axqm/module edges: {s}")
    _require(s["qit_declaration_count"] > 0 and s["declaration_edge_count"] > 0, f"missing decls/edges: {s}")
    _require(s["axqm_postulate_grounded_declarations"] > 0, f"zero grounded decls: {s}")

    mod_names = [m["name"] for m in d["modules"]]
    mod_name_set = set(mod_names)
    _require(len(mod_names) == len(mod_name_set), "duplicate module names in modules list")
    mod_by_name = {m["name"]: m for m in d["modules"]}
    mod_kind_map = {m["name"]: m["kind"] for m in d["modules"]}
    _require(
        len(mod_names) == s["qit_module_count"] + s["axqm_module_count"],
        f"module count mismatch vs summary: {len(mod_names)} vs {s}",
    )
    if root is not None:
        disk_qit, disk_axqm = _load_disk_qit_imports(root)
        actual_qit_mods = {m["name"] for m in d["modules"] if m["kind"] == "QITFoundation"}
        expected_qit_mods = set(disk_qit.keys()) | set(extra_roots)
        _require(
            actual_qit_mods == expected_qit_mods,
            f"QITFoundation module inventory mismatch vs disk: missing={sorted(expected_qit_mods - actual_qit_mods)[:5]}, "
            f"extra={sorted(actual_qit_mods - expected_qit_mods)[:5]}",
        )
        for m_name, exp_imps in disk_qit.items():
            got_imps = sorted(mod_by_name[m_name]["qit_imports"])
            _require(
                got_imps == exp_imps,
                f"QIT source import mismatch on {m_name}: missing={sorted(set(exp_imps) - set(got_imps))[:5]}, "
                f"extra={sorted(set(got_imps) - set(exp_imps))[:5]}",
            )
            got_axqm = sorted(mod_by_name[m_name]["axqm_imports"])
            exp_axqm = disk_axqm[m_name]
            _require(
                got_axqm == exp_axqm,
                f"AxQM/ToMathlib source import mismatch on {m_name}: missing={sorted(set(exp_axqm) - set(got_axqm))[:5]}, "
                f"extra={sorted(set(got_axqm) - set(exp_axqm))[:5]}",
            )
    qit_mod_cnt = sum(1 for m in d["modules"] if m["kind"] == "QITFoundation")
    axqm_mod_cnt = sum(1 for m in d["modules"] if m["kind"] in {"AxQM", "ToMathlib"})
    post_mod_cnt = sum(1 for m in d["modules"] if m.get("is_axqm_postulate"))
    _require(qit_mod_cnt == s["qit_module_count"], f"qit_module_count mismatch: {qit_mod_cnt} vs {s}")
    _require(axqm_mod_cnt == s["axqm_module_count"], f"axqm_module_count mismatch: {axqm_mod_cnt} vs {s}")
    _require(
        post_mod_cnt == s["axqm_postulate_module_count"],
        f"axqm_postulate_module_count mismatch: {post_mod_cnt} vs {s}",
    )
    for m in d["modules"]:
        _require(
            m.get("is_axqm_postulate") == m["name"].startswith("AxQM.Postulates."),
            f"is_axqm_postulate flag mismatch on module {m['name']}",
        )
        _require(
            m["name"] not in m["qit_imports"] and m["name"] not in m["axqm_imports"],
            f"self-import in module {m['name']}",
        )
        _require(
            len(m["qit_imports"]) == len(set(m["qit_imports"]))
            and len(m["axqm_imports"]) == len(set(m["axqm_imports"])),
            f"duplicate import entries in module {m['name']}",
        )
        for imp in m["qit_imports"]:
            _require(
                mod_kind_map.get(imp) == "QITFoundation",
                f"module {m['name']}.qit_imports contains non-QIT module {imp!r}",
            )
        for imp in m["axqm_imports"]:
            _require(
                mod_kind_map.get(imp) in {"AxQM", "ToMathlib"},
                f"module {m['name']}.axqm_imports contains non-AxQM module {imp!r}",
            )

    _require(len(d["module_edges"]) == s["module_edge_count"], f"module_edge_count mismatch: {len(d['module_edges'])} vs {s}")
    mod_edge_keys = [(e["from"], e["to"]) for e in d["module_edges"]]
    _require(len(mod_edge_keys) == len(set(mod_edge_keys)), "duplicate module_edges")
    _require(
        all(e["from"] in mod_name_set and e["to"] in mod_name_set for e in d["module_edges"]),
        "dangling module edge",
    )
    _require(all(e["from"] != e["to"] for e in d["module_edges"]), "self-loop in module_edges")

    expected_mod_edges = {
        (m["name"], imp, m["kind"], mod_kind_map[imp])
        for m in d["modules"]
        for imp in (m["qit_imports"] + m["axqm_imports"])
    }
    actual_mod_edges = {
        (e["from"], e["to"], e["from_kind"], e["to_kind"]) for e in d["module_edges"]
    }
    _require(
        actual_mod_edges == expected_mod_edges,
        f"module_edges mismatch vs module imports: extra={sorted(actual_mod_edges - expected_mod_edges)[:5]}, "
        f"missing={sorted(expected_mod_edges - actual_mod_edges)[:5]}",
    )

    mod_adj: dict[str, list[str]] = collections.defaultdict(list)
    indeg = {m: 0 for m in mod_name_set}
    for e in d["module_edges"]:
        mod_adj[e["from"]].append(e["to"])
        indeg[e["to"]] += 1
    mq = collections.deque([m for m, deg in indeg.items() if deg == 0])
    seen_mods = 0
    while mq:
        cur = mq.popleft()
        seen_mods += 1
        for nxt in mod_adj[cur]:
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                mq.append(nxt)
    _require(seen_mods == len(mod_name_set), f"cycle in module_edges ({seen_mods}/{len(mod_name_set)} acyclic)")

    root_mod = d.get("root_module")
    _require(root_mod in mod_name_set, f"missing or unknown root_module: {root_mod!r}")
    reach_seeds = [root_mod, *[r for r in extra_roots if r in mod_name_set]]
    reachable_mods = set(reach_seeds)
    rq = collections.deque(reach_seeds)
    while rq:
        cur = rq.popleft()
        for nxt in mod_adj[cur]:
            if nxt not in reachable_mods:
                reachable_mods.add(nxt)
                rq.append(nxt)
    unreached = mod_name_set - reachable_mods
    _require(
        not unreached,
        f"{len(unreached)} unreachable module(s) from root {root_mod!r}: {sorted(unreached)[:5]}",
    )
    _require(
        any(e["from_kind"] == "AxQM" and e["to_kind"] == "AxQM" for e in d["module_edges"]),
        "missing AxQM->AxQM module edges",
    )

    decl_names = [x["name"] for x in d["declarations"]]
    _require(len(decl_names) == len(set(decl_names)), "duplicate declaration names in declarations")
    _require(
        len(d["declarations"]) == s["declaration_count"],
        f"declaration_count mismatch: {len(d['declarations'])} vs {s}",
    )
    decl_map = {x["name"]: x for x in d["declarations"]}
    for x in d["declarations"]:
        _require(
            x["module"] in mod_kind_map,
            f"declaration {x['name']} references unknown module {x['module']!r}",
        )
        _require(
            x["package_kind"] == mod_kind_map[x["module"]],
            f"declaration {x['name']} package_kind={x['package_kind']!r} mismatches module kind {mod_kind_map[x['module']]!r}",
        )

    qit_decl_pairs = {(x["module"], x["name"]) for x in d["declarations"] if x["package_kind"] == "QITFoundation"}
    qit_decl_names = {x["name"] for x in d["declarations"] if x["package_kind"] == "QITFoundation"}
    if inventory is not None:
        _require(
            qit_decl_pairs == inventory,
            f"QITFoundation declaration inventory mismatch: missing={sorted(inventory - qit_decl_pairs)[:5]}, "
            f"extra={sorted(qit_decl_pairs - inventory)[:5]}",
        )
    qit_decl_cnt = len(qit_decl_names)
    axqm_decl_cnt = sum(1 for x in d["declarations"] if x["package_kind"] in {"AxQM", "ToMathlib"})
    grounded_cnt = sum(
        1
        for x in d["declarations"]
        if x["package_kind"] == "QITFoundation" and x["transitive_axqm_postulate_modules"]
    )
    _require(qit_decl_cnt == s["qit_declaration_count"], f"qit_declaration_count mismatch: {qit_decl_cnt} vs {s}")
    _require(
        axqm_decl_cnt == s["reachable_axqm_declaration_count"],
        f"reachable_axqm_declaration_count mismatch: {axqm_decl_cnt} vs {s}",
    )
    _require(
        grounded_cnt == s["axqm_postulate_grounded_declarations"],
        f"axqm_postulate_grounded_declarations mismatch: {grounded_cnt} vs {s}",
    )

    _require(
        len(d["declaration_edges"]) == s["declaration_edge_count"],
        f"declaration_edge_count mismatch: {len(d['declaration_edges'])} vs {s}",
    )
    edges = [(e["from"], e["to"], e["scope"]) for e in d["declaration_edges"]]
    _require(len(edges) == len(set(edges)), "duplicate declaration_edges")
    _require(
        all(e["from"] in decl_map and e["to"] in decl_map for e in d["declaration_edges"]),
        "dangling declaration edge",
    )
    for e in d["declaration_edges"]:
        _require(
            e.get("scope") in VALID_EDGE_SCOPES,
            f"invalid declaration edge scope {e.get('scope')!r} on {e}",
        )
        _require(
            e["from_kind"] == decl_map[e["from"]]["package_kind"]
            and e["to_kind"] == decl_map[e["to"]]["package_kind"],
            f"declaration edge kind mismatch on {e}",
        )

    fwd_adj: dict[str, list[str]] = collections.defaultdict(list)
    for e in d["declaration_edges"]:
        fwd_adj[e["from"]].append(e["to"])
    qit_decl_seeds = [x["name"] for x in d["declarations"] if x["package_kind"] == "QITFoundation"]
    fwd_seen = set(qit_decl_seeds)
    fq = collections.deque(qit_decl_seeds)
    while fq:
        cur = fq.popleft()
        for nxt in fwd_adj[cur]:
            if nxt not in fwd_seen:
                fwd_seen.add(nxt)
                fq.append(nxt)
    unreachable_axqm = [
        x["name"]
        for x in d["declarations"]
        if x["package_kind"] in {"AxQM", "ToMathlib"} and x["name"] not in fwd_seen
    ]
    _require(
        not unreachable_axqm,
        f"{len(unreachable_axqm)} AxQM/ToMathlib declaration(s) unreachable from QITFoundation: {unreachable_axqm[:5]}",
    )

    dir_qit: dict[str, set[str]] = collections.defaultdict(set)
    dir_axqm: dict[str, set[str]] = collections.defaultdict(set)
    dir_post: dict[str, set[str]] = collections.defaultdict(set)
    for e in d["declaration_edges"]:
        src, dst = e["from"], e["to"]
        dst_decl = decl_map[dst]
        if dst_decl["package_kind"] == "QITFoundation":
            dir_qit[src].add(dst)
        elif dst_decl["package_kind"] in {"AxQM", "ToMathlib"}:
            dir_axqm[src].add(dst)
            if mod_by_name[dst_decl["module"]]["is_axqm_postulate"]:
                dir_post[src].add(dst)
    for x in d["declarations"]:
        nm = x["name"]
        _require(
            sorted(dir_qit[nm]) == sorted(x["direct_qit_deps"])
            and len(x["direct_qit_deps"]) == len(set(x["direct_qit_deps"])),
            f"direct_qit_deps mismatch on {nm}",
        )
        _require(
            sorted(dir_axqm[nm]) == sorted(x["direct_axqm_deps"])
            and len(x["direct_axqm_deps"]) == len(set(x["direct_axqm_deps"])),
            f"direct_axqm_deps mismatch on {nm}",
        )
        _require(
            sorted(dir_post[nm]) == sorted(x["direct_axqm_postulates"])
            and len(x["direct_axqm_postulates"]) == len(set(x["direct_axqm_postulates"])),
            f"direct_axqm_postulates mismatch on {nm}",
        )

    by_user = {x["user_name"]: x for x in d["declarations"]}
    bad_aux = []
    for x in d["declarations"]:
        uname = x["user_name"]
        last = uname.rsplit(".", 1)[-1]
        parent = uname.rsplit(".", 1)[0] if "." in uname else ""
        parent_kind = by_user.get(parent, {}).get("decl_kind")
        parent_last = parent.rsplit(".", 1)[-1] if parent else ""
        if last in {"inj", "injEq"} and parent_kind == "ctor":
            bad_aux.append(uname)
        elif x.get("is_congr_aux", False):
            bad_aux.append(uname)
        elif MATCH_AUX_RE.match(last) and (
            parent_kind in {"def", "inductive"} or MATCH_AUX_RE.match(parent_last)
        ):
            bad_aux.append(uname)
        elif EQ_AUX_RE.match(last) and (parent_kind == "def" or MATCH_AUX_RE.match(parent_last)):
            bad_aux.append(uname)
        elif PROOF_AUX_RE.search(uname):
            bad_aux.append(uname)
    _require(not bad_aux, f"unexpected compiler aux decls: {bad_aux[:10]}")

    rev_adj = collections.defaultdict(list)
    for e in d["declaration_edges"]:
        rev_adj[e["to"]].append(e["from"])

    expected = {x["name"]: set() for x in d["declarations"]}
    postulate_mods = sorted(
        {x["module"] for x in d["declarations"] if x["module"].startswith("AxQM.Postulates.")}
    )
    decls_by_mod = collections.defaultdict(list)
    for x in d["declarations"]:
        decls_by_mod[x["module"]].append(x["name"])
    for pm in postulate_mods:
        seen = set(decls_by_mod[pm])
        q = collections.deque(seen)
        while q:
            cur = q.popleft()
            expected[cur].add(pm)
            for prv in rev_adj[cur]:
                if prv not in seen:
                    seen.add(prv)
                    q.append(prv)

    expected_hist: collections.Counter[str] = collections.Counter()
    for decl in d["declarations"]:
        got = set(decl["transitive_axqm_postulate_modules"])
        exp = expected[decl["name"]]
        _require(
            got == exp,
            f"provenance mismatch on {decl['name']}: extra={sorted(got - exp)}, missing={sorted(exp - got)}",
        )
        if decl["package_kind"] == "QITFoundation" and exp:
            for pm in exp:
                expected_hist[pm] += 1
    _require(
        dict(expected_hist) == d.get("axqm_postulate_grounding_counts"),
        f"axqm_postulate_grounding_counts mismatch vs verified transitive sets",
    )
    return s


def main() -> int:
    parser = argparse.ArgumentParser(description="Validate QIT_DEP_GRAPH.json invariants.")
    parser.add_argument("path", nargs="?", default="out/QIT_DEP_GRAPH.json")
    parser.add_argument(
        "--extra-root",
        action="append",
        default=[],
        help="Additional root module name for overlay reachability tests.",
    )
    parser.add_argument(
        "--root",
        type=pathlib.Path,
        default=DEFAULT_ROOT,
        help="Repository root for on-disk QITFoundation inventory and import parity check.",
    )
    parser.add_argument(
        "--inventory",
        type=pathlib.Path,
        default=None,
        help="Independent Lean environment QIT declaration inventory file.",
    )
    args = parser.parse_args()
    json_path = pathlib.Path(args.path)
    with json_path.open(encoding="utf-8") as f:
        data = json.load(f)
    inv_path = args.inventory
    if inv_path is None:
        candidate = json_path.parent / "QIT_DECL_INVENTORY.txt"
        if candidate.is_file():
            inv_path = candidate
    inv_set: set[tuple[str, str]] | None = None
    if args.inventory is not None and not args.inventory.is_file():
        print(f"DepGraph JSON FAILED: missing inventory file {args.inventory}", file=sys.stderr)
        return 1
    if inv_path is not None and inv_path.is_file():
        inv_set = set()
        for lineno, raw_line in enumerate(inv_path.read_text(encoding="utf-8").splitlines(), 1):
            line = raw_line.strip()
            if not line:
                continue
            try:
                parsed = json.loads(line)
            except json.JSONDecodeError as exc:
                print(
                    f"DepGraph JSON FAILED: malformed inventory row {lineno} in {inv_path}: {exc}",
                    file=sys.stderr,
                )
                return 1
            if not (
                isinstance(parsed, list)
                and len(parsed) == 2
                and all(isinstance(part, str) and part for part in parsed)
            ):
                print(
                    f"DepGraph JSON FAILED: malformed inventory row {lineno} in {inv_path}: {raw_line!r}",
                    file=sys.stderr,
                )
                return 1
            inv_set.add((parsed[0], parsed[1]))
    try:
        summary = validate_dep_graph_data(
            data,
            extra_roots=tuple(args.extra_root),
            root=args.root.resolve(),
            inventory=inv_set,
        )
    except DepGraphValidationError as exc:
        print(f"DepGraph JSON FAILED: {exc}", file=sys.stderr)
        return 1
    print("DepGraph JSON OK:", summary)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
