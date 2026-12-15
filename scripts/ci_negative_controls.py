#!/usr/bin/env python3
"""Fail-closed positive and negative CI control suite for QITFoundation (Issue #7).

Verifies that:
  1. Positive controls pass (`check_orphan_modules.py`, `AxiomAudit.lean`, `VacuityAudit.lean`),
  2. Orphan-module checks fail closed on missing source roots and unimported `.lean` files even
     when multiline strings look like imports,
  3. `AxiomAudit.lean` fails closed BOTH on local spliced fixtures AND on a separately compiled
     `.olean` library module (`QITFoundation.CompiledProbe`) containing:
       - a bare `sorry` theorem,
       - a `sorry` inside an unused `private def`,
       - a `sorry` inside an `opaque` declaration,
       - an unused `private axiom`,
       - `native_decide`,
       - an `unsafe def` (`isImportedQitDecl && ci.isUnsafe`),
       - a mutual-recursion cycle (`probeCycleA` <-> `probeCycleB`) with `sorry`,
  4. `VacuityAudit.lean` fails closed on:
       - a trivial `True` / `∃ _, True` witness,
       - a contradictory `False → ...` premise,
       - a positive statement in a counterexample slot (`lacks Not/Ne/False`),
       - a falsification statement in a witness slot (including duplicate counterexamples),
       - a theorem that does not reference the target predicate,
       - a dropped required registry target or duplicate registry targets,
  5. A real `lake build --wfail` target fails closed on compiler/linter warnings.
"""

from __future__ import annotations

import os
import pathlib
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
SCRIPTS = ROOT / "scripts"


def run_cmd(
    cmd: list[str],
    *,
    env: dict[str, str] | None = None,
    cwd: pathlib.Path = ROOT,
) -> subprocess.CompletedProcess[str]:
    merged_env = os.environ.copy()
    if env:
        merged_env.update(env)
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        env=merged_env,
        text=True,
        capture_output=True,
        check=False,
    )


def assert_fails(label: str, proc: subprocess.CompletedProcess[str], *needles: str) -> None:
    combined = proc.stdout + "\n" + proc.stderr
    if proc.returncode == 0:
        raise AssertionError(
            f"[NEGATIVE CONTROL FAILED TO REJECT] {label}\nstdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    for needle in needles:
        if needle and needle not in combined:
            raise AssertionError(
                f"[NEGATIVE CONTROL REJECTED WITH UNEXPECTED MESSAGE] {label}\n"
                f"expected substring: {needle!r}\ncombined output:\n{combined}"
            )
    print(f"PASS (negative rejected as expected): {label}")


def assert_passes(label: str, proc: subprocess.CompletedProcess[str]) -> None:
    if proc.returncode != 0:
        raise AssertionError(
            f"[POSITIVE CONTROL FAILED] {label}\nstdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    print(f"PASS (positive): {label}")


def splice_before_eval(script_path: pathlib.Path, insertion: str) -> str:
    text = script_path.read_text(encoding="utf-8")
    marker = "open Lean Elab Command in\n#eval"
    if marker not in text:
        raise RuntimeError(f"Expected marker not found in {script_path}")
    return text.replace(marker, insertion + "\n\n" + marker, 1)


def run_axiom_negative(label: str, snippet: str, expected_substr: str) -> None:
    content = splice_before_eval(SCRIPTS / "AxiomAudit.lean", snippet)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(content)
        tmp_path = pathlib.Path(tf.name)
    try:
        proc = run_cmd(["lake", "env", "lean", str(tmp_path)])
        assert_fails(label, proc, expected_substr)
    finally:
        tmp_path.unlink(missing_ok=True)


def run_vacuity_negative(
    label: str, snippet: str, registry_expr: str, *expected_substrs: str
) -> None:
    text = (SCRIPTS / "VacuityAudit.lean").read_text(encoding="utf-8")
    target_line = "  QITFoundationVacuityGate.verifyVacuityRegistry (← getEnv) QITFoundationVacuityGate.vacuityRegistry"
    if target_line not in text:
        raise RuntimeError("Expected registry call not found in scripts/VacuityAudit.lean")
    marker = "open Lean Elab Command in\n#eval"
    patched = text.replace(marker, snippet + "\n\n" + marker, 1).replace(
        target_line,
        f"  QITFoundationVacuityGate.verifyVacuityRegistry (← getEnv) ({registry_expr})",
        1,
    )
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(patched)
        tmp_path = pathlib.Path(tf.name)
    try:
        proc = run_cmd(["lake", "env", "lean", str(tmp_path)])
        assert_fails(label, proc, *expected_substrs)
    finally:
        tmp_path.unlink(missing_ok=True)


def test_orphan_controls() -> None:
    assert_passes(
        "check_orphan_modules.py on repository root",
        run_cmd([sys.executable, str(SCRIPTS / "check_orphan_modules.py")]),
    )

    # Positive & disambiguation controls: guillemet components with spaces, `--`, `.`, and `-`
    # (`QITFoundation.«A.B»` -> A.B.lean vs `QITFoundation.A.B` -> A/B.lean; `A-B.lean` -> `«A-B»`).
    with tempfile.TemporaryDirectory() as td:
        hdr_dir = pathlib.Path(td)
        (hdr_dir / "QITFoundation" / "A").mkdir(parents=True)
        (hdr_dir / "QITFoundation" / "A B.lean").write_text("theorem a : True := trivial\n", encoding="utf-8")
        (hdr_dir / "QITFoundation" / "A--B.lean").write_text("theorem b : True := trivial\n", encoding="utf-8")
        (hdr_dir / "QITFoundation" / "A-B.lean").write_text("theorem ab_hyph : True := trivial\n", encoding="utf-8")
        (hdr_dir / "QITFoundation" / "A.B.lean").write_text("theorem ab_dot : True := trivial\n", encoding="utf-8")
        (hdr_dir / "QITFoundation" / "A" / "B.lean").write_text("theorem ab_dir : True := trivial\n", encoding="utf-8")
        (hdr_dir / "QITFoundation.lean").write_text(
            "import\n  QITFoundation.«A B»\nimport/- c -/QITFoundation.«A--B»\n"
            "import QITFoundation.«A-B»\nimport QITFoundation.«A.B»\nimport QITFoundation.A.B\n",
            encoding="utf-8",
        )
        assert_passes(
            "check_orphan_modules.py resolves spaces, `--`, `-`, and quoted dots (`A.B.lean` vs `A/B.lean`)",
            run_cmd([sys.executable, str(SCRIPTS / "check_orphan_modules.py"), "--root", str(hdr_dir)]),
        )
        (hdr_dir / "QITFoundation.lean").write_text(
            "import QITFoundation.«A B»\nimport QITFoundation.«A--B»\nimport QITFoundation.A.B\n",
            encoding="utf-8",
        )
        assert_fails(
            "check_orphan_modules.py detects unimported A.B.lean and A-B.lean using Lean-style guillemets",
            run_cmd([sys.executable, str(SCRIPTS / "check_orphan_modules.py"), "--root", str(hdr_dir)]),
            "QITFoundation.«A.B»",
            "QITFoundation.«A-B»",
        )

    with tempfile.TemporaryDirectory() as td:
        missing_root = pathlib.Path(td) / "missing_tree"
        missing_root.mkdir()
        (missing_root / "QITFoundation.lean").write_text("", encoding="utf-8")
        assert_fails(
            "check_orphan_modules.py fails closed when QITFoundation/ dir is missing",
            run_cmd([sys.executable, str(SCRIPTS / "check_orphan_modules.py"), "--root", str(missing_root)]),
            "Missing library directory",
        )
        assert_fails(
            "AxiomAudit.lean fails closed when QIT_AUDIT_ROOT/QITFoundation is missing",
            run_cmd(
                ["lake", "env", "lean", str(SCRIPTS / "AxiomAudit.lean")],
                env={"QIT_AUDIT_ROOT": str(missing_root)},
            ),
            "source directory not found",
        )

    # Negative control: unimported file + fake import inside a multiline string literal.
    with tempfile.TemporaryDirectory() as td:
        tmp_root = pathlib.Path(td)
        fake_header_str = '\ndef _docFake : String := "\nimport QITFoundation.OrphanProbe\n"\n'
        (tmp_root / "QITFoundation.lean").write_text(
            (ROOT / "QITFoundation.lean").read_text(encoding="utf-8") + fake_header_str,
            encoding="utf-8",
        )
        dst_qit = tmp_root / "QITFoundation"
        shutil.copytree(ROOT / "QITFoundation", dst_qit)
        orphan_file = dst_qit / "OrphanProbe.lean"
        orphan_file.write_text("theorem orphan_probe : True := trivial\n", encoding="utf-8")

        assert_fails(
            "check_orphan_modules.py detects QITFoundation/OrphanProbe.lean despite string-literal fake import",
            run_cmd([sys.executable, str(SCRIPTS / "check_orphan_modules.py"), "--root", str(tmp_root)]),
            "QITFoundation.OrphanProbe",
        )
        assert_fails(
            "AxiomAudit.lean detects unimported QITFoundation/OrphanProbe.lean via QIT_AUDIT_ROOT",
            run_cmd(
                ["lake", "env", "lean", str(SCRIPTS / "AxiomAudit.lean")],
                env={"QIT_AUDIT_ROOT": str(tmp_root)},
            ),
            "QITFoundation.OrphanProbe",
        )


def _compile_qit_overlay(probe_dir: pathlib.Path, mod_leaf: str, source: str) -> None:
    """Symlink built QITFoundation `.olean`s into `probe_dir` and compile `QITFoundation.<mod_leaf>`."""
    qit_build_lib = ROOT / ".lake" / "build" / "lib" / "lean"
    root_olean = probe_dir / "QITFoundation.olean"
    if not root_olean.exists():
        os.symlink(qit_build_lib / "QITFoundation.olean", root_olean)
    pkg_dir = probe_dir / "QITFoundation"
    pkg_dir.mkdir(parents=True, exist_ok=True)
    for child in (qit_build_lib / "QITFoundation").iterdir():
        dst = pkg_dir / child.name
        if not dst.exists():
            os.symlink(child, dst)
    probe_src = pkg_dir / f"{mod_leaf}.lean"
    probe_olean = pkg_dir / f"{mod_leaf}.olean"
    probe_src.write_text(source, encoding="utf-8")
    compile_proc = run_cmd(
        [
            "lake",
            "env",
            "sh",
            "-c",
            f'LEAN_PATH="{probe_dir}:$LEAN_PATH" lean --root="{probe_dir}" -o "{probe_olean}" "{probe_src}"',
        ]
    )
    assert_passes(f"compile QITFoundation.{mod_leaf} overlay .olean", compile_proc)


def test_compiled_olean_probe_control() -> None:
    """Compile a separate `QITFoundation.CompiledProbe` .olean and audit it via import."""
    with tempfile.TemporaryDirectory() as td:
        probe_dir = pathlib.Path(td)
        _compile_qit_overlay(
            probe_dir,
            "CompiledProbe",
            """import QITFoundation

private axiom probePrivateAxiom : False

private def probeUnusedPrivateSorry : Nat := sorry

opaque probeOpaqueSorry : Nat := sorry

theorem probeNativeDecide : 1 + 1 = 2 := by native_decide

unsafe def probeUnsafeDef : Nat := 0

mutual
  def probeCycleA : Nat → Nat
    | 0 => sorry
    | n + 1 => probeCycleB n
  def probeCycleB : Nat → Nat
    | 0 => 1
    | n + 1 => probeCycleA n
end
""",
        )

        audit_text = (SCRIPTS / "AxiomAudit.lean").read_text(encoding="utf-8")
        runner = probe_dir / "RunCompiledProbeAudit.lean"
        runner.write_text(
            audit_text.replace(
                "import QITFoundation\n",
                "import QITFoundation\nimport QITFoundation.CompiledProbe\n",
                1,
            ),
            encoding="utf-8",
        )
        audit_proc = run_cmd(
            [
                "lake",
                "env",
                "sh",
                "-c",
                f'LEAN_PATH="{probe_dir}:$LEAN_PATH" lean "{runner}"',
            ],
            env={"QIT_AUDIT_ROOT": str(ROOT)},
        )
        assert_fails(
            "AxiomAudit rejects imported .olean private axiom/sorry, opaque sorry, native_decide, unsafe def, and mutual cycle",
            audit_proc,
            "probePrivateAxiom",
            "probeUnusedPrivateSorry",
            "probeOpaqueSorry",
            "probeNativeDecide",
            "probeUnsafeDef",
            "_unsafe_decl",
            "probeCycleB",
        )


def test_axiom_controls() -> None:
    assert_passes(
        "AxiomAudit.lean on clean repository",
        run_cmd(["lake", "env", "lean", "-DwarningAsError=true", str(SCRIPTS / "AxiomAudit.lean")]),
    )
    test_compiled_olean_probe_control()
    run_axiom_negative(
        "AxiomAudit rejects bare sorry theorem",
        "theorem planted_sorry_thm : 1 = 2 := by sorry",
        "sorryAx",
    )
    run_axiom_negative(
        "AxiomAudit rejects sorry inside unused private def",
        "private def planted_unused_private_sorry : Nat := sorry",
        "sorryAx",
    )
    run_axiom_negative(
        "AxiomAudit rejects sorry inside opaque declaration",
        "opaque planted_opaque_sorry : Nat := sorry",
        "sorryAx",
    )
    run_axiom_negative(
        "AxiomAudit rejects unused private axiom",
        "private axiom planted_unused_private_axiom : False",
        "planted_unused_private_axiom",
    )
    run_axiom_negative(
        "AxiomAudit rejects native_decide (auxiliary native axiom / trustCompiler)",
        "theorem planted_native_decide : 1 + 1 = 2 := by native_decide",
        "_native.native_decide",
    )


def test_vacuity_controls() -> None:
    assert_passes(
        "VacuityAudit.lean on clean repository",
        run_cmd(["lake", "env", "lean", "-DwarningAsError=true", str(SCRIPTS / "VacuityAudit.lean")]),
    )
    run_vacuity_negative(
        "VacuityAudit rejects trivial ∃ _, True witness",
        "theorem planted_trivial_witness : ∃ _ : Nat, True := ⟨0, trivial⟩",
        "⟨``Native.Fock.IsThermal, true, ``planted_trivial_witness, ``QITFoundationVacuity.isThermal_counterexample⟩ :: QITFoundationVacuityGate.vacuityRegistry.tail!",
        "trivial `True` conclusion",
    )
    run_vacuity_negative(
        "VacuityAudit rejects False → ... premise",
        "theorem planted_false_premise : False → Native.Fock.IsThermal 1 (Native.Fock.thermalState 1 (le_refl (0 : ℝ))) := False.elim",
        "⟨``Native.Fock.IsThermal, true, ``planted_false_premise, ``QITFoundationVacuity.isThermal_counterexample⟩ :: []",
        "contradictory `False` premise",
    )
    run_vacuity_negative(
        "VacuityAudit rejects counterexample without Not/Ne/False conclusion",
        "theorem planted_nonneg_counterexample : ∃ ρ : Native.Fock.FState 1, Native.Fock.IsThermal 1 ρ := QITFoundationVacuity.isThermal_witness",
        "[⟨``Native.Fock.IsThermal, true, ``QITFoundationVacuity.isThermal_witness, ``planted_nonneg_counterexample⟩]",
        "lacks strict grounded falsification conclusion",
    )
    run_vacuity_negative(
        "VacuityAudit rejects vacuous self-implication ∀ ρ, P ρ → P ρ as witness",
        "theorem planted_tautology_witness : ∀ ρ : Native.Fock.FState 1, Native.Fock.IsThermal 1 ρ → Native.Fock.IsThermal 1 ρ := fun _ h => h",
        "[⟨``Native.Fock.IsThermal, true, ``planted_tautology_witness, ``QITFoundationVacuity.isThermal_counterexample⟩]",
        "vacuous/unwitnessed implication",
    )
    run_vacuity_negative(
        "VacuityAudit rejects vacuous premise counterexample ∀ ρ, P ρ → (0 : Nat) ≠ 1",
        "theorem planted_vacuous_counterexample : ∀ ρ : Native.Fock.FState 1, Native.Fock.IsThermal 1 ρ → (0 : Nat) ≠ 1 := fun _ _ => Nat.zero_ne_one",
        "[⟨``Native.Fock.IsThermal, true, ``QITFoundationVacuity.isThermal_witness, ``planted_vacuous_counterexample⟩]",
        "vacuous/unwitnessed implication",
        "lacks strict grounded falsification conclusion",
    )
    run_vacuity_negative(
        "VacuityAudit rejects identical counterexample in both witness and counterexample slots",
        "def planted_noop : Nat := 0",
        "[⟨``Native.Fock.IsThermal, true, ``QITFoundationVacuity.isThermal_counterexample, ``QITFoundationVacuity.isThermal_counterexample⟩]",
        "witness and counterexample must be distinct",
        "has negated/falsification conclusion",
    )
    run_vacuity_negative(
        "VacuityAudit rejects distinct negated theorem in witness slot",
        """
theorem planted_neg_witness : ∃ ρ : Native.Fock.FState 1, ¬ Native.Fock.IsThermal 1 ρ :=
  QITFoundationVacuity.isThermal_counterexample
""",
        "[⟨``Native.Fock.IsThermal, true, ``planted_neg_witness, ``QITFoundationVacuity.isThermal_counterexample⟩]",
        "has negated/falsification conclusion",
    )
    run_vacuity_negative(
        "VacuityAudit rejects statement ignoring target predicate",
        "theorem planted_unrelated_witness : (1 : Nat) = 1 := rfl",
        "[⟨``Native.Fock.IsThermal, true, ``planted_unrelated_witness, ``QITFoundationVacuity.isThermal_counterexample⟩]",
        "does not reference target",
    )
    run_vacuity_negative(
        "VacuityAudit rejects duplicate target in registry",
        "def planted_dup_target : Nat := 0",
        "⟨``Native.Fock.IsThermal, true, ``QITFoundationVacuity.isThermal_witness, ``QITFoundationVacuity.isThermal_counterexample⟩ :: QITFoundationVacuityGate.vacuityRegistry",
        "duplicate target in vacuity registry",
    )
    run_vacuity_negative(
        "VacuityAudit rejects dropping required target from registry",
        "def planted_drop_check : Nat := 0",
        "QITFoundationVacuityGate.vacuityRegistry.tail!",
        "required vacuity target missing from registry",
    )
    run_vacuity_negative(
        "VacuityAudit rejects non-theorem List (...) := [] in witness slot",
        "def planted_bogus_list : List (∃ ρ : Native.Fock.FState 1, Native.Fock.IsThermal 1 ρ) := []",
        "[⟨``Native.Fock.IsThermal, true, ``planted_bogus_list, ``QITFoundationVacuity.isThermal_counterexample⟩]",
        "is not a theorem",
    )
    run_vacuity_negative(
        "VacuityAudit rejects disjunctive tautology witness ∃ ρ, P ρ ∨ True",
        "theorem planted_or_true_witness : ∃ ρ : Native.Fock.FState 1, Native.Fock.IsThermal 1 ρ ∨ True := ⟨Native.Fock.thermalState 1 (le_refl 0), Or.inr trivial⟩",
        "[⟨``Native.Fock.IsThermal, true, ``planted_or_true_witness, ``QITFoundationVacuity.isThermal_counterexample⟩]",
        "does not satisfy strict witness shape",
    )
    run_vacuity_negative(
        "VacuityAudit rejects negated-conjunction counterexample ∃ ρ, ¬ (P ρ ∧ False)",
        "theorem planted_not_and_false_counterexample : ∃ ρ : Native.Fock.FState 1, ¬ (Native.Fock.IsThermal 1 ρ ∧ False) := ⟨Native.Fock.thermalState 1 (le_refl 0), fun h => h.2⟩",
        "[⟨``Native.Fock.IsThermal, true, ``QITFoundationVacuity.isThermal_witness, ``planted_not_and_false_counterexample⟩]",
        "lacks strict grounded falsification conclusion",
    )
    run_vacuity_negative(
        "VacuityAudit rejects spoofed isPredicateTarget flag for required target",
        "def planted_spoof_flag : Nat := 0",
        "QITFoundationVacuityGate.vacuityRegistry.map fun p => if p.target == ``Native.Fock.IsThermal then { p with isPredicateTarget := false } else p",
        "wrong isPredicateTarget=false",
    )
    run_vacuity_negative(
        "VacuityAudit rejects unrelated existential replacing FState pair in full registry",
        """
theorem planted_fstate_unrelated_w : ∃ (_ : Native.Fock.FState 1) (n : Nat), n = 0 :=
  ⟨Native.Fock.thermalState 1 (le_refl 0), 0, rfl⟩
theorem planted_fstate_unrelated_c : ∃ (_ : Native.Fock.FState 1) (n : Nat), n ≠ n + 1 :=
  ⟨Native.Fock.thermalState 1 (le_refl 0), 0, by omega⟩
""",
        "QITFoundationVacuityGate.vacuityRegistry.map fun p => if p.target == ``Native.Fock.FState then ⟨``Native.Fock.FState, false, ``planted_fstate_unrelated_w, ``planted_fstate_unrelated_c⟩ else p",
        "does not satisfy strict witness shape",
        "lacks strict grounded falsification conclusion",
    )
    run_vacuity_negative(
        "VacuityAudit rejects empty binder wrapping target equation in FState counterexample",
        """
theorem planted_empty_binder_c : ¬ ∃ (_ : Empty) (ρ : Native.Fock.FState 1), ρ.op = 0 := by
  rintro ⟨e, _⟩
  exact e.elim
""",
        "QITFoundationVacuityGate.vacuityRegistry.map fun p => if p.target == ``Native.Fock.FState then { p with counterexample := ``planted_empty_binder_c } else p",
        "lacks strict grounded falsification conclusion",
    )
    run_vacuity_negative(
        "VacuityAudit rejects reducible Prop alias in Eq carrier via Meta.whnf",
        """
abbrev PlantedPropAlias := Prop
theorem planted_prop_alias_w :
    ∃ ρ : Native.Fock.FState 1, @Eq PlantedPropAlias (ρ.op = ρ.op) True :=
  ⟨Native.Fock.thermalState 1 (le_refl 0), propext ⟨fun _ => trivial, fun _ => rfl⟩⟩
""",
        "[⟨``Native.Fock.FState, false, ``planted_prop_alias_w, ``QITFoundationVacuity.fstate_counterexample⟩]",
        "does not satisfy strict witness shape",
    )
    run_vacuity_negative(
        "VacuityAudit rejects defeq id lhs = rhs witness via Meta.isDefEq",
        """
theorem planted_id_defeq_w :
    ∃ ρ : Native.Fock.FState 1, id ρ.op = ρ.op :=
  ⟨Native.Fock.thermalState 1 (le_refl 0), rfl⟩
""",
        "[⟨``Native.Fock.FState, false, ``planted_id_defeq_w, ``QITFoundationVacuity.fstate_counterexample⟩]",
        "does not satisfy strict witness shape",
    )

    # Rejects changing a pinned Spec.* declaration from `def` to `opaque`.
    vac_text = (SCRIPTS / "VacuityAudit.lean").read_text(encoding="utf-8")
    target_spec = "def fstateWitness : Prop :="
    if target_spec not in vac_text:
        raise RuntimeError("Expected Spec.fstateWitness not found in scripts/VacuityAudit.lean")
    opaque_vac = vac_text.replace(target_spec, "opaque fstateWitness : Prop :=", 1)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(opaque_vac)
        tmp_path = pathlib.Path(tf.name)
    try:
        assert_fails(
            "VacuityAudit rejects changing pinned Spec from def to opaque",
            run_cmd(["lake", "env", "lean", str(tmp_path)]),
            "is not a def",
        )
    finally:
        tmp_path.unlink(missing_ok=True)


def _expect_depgraph_error(label: str, validator_fn, payload: dict, needle: str) -> None:
    try:
        validator_fn(payload)
    except Exception as exc:
        if exc.__class__.__name__ != "DepGraphValidationError":
            raise AssertionError(f"[{label}] unexpected exception type {type(exc)}: {exc}") from exc
        if needle not in str(exc):
            raise AssertionError(f"[{label}] expected {needle!r}, got: {exc}") from exc
        print(f"PASS (negative rejected as expected): {label}")
    else:
        raise AssertionError(f"[NEGATIVE CONTROL FAILED TO REJECT] {label}")


def test_depgraph_controls() -> None:
    """Verify DepGraphExport + QitDeclInventory + validate_dep_graph end-to-end."""
    import copy
    import json

    sys.path.insert(0, str(SCRIPTS))
    from validate_dep_graph import validate_dep_graph_data

    dep_text = (SCRIPTS / "DepGraphExport.lean").read_text(encoding="utf-8")
    inv_text = (SCRIPTS / "QitDeclInventory.lean").read_text(encoding="utf-8")
    target_line = '  liftTermElabM (QITFoundationDepGraph.exportDepGraph (← getEnv) ⟨"out/QIT_DEP_GRAPH.json"⟩)'
    inv_target_line = '  liftTermElabM (QITFoundationDeclInventory.writeInventory (← getEnv) ⟨"out/QIT_DECL_INVENTORY.txt"⟩)'
    if target_line not in dep_text or inv_target_line not in inv_text:
        raise RuntimeError("Expected export/inventory call not found in scripts")

    with tempfile.TemporaryDirectory() as td:
        probe_dir = pathlib.Path(td) / "olean"
        probe_dir.mkdir()
        hyphen_src = """import QITFoundation

theorem hyphenProbeThm : True := trivial
"""
        dep_probe_src = """import QITFoundation
import QITFoundation.«A-B»
import Lean

inductive DepProbeInd
  | mk (n : Nat) : DepProbeInd

inductive MyTree
  | leaf : MyTree
  | node (l r : MyTree) : MyTree

inductive RangeLessInd
  | leaf : RangeLessInd
  | node (x : RangeLessInd) : RangeLessInd

inductive ProbeRose
  | leaf : ProbeRose
  | node (xs : List ProbeRose) : ProbeRose

def reviewFn (n : Nat) : Nat := n + 1

theorem authoredFn.congr_simp : True := trivial

def authoredFn (n : Nat) : Nat := n

theorem authoredFn._proof_123count : True := trivial

def «alpha\tbeta» : Nat := 7

def MyTree.ofNat : Nat → MyTree
  | _ => .leaf

inductive ReviewBox
  | wrap (n : Nat)

theorem ReviewBox.below_99 : True := trivial

theorem ReviewBox.brecOn_99 : True := trivial

theorem MyTree.below_99 : True := trivial

theorem MyTree.below_threshold : True := trivial

set_option linter.defProp false in
def probeUseNatAddCongr := @Nat.add.congr_simp

set_option linter.defProp false in
def probeUseReviewHCongr := @reviewFn.hcongr_1

open Lean Elab Command in
run_cmd liftTermElabM do
  for nm in [`RangeLessInd.below_99, `RangeLessInd.brecOn_99] do
    Lean.addDecl <| .defnDecl {
      name := nm
      levelParams := []
      type := .const ``Nat []
      value := Lean.mkNatLit 42
      hints := .abbrev
      safety := .safe
    }
  let some fnRange ← Lean.findDeclarationRanges? ``authoredFn
    | throwError "missing range for authoredFn"
  Lean.addDeclarationRanges ``Nat.add.congr_simp fnRange

inductive ProbeColor
  | red
  | green
  deriving DecidableEq

theorem useProbeColor : decide (ProbeColor.red = ProbeColor.green) = false := rfl

theorem AuthoredMap.inj (_ : DepProbeInd.mk 0 = DepProbeInd.mk 0) : True := trivial

theorem AuthoredThm : True := trivial

theorem AuthoredThm.match_1 : True := trivial

theorem ThmWithRealMatch (n : Nat) : n = n := by
  match n with
  | 0 => rfl
  | _ + 1 => rfl

theorem Examples.eq_1 : True := trivial

def probeSampleDef (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => k

theorem probeSampleDef.match___ : True := trivial

theorem probeSampleDef.match_1_ : True := trivial

theorem probeSampleDef.eq___ : True := trivial

theorem probeSampleDef.eq_1_ : True := trivial

structure NatBox where
  val : Nat

def NatBox.ofNat (n : Nat) : NatBox := ⟨n⟩

theorem NatBox.ofNat_ctorIdx : True := trivial

theorem probeUseEq : probeSampleDef 0 = 0 := by
  rw [probeSampleDef.eq_1]

theorem probeUseEqDef : probeSampleDef 0 = 0 := by
  rw [probeSampleDef.eq_def]
"""
        _compile_qit_overlay(probe_dir, "A-B", hyphen_src)
        _compile_qit_overlay(probe_dir, "DepProbe", dep_probe_src)

        src_root = pathlib.Path(td) / "src"
        src_root.mkdir()
        os.symlink(ROOT / "QITFoundation.lean", src_root / "QITFoundation.lean")
        for p in (ROOT / "QITFoundation").rglob("*.lean"):
            rel = p.relative_to(ROOT)
            if any(part.startswith(".") for part in rel.parts):
                continue
            dst = src_root / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            os.symlink(p, dst)
        (src_root / "QITFoundation" / "A-B.lean").write_text(hyphen_src, encoding="utf-8")
        (src_root / "QITFoundation" / "DepProbe.lean").write_text(dep_probe_src, encoding="utf-8")

        probe_json = probe_dir / "probe_dep_graph.json"
        probe_inv = probe_dir / "probe_inventory.txt"
        runner = probe_dir / "RunDepProbeExport.lean"
        runner.write_text(
            dep_text.replace(
                "import QITFoundation\n",
                "import QITFoundation\nimport QITFoundation.DepProbe\n",
                1,
            ).replace(
                target_line,
                f'  liftTermElabM (QITFoundationDepGraph.exportDepGraph (← getEnv) ⟨"{probe_json}"⟩)',
                1,
            ),
            encoding="utf-8",
        )
        inv_runner = probe_dir / "RunDepProbeInventory.lean"
        inv_runner.write_text(
            inv_text.replace(
                "import QITFoundation\n",
                "import QITFoundation\nimport QITFoundation.DepProbe\n",
                1,
            ).replace(
                inv_target_line,
                f'  liftTermElabM (QITFoundationDeclInventory.writeInventory (← getEnv) ⟨"{probe_inv}"⟩)',
                1,
            ),
            encoding="utf-8",
        )
        assert_passes(
            "independent QitDeclInventory with QITFoundation.DepProbe + QITFoundation.«A-B» overlay",
            run_cmd(
                [
                    "lake",
                    "env",
                    "sh",
                    "-c",
                    f'LEAN_PATH="{probe_dir}:$LEAN_PATH" lean -DwarningAsError=true "{inv_runner}"',
                ]
            ),
        )
        export_proc = run_cmd(
            [
                "lake",
                "env",
                "sh",
                "-c",
                f'LEAN_PATH="{probe_dir}:$LEAN_PATH" lean -DwarningAsError=true "{runner}"',
            ]
        )
        assert_passes("end-to-end DepGraphExport with QITFoundation.DepProbe + QITFoundation.«A-B» overlay", export_proc)

        probe_data = json.loads(probe_json.read_text(encoding="utf-8"))
        probe_inv_set = {
            tuple(json.loads(line))
            for line in probe_inv.read_text(encoding="utf-8").splitlines()
            if line.strip()
        }
        exported_by_user = {x["user_name"]: x for x in probe_data["declarations"]}
        for must_keep in (
            "AuthoredMap.inj",
            "AuthoredThm.match_1",
            "MyTree.ofNat",
            "MyTree.below_threshold",
            "MyTree.below_99",
            "ReviewBox.below_99",
            "ReviewBox.brecOn_99",
            "RangeLessInd.below_99",
            "RangeLessInd.brecOn_99",
            "authoredFn.congr_simp",
            "authoredFn._proof_123count",
            "«alpha\tbeta»",
            "NatBox.ofNat",
            "NatBox.ofNat_ctorIdx",
            "probeSampleDef.match___",
            "probeSampleDef.match_1_",
            "probeSampleDef.eq___",
            "probeSampleDef.eq_1_",
            "Examples.eq_1",
            "DepProbeInd.mk",
            "probeSampleDef",
            "probeUseEqDef",
            "useProbeColor",
            "hyphenProbeThm",
        ):
            if must_keep not in exported_by_user:
                raise AssertionError(f"authored declaration {must_keep!r} was dropped from DepGraphExport")
        if "probeSampleDef" not in exported_by_user["probeUseEqDef"]["direct_qit_deps"]:
            raise AssertionError("contraction through probeSampleDef.eq_def lost edge to probeSampleDef")
        for must_drop in (
            "DepProbeInd.mk.inj",
            "DepProbeInd.mk.injEq",
            "DepProbeInd.casesOn",
            "ProbeColor.ofNat",
            "ProbeColor.ofNat_ctorIdx",
            "ThmWithRealMatch.match_1",
            "ProbeRose.below",
            "ProbeRose.below_1",
            "ProbeRose.brecOn",
            "ProbeRose.brecOn_1",
            "Nat.add.congr_simp",
            "reviewFn.hcongr_1",
            "probeSampleDef.eq_1",
            "probeSampleDef.eq_def",
            "probeSampleDef.match_1",
        ):
            if must_drop in exported_by_user:
                raise AssertionError(f"compiler aux declaration {must_drop!r} leaked into DepGraphExport")
        print("PASS (positive): end-to-end DepGraphExport retains authored names and contracts eq_def/aux decls")

        validate_dep_graph_data(
            probe_data,
            extra_roots=("QITFoundation.DepProbe",),
            root=src_root,
            inventory=probe_inv_set,
        )
        print("PASS (positive): validate_dep_graph accepts overlay JSON with A-B.lean, eq_1_, eq_def, and inventory")
        assert_passes(
            "validate_dep_graph.py -O accepts overlay JSON with --root and --inventory",
            run_cmd(
                [
                    sys.executable,
                    "-O",
                    str(SCRIPTS / "validate_dep_graph.py"),
                    "--root",
                    str(src_root),
                    "--extra-root",
                    "QITFoundation.DepProbe",
                    "--inventory",
                    str(probe_inv),
                    str(probe_json),
                ]
            ),
        )

    prod_inv = ROOT / "out" / "QIT_DECL_INVENTORY.txt"
    dep_json = ROOT / "out" / "QIT_DEP_GRAPH.json"
    if not prod_inv.is_file():
        assert_passes(
            "generate out/QIT_DECL_INVENTORY.txt",
            run_cmd(["lake", "env", "lean", "-DwarningAsError=true", str(SCRIPTS / "QitDeclInventory.lean")]),
        )
    if not dep_json.is_file():
        assert_passes(
            "generate out/QIT_DEP_GRAPH.json",
            run_cmd(["lake", "env", "lean", "-DwarningAsError=true", str(SCRIPTS / "DepGraphExport.lean")]),
        )
    assert_passes(
        "validate_dep_graph.py -O accepts clean QIT_DEP_GRAPH.json with QIT_DECL_INVENTORY.txt",
        run_cmd(
            [
                sys.executable,
                "-O",
                str(SCRIPTS / "validate_dep_graph.py"),
                "--inventory",
                str(prod_inv),
                str(dep_json),
            ]
        ),
    )

    prod_inv_set = {
        tuple(json.loads(line))
        for line in prod_inv.read_text(encoding="utf-8").splitlines()
        if line.strip()
    }
    base = json.loads(dep_json.read_text(encoding="utf-8"))
    cyclic = copy.deepcopy(base)
    e0 = cyclic["module_edges"][0]
    cyclic["module_edges"].append(
        {"from": e0["to"], "to": e0["from"], "from_kind": e0["to_kind"], "to_kind": e0["from_kind"]}
    )
    cyclic["summary"]["module_edge_count"] += 1
    imp_field = "qit_imports" if e0["from_kind"] == "QITFoundation" else "axqm_imports"
    for mod_obj in cyclic["modules"]:
        if mod_obj["name"] == e0["to"] and e0["from"] not in mod_obj[imp_field]:
            mod_obj[imp_field].append(e0["from"])
    _expect_depgraph_error("validate_dep_graph rejects cyclic module_edges", validate_dep_graph_data, cyclic, "cycle in module_edges")

    isolated_root = copy.deepcopy(base)
    root_name = isolated_root["root_module"]
    kept_edges = [e for e in isolated_root["module_edges"] if e["from"] != root_name]
    removed_cnt = len(isolated_root["module_edges"]) - len(kept_edges)
    isolated_root["module_edges"] = kept_edges
    isolated_root["summary"]["module_edge_count"] -= removed_cnt
    for mod_obj in isolated_root["modules"]:
        if mod_obj["name"] == root_name:
            mod_obj["qit_imports"] = []
            mod_obj["axqm_imports"] = []
    _expect_depgraph_error(
        "validate_dep_graph rejects isolated root_module leaving unreachable modules (root=None)",
        lambda d: validate_dep_graph_data(d, root=None),
        isolated_root,
        "unreachable module(s) from root",
    )

    isolated_axqm = copy.deepcopy(base)
    isolated_axqm["modules"].append(
        {
            "name": "AxQM.SyntheticUnreached",
            "kind": "AxQM",
            "is_axqm_postulate": False,
            "qit_imports": [],
            "axqm_imports": [],
            "mathlib_import_count": 0,
            "constant_count": 0,
        }
    )
    isolated_axqm["summary"]["axqm_module_count"] += 1
    _expect_depgraph_error(
        "validate_dep_graph rejects unreachable external module under root=ROOT",
        validate_dep_graph_data,
        isolated_axqm,
        "unreachable module(s) from root",
    )

    self_imp = copy.deepcopy(base)
    self_imp["modules"][0]["qit_imports"].append(self_imp["modules"][0]["name"])
    _expect_depgraph_error(
        "validate_dep_graph rejects module self-import",
        validate_dep_graph_data,
        self_imp,
        "self-import in module",
    )

    wrong_pkg_imp = copy.deepcopy(base)
    for mod_obj in wrong_pkg_imp["modules"]:
        if mod_obj["axqm_imports"]:
            mod_obj["qit_imports"].append(mod_obj["axqm_imports"].pop(0))
            break
    _expect_depgraph_error(
        "validate_dep_graph rejects AxQM import misfiled in qit_imports",
        lambda d: validate_dep_graph_data(d, root=None),
        wrong_pkg_imp,
        "non-QIT module",
    )

    bad_decl_mod = copy.deepcopy(base)
    bad_decl_mod["declarations"][0]["module"] = "QITFoundation.DoesNotExist"
    _expect_depgraph_error(
        "validate_dep_graph rejects declaration assigned to unknown module",
        validate_dep_graph_data,
        bad_decl_mod,
        "unknown module",
    )

    cleared_post = copy.deepcopy(base)
    for decl in cleared_post["declarations"]:
        if decl["direct_axqm_postulates"]:
            decl["direct_axqm_postulates"] = []
            break
    _expect_depgraph_error(
        "validate_dep_graph rejects cleared direct_axqm_postulates",
        validate_dep_graph_data,
        cleared_post,
        "direct_axqm_postulates mismatch",
    )

    cleared_hist = copy.deepcopy(base)
    cleared_hist["axqm_postulate_grounding_counts"] = {}
    _expect_depgraph_error(
        "validate_dep_graph rejects falsified axqm_postulate_grounding_counts histogram",
        validate_dep_graph_data,
        cleared_hist,
        "axqm_postulate_grounding_counts mismatch",
    )

    missing_disk_mod = copy.deepcopy(base)
    drop_target = "QITFoundation.Postulates.Measurement"
    missing_disk_mod["modules"] = [m for m in missing_disk_mod["modules"] if m["name"] != drop_target]
    for m in missing_disk_mod["modules"]:
        if drop_target in m["qit_imports"]:
            m["qit_imports"] = [i for i in m["qit_imports"] if i != drop_target]
    missing_disk_mod["module_edges"] = [
        e for e in missing_disk_mod["module_edges"] if e["from"] != drop_target and e["to"] != drop_target
    ]
    missing_disk_mod["summary"]["qit_module_count"] -= 1
    missing_disk_mod["summary"]["module_edge_count"] = len(missing_disk_mod["module_edges"])
    _expect_depgraph_error(
        "validate_dep_graph rejects export missing on-disk QIT module",
        validate_dep_graph_data,
        missing_disk_mod,
        "QITFoundation module inventory mismatch vs disk",
    )

    disconnected_axqm = copy.deepcopy(base)
    ext_mod = next(m["name"] for m in disconnected_axqm["modules"] if m["kind"] == "AxQM" and not m["is_axqm_postulate"])
    disconnected_axqm["declarations"].append(
        {
            "name": "AxQM.SyntheticDisconnected",
            "user_name": "AxQM.SyntheticDisconnected",
            "is_private": False,
            "decl_kind": "theorem",
            "package_kind": "AxQM",
            "module": ext_mod,
            "direct_qit_deps": [],
            "direct_axqm_deps": [],
            "direct_axqm_postulates": [],
            "transitive_axqm_postulate_modules": [],
        }
    )
    disconnected_axqm["summary"]["reachable_axqm_declaration_count"] += 1
    disconnected_axqm["summary"]["declaration_count"] += 1
    _expect_depgraph_error(
        "validate_dep_graph rejects disconnected AxQM declaration unreachable from QIT",
        validate_dep_graph_data,
        disconnected_axqm,
        "unreachable from QITFoundation",
    )

    bad_scope = copy.deepcopy(base)
    bad_scope["declaration_edges"][0]["scope"] = "typo"
    _expect_depgraph_error(
        "validate_dep_graph rejects invalid declaration edge scope",
        validate_dep_graph_data,
        bad_scope,
        "invalid declaration edge scope",
    )

    missing_mod_edge = copy.deepcopy(base)
    missing_mod_edge["module_edges"].pop(0)
    missing_mod_edge["summary"]["module_edge_count"] -= 1
    _expect_depgraph_error(
        "validate_dep_graph rejects module_edges missing declared module import",
        validate_dep_graph_data,
        missing_mod_edge,
        "module_edges mismatch vs module imports",
    )

    dup_decl = copy.deepcopy(base)
    dup_decl["declarations"].append(copy.deepcopy(dup_decl["declarations"][0]))
    dup_decl["summary"]["declaration_count"] += 1
    _expect_depgraph_error(
        "validate_dep_graph rejects duplicate declaration names",
        validate_dep_graph_data,
        dup_decl,
        "duplicate declaration names",
    )

    first_def = next(x["user_name"] for x in base["declarations"] if x["decl_kind"] == "def")
    eq_leak = copy.deepcopy(base)
    for decl in eq_leak["declarations"]:
        if decl["decl_kind"] == "theorem":
            decl["user_name"] = f"{first_def}.eq_1"
            break
    _expect_depgraph_error(
        "validate_dep_graph rejects leaked <def>.eq_1 declaration",
        validate_dep_graph_data,
        eq_leak,
        "unexpected compiler aux decls",
    )

    eq_def_leak = copy.deepcopy(base)
    for decl in eq_def_leak["declarations"]:
        if decl["decl_kind"] == "theorem":
            decl["user_name"] = f"{first_def}.eq_def"
            break
    _expect_depgraph_error(
        "validate_dep_graph rejects leaked <def>.eq_def declaration",
        validate_dep_graph_data,
        eq_def_leak,
        "unexpected compiler aux decls",
    )

    missing_axqm_imp = copy.deepcopy(base)
    qsys_mod = "QITFoundation.Postulates.QSystem"
    ax_qsys_mod = "AxQM.Postulates.QSystem"
    for m in missing_axqm_imp["modules"]:
        if m["name"] == qsys_mod:
            m["axqm_imports"] = [i for i in m["axqm_imports"] if i != ax_qsys_mod]
    missing_axqm_imp["module_edges"] = [
        e for e in missing_axqm_imp["module_edges"]
        if not (e["from"] == qsys_mod and e["to"] == ax_qsys_mod)
    ]
    missing_axqm_imp["summary"]["module_edge_count"] = len(missing_axqm_imp["module_edges"])
    _expect_depgraph_error(
        "validate_dep_graph rejects missing direct QIT->AxQM source import",
        validate_dep_graph_data,
        missing_axqm_imp,
        "AxQM/ToMathlib source import mismatch",
    )

    dropped_isolated = copy.deepcopy(base)
    iso_target = "AxQM.R50Aux.Exercise2_81.exists_isometry_of_gram"
    dropped_isolated["declarations"] = [
        x for x in dropped_isolated["declarations"] if x["name"] != iso_target
    ]
    dropped_isolated["summary"]["qit_declaration_count"] -= 1
    dropped_isolated["summary"]["declaration_count"] -= 1
    _expect_depgraph_error(
        "validate_dep_graph rejects dropping isolated QIT theorem vs Lean inventory",
        lambda d: validate_dep_graph_data(d, inventory=prod_inv_set),
        dropped_isolated,
        "QITFoundation declaration inventory mismatch",
    )

    congr_leak = copy.deepcopy(base)
    congr_leak["declarations"][0]["is_congr_aux"] = True
    _expect_depgraph_error(
        "validate_dep_graph rejects leaked congrKindsExt declaration",
        validate_dep_graph_data,
        congr_leak,
        "unexpected compiler aux decls",
    )

    spoof_mod = copy.deepcopy(base)
    for decl in spoof_mod["declarations"]:
        if decl["package_kind"] == "QITFoundation" and decl["module"] != "QITFoundation":
            decl["module"] = "QITFoundation"
            break
    _expect_depgraph_error(
        "validate_dep_graph rejects mismatched declaration module vs Lean inventory",
        lambda d: validate_dep_graph_data(d, inventory=prod_inv_set),
        spoof_mod,
        "QITFoundation declaration inventory mismatch",
    )

    bad_prov = copy.deepcopy(base)
    grounded_idx = next(
        idx
        for idx, x in enumerate(bad_prov["declarations"])
        if x["package_kind"] == "QITFoundation" and x["transitive_axqm_postulate_modules"]
    )
    bad_prov["declarations"][grounded_idx]["transitive_axqm_postulate_modules"] = ["Invalid"]
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as jf:
        json.dump(bad_prov, jf)
        bad_json_path = pathlib.Path(jf.name)
    try:
        assert_fails(
            "validate_dep_graph.py -O rejects false provenance",
            run_cmd([sys.executable, "-O", str(SCRIPTS / "validate_dep_graph.py"), str(bad_json_path)]),
            "provenance mismatch",
        )
    finally:
        bad_json_path.unlink(missing_ok=True)


def test_wfail_control() -> None:
    """Verify real `lake build --wfail` fails closed on a warning-producing library target."""
    with tempfile.TemporaryDirectory() as td:
        tmp_pkg = pathlib.Path(td)
        shutil.copy2(ROOT / "lean-toolchain", tmp_pkg / "lean-toolchain")
        (tmp_pkg / "lakefile.toml").write_text(
            'name = "WfailProbe"\ndefaultTargets = ["WfailProbe"]\n\n[[lean_lib]]\nname = "WfailProbe"\n',
            encoding="utf-8",
        )
        (tmp_pkg / "WfailProbe.lean").write_text(
            "theorem wfail_probe_warning (unusedVar : Nat) : True := trivial\n",
            encoding="utf-8",
        )
        proc = run_cmd(["lake", "build", "--wfail"], cwd=tmp_pkg)
        assert_fails("lake build --wfail rejects compiler warning on Lake target", proc, "unusedVar")


def test_milestone2_controls() -> None:
    """Verify Milestone 2 physics guards (Gaussian admissibility, Redheffer singular loop, qubitAD, -O)."""
    assert_fails(
        "rosetta_checks.py -O fails closed when asserts/checks disabled",
        run_cmd([sys.executable, "-O", str(SCRIPTS / "rosetta_checks.py")]),
        "refuses to run with -O",
    )

    swapped_att_probe = """import QITFoundation

open QITFoundation.Bosonic.Gaussian

noncomputable def swappedMean (η : ℝ) (g gEnv : GaussianState 1) : ModeIdx 1 → ℝ :=
  Real.sqrt (1 - η) • g.mean + Real.sqrt η • gEnv.mean

noncomputable def swappedCov (η : ℝ) (g gEnv : GaussianState 1) : Matrix (ModeIdx 1) (ModeIdx 1) ℝ :=
  (1 - η) • g.cov + η • gEnv.cov

theorem swapped_mean_fails :
    swappedMean 1 (vacuum 1) (displaced (fun _ => 1) (vacuum 1)) (Sum.inl 0) = 0 := by
  simp [swappedMean, vacuum, displaced, symplecticMap]

theorem swapped_cov_fails :
    swappedCov 1 (vacuum 1) (thermal 1 (fun _ => 2) (fun _ => by norm_num))
      (Sum.inl 0) (Sum.inl 0) = 1 := by
  simp [swappedCov, vacuum, thermal]
"""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(swapped_att_probe)
        swapped_path = pathlib.Path(tf.name)
    try:
        assert_fails(
            "Gaussian attenuator swapped mean and cov coefficients fail endpoint checks",
            run_cmd(["lake", "env", "lean", str(swapped_path)]),
            ":12:",
            ":17:",
            "unsolved goals",
            "⊢ False",
        )
    finally:
        swapped_path.unlink(missing_ok=True)

    run_vacuity_negative(
        "VacuityAudit rejects dropping Gaussian IsBonaFideCovariance from registry",
        "def planted_keep_dummy : Nat := 0",
        "QITFoundationVacuityGate.vacuityRegistry.filter fun p => p.target != ``QITFoundation.Bosonic.Gaussian.IsBonaFideCovariance",
        "required vacuity target missing from registry: QITFoundation.Bosonic.Gaussian.IsBonaFideCovariance",
    )

    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(
            "import QITFoundation\n\n"
            "noncomputable def plantedSingularRedheffer : QITFoundation.Optics.TwoPortS (Fin 1) (Fin 1) :=\n"
            "  QITFoundation.Optics.TwoPortS.redheffer\n"
            "    (⟨0, 0, 1, 1⟩ : QITFoundation.Optics.TwoPortS (Fin 1) (Fin 1))\n"
            "    (⟨1, 0, 0, 0⟩ : QITFoundation.Optics.TwoPortS (Fin 1) (Fin 1))\n"
            "    (by simp)\n"
        )
        sing_path = pathlib.Path(tf.name)
    try:
        assert_fails(
            "TwoPortS.redheffer rejects singular loop without IsUnit proof",
            run_cmd(["lake", "env", "lean", str(sing_path)]),
            "unsolved goals",
            "⊢ False",
        )
    finally:
        sing_path.unlink(missing_ok=True)

    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(
            "import QITFoundation\n\n"
            "noncomputable def plantedNegQubitAD : QITFoundation.Lindblad.Lindbladian AxQM.qubit :=\n"
            "  QITFoundation.Lindblad.Lindbladian.qubitAD (-1) (by linarith)\n"
        )
        neg_ad_path = pathlib.Path(tf.name)
    try:
        assert_fails(
            "Lindbladian.qubitAD rejects negative damping rate γ = -1",
            run_cmd(["lake", "env", "lean", str(neg_ad_path)]),
            "linarith failed",
            "-1 < 0",
        )
    finally:
        neg_ad_path.unlink(missing_ok=True)

    # Doubling addedOutputNoise 1/2 prefactor in Scattering.lean MUST fail Lean elaboration
    # of `addedOutputNoise_vacuum_attenuator_eq`.
    scat_path = ROOT / "QITFoundation" / "Optics" / "Scattering.lean"
    scat_src = scat_path.read_text(encoding="utf-8")
    old_pref = "def addedOutputNoise {m k : ℕ} (p : Fin m → ℂ) (q : Fin k → ℂ)\n    (nTh : Fin m → ℝ) (mTh : Fin k → ℝ) : ℝ :=\n  (1 / 2 : ℝ) *"
    new_pref = "def addedOutputNoise {m k : ℕ} (p : Fin m → ℂ) (q : Fin k → ℂ)\n    (nTh : Fin m → ℝ) (mTh : Fin k → ℝ) : ℝ :=\n  (1 : ℝ) *"
    assert scat_src.count(old_pref) == 1, "Expected unique addedOutputNoise prefactor in Scattering.lean"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(scat_src.replace(old_pref, new_pref, 1))
        scat_mut_path = pathlib.Path(tf.name)
    try:
        assert_fails(
            "Scattering.lean fails when addedOutputNoise 1/2 prefactor is doubled",
            run_cmd(["lake", "env", "lean", "-DwarningAsError=true", str(scat_mut_path)]),
            "unsolved goals",
            "1 - Complex.normSq g = 2⁻¹ * (1 - Complex.normSq g)",
        )
    finally:
        scat_mut_path.unlink(missing_ok=True)


def test_issue10_controls() -> None:
    """Verify Issue #10 multi-mode Heisenberg/Symplectic guards fail closed."""
    run_vacuity_negative(
        "VacuityAudit rejects dropping Gaussian IsPassiveComplexPair from registry",
        "def planted_keep_dummy : Nat := 0",
        "QITFoundationVacuityGate.vacuityRegistry.filter fun p => p.target != ``QITFoundation.Bosonic.Gaussian.IsPassiveComplexPair",
        "required vacuity target missing from registry: QITFoundation.Bosonic.Gaussian.IsPassiveComplexPair",
    )

    positive_probes = [
        (
            "unitaryToSymplectic accepts valid identity matrix diag(1, 1) with entrywise tactic",
            "import QITFoundation\n\n"
            "open QITFoundation.Bosonic.Gaussian\n\n"
            "noncomputable def goodSymp : Matrix (ModeIdx 2) (ModeIdx 2) ℝ :=\n"
            "  unitaryToSymplectic !![(1 : ℂ), 0; 0, 1]\n\n"
            "theorem good_unitary_symp : IsSymplectic goodSymp := by\n"
            "  exact isSymplectic_unitaryToSymplectic (U := !![(1 : ℂ), 0; 0, 1])\n"
            "    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two])\n",
        ),
        (
            "PassiveLossyChannel.ofComplex accepts genuine lossy non-normal pair with nonzero L",
            "import QITFoundation\n\n"
            "open QITFoundation.Bosonic.Gaussian\n\n"
            "noncomputable def goodLossy : PassiveLossyChannel 2 2 :=\n"
            "  PassiveLossyChannel.ofComplex !![(0 : ℂ), (3 / 5 : ℂ); 0, 0] !![(4 / 5 : ℂ), 0; 0, 1]\n"
            "    (by\n"
            "      rw [IsPassiveComplexPair]\n"
            "      ext i j\n"
            "      fin_cases i <;> fin_cases j <;> simp [Matrix.vecMul, dotProduct, map_div₀, map_ofNat]\n"
            "      norm_num)\n",
        ),
    ]
    for label, src in positive_probes:
        with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
            tf.write(src)
            probe_path = pathlib.Path(tf.name)
        try:
            assert_passes(label, run_cmd(["lake", "env", "lean", "-DwarningAsError=true", str(probe_path)]))
        finally:
            probe_path.unlink(missing_ok=True)

    probes = [
        (
            "unitaryToSymplectic rejects non-unitary matrix diag(2, 1)",
            "import QITFoundation\n\n"
            "open QITFoundation.Bosonic.Gaussian\n\n"
            "noncomputable def badSymp : Matrix (ModeIdx 2) (ModeIdx 2) ℝ :=\n"
            "  unitaryToSymplectic !![(2 : ℂ), 0; 0, 1]\n\n"
            "theorem bad_unitary_symp : IsSymplectic badSymp := by\n"
            "  exact isSymplectic_unitaryToSymplectic (U := !![(2 : ℂ), 0; 0, 1])\n"
            "    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two])\n",
            ("case «0».«0»\n⊢ (starRingEnd ℂ) 2 * 2 = 1",),
        ),
        (
            "PassiveLossyChannel.ofComplex rejects non-normal T^H T + L^H L = I pair (row CCR violated)",
            "import QITFoundation\n\n"
            "open QITFoundation.Bosonic.Gaussian\n\n"
            "noncomputable def badLossy : PassiveLossyChannel 2 2 :=\n"
            "  PassiveLossyChannel.ofComplex !![(0 : ℂ), 1; 0, 0] !![(1 : ℂ), 0; 0, 0]\n"
            "    (by\n"
            "      rw [IsPassiveComplexPair]\n"
            "      ext i j\n"
            "      fin_cases i <;> fin_cases j <;> simp [Matrix.vecMul, dotProduct])\n",
            ("case «0».«0»\n⊢ False", "case «1».«1»\n⊢ False"),
        ),
        (
            "embedBeamSplitter rejects colliding mode indices j = k",
            "import QITFoundation\n\n"
            "open QITFoundation.Bosonic.Gaussian\n\n"
            "noncomputable def badBS : Matrix (ModeIdx 3) (ModeIdx 3) ℝ :=\n"
            "  embedBeamSplitter 3 0 0 (by simp) (1 / 2 : ℝ)\n",
            ("⊢ False",),
        ),
    ]
    for label, src, needles in probes:
        with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
            tf.write(src)
            probe_path = pathlib.Path(tf.name)
        try:
            assert_fails(label, run_cmd(["lake", "env", "lean", str(probe_path)]), *needles)
        finally:
            probe_path.unlink(missing_ok=True)


def main() -> int:
    test_orphan_controls()
    test_axiom_controls()
    test_vacuity_controls()
    test_depgraph_controls()
    test_wfail_control()
    test_milestone2_controls()
    test_issue10_controls()
    print("ALL NEGATIVE & POSITIVE CI CONTROLS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
