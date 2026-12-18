# CLAUDE.md — Englund-Garage/axiomatic-world-model

## Core principle

`axiomatic-world-model` is a pinned, kernel-checked Lean 4 foundation library.
Read [`AGENTS.md`](AGENTS.md) and [`README.md`](README.md) before changing it.

- **Proofs.** Zero `sorry`, `admit`, `native_decide`, and custom `axiom`.
  Only `propext`, `Classical.choice`, and `Quot.sound` are permitted.
  `lean-toolchain` and `lake-manifest.json` stay pinned.
- **Statements.** Definitions and theorems are the mathematics they name:
  well-typed, non-vacuous, and free of unused fields that would make a result
  hold for the wrong reason.
- **Checking.** Lean's kernel verifies every theorem. `scripts/AxiomAudit.lean`,
  `scripts/VacuityAudit.lean`, `scripts/check_orphan_modules.py`, and
  `scripts/rosetta_checks.py` are the repository gates. Do not weaken them.
