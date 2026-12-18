# AGENTS.md — Englund-Garage/axiomatic-world-model

## Governing role

`axiomatic-world-model` is a pinned, kernel-checked Lean 4 foundation library.
Agents working in this repository keep that standard.

1. **Standard axioms only.** Lean's kernel is the checker. The only permitted
   axioms are `propext`, `Classical.choice`, and `Quot.sound`. Do not add
   `sorry`, `admit`, `native_decide` (`Lean.ofReduceBool`), or a custom
   `axiom`. Keep `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`
   pinned.
2. **Definitions match the mathematics.** New declarations are well-typed,
   non-vacuous, and free of unused fields. Theorems cite the definitions they
   claim to use. `scripts/VacuityAudit.lean` and `scripts/AxiomAudit.lean`
   stay in force.
3. **Kernel checking.** External solvers and language-model agents are outside
   the trusted base. A change is ready when Lean's kernel and the repository
   audits accept it.

The public description of the modules, the build, and the verification suite
is `README.md`. Contribution rules are `CONTRIBUTING.md`.
