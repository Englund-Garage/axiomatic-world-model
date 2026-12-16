# AGENTS.md — Englund-Garage/axiomatic-world-model

## Governing Role: Tier-1 Minimal Pinned TCB / Proof-Carrying Code

Every agent and contributor working in `Englund-Garage/axiomatic-world-model` MUST uphold its **Tier-1 Minimal Pinned TCB** invariants:

1. **Zero `sorry`, Standard Axioms Only:** Only Lean's kernel and `[propext, Classical.choice, Quot.sound]` are trusted. Never admit `sorry`, `native_decide` (`Lean.ofReduceBool`), or unapproved custom axioms; keep `lean-toolchain`, `lakefile.*`, and `lake-manifest.json` pinned.
2. **Foundational Integrity for Downstream Locked Bundles:** Because downstream Proof-Carrying Code repositories derive `specialUnitaryGroup`-style Locked Foundation Bundles (Gate E2) from declarations exported here and index canonical truth in **`neo4j-shared`**, preserve clean, non-vacuous, well-typed foundational definitions and theorems without ad-hoc shortcuts or dead fields.
3. **Untrusted Search, Zero-Trust Kernel Checking:** External solvers and LLM agents sit outside the TCB; every contribution must pass Lean's kernel and statement/axiom audits before merge.
