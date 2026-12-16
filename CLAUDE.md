# CLAUDE.md — Englund-Garage/axiomatic-world-model

## Core Principle: Tier-1 Minimal Pinned TCB / Proof-Carrying Code

`Englund-Garage/axiomatic-world-model` is a **Tier-1 Minimal Pinned TCB** foundation library (see [`AGENTS.md`](AGENTS.md) and [`README.md`](README.md)):

- **Minimal Pinned TCB:** Zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only, pinned `lean-toolchain` and `lake-manifest.json`.
- **Canonical Truth for Downstream PCC Repos:** Declarations here serve as canonical truth indexed in `neo4j-shared` and consumed by downstream Proof-Carrying Code repos (`specialUnitaryGroup`-style Locked Foundation Bundles, Gate E2 — zero ad-hoc un-derived formula `def`s).
- **Untrusted Search, Zero-Trust Kernel Checking:** External solvers and LLM agents sit outside the TCB; Lean's kernel independently verifies all theorems.
