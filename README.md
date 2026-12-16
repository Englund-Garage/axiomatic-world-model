# foundation-ax


## Governing Role: Tier-1 Minimal Pinned Trusted Computing Base (TCB) / Proof-Carrying Code

`Englund-Garage/axiomatic-world-model` serves as a **Tier-1 Minimal Pinned TCB** foundation library in the **Trusted Computing Base (TCB) / Proof-Carrying Code** architecture for formal science & engineering:

- **Minimal Pinned TCB Role:** This repository provides pinned quantum-information postulates (`QITFoundation` / `AxQMLib`), Hilbert-space observables, Heisenberg dynamics, and canonical truth indexed in `neo4j-shared`. Every exported declaration MUST compile with **zero `sorry`** and depend exclusively on Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`; no `Lean.ofReduceBool` / `native_decide`, no unreviewed axioms), with pinned `lean-toolchain` and `lake-manifest.json`.
- **Canonical Truth for Downstream Proof-Carrying Code:** Downstream engineering, physics digital-twin, and bounty repositories (e.g., `Englund-Garage/LeanEDA`, `nonlocally/market`) consume this library as pinned TCB truth to build `specialUnitaryGroup`-style **Locked Foundation Bundles** (Gate E2 — zero ad-hoc un-derived formula `def`s) indexed in **`neo4j-shared`**.
- **Untrusted Search, Zero-Trust Kernel Checking:** External solvers, simulators, and LLM formalization agents sit outside the TCB; Lean's kernel is the sole certifier of every theorem admitted here.

Quantum-information foundations in Lean 4, built on the postulates of quantum mechanics as
formalized in [AxQMLib](https://github.com/Axiomatic-AI/AxQMLib).

AxQMLib states the postulates (quantum systems, states, unitary evolution, measurement,
composition by tensor product, observables) as Lean structures and develops Nielsen & Chuang on
top of them. foundation-ax adds the operator and state-level layer used by our paper
formalizations:

- **Postulates/**: Hamiltonian dynamics (propagator, Schrödinger and Heisenberg pictures,
  Heisenberg equation of motion), observables and measurement API on `AxQM.*`.
- **Mathlib/**: density operators, partial traces, spectral calculus, eigenbases, polar
  decomposition, trace norm (duality, triangle inequality, tensor products), von Neumann and
  quantum relative entropy, and the supporting lemmas for Klein's inequality.
- **API/**: state-level entropies, trace distance and relative entropy.
- **Bosonic/**: truncated bosonic modes (annihilation, creation and number operators, exact and
  truncated canonical commutation relations, two-mode systems).
- **R50/Wilde/** (v0.2.0): Wilde, *Quantum Information Theory* (2nd ed.) — definitions, theorems and
  exercises across the book (channels, Stinespring dilations, entropies, coherent information,
  coding), on AxQMLib's postulates.
- **R50/QA/**: Nielsen & Chuang chapters and the postulate-level API (mixtures, reduced states,
  tensor powers) used by the Wilde layer.
- **R50/Mathlib/**: supporting operator-theory lemmas (relative-entropy monotonicity, tensor
  products of Hilbert spaces, ...).
- **R50/Native/**: the photon-number (Fock) layer (number basis, entropy, thermal states, beam
  splitter, generators, Herglotz representation, and the entropy photon-number inequality `EPnI`
  with thermal-attenuator minimum output entropy), the generalized amplitude-damping channel
  (classical capacity `C = χ`), and the channel-coding statement layer (classical capacity, HSW
  direct and converse).

## Guarantees

- Lean `v4.36.0`; depends only on AxQMLib (pinned commit) and the Mathlib it pins.
- Every declaration in `QITFoundation.*` uses only Lean's three standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), except for the open statements listed in
  `SORRY_BOUNTIES.md` (and in `openStatements` in `scripts/AxiomAudit.lean`; currently none) and the declarations
  that use them. The audit fails on any other `sorry`, on `native_decide` and on any project-local
  `axiom`. The postulates of quantum mechanics are AxQMLib structures, not Lean axioms.
- `⊗` on systems, states and evolutions is AxQMLib's `infixr:70`: `A ⊗ B ⊗ C = A ⊗ (B ⊗ C)`
  (checked in the audit script).
- CI builds the library and runs the axiom audit `scripts/AxiomAudit.lean` on every push.

## Build

```
lake exe cache get   # Mathlib cache
lake build
lake env lean scripts/AxiomAudit.lean
```

## Use

```toml
[[require]]
name = "QITFoundation"
git = "https://github.com/Englund-Garage/foundation-ax"
rev = "v0.2.0"
```

## Status

v0.2.0 adds the Wilde, Nielsen & Chuang, supporting-Mathlib and Native layers, ported to
AxQMLib and Lean v4.36.0. No statements are open: the HSW direct part
(`Native.channelHolevo_le_classicalCapacity`) is proved in-place in
`QITFoundation/R50/Native/Coding/ClassicalCapacity.lean` (see `SORRY_BOUNTIES.md`). All sixteen
previously excluded files (the Wilde dephasing-channel exercises and the Fock entropy photon-number
inequality ladder) are restored and built in `QITFoundation`.

## Licence

MIT (see `LICENSE`), except the portions adapted from openai/math, which remain under the
Apache License 2.0 (see `NOTICE` and `LICENSES/Apache-2.0.txt`). See `NOTICE` for third-party credits.
