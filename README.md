# axiomatic-world-model

[![CI](https://github.com/Englund-Garage/axiomatic-world-model/actions/workflows/ci.yml/badge.svg)](https://github.com/Englund-Garage/axiomatic-world-model/actions/workflows/ci.yml)

Quantum-information and physical foundations in Lean 4, by Dirk Englund
(Massachusetts Institute of Technology). The library builds on the postulates
of quantum mechanics as formalized in
[AxQMLib](https://github.com/Axiomatic-AI/AxQMLib) and on
[Mathlib](https://github.com/leanprover-community/mathlib4).

AxQMLib states quantum systems, states, unitary evolution, measurement,
composition by tensor product, and observables as Lean structures, and develops
Nielsen & Chuang on top of them. This repository adds the operator,
information-theoretic, and physical layers. Lean's kernel checks every theorem.
The toolchain and the AxQMLib and Mathlib commits are pinned. Every declaration
in `QITFoundation` uses only Lean's three standard axioms: `propext`,
`Classical.choice`, and `Quot.sound`.

The Lake package name is `QITFoundation`. There are 278 Lean modules.

## What is proved

### Quantum information

- **Postulates/** — Hamiltonian dynamics (propagator, Schrödinger and Heisenberg
  pictures, Heisenberg equation of motion), observables and measurement on
  `AxQM.*`, the Robertson–Schrödinger and Heisenberg–Robertson uncertainty
  relations, and the GKSL / Lindblad master equation (trace preservation,
  Heisenberg adjoint, open Ehrenfest theorem, and the qubit amplitude-damping
  semigroup).
- **Mathlib/** — density operators, partial traces, spectral calculus,
  eigenbases, polar decomposition, trace norm (duality, triangle inequality,
  tensor products), von Neumann entropy, quantum relative entropy, and the
  lemmas supporting Klein's inequality.
- **API/** — state-level entropies, trace distance, and relative entropy.
- **Bosonic/** — truncated bosonic modes (annihilation, creation, and number
  operators, exact and truncated canonical commutation relations, two-mode
  systems) and multi-mode Gaussian states (symplectic group, uncertainty
  matrix, lossy Heisenberg–Langevin channels, passive embeddings).
- **R50/Wilde/** — Wilde, *Quantum Information Theory* (2nd ed.): definitions,
  theorems, and exercises (channels, Stinespring dilations, entropies, coherent
  information, coding) on AxQMLib's postulates. 135 modules.
- **R50/QA/** — Nielsen & Chuang chapters and the postulate-level API
  (mixtures, reduced states, tensor powers, teleportation) used by the Wilde
  layer. 24 modules.
- **R50/Mathlib/** — supporting operator-theory lemmas (relative-entropy
  monotonicity, tensor products of Hilbert spaces, and related results).
  16 modules.
- **R50/Native/** — the photon-number (Fock) layer (number basis, entropy,
  thermal states, beam splitter, generators, Herglotz representation, and the
  entropy photon-number inequality `EPnI` with the thermal-attenuator minimum
  output entropy), the generalized amplitude-damping channel (classical
  capacity `C = χ`), and channel coding (classical capacity, Holevo–Schumacher–
  Westmoreland direct part and converse). 74 modules.

### Physical bridges

These modules are imported through `QITFoundation/Core.lean`. They were added
on `main` after tag `v0.2.1`, in pull requests
[#14](https://github.com/Englund-Garage/axiomatic-world-model/pull/14),
[#15](https://github.com/Englund-Garage/axiomatic-world-model/pull/15),
[#16](https://github.com/Englund-Garage/axiomatic-world-model/pull/16), and
[#17](https://github.com/Englund-Garage/axiomatic-world-model/pull/17).

| Module | What it proves |
| --- | --- |
| `Bosonic/Gaussian.lean` | Bona-fide Gaussian states, the symplectic group, and lossy multi-mode channels. |
| `Bosonic/GaussianBridge.lean` | A Gaussian state from an AxQM pure state whose covariance meets Robertson–Schrödinger, and a shared transmittance between the Gaussian attenuator and the AxQM Lindblad amplitude-damping solution. |
| `Thermodynamics/Boltzmann.lean` | The two-level Gibbs state from `AxQM.Concrete.BoltzmannTemperature`, the thermal energy scale, and the Johnson–Nyquist current-noise formulas `S_I = 4 k_B T / R` and `⟨i_n²⟩ = S_I B`. |
| `Electromagnetism/ChargeContinuity.lean` | Ehrenfest charge conservation from unitary dynamics, time-domain Kirchhoff current law, and continuum charge continuity `∂ₜρ + ∇·J = 0`. |
| `Electromagnetism/Maxwell3D.lean` | Homogeneous 3D Maxwell equations from smooth potentials, derivative commutation, inhomogeneous Maxwell PDEs from stationarity of the Maxwell Lagrangian, and field-level charge continuity. |
| `Optics/Scattering.lean` | Passive and lossless scattering, the Redheffer star product, the Halmos unitary dilation, and the Caves quantum-limited amplifier noise floor. |

`scripts/rosetta_checks.py` numerically cross-checks these bridges with NumPy
and SciPy. The cross-checks are regression tests. The Lean proofs are the
certificate.

## Proof guarantees

- Lean `v4.36.0`, declared in `lean-toolchain`. AxQMLib is pinned to commit
  `1bc3602193961227cad4f5fd3ae794fb584c05b6`, which brings Mathlib
  `8b36beaad4bfbdbc36285e5df5e95964af6b2545`. Both pins live in
  `lake-manifest.json`.
- `scripts/AxiomAudit.lean` checks every `QITFoundation` declaration, including
  `private`, internal, and `opaque` ones. The transitive axiom closure may
  contain only `propext`, `Classical.choice`, and `Quot.sound`. `sorry`,
  `native_decide` (`Lean.ofReduceBool`), and any project-local `axiom` fail
  the audit. `openStatements` is empty (see `SORRY_BOUNTIES.md`). The
  postulates of quantum mechanics are AxQMLib structures, and they are Lean
  definitions.
- `⊗` on systems, states, and evolutions is AxQMLib's `infixr:70`:
  `A ⊗ B ⊗ C = A ⊗ (B ⊗ C)`. The audit checks that parse.
- `scripts/VacuityAudit.lean` requires non-vacuous witness and counterexample
  pairs for the registered physical statements.
- `scripts/check_orphan_modules.py` requires every `QITFoundation/**/*.lean`
  file to be transitively imported from `QITFoundation.lean`.
- `scripts/DepGraphExport.lean` writes `out/QIT_DEP_GRAPH.json`, and
  `scripts/validate_dep_graph.py` checks it against
  `out/QIT_DECL_INVENTORY.txt`.
- `scripts/ci_negative_controls.py` plants `sorry`, `axiom`, `native_decide`,
  vacuous witnesses, and compiler warnings, and requires the gates to reject
  them.
- `scripts/proof_surface_scan.py` is a fast textual precheck for `sorry`,
  `admit`, `native_decide`, and `axiom` declarations in library sources.
  `AxiomAudit` is the kernel check.

## Build and verify

Fast checks use Python 3.12 and do not need Lean:

```bash
python3 -m pip install -r scripts/requirements-ci.txt
scripts/verify_fast.sh
```

That script syntax-checks `scripts/`, runs the orphan-module check, the
public-repo hygiene gate (with planted fixtures), the proof-surface scan (with
planted fixtures), and `rosetta_checks.py --verify-negative-controls`.

The Lean verification matches CI. Install [elan](https://github.com/leanprover/elan)
(the CI workflow pins elan `v4.5.0`); `lean-toolchain` selects Lean `v4.36.0`.

```bash
lake exe cache get
lake build --wfail
lake env lean -DwarningAsError=true scripts/AxiomAudit.lean
lake env lean -DwarningAsError=true scripts/VacuityAudit.lean
lake env lean -DwarningAsError=true scripts/QitDeclInventory.lean
lake env lean -DwarningAsError=true scripts/DepGraphExport.lean
python3 scripts/validate_dep_graph.py --inventory out/QIT_DECL_INVENTORY.txt out/QIT_DEP_GRAPH.json
python3 scripts/ci_negative_controls.py
```

`out/` is gitignored. CI uploads `out/QIT_DEP_GRAPH.json` as an artifact.

Continuous integration runs on pull requests, on pushes to `main`, on a weekly
schedule, and on manual dispatch. The three jobs are **Repo hygiene**,
**Rosetta numerical checks**, and **Lean build and kernel audits**.

## Use as a dependency

```toml
[[require]]
name = "QITFoundation"
git = "https://github.com/Englund-Garage/axiomatic-world-model"
rev = "v0.2.1" # quantum-information snapshot; see Status for the physical bridges
```

Pin a commit on `main` when you need the physical bridge modules. Those modules
are not in tag `v0.2.1`.

## Status

The Lake version string in `lakefile.toml` is `0.2.0`. The latest Git tag is
`v0.2.1` (quantum-information layers, including the in-place proof of
`Native.channelHolevo_le_classicalCapacity` and the restored Wilde dephasing
and Fock `EPnI` modules). `main` adds the physical bridges listed above.
`SORRY_BOUNTIES.md` records that no statements are open.

## Cite and contribute

Cite this software with [`CITATION.cff`](CITATION.cff). Contribution rules,
including the proof obligations, are in [`CONTRIBUTING.md`](CONTRIBUTING.md).
Vulnerability reports go through the policy in [`SECURITY.md`](SECURITY.md).

## Licence

MIT (see `LICENSE`). Portions adapted from openai/math, and the Wilde and
Nielsen & Chuang files ported from an earlier Apache-2.0 formalization by the
same author, remain under the Apache License 2.0 (see `NOTICE` and
`LICENSES/Apache-2.0.txt`).
