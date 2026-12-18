# Contributing

Contributions are welcome as pull requests against `main`. The public name of
this repository is `axiomatic-world-model`.

## Proof obligations

The library is a pinned kernel-checked foundation.

- Lean's kernel is the checker. Do not add `sorry`, `admit`, `native_decide`
  (`Lean.ofReduceBool`), or a project-local `axiom`.
- The only permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.
  `scripts/AxiomAudit.lean` enforces that closure, including on `private` and
  `opaque` declarations. `openStatements` in that file stays empty unless
  `SORRY_BOUNTIES.md` lists the same names.
- Keep `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` pinned.
  A dependency bump is its own change and has to rebuild cleanly with
  `lake build --wfail`.
- New modules under `QITFoundation/` must be imported from `QITFoundation.lean`
  or from a module that it reaches. `scripts/check_orphan_modules.py` fails
  otherwise. That directory contains only `.lean` files.
- Physical statements that `scripts/VacuityAudit.lean` registers need a
  non-vacuous witness and a counterexample pair. Extend
  `scripts/rosetta_checks.py` when you add a numerical claim, and keep
  `--verify-negative-controls` failing closed on planted mutations.
- Definitions should be the statement they claim to be: well-typed, used by
  the theorems that cite them, and free of unused fields that make a result
  vacuously true.

## Before opening a pull request

Fast checks, from a clean checkout:

```bash
python3 -m pip install -r scripts/requirements-ci.txt
scripts/verify_fast.sh
```

When you touch Lean sources, also run the Lean sequence in `README.md`
(`lake build --wfail`, `AxiomAudit`, `VacuityAudit`, the dependency-graph
export, and `scripts/ci_negative_controls.py`). CI runs those on every pull
request.

## Licence

New code is MIT, matching `LICENSE`, and keeps the copyright header used by
neighbouring files. Material adapted from an Apache-2.0 source stays under
that licence and is recorded in `NOTICE`, with the source module named in the
file header.

## Hygiene

Do not commit secrets, private hostnames, overlay-network addresses, scratch notes, or
editor swap files. `scripts/repo_hygiene.py` blocks those on CI. Generated
files under `out/` and `.lake/` stay untracked.
