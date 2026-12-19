## Summary

<!-- What changed, and which theorems or modules it affects. -->

## Proof integrity

- [ ] No new `sorry`, `admit`, `native_decide`, or project-local `axiom`
- [ ] `lake build --wfail` succeeds when Lean sources change
- [ ] `AxiomAudit`, `VacuityAudit`, and the orphan-module check still pass
- [ ] New modules are imported from `QITFoundation.lean` (directly or transitively)
- [ ] Numerical claims have a Rosetta check, and `--verify-negative-controls` still fails closed

## Public tree

- [ ] Docs name this repository `axiomatic-world-model` and describe the public modules
- [ ] No secrets, private hostnames, overlay-network addresses, or scratch files
