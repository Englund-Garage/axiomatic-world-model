# Security policy

`axiomatic-world-model` is a Lean proof library. It does not run a network
service and it does not accept user data.

## What to report

- A proof that uses `sorry`, `admit`, `native_decide`, or an undeclared
  project `axiom` while CI is green.
- A pinned dependency (`lean-toolchain`, `lake-manifest.json`, or a GitHub
  Action) that is compromised or that no longer matches the commit this
  repository claims to build.
- Secrets, credentials, private hostnames, or overlay-network addresses
  committed to the tree.

## How to report

Use GitHub private vulnerability reporting on this repository
(<https://github.com/Englund-Garage/axiomatic-world-model/security/advisories/new>).
Please include the commit SHA, the declaration or file involved, and a
`#print axioms` or CI-log excerpt when the issue is a proof-integrity failure.

A public issue is appropriate for an already-fixed pin mismatch or for a
broken build that does not expose a secret.
