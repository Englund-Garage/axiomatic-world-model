#!/usr/bin/env bash
# Fast checks that do not need a Lean toolchain: syntax, orphan modules,
# public-repo hygiene, the proof-surface scan, and Rosetta numerical checks.
set -euo pipefail
cd "$(dirname "$0")/.."

python3 -m compileall -q scripts
python3 scripts/check_orphan_modules.py
python3 scripts/repo_hygiene.py --self-test
python3 scripts/proof_surface_scan.py --self-test
python3 scripts/rosetta_checks.py --verify-negative-controls
echo "verify_fast: all non-Lean checks passed"
