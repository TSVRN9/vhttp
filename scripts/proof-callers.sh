#!/bin/bash --posix
set -eu
set -o pipefail
# proof-callers.sh [ROOT]: every proof fn under crates/ is reached from a root, and has a caller, is a `*_rejects` witness or is
# listed in tools/proof-uncalled.txt with why it stays (C30, tools/proof_callers.py; RCA docs/rca/2026-12-08-lemma-stale-premise.md,
# 2026-12-22-callers-cycles.md). An unproved script: it carries no guarantee.
root=${1:-$(cd "$(dirname "$0")/.." && pwd)}
exec python3 -I "$(cd "$(dirname "$0")/../tools" && pwd)/proof_callers.py" "$root"
