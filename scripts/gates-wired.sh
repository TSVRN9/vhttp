#!/bin/bash --posix
set -eu
set -o pipefail
# gates-wired.sh [ROOT]: every scripts/*.sh, scripts/*.py and tools/*.py is run by quick.sh or verify.sh (transitively)
# or listed in tools/gates-unwired.txt with what it is (tools/gates_wired.py; RCA docs/rca/2026-12-03-gate-unwired.md).
root=${1:-$(cd "$(dirname "$0")/.." && pwd)}
exec python3 -I "$(cd "$(dirname "$0")/../tools" && pwd)/gates_wired.py" "$root"
