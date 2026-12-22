#!/bin/bash --posix
set -eu
set -o pipefail
# exec-callers.sh [ROOT]: every exec method of a trait under crates/ has a caller outside its own impl, or is listed in
# tools/exec-uncalled.txt with why it stays (C9, tools/exec_callers.py; RCA docs/rca/2026-12-22-burst-never-reset.md).
root=${1:-$(cd "$(dirname "$0")/.." && pwd)}
exec python3 -I "$(cd "$(dirname "$0")/../tools" && pwd)/exec_callers.py" "$root"
