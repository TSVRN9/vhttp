#!/bin/sh
set -eu
set -o pipefail
# shell-calls.sh [ROOT]: the unverified adapter crates/os calls no verified fn that has a requires and implements no
# trait that has a contract (C9, carryover cat-C9; tools/shell_calls.py).
root=${1:-$(cd "$(dirname "$0")/.." && pwd)}
exec python3 -I "$(cd "$(dirname "$0")/../tools" && pwd)/shell_calls.py" "$root"
