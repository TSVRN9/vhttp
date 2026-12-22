#!/bin/sh
set -eu
set -o pipefail
# check.sh [N [MODULE..]]: verifies this crate at --rlimit 4 --no-cheating under Z3 seeds 0..N-1 (default 1), two seeds at a
# time, each in its own target dir; fails on any error or a fn above 8,000,000 (check.py). With MODULEs, those only.
# tools/rl.py cannot be used as is: it looks for fns named `db-query::`, and Verus names them `db_query::`.
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
n=${1:-1}
[ $# -eq 0 ] || shift
mod=
for m in "$@"; do mod="$mod --verify-only-module $m"; done
ver=$(sed -n 's/^version //p' "$root/tools/verus-pin.txt")
PATH="${VERUS_HOME:-$HOME/.local/opt/verus/$ver/verus-x86-linux}:$PATH"
out=$root/target/db-query-check
mkdir -p "$out"
rm -f "$out"/seed-*.json "$out"/seed-*.log
th=2
[ "$n" -gt 1 ] || th=4
one() {
    export CARGO_TARGET_DIR="$out/t$(($1 % 2))"
    cd "$here"
    # cargo does not fingerprint Verus's arguments: clean, or a cached crate verifies nothing
    cargo clean -q -p db-query --target-dir "$CARGO_TARGET_DIR/verus-partial" 2>/dev/null || true
    # shellcheck disable=SC2086 # $mod is a word list
    cargo verus focus -- --rlimit 4 --no-cheating --num-threads "$th" --triggers-mode silent $mod --smt-option smt.random_seed="$1" \
        --output-json --time-expanded > "$out/seed-$1.json" 2> "$out/seed-$1.log" || echo "seed $1: Verus failed" >> "$out/seed-$1.log"
}
lane() { i=$1; while [ "$i" -lt "$n" ]; do one "$i"; i=$((i + 2)); done; }
lane 0 & a=$!
lane 1 & b=$!
wait "$a"; wait "$b"
python3 -I "$here/check.py" "$n" "$out"
