#!/bin/bash --posix
set -eu
set -o pipefail
# textgate.sh [--pins] [ROOT]: the text gates, decided by the verified crates/textgate (`gate::run`: Ok exactly when `gate_ok`)
# on the bytes `os::inputs` reads. No tracked file holds a merge conflict marker (C21); no crates/ .rs file names a Verus
# escape hatch; crates/os names no fn of shell or loader with a `requires` and implements no trait there with a contract (C9);
# tools/textgate-pins.txt lists every module, conditional item and source-splicing macro of crates/*/src
# (aud-s2) and every `Debug` in crypto, tls, quic and quictls (C17). This script only hands over git's index and the names
# `git ls-files` prints; the checker refuses them unless they are the index's whole list and every file was read.
# --pins rewrites ROOT's tools/textgate-pins.txt (tracked files only: `git add` a new file first); its diff is for review.
repo=$(cd "$(dirname "$0")/.." && pwd)
fail() { echo "textgate: $*" >&2; exit 1; }
mode=check
if [ "${1-}" = --pins ]; then mode=pins; shift; fi
root=${1:-$repo}
cd "$repo"
log=$(cargo build -q --locked -p os --example textgate 2>&1) || { printf '%s\n' "$log" >&2; fail "the checker does not build"; }
bin=$(cargo metadata --no-deps --locked --format-version 1 | python3 -I -c 'import json, sys; print(json.load(sys.stdin)["target_directory"])')/debug/examples/textgate
cd "$root"
idx=$(git rev-parse --git-path index) || fail "no git repository at $root"
tmp=$(mktemp) || fail "mktemp failed"
trap 'rm -f "$tmp" "$tmp.err"' EXIT
rc=0
# one invocation or none: -x fails rather than split the list (and a part of the list is refused)
git ls-files -z | xargs -0 -x -s 1500000 "$bin" "$mode" "$idx" > "$tmp" 2> "$tmp.err" || rc=$?
# the checker's exit 255 (mode pins) is xargs's 124
if [ "$mode" = pins ]; then
    [ "$rc" -eq 124 ] || { cat "$tmp" "$tmp.err" >&2; fail "no pins (exit $rc)"; }
    cat "$tmp" > tools/textgate-pins.txt
    echo "textgate: wrote $(wc -l < "$tmp") lines to tools/textgate-pins.txt"
elif [ "$rc" -eq 0 ]; then
    echo "textgate: $(cat "$tmp")"
else
    cat "$tmp" "$tmp.err" >&2
    fail "failed (above)"
fi
