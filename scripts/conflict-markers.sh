#!/bin/sh
set -eu
set -o pipefail
# conflict-markers.sh [ROOT]: no tracked file holds an unresolved merge conflict (C21, docs/rca/2026-12-01-conflict-markers-committed.md):
# a line starting with git's `<<<<<<< `, `||||||| ` (diff3) or `>>>>>>> ` marker, or a line that is `=======` alone (a CR
# before the end counts). No file is exempt. Fails closed: only git grep's "no match" (exit 1) over a non-empty file list passes.
root=${1:-$(cd "$(dirname "$0")/.." && pwd)}
fail() { echo "conflict-markers: $*" >&2; exit 1; }
n=$(git -C "$root" ls-files | wc -l) || fail "git ls-files failed in $root"
[ "$n" -gt 0 ] || fail "no tracked files in $root"
cr=$(printf '\r')
rc=0
hits=$(git -C "$root" grep -n -E -e '^<<<<<<< ' -e '^\|\|\|\|\|\|\| ' -e "^=======${cr}?\$" -e '^>>>>>>> ') || rc=$?
case $rc in
    1) echo "conflict-markers: ok ($n tracked files)" ;;
    0) printf '%s\n' "$hits" >&2; fail "unresolved merge conflict markers in tracked files (above)" ;;
    *) fail "git grep failed (exit $rc) in $root" ;;
esac
