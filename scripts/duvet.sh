#!/bin/bash --posix
set -eu
set -o pipefail
# duvet.sh [check|list]: runs `duvet report` and fails on a MUST with no annotation (tools/duvet_open.py; docs/conventions.md)
# that is not in tools/duvet-open.txt. That list only shrinks: it is capped (MAX_OPEN) and may hold nothing its copy at the
# merge-base with main lacks (on main, the copy one first-parent step back); a commit without the file is skipped, and said so.
# `duvet report` itself exits 0 whatever is uncovered. list prints the open MUSTs with their text.
mode=${1:-check}
root=$(cd "$(dirname "$0")/.." && pwd)
open=tools/duvet-open.txt
cd "$root"
die() { echo "duvet: $*" >&2; exit 1; }
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
duvet report --json "$t/r.json" > "$t/log" 2>&1 || { cat "$t/log" >&2; die "duvet report failed"; }
old=
if [ "$mode" = check ]; then
    head=$(git rev-parse HEAD) || die "cannot resolve HEAD"
    base=$(git merge-base HEAD main) || die "cannot resolve the merge-base of HEAD and main"
    [ "$base" != "$head" ] || base=$(git rev-parse HEAD^1) || die "cannot resolve HEAD^1"
    present=$(git ls-tree --name-only "$base" -- "$open") || die "git ls-tree $base failed"
    if [ -n "$present" ]; then
        old=$t/old
        git show "$base:$open" > "$old" || die "git show $base:$open failed"
    else
        echo "duvet: $base has no $open, so only the cap bounds it" >&2
    fi
fi
python3 -I tools/duvet_open.py "$mode" "$root" "$t/r.json" "$open" ${old:+"$old"}
