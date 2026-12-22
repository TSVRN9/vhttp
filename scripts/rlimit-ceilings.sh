#!/bin/sh
set -eu
set -o pipefail
# rlimit-ceilings.sh ROOT LOGDIR: the ceilings ratchet over the per-crate JSON logs in LOGDIR (see tools/rl.py --ceilings):
# every fn above 8,000,000 in any crate is listed in ROOT/tools/rlimit-ceilings.txt at no more than its listed value, the
# file only shrinks (on a branch compared with the merge-base with main, skipped, and said so, when that commit has no
# file; on main by the first-parent floor walk of tools/ratchet_walk.py), and the unverified-code exemption of the adapter
# crates/os, and of crates/rt and crates/nostd, holds only while each one's src exists and has no verus!, #[verifier, #![verifier or verus_spec; a log with no crate is stale.
root=${1:?root}
logs=${2:?logdir}
tools=$(cd "$(dirname "$0")/../tools" && pwd)
die() { echo "rlimit-gate: $*" >&2; exit 1; }
for u in os nostd rt; do
    [ -d "$root/crates/$u/src" ] || die "crates/$u/src is missing (the unverified-code exemption names a crate that must exist)"
    hits=$(grep -rnE 'verus!|#!?\[verifier|verus_spec' "$root/crates/$u/src" || [ $? -eq 1 ])
    [ -z "$hits" ] || die "crates/$u is exempt as unverified code but has proofs:
$hits"
done
set -- "$logs"/*.json
[ -f "$1" ] || die "no JSON logs in $logs"
for f in "$@"; do
    [ -d "$root/crates/$(basename "$f" .json)" ] || die "$f has no crate crates/$(basename "$f" .json) (stale log)"
done
extra=
walk=0
if [ -d "$root/.git" ] || [ -f "$root/.git" ]; then
    head=$(git -C "$root" rev-parse HEAD) || die "cannot resolve HEAD"
    cmp=$(git -C "$root" merge-base HEAD main) || die "cannot resolve the merge-base of HEAD and main"
    if [ "$cmp" = "$head" ]; then walk=1; fi
    present=$(git -C "$root" ls-tree --name-only "$cmp" -- tools/rlimit-ceilings.txt) || die "git ls-tree $cmp failed"
    if [ "$walk" -eq 1 ]; then
        :
    elif [ -n "$present" ]; then
        old=$(mktemp)
        trap 'rm -f "$old"' EXIT
        git -C "$root" show "$cmp:tools/rlimit-ceilings.txt" > "$old" || die "git show $cmp:tools/rlimit-ceilings.txt failed"
        extra="--old $old"
    else
        echo "rlimit-gate: skipping the merge-base ceilings check: $cmp has no tools/rlimit-ceilings.txt" >&2
    fi
else
    die "$root is not a git checkout; cannot compare the ceilings with history"
fi
[ "$walk" -eq 0 ] || python3 -I "$tools/ratchet_walk.py" "$root" tools/rlimit-ceilings.txt ceilings
# shellcheck disable=SC2086 # $extra is `--old FILE` or empty
python3 -I "$tools/rl.py" --ceilings "$root/tools/rlimit-ceilings.txt" $extra "$@"
