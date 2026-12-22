#!/bin/bash --posix
set -eu
set -o pipefail
# requirements.sh ROOT: every row of docs/requirements.md's RFC tables has a Status (tools/requirements.py check): proved:
# names resolve to a verified fn with an ensures, tested: names to #[test] fns and come with an open: owner, false (ID) is
# an open TRUSTED.md carryover with its owner, open: names an unmerged roadmap phase with a req- carryover row, and a ticked
# row is proved: alone. No row goes, and so no RFC section: per RFC and § cell, there are at least as many rows as in the merge-base
# with main's copy, or on main as in every first-parent copy (tools/ratchet_walk.py reqs).
root=${1:?root}
tools=$(cd "$(dirname "$0")/../tools" && pwd)
die() { echo "requirements: $*" >&2; exit 1; }
python3 -I "$tools/requirements.py" check "$root"
head=$(git -C "$root" rev-parse HEAD) || die "cannot resolve HEAD"
cmp=$(git -C "$root" merge-base HEAD main) || die "cannot resolve the merge-base of HEAD and main"
[ "$cmp" != "$head" ] || cmp=
python3 -I "$tools/ratchet_walk.py" "$root" docs/requirements.md reqs ${cmp:+"$cmp"}
