#!/bin/bash --posix
set -eu
set -o pipefail
# incr.sh CMD..: run CMD (scripts/quick.sh, scripts/rlimit-seeds.sh, ..) with tools/incr/z3.py in Z3's place, so a query whose text, and all that
# was sent before it, already passed is answered from the cache (docs/design/incremental-verification.md). For the development loop
# and the batch gates; scripts/verify.sh refuses to run under it. Prints on stderr how many checks were replayed and how many were new.
# If Z3 did not give a replayed answer again (seen when a process's text diverges and Z3 is brought up to that point), the run
# proves nothing about the cache: those answers are dropped, and the exit is 1 whatever CMD's is.
# The compiler runs with tools/incr/fixhash.c preloaded, so one source gives one text (Verus's enum macro follows a random hash order).
#   INCR=0     run CMD as it is
#   INCR_DIR   the cache (default .git/incr, shared by a clone's worktrees); rows not used for 30 days are dropped
#   INCR_Z3    the real Z3 (default VERUS_Z3_PATH, else the pinned Verus's)
root=$(cd "$(dirname "$0")/../.." && pwd)
fail() { echo "incr: $*" >&2; exit 1; }
[ $# -gt 0 ] || fail "usage: incr.sh CMD.."
# already on (a script under incr.sh that calls it again), or off
if [ "${INCR:-1}" = 0 ] || [ "${VERUS_Z3_PATH:-}" = "$root/tools/incr/z3.py" ]; then exec "$@"; fi
ver=$(sed -n 's/^version //p' "$root/tools/verus-pin.txt")
[ -n "$ver" ] || fail "no version line in tools/verus-pin.txt"
INCR_Z3=${INCR_Z3:-${VERUS_Z3_PATH:-${VERUS_HOME:-$HOME/.local/opt/verus/$ver/verus-x86-linux}/z3}}
[ -x "$INCR_Z3" ] || fail "no Z3 at $INCR_Z3"
if [ -z "${INCR_DIR:-}" ]; then
    g=$(git -C "$root" rev-parse --git-common-dir) || fail "not a git clone: set INCR_DIR"
    INCR_DIR=$(cd "$root" && cd "$g" && pwd)/incr
fi
mkdir -p "$INCR_DIR"
so=$INCR_DIR/fixhash-$(cksum < "$root/tools/incr/fixhash.c" | tr -dc '0-9').so
if [ ! -f "$so" ]; then
    # moved into place whole: another run may be loading it
    cc -O2 -shared -fPIC -o "$so.$$" "$root/tools/incr/fixhash.c" || fail "cannot build tools/incr/fixhash.c"
    mv "$so.$$" "$so"
fi
INCR_LOG=$(mktemp)
trap 'rm -f "$INCR_LOG"' EXIT
export INCR_Z3 INCR_DIR INCR_LOG VERUS_Z3_PATH="$root/tools/incr/z3.py"
# one process makes a new cache before CMD's many solvers open it: of several that make it at once, SQLite refuses some ("database is
# locked", without the timeout), and those run with no cache (docs/rca/2026-12-23-new-cache-race.md)
python3 -I "$root/tools/incr/z3.py" --prune 30 || true
rc=0
# tcmalloc: 15 to 20% less CPU in Verus's front end, which is most of a run that replays (Z3 itself runs without it, tools/incr/z3.py)
pre=${LD_PRELOAD:-}
for f in /usr/lib64/libtcmalloc_minimal.so.4 /usr/lib/x86_64-linux-gnu/libtcmalloc_minimal.so.4; do
    if [ -e "$f" ]; then
        case " $pre " in *tcmalloc*) ;; *) pre="$f $pre" ;; esac
        break
    fi
done
LD_PRELOAD="$so $pre" "$@" || rc=$?
awk '/^replayed/ { r += $2; a += $4; g += $6 } END { printf "incr: %d checks replayed (%d of them put to Z3 again), %d new\n", r, g, a }' "$INCR_LOG" >&2
bad=$(awk '/^MISMATCH/' "$INCR_LOG")
[ -z "$bad" ] || fail "the cache was wrong, run again: $bad"
exit "$rc"
