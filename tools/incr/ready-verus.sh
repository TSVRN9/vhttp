#!/bin/bash --posix
set -eu
set -o pipefail
# ready-verus.sh TARGET_DIR PATHS CRATE all|MOD..: scripts/ready.sh's Verus step, run under tools/incr/incr.sh: crate CRATE, whole or
# those modules (- is the root), under seed 0, then the other seeds for its dear texts; tools/incr/dear.py judges both. PATHS: the
# changed files, NUL-separated.
[ $# -ge 4 ] || { echo "usage: ready-verus.sh TARGET_DIR PATHS CRATE all|MOD.." >&2; exit 2; }
cd "$(dirname "$0")/../.."
tdir=$1 paths=$2 crate=$3
shift 3
ms=
[ "$1" = all ] || for m in "$@"; do
    case $m in -) ms="$ms --verify-root" ;; *) ms="$ms --verify-only-module $m" ;; esac
done
ver=$(sed -n 's/^version //p' tools/verus-pin.txt)
PATH=${VERUS_HOME:-$HOME/.local/opt/verus/$ver/verus-x86-linux}:$PATH
vf=$(scripts/verus-features.sh "$crate")
o=$(mktemp -d)
trap 'rm -rf "$o"' EXIT
mkdir "$o/smt"
# cargo does not fingerprint verus args: clean the crate, else a cached build verifies nothing
cargo clean -q -p "$crate" --target-dir "$tdir"
r=0
# shellcheck disable=SC2086 # $vf and $ms are word lists
(cd "crates/$crate" && cargo verus focus $vf -- --rlimit 4 --no-cheating --smt-option smt.random_seed=0 --output-json --time-expanded $ms \
    --log smt --log smt-transcript --log-dir "$o/smt") > "$o/seed-0.json" 2> "$o/err" || r=$?
if [ "$r" -ne 0 ]; then
    awk '/^error/ { n = 14 } n-- > 0' "$o/err"
    echo "ready-verus: the end of its output:"
    tail -15 "$o/err"
    echo "ready-verus: $crate: Verus exited $r"
    exit 1
fi
set --
# on a cold cache every text is new: then only the modules this branch touched get the other seeds
if awk '/^replayed/ { r += $2; a += $4 } END { exit !(a > r) }' "$INCR_LOG"; then
    tr '\0' '\n' < "$paths" | sed -n "s|^crates/$crate/src/\(.*\)\.rs\$|\1|p" | sed 's|/mod$||; s|/|::|g; s|^lib$|-|' > "$o/mods"
    echo "dear: cold cache, changed modules only"
    set -- --mods "$o/mods"
fi
python3 -I tools/incr/dear.py --logs "$o/smt" --run "$o/seed-0.json" --crate "$crate" --z3 "$VERUS_Z3_PATH" --ceilings tools/rlimit-ceilings.txt --pin tools/verus-pin.txt "$@"
