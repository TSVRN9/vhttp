#!/bin/bash --posix
set -eu
set -o pipefail
# ready-verus.sh CRATE TARGET_DIR PATHS: scripts/ready.sh's Verus step, run under tools/incr/incr.sh: crate CRATE whole under seed 0,
# judged by rlseeds.py, then the other seeds for its dear texts (tools/incr/dear.py). PATHS: the changed files, NUL-separated.
[ $# -eq 3 ] || { echo "usage: ready-verus.sh CRATE TARGET_DIR PATHS" >&2; exit 2; }
cd "$(dirname "$0")/../.."
crate=$1 tdir=$2 paths=$3
ver=$(sed -n 's/^version //p' tools/verus-pin.txt)
PATH=${VERUS_HOME:-$HOME/.local/opt/verus/$ver/verus-x86-linux}:$PATH
vf=$(scripts/verus-features.sh "$crate")
o=$(mktemp -d)
trap 'rm -rf "$o"' EXIT
mkdir "$o/smt"
# cargo does not fingerprint verus args: clean the crate, else a cached build verifies nothing
cargo clean -q -p "$crate" --target-dir "$tdir"
r=0
# shellcheck disable=SC2086 # $vf is a word list
(cd "crates/$crate" && cargo verus focus $vf -- --rlimit 4 --no-cheating --smt-option smt.random_seed=0 --output-json --time-expanded \
    --log smt --log smt-transcript --log-dir "$o/smt") > "$o/seed-0.json" 2> "$o/err" || r=$?
if [ "$r" -ne 0 ]; then
    awk '/^error/ { n = 14 } n-- > 0' "$o/err"
    echo "ready-verus: $crate: Verus exited $r"
    exit 1
fi
python3 -I tools/rlseeds.py "$crate" --pin tools/verus-pin.txt --ceilings tools/rlimit-ceilings.txt "$o/seed-0.json"
set --
# on a cold cache every text is new: then only the modules this branch touched get the other seeds
if awk '/^replayed/ { r += $2; a += $4 } END { exit !(a > r) }' "$INCR_LOG"; then
    tr '\0' '\n' < "$paths" | sed -n "s|^crates/$crate/src/\(.*\)\.rs\$|\1|p" | sed 's|/mod$||; s|/|::|g' > "$o/mods"
    echo "dear: cold cache, changed modules only"
    set -- --mods "$o/mods"
fi
python3 -I tools/incr/dear.py --logs "$o/smt" --run "$o/seed-0.json" --crate "$crate" --z3 "$VERUS_Z3_PATH" --ceilings tools/rlimit-ceilings.txt "$@"
