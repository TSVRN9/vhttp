#!/bin/bash --posix
set -eu
set -o pipefail
# ready.sh [-w] [BASE]: what a session runs before a `Ready: <sha>` line: a few minutes, on the crates that HEAD's commits since BASE
# (default origin/phase-cl-stage) touch and the crates that depend on them. NOT a gate of record: it can miss what the
# batch gate and scripts/verify.sh find, and no claim rests on it. Side by side, each with its time:
#   verus-CRATE   the modules whose queries the change can alter, guessed from names (tools/incr/affected.py; the whole crate if
#                 that is most of it, or with -w), under Z3 seed 0, what already passed answered from tools/incr's cache: every
#                 fn proved, within its ceiling or 8,000,000. Then seeds 1..4 for the Z3 texts that hold a fn of 4,000,000 or
#                 more (tools/incr/dear.py)
#   tests, build  the tests of those crates, and their plain build (a crate can verify and still not compile without ghost code)
#   the cheap gates
# Not here: five seeds of every fn, ct-check, ct-binary, interop, gate-demos (scripts/prepush.sh runs five seeds; the batch, all).
# A Verus or test run that passed on the same committed inputs, in any worktree of this clone, is skipped (.git/prepush).
# Every step runs to its end whatever another found; the exit is 1 if any failed. The logs stay in the directory it names if a step failed.
cd "$(dirname "$0")/.."
root=$PWD
PATH=$HOME/.local/bin:$PATH
t0=$(date +%s)
fail() { echo "ready: $*" >&2; exit 1; }
whole=
[ "${1-}" != -w ] || { whole=-w; shift; }
[ $# -le 1 ] || fail "usage: ready.sh [-w] [BASE]"
base=${1:-origin/phase-cl-stage}
scripts/cloud-setup.sh
case $base in origin/*) git fetch -q origin "${base#origin/}" ;; esac
mb=$(git merge-base HEAD "$base") || fail "no merge base with $base"
# what is not committed: tracked edits and files never added, anywhere (a test may read any of them)
dirty() { git status --porcelain; }
[ -z "$(dirty)" ] || { dirty; fail "uncommitted changes: commit them, a Ready line names a commit"; }
[ "$mb" != "$(git rev-parse HEAD)" ] || fail "HEAD has nothing that $base lacks"
sha=$(git rev-parse HEAD)
behind=$(git rev-list --count "HEAD..$base")
seen=$(git rev-parse --git-common-dir)/prepush
mkdir -p "$seen"
d=$(mktemp -d)
set -m  # each background job a process group of its own, so a stopped run takes its Verus along
j=
trap 'for j in $(jobs -p); do kill -- "-$j" 2> /dev/null || true; done' EXIT
trap 'exit 130' INT TERM HUP
git diff --name-only --no-renames -z "$mb" HEAD > "$d/paths"
cargo metadata --no-deps --locked --format-version 1 > "$d/meta.json"
crates=$(python3 -I tools/quick.py scope "$d/meta.json" "$d/paths" | sed -n 1p)
tdir=$(python3 -I -c 'import json, sys; print(json.load(sys.stdin)["target_directory"])' < "$d/meta.json")
echo "ready: $(git rev-parse --short HEAD) since $(git rev-parse --short "$mb"): tests of [$crates]; Verus on:"
# shellcheck disable=SC2086 # $whole is an option or empty
python3 -I tools/incr/affected.py $whole "$root" "$mb" > "$d/plan"
cut -c1-150 "$d/plan" | sed 's/^/ready:   /'
[ "$behind" -eq 0 ] || echo "ready: $behind commits behind $base: merge it before you offer this"

# run NAME CMD..: CMD with its output in a file; its time and result on one line, the end of the output if it failed
run() {
    name=$1 t=$(date +%s)
    shift
    if "$@" > "$d/$name.log" 2>&1; then
        : > "$d/$name.ok"
        echo "ready: $name ok ($(($(date +%s) - t)) s)$(sed -n 's/^\(incr\|dear\): /; /p' "$d/$name.log" | tr -d '\n')"
    else
        { echo "ready: $name FAILED ($(($(date +%s) - t)) s), $d/$name.log:"; tail -25 "$d/$name.log"; }
    fi
}
# key NAME: the hash of what NAME (tests-CRATES or verus-CRATE) reads of the commit
key() {
    { echo "$1 ${VERUS_HOME-} ${INCR_Z3-} ${VERUS_Z3_PATH-} ${RUSTFLAGS-} ${CARGO_ENCODED_RUSTFLAGS-}"
    case $1 in
        tests-*) # the whole tree but the files no test reads
            git ls-tree -r HEAD | awk -F'\t' '$2 !~ /^docs\/|^[^\/]*\.md$|^tools\/(mutants|textgate-pins|proof-uncalled|rfc-quantity)/' ;;
        *) # the crate, the workspace crates it builds on, and what builds and judges the run
            deps=$(cargo tree --locked -q -p "${1#verus-}" -e normal,build --all-features --prefix none -f '{p}' |
                sed -n 's|.*/\(crates/[a-z0-9_-]*\)).*|\1|p' | sort -u)
            sed -n "s/^${1#verus-} //p" "$d/plan"
            # shellcheck disable=SC2086 # $deps is a word list
            git ls-tree HEAD -- $deps Cargo.toml Cargo.lock rust-toolchain.toml .cargo scripts/ready.sh \
                scripts/verus-features.sh tools/verus-features.txt tools/verus-pin.txt tools/rlreplay.py tools/incr \
                tools/rlimit-ceilings.txt ;;
    esac; } | sha256sum | cut -c1-32
}
# once NAME CMD..: run, unless NAME already passed on the same key
once() {
    k=$1-$(key "$1")
    if [ -f "$seen/$k" ]; then
        : > "$d/$1.ok"
        echo "ready: $1 skipped: passed before on the same inputs"
        return 0
    fi
    run "$@"
    # a Verus run on a cold cache tried fewer seeds: it passes, but is not remembered
    if [ -f "$d/$1.ok" ] && ! awk '/^dear: cold cache/ { c = 1 } END { exit !c }' "$d/$1.log" && [ -z "$(dirty)" ] &&
        [ "$(git rev-parse HEAD)" = "$sha" ]; then
        : > "$seen/$k"
    fi
}
gates() {
    for g in textgate deps-gate cost-charge gates-wired carryovers requirements proof-callers exec-callers shell-calls stub-gate; do
        echo "$g scripts/$g.sh ."
    done
    for g in check-quotes acceptance rfc-quantity lint-scripts duvet; do echo "$g scripts/$g.sh"; done
    cat << EOF
citations python3 -I tools/citations.py cite $root
closes python3 -I tools/citations.py closes $root tools/mutants.tsv
doclint python3 -I tools/doclint.py $root
conn-view python3 -I tools/sc_conn_view.py --check crates/quic/src/conn crates/quic/src/api_spec
sc-rel python3 -I tools/sc_rel.py --check
gen-tables python3 -I scripts/gen_tables.py --check
gen-static-sum python3 -I scripts/gen_static_sum.py --check
gen-p256 python3 -I scripts/gen_p256_group.py --check
mutants scripts/mutants.sh check
EOF
}
# The long steps side by side: Verus crate by crate (they share a build directory), then the build and the tests, and two gates at a
# time, those two at a lower priority, as Verus is what the end waits for.
pkgs=
for c in $crates; do pkgs="$pkgs -p $c"; done
v() {
    while read -r c m; do
        # shellcheck disable=SC2086 # $m is a word list
        once "verus-$c" tools/incr/incr.sh tools/incr/ready-verus.sh "$tdir/verus-partial" "$d/paths" "$c" $m < /dev/null
    done < "$d/plan"
}
t() {
    renice -n 5 "$BASHPID" > /dev/null
    [ -n "$crates" ] || return 0
    # shellcheck disable=SC2086 # $pkgs is a word list
    run build cargo check --locked -q $pkgs
    # shellcheck disable=SC2086 # $pkgs is a word list
    once "$tests" cargo test --locked -q $pkgs
}
# g K: every second line of `gates`, from line K
g() {
    renice -n 5 "$BASHPID" > /dev/null
    gates | awk -v k="$1" 'NR % 2 == k' > "$d/gates-$1"
    while read -r n c; do
        # shellcheck disable=SC2086 # $c is a command line
        run "$n" $c < /dev/null
    done < "$d/gates-$1"
}
tests=tests$(printf '%s' "$pkgs" | sed 's/ -p /-/g')
v & t & g 0 & g 1 &
wait
[ -z "$(dirty)" ] && [ "$(git rev-parse HEAD)" = "$sha" ] || { echo "ready: the tree changed during the run"; rm -f "$d"/*.ok; }
# every step that was due must have left its .ok: a job that died left none
due=$(gates | cut -d' ' -f1; cut -d' ' -f1 "$d/plan" | sed 's/^/verus-/'; [ -z "$pkgs" ] || printf 'build\n%s\n' "$tests")
bad=
for n in $due; do [ -f "$d/$n.ok" ] || bad="$bad $n"; done
s=$(($(date +%s) - t0))
if [ -n "$bad" ] || [ -z "$due" ]; then
    echo "ready: FAILED ($s s):${bad:- nothing ran}; logs in $d"
    exit 1
fi
rm -rf "$d"
echo "ready: ok ($s s) $sha"
