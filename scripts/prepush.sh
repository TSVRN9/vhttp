#!/bin/bash --posix
set -eu
set -o pipefail
# prepush.sh [-k] CRATE..: everything a branch must pass before it is reported ready, for the crates it touched. Merges
# origin/phase-srv-int and rekeys the mutants first; stops there if either leaves work. Then, cheapest first: the gates side by
# side, the tests of CRATE.. and its dependents, the pinned step counts and budgets (ct-check.sh), 5 seeds of each CRATE. A failed gate stops the run before the long part; -k goes
# on (for a failure only the reviewer may settle: MAX_UNCALLED, rfc-quantity's allowlist), and the exit is still 1.
# No quick.sh run: rlimit-seeds.sh's seed 0 is the same whole-crate Verus run, judged by the same cap.
# A test or seed run that passed on the same committed inputs, in any worktree of this clone, is skipped (.git/prepush), so a
# rerun after a docs, pin or mutant commit costs the gates only; for a seed run those inputs are the crate's own code and the
# declarations of the crates it builds on (tools/incr/cratekey.py). In the rest, a check whose exact text already passed under the
# same Z3 and seed is answered from tools/incr's cache (.git/incr; INCR=0 turns it off), whose self-test runs first. Not a gate of record: the merge runs its own (verify.sh).
cd "$(dirname "$0")/.."
keep=0
[ "${1-}" != -k ] || { keep=1; shift; }
[ $# -gt 0 ] || { echo "usage: prepush.sh [-k] CRATE.."; exit 2; }
for c in "$@"; do [ -d "crates/$c/src" ] || { echo "prepush: no crates/$c"; exit 2; }; done
PATH=$HOME/.local/bin:$PATH
scripts/cloud-setup.sh
git fetch -q origin
git merge -q --no-edit origin/phase-srv-int
scripts/mutants.sh rekey
# what is not committed: tracked edits, and files under crates/ that were never added
dirty() { git status --porcelain --untracked-files=no; git ls-files -o --exclude-standard -- crates; }
[ -z "$(dirty)" ] || { dirty; echo "FAIL uncommitted changes (commit them, rekey's too)"; exit 1; }
sha=$(git rev-parse HEAD)
seen=$(git rev-parse --git-common-dir)/prepush
mkdir -p "$seen"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
rc=0
say() { echo "$(date +%T) $*"; }

n=0
gate() {
    n=$((n + 1))
    { "$@" > "$d/$n" 2>&1 || { echo "FAIL $*"; tail -15 "$d/$n"; } > "$d/$n.fail"; } &
}
say gates
for g in textgate deps-gate cost-charge gates-wired carryovers requirements proof-callers exec-callers ask-sites stub-gate; do
    gate "scripts/$g.sh" .
done
for g in check-quotes acceptance rfc-quantity lint-scripts duvet; do
    gate "scripts/$g.sh"
done
gate python3 -I tools/citations.py cite "$PWD"
gate python3 -I tools/citations.py closes "$PWD" tools/mutants.tsv
gate python3 -I tools/sc_conn_view.py --check crates/quic/src/conn crates/quic/src/api_spec
gate python3 -I tools/sc_rel.py --check
gate cargo check --locked --workspace --all-targets --all-features -q
wait
for f in "$d"/*.fail; do
    [ ! -f "$f" ] || { cat "$f"; rc=1; }
done
# the plain build: a crate can verify and still not compile without ghost code
for c in "$@"; do
    cargo build --locked -q -p "$c" > "$d/log" 2>&1 || { echo "FAIL cargo build -p $c"; tail -15 "$d/log"; rc=1; }
done
if [ "$rc" -ne 0 ] && [ "$keep" -eq 0 ]; then
    echo "prepush rc=1 sha=$sha: stopped at the gates, tests and seeds not run (fix them, or -k if only the reviewer can)"
    exit 1
fi

# key NAME: the hash of what NAME (test-PKG or seeds-CRATE) reads of the commit
key() {
    { echo "${VERUS_HOME-} ${VERUS_Z3_PATH-} ${RUSTFLAGS-} ${CARGO_ENCODED_RUSTFLAGS-}"
    case $1 in
        test-*) # the whole tree but the files no test reads
            git ls-tree -r HEAD | awk -F'\t' '$2 !~ /^docs\/|^[^\/]*\.md$|^tools\/(mutants|textgate-pins|proof-uncalled|rfc-quantity)/' ;;
        incr) git ls-tree HEAD -- tools/incr tools/verus-pin.txt ;;
        ct-check) git ls-tree HEAD -- crates scripts tools Cargo.toml Cargo.lock .cargo rust-toolchain.toml ;;
        *) # what a whole-crate Verus run reads of the sources and the pins, and what judges the run
            python3 -I tools/incr/cratekey.py . "${1#seeds-}"
            git ls-tree HEAD -- scripts/rlimit-seeds.sh scripts/verus-features.sh tools/rlseeds.py tools/rlreplay.py tools/incr \
                tools/rlimit-ceilings.txt ;;
    esac; } | sha256sum | cut -c1-32
}
# once NAME CMD..: CMD, unless NAME already passed on the same key.
once() {
    name=$1
    shift
    k=$(key "$name")
    if [ -f "$seen/$name-$k" ]; then
        say "skip $*: passed before on the same inputs"
        return 0
    fi
    say "$*"
    if ! "$@" > "$d/log-$name" 2>&1; then
        echo "FAIL $*"
        tail -15 "$d/log-$name"
        rc=1
    elif [ -z "$(dirty)" ] && [ "$(key "$name")" = "$k" ]; then
        : > "$seen/$name-$k"
    fi
}
pkgs=$(for c in "$@"; do
    cargo tree --locked -q --workspace -i "$c" -e normal,dev,build --prefix none -f '{p}'
done | awk 'NF {print $1}' | sort -u)
once incr tools/incr/selftest.sh
for p in $pkgs; do
    once "test-$p" cargo test --locked -q -p "$p"
done
# beside the seeds: its longest part is one thread for minutes
(rc=0; once ct-check scripts/ct-check.sh; exit "$rc") > "$d/ct-check" 2>&1 &
ct=$!
for c in "$@"; do
    once "seeds-$c" tools/incr/incr.sh scripts/rlimit-seeds.sh "$c" 5
done
wait "$ct" || rc=1
cat "$d/ct-check"
if [ -n "$(dirty)" ] || [ "$(git rev-parse HEAD)" != "$sha" ]; then
    echo "FAIL the tree changed during the run: run again (what passed on unchanged inputs is skipped)"
    rc=1
fi
say "prepush rc=$rc sha=$sha"
exit $rc
