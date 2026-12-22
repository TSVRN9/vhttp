#!/bin/bash --posix
set -eu
set -o pipefail
# prepush.sh CRATE..: everything a branch must pass before it is reported ready, for the crates it touched. Merges
# origin/phase-srv-int and rekeys the mutants first; stops there if either leaves work. Not a gate of record: the merge
# runs its own (verify.sh).
cd "$(dirname "$0")/.."
[ $# -gt 0 ] || { echo "usage: prepush.sh CRATE.."; exit 2; }
git fetch -q origin
git merge -q --no-edit origin/phase-srv-int
scripts/mutants.sh rekey
[ -z "$(git status --porcelain --untracked-files=no)" ] || { echo "FAIL uncommitted changes (commit them, rekey's too)"; exit 1; }
rc=0
log=$(mktemp)
run() { "$@" >"$log" 2>&1 || { echo "FAIL $*"; tail -15 "$log"; rc=1; }; }
for g in deps-gate escape-gate cost-charge conflict-markers gates-wired carryovers requirements proof-callers exec-callers stub-gate; do
    run "scripts/$g.sh" .
done
for g in check-quotes acceptance rfc-quantity lint-scripts; do
    run "scripts/$g.sh"
done
run python3 -I tools/citations.py cite "$PWD"
run python3 -I tools/citations.py closes "$PWD" tools/mutants.tsv
run python3 -I tools/sc_conn_view.py --check crates/quic/src/conn crates/quic/src/api_spec
run python3 -I tools/sc_rel.py --check
run python3 -I tools/tls_twin.py --check
run cargo check --workspace --all-targets --all-features -q
for c in "$@"; do
    run scripts/quick.sh "$c"
    run scripts/rlimit-seeds.sh "$c" 5
done
pkgs=$(for c in "$@"; do
    cargo tree --locked -q --workspace -i "$c" -e normal,dev,build --prefix none -f '{p}'
done | awk 'NF {print $1}' | sort -u)
for p in $pkgs; do
    run cargo test --locked -q -p "$p"
done
rm -f "$log"
echo "prepush rc=$rc sha=$(git rev-parse HEAD)"
exit $rc
