#!/bin/bash --posix
set -eu
set -o pipefail
# interop.sh ROOT: runs crates/os/tests/interop.rs's ignored tests (the shipped binary `os` against each client) for each external HTTP/3 client that is present, with
# INTEROP_STRICT=1, and requires `test NAME ... ok`. The tests link the shipped build (scripts/ct-lib.sh `shipped`: the
# release profile under .cargo/shipped.toml, ct-driver as the workspace wrapper; target dir ROOT/target/interop). curl is
# present when `curl --version` lists HTTP3; quiche when $QUICHE_CLIENT is set, else
# <main checkout>/.worktrees/ext-quiche/src/target/release/quiche-client is executable. An absent client is said so.
root=${1:?root}
die() { echo "interop: $*" >&2; exit 1; }
fail() { die "$@"; }
[ -f "$root/crates/os/tests/interop.rs" ] || die "no crates/os/tests/interop.rs under $root"
# shellcheck source=scripts/ct-lib.sh
. "$(dirname "$0")/ct-lib.sh"
T=$root/target/interop
qs="skipped (no client)"
cs="skipped (no HTTP3)"
case $(curl --version 2>/dev/null) in *HTTP3*) cs=ok ;; esac
q=${QUICHE_CLIENT:-}
if [ -z "$q" ]; then
    gc=$(git -C "$root" rev-parse --path-format=absolute --git-common-dir) || die "cannot find the git common dir of $root"
    q=$(dirname "$gc")/.worktrees/ext-quiche/src/target/release/quiche-client
    [ -x "$q" ] || q=
fi
[ -z "$q" ] || [ -x "$q" ] || die "QUICHE_CLIENT $q is not executable"
[ -z "$q" ] || qs=ok
drv=
run() { # run NAME: the test must print `test NAME ... ok`
    if [ -z "$drv" ]; then
        drv=$(ct_driver "$T/driver") || exit 1
    fi
    rm -rf "$T/mir" # the dumper never overwrites a dump: a crate cargo recompiles writes a fresh one
    out=$(cd "$root" && INTEROP_STRICT=1 QUICHE_CLIENT=$q shipped "$drv" "$T/mir" "$shipped_crates" test --release --locked \
        -p os --test interop --target-dir "$T" -- --ignored --exact "$1" 2>&1) || { printf '%s\n' "$out" >&2; die "$1 failed"; }
    printf '%s\n' "$out" | grep "^test $1 \.\.\. ok" > /dev/null || { printf '%s\n' "$out" >&2; die "$1 did not print ok"; }
}
[ "$cs" != ok ] || { run curl_fetches; run curl_two_requests; }
[ "$qs" != ok ] || run quiche_fetches
echo "interop: curl $cs, quiche $qs"
