#!/bin/bash --posix
# verus-features.sh CRATE: print the cargo feature flags Verus passes for CRATE (its own, and `dep/feature` for each table crate it depends on directly) ("--features a,b", or nothing), from
# tools/verus-features.txt. Fails closed: a missing or malformed table, or a table crate that is not a workspace crate.
set -eu
set -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
# verus-features.sh --check [ROOT]: every `cargo verus focus` line in ROOT/scripts (but gate-demos.sh) passes $vf, the table's flags.
if [ "${1-}" = --check ]; then
    r=${2:-$root}
    # one awk, not `grep .. || true`: an unreadable script fails here (docs/rca/2026-12-22-shellcheck.md). [s]: not this line itself
    bad=$(awk '/cargo verus focu[s]/ && FILENAME !~ /\/gate-demos\.sh$/ && !/^[[:space:]]*#/ && !/cargo verus focu[s] \$vf/ { print FILENAME ":" FNR ":" $0 }' "$r"/scripts/*.sh) || { echo "verus-features: cannot read $r/scripts/*.sh" >&2; exit 1; }
    [ -z "$bad" ] || { echo "verus-features: a Verus run that ignores tools/verus-features.txt:
$bad" >&2; exit 1; }
    exit 0
fi
t=$root/tools/verus-features.txt
[ $# -eq 1 ] || { echo "verus-features: usage: verus-features.sh CRATE" >&2; exit 1; }
[ -f "$t" ] || { echo "verus-features: $t missing" >&2; exit 1; }
out='' fl='' pk=''
while read -r c f extra; do
    case $c in ''|'#'*) continue ;; esac
    { [ -n "$f" ] && [ -z "$extra" ] && [ -d "$root/crates/$c" ]; } || { echo "verus-features: bad line '$c $f $extra' in $t" >&2; exit 1; }
    # the shipped build unifies the feature across the workspace, so a direct dependent's Verus compile of the crate needs it
    # too (E9 compares every record of a crate, ctmir::e9_feat)
    if [ "$c" = "$1" ]; then fl="$fl${fl:+,}$f"; continue; fi
    dep=$(sed -n '/^\[dependencies\]/,/^\[/{/^'"$c"' = .*path/p;}' "$root/crates/$1/Cargo.toml")
    if [ -n "$dep" ]; then fl="$fl${fl:+,}$c/$f"
    # reached only through other crates: `dep/feature` is refused there, but with several -p a bare feature goes to the selected packages that have it (assumes CRATE has no feature of that name)
    elif (cd "$root/crates/$1" && cargo tree --locked -q -e normal -i "$c" > /dev/null 2>&1); then fl="$fl${fl:+,}$f"; pk="$pk -p $c"; fi
done < "$t"
[ -z "$fl" ] || out="${pk:+-p $1$pk }--features $fl"
printf '%s\n' "$out"
