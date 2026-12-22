#!/bin/bash --posix
set -eu
set -o pipefail
# stub-gate.sh [--strict] [ROOT]: rule 8's stub gate (docs/rca/2026-12-09-placeholder-vacuous-guarantee.md). Every
# deliberate placeholder body under crates/ carries `// SC-STUB: <carryover id>` on the line before its fn, the id an
# open row of docs/carryovers.tsv. Strict (--strict, as verify.sh runs it, or HEAD is main or main's tip): any marker
# fails. Otherwise (quick.sh, cheapgates: a phase branch may carry stubs) the markers are listed as a warning. In
# every mode a malformed marker fails: another line naming SC-STUB, an id that is no open row, or no fn on the next line.
# Limit: it sees marked placeholders only; an unmarked one is caught only in Verus (the sat_* non-vacuity witnesses).
strict=0
[ "${1:-}" = --strict ] && { strict=1; shift; }
root=${1:-$(cd "$(dirname "$0")/.." && pwd)}
fail() { echo "stub-gate: $*" >&2; exit 1; }
head=$(git -C "$root" rev-parse HEAD) || fail "git rev-parse HEAD failed in $root"
br=$(git -C "$root" symbolic-ref -q --short HEAD || true)
mtip=$(git -C "$root" rev-parse -q --verify refs/heads/main || true)
{ [ "$br" = main ] || [ "$head" = "$mtip" ]; } && strict=1
rows="$root/docs/carryovers.tsv"
[ -f "$rows" ] || fail "no $rows"
rc=0
hits=$(git -C "$root" grep --untracked -n -e 'SC-STUB' -- crates) || rc=$?
case $rc in
    0) ;;
    1) echo "stub-gate: ok (no SC-STUB marker under crates/)"; exit 0 ;;
    *) fail "git grep failed (exit $rc) in $root" ;;
esac
bad=0
list=$(printf '%s\n' "$hits" | while IFS= read -r h; do
    f=${h%%:*}; r=${h#*:}; n=${r%%:*}; t=${r#*:}
    id=$(printf '%s\n' "$t" | sed -n 's#^[[:space:]]*// SC-STUB: \([A-Za-z0-9_.-]*\)[[:space:]]*$#\1#p')
    if [ -z "$id" ]; then echo "BAD $f:$n: not \`// SC-STUB: <carryover id>\` alone on its line"; continue; fi
    awk -F '\t' -v id="$id" '$1 == id && $3 == "open" { ok = 1 } END { exit !ok }' "$rows" \
        || { echo "BAD $f:$n: $id is no open row of docs/carryovers.tsv"; continue; }
    sed -n "$((n + 1))p" "$root/$f" | grep '\bfn\b' > /dev/null || { echo "BAD $f:$n: the next line is no fn"; continue; }
    echo "STUB $f:$n: $id"
done)
case "
$list" in *"
BAD "*) bad=1 ;; esac
printf '%s\n' "$list" >&2
[ "$bad" -eq 0 ] || fail "malformed SC-STUB markers (above)"
n=$(printf '%s\n' "$list" | grep -c '^STUB ')
[ "$strict" -eq 1 ] && fail "$n placeholder body(ies) marked SC-STUB (above); main and verify.sh carry none (rule 8)"
echo "stub-gate: WARNING: $n placeholder body(ies) marked SC-STUB (above; allowed off main, they fail verify.sh)"
