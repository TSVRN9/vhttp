#!/bin/sh
set -eu
set -o pipefail
# ct-lib.sh: the report readers of ct-check.sh (sourced; the sourcer defines fail and CT_OUT).

# grep_hits [-v] PATTERN FILE..: (ERE) prints the matching lines; returns 0 on a match, 1 on none, and
# fails on a missing file or a grep exit of 2 or more (a bare `grep .. && fail` reads those as no match).
grep_hits() {
    v=
    if [ "${1-}" = -v ]; then v=-v; shift; fi
    [ $# -ge 2 ] || fail "grep_hits: usage: grep_hits [-v] PATTERN FILE.."
    gp=$1
    shift
    for gf in "$@"; do [ -f "$gf" ] || fail "grep_hits: no $gf"; done
    grc=0
    grep -E $v -e "$gp" "$@" || grc=$?
    [ "$grc" -le 1 ] || fail "grep_hits: grep failed (exit $grc) on $*"
    return "$grc"
}
# hang <cpu-secs> <cmd>..: <cmd> under a CPU-time hang guard (RLIMIT_CPU per process: soft and hard limit alike, so SIGKILL
# at the limit; time spent waiting does not count). Set at least 10x the CPU time measured for that command under load, since
# load itself inflates CPU time (2-3x seen); a command that blocks without using CPU is not stopped. Never a gate.
hang() {
    hg=$1
    shift
    (ulimit -t "$hg" && exec "$@")
}

# budget <run> <pin file> <report>: the `pass <path> steps=<n>` lines of <report> total exactly <run>'s line of <pin file>
# (`<run> <steps>`). MIR steps are deterministic (fixed vectors, fixed MIR), so any difference is a real change in what a
# vector does: review it, then re-pin in the same commit with the reason. Every `pass` line must be `pass <path> steps=<n>` or
# `pass <path> panic`; a panic vector adds no steps (steps_diff pins it). Fails if <run> has no line, <report> is missing or
# holds no steps line.
budget() {
    [ $# -eq 3 ] || fail "budget: usage: budget RUN PINFILE REPORT"
    [ -f "$2" ] && [ -f "$3" ] || fail "budget: no $2 or $3"
    bmax=$(awk -v r="$1" '$1 == r && $2 ~ /^[0-9]+$/ { print $2 }' "$2")
    [ -n "$bmax" ] || fail "budget: no '$1 <steps>' line in $2"
    bbad=$(awk '/^pass / && $0 !~ /^pass [^ ]+ (steps=[0-9]+|panic)$/' "$3")
    [ -z "$bbad" ] || fail "$1: a pass line of $3 is neither 'pass <path> steps=<n>' nor 'pass <path> panic': $bbad"
    bused=$(awk '/^pass .* steps=[0-9]+$/ { sub(/.*steps=/, ""); s += $0; k++ } END { if (k) printf "%.0f", s }' "$3")
    [ -n "$bused" ] || fail "$1: no 'pass .. steps=' line in $3"
    [ "$bused" -eq "$bmax" ] || fail "$1: the selftest took $bused MIR steps, $2 pins $bmax (review the change, then re-pin it with its reason)"
    echo "ct-check: $1 steps $bused (pinned)"
}

# steps_diff <run> <expected file> <report>: the `pass` lines of <report> equal the lines `<run> <pass line>` of <expected file>,
# vector by vector, in order. Fails if the expected file has no line for <run>.
steps_diff() {
    [ $# -eq 3 ] || fail "steps_diff: usage: steps_diff RUN EXPECTED REPORT"
    [ -f "$2" ] && [ -f "$3" ] || fail "steps_diff: no $2 or $3"
    sd=$(mktemp -d)
    awk -v r="$1" '$1 == r { sub(/^[^ ]+ /, ""); print }' "$2" > "$sd/want"
    awk '/^pass / { print }' "$3" > "$sd/got"
    [ -s "$sd/want" ] || { rm -rf "$sd"; fail "steps_diff: $2 has no '$1' lines"; }
    sdr=0
    diff -u "$sd/want" "$sd/got" >&2 || sdr=$?
    rm -rf "$sd"
    [ "$sdr" -eq 0 ] || fail "$1: the selftest's per-vector steps differ from $2 (diff above: < pinned, > run; review, then re-pin with the reason)"
}

# verdicts <report>: one line per root, `ok <path>` or `reject <path> <K1,K2,..>` (kinds sorted
# and unique), sorted.
verdicts() {
    { awk '$1 == "root" && $3 == "ok" { print "ok", $2 }' "$1"
      awk '$1 == "reject" { print $2, $3 }' "$1" | LC_ALL=C sort -u |
          awk '{ k[$1] = ($1 in k) ? k[$1] "," $2 : $2 } END { for (p in k) print "reject", p, k[p] }'
    } | LC_ALL=C sort
}

# no_missing <manifest> <verdicts file>: every manifest root has a verdict line.
no_missing() {
    awk '{ print $2 }' "$2" | LC_ALL=C sort -u > "$2.paths"
    missing=$(awk '$1 == "root" { print $2 }' "$1" | LC_ALL=C sort | LC_ALL=C comm -23 - "$2.paths")
    [ -z "$missing" ] || fail "roots with no verdict: $missing"
}

# cost_verdicts <report> [atoms]: its lines without coefficients, a first error's text or a
# `CalleeNone` or `Validator` index (the closure's own numbering), sorted. With a second argument a
# `bounded` line keeps its non-constant monomials' atoms (`bounded p deg=1 len(b)`), so a bound that
# stops being in `len(..)` atoms shows as a diff.
cost_verdicts() {
    sed -E 's/^(bounded .* deg=[012]) steps <= (.*)$/\1 \2/
            s/^(none .* (Unsupported|Unresolved)) .*$/\1/
            s/ (CalleeNone|Validator)\([0-9]+\)$/ \1/' "$1" |
        awk -v atoms="${2:-}" '$1 == "bounded" { out = $1 " " $2 " " $3
                if (atoms == "") { print out; next }
                sub(/^bounded [^ ]+ deg=[012] ?/, ""); n = split($0, t, / \+ /); seen = ""
                for (i = 1; i <= n; i++) { m = t[i]; sub(/^[0-9]+\*/, "", m); if (m ~ /[a-z_#]/) seen = seen " " m }
                print out seen; next } { print }' | LC_ALL=C sort
}

# cost_no_missing <manifest> <report>..: every cost-root has a verdict line in some report. Grepped
# whole, because a path may hold spaces (`<a::B as a::C>::f`).
cost_no_missing() {
    sed -nE 's/^[[:space:]]*cost-root[[:space:]]+//; T; s/[[:space:]]+#.*$//; p' "$1" > "$CT_OUT/cost-roots.txt"
    shift
    while IFS= read -r p; do
        grep -qF -e "bounded $p deg=" -e "none $p " -e "cost-rel $p k1=" "$@" || fail "cost-root with no verdict: $p"
    done < "$CT_OUT/cost-roots.txt"
}
