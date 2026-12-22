#!/bin/bash --posix
set -eu
set -o pipefail
# quick-lib.sh: quick.sh's gate bookkeeping (sourced; the sourcer defines `out` (a directory), `fail` and sets `cont`).
# With cont=1 a failing gate does not stop the run: it is recorded, every gate whose inputs exist still runs, and `summary`
# lists each gate as passed, FAILED or NOT REACHED and exits non-zero unless every gate passed. A gate that needs another
# gate's output (`stepd`) is NOT REACHED, and counts as a failure, when that gate did not pass: a failure that is noise (load)
# can no longer hide the gates behind it (docs/rca/2026-11-21-load-sensitive-gates.md, the 2026-11-23 masking).

results=${out:?}/results
: > "$results"

# passed GATE: GATE passed in this run.
passed() { awk -F'\t' -v g="$1" '$1 == "passed" && $2 == g { f = 1 } END { exit !f }' "$results"; }

# step NAME CMD..: run CMD, print its time and record the result; its failure ends the run unless cont=1.
step() {
    s=$1
    shift
    t=$(date +%s)
    if "$@"; then
        echo "quick: $s ok ($(($(date +%s) - t)) s)"
        printf 'passed\t%s\n' "$s" >> "$results"
    elif [ "${cont:-0}" -eq 1 ]; then
        echo "quick: $s FAILED ($(($(date +%s) - t)) s); the run goes on" >&2
        printf 'FAILED\t%s\n' "$s" >> "$results"
    else
        fail "$s failed"
    fi
}

# stepd NEEDS NAME CMD..: step NAME, which reads the output of gate NEEDS; NOT REACHED (a failure) unless NEEDS passed.
stepd() {
    sn=$1 s=$2
    shift 2
    if passed "$sn"; then
        step "$s" "$@"
    else
        echo "quick: $s NOT REACHED: needs $sn" >&2
        printf 'NOT REACHED\t%s (needs %s)\n' "$s" "$sn" >> "$results"
    fi
}

# summary: every gate's state, then 0 if all passed and 1 if any failed or was not reached.
summary() {
    echo "quick: summary"
    sed 's/^/quick:   /' "$results"
    np=$(awk -F'\t' '$1 == "passed"' "$results" | wc -l | tr -d ' ')
    nf=$(awk -F'\t' '$1 == "FAILED"' "$results" | wc -l | tr -d ' ')
    nr=$(awk -F'\t' '$1 == "NOT REACHED"' "$results" | wc -l | tr -d ' ')
    echo "quick: $((np + nf + nr)) gates: $np passed, $nf failed, $nr not reached"
    [ "$nf" -eq 0 ] && [ "$nr" -eq 0 ]
}
