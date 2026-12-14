#!/bin/sh
set -eu
set -o pipefail
# ct-report.sh REPORT MANIFEST LABELS OUTDIR [RUN]: ct-check.sh's reader of a CT check report (runnable
# alone; scripts/gate-demos.sh feeds it canned reports). No `reject` line, a verdict for every
# MANIFEST root, and the report's `checked` lines equal to LABELS. Verdicts and labels go to OUTDIR. RUN (default
# crypto) names the run in its messages.
[ $# -eq 4 ] || [ $# -eq 5 ] || { echo "usage: ct-report.sh REPORT MANIFEST LABELS OUTDIR [RUN]" >&2; exit 1; }
report=$1 cm=$2 labels=$3 out=$4 run=${5:-crypto}
CT_OUT=${CT_OUT:-$out}
fail() { echo "ct-check: $*" >&2; exit 1; }
. "$(dirname "$0")/ct-lib.sh"
[ -f "$report" ] || fail "$run: no report $report"
[ -s "$report" ] || fail "$run: empty report $report"
[ -f "$cm" ] && [ -f "$labels" ] || fail "$run: no manifest $cm or labels $labels"
[ "$(grep -c '^root ' "$cm" || true)" -gt 0 ] || fail "$run: no root in $cm"
mkdir -p "$out"
grep_hits '^reject ' "$report" >&2 && fail "$run: rejects (above)"
got=$out/verdicts.txt
verdicts "$report" > "$got"
no_missing "$cm" "$got"
grep '^checked ' "$report" > "$out/labels.txt" || true
diff -u "$labels" "$out/labels.txt" || fail "$run: checked lines differ from $labels"
