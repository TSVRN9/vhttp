#!/bin/bash --posix
set -eu
set -o pipefail
# lint-scripts.sh [DIR]: every DIR/*.sh (default: this directory) must start with `#!/bin/bash --posix`: dash 0.5.12 has no
# pipefail, and plain bash drops `set -e` inside `$(..)` and runs $BASH_ENV; --posix bash is what /bin/sh is where the gates were
# written (docs/rca/2026-12-22-shellcheck.md). It must also have `set -eu` and
# `set -o pipefail` (or `set -euo pipefail`) among its leading `set` lines, before the first other
# command. Comments and blank lines are skipped. Also rejects grep used as a verdict (`grep .. && fail`,
# `if grep ..`, `! grep ..`, `while grep ..`): grep exits 2 on a missing file, which those read as "no match";
# use grep_hits (scripts/ct-lib.sh), or `grep .. || fail` for a required match. Fails closed: no *.sh file is a failure.
# Wall-clock sources (rule 11: no gate or test passes or fails on elapsed time or machine load): a time source in a Rust file
# under crates/ or tools/, or a timeout/sleep/ulimit -t/date +%s/time.time in a script under DIR or a tools/*.py, must be listed
# in DIR/wallclock-allow.txt (tab-separated: path relative to DIR/.., kinds (comma-separated), exact number of matching lines, reason; kinds:
# print-only, measurement, hang-guard, protocol-timer, poll, fixture, grace). The patterns cover the guard forms too: timeout
# with any flag, `hang N`, `front N`, ulimit -t in any flag spelling, $EPOCHSECONDS/$SECONDS, `time cmd`, prlimit, curl -m/--max-time; Rust also UNIX_EPOCH, clock_gettime and Command::new("timeout"). A stale entry
# or a changed count fails, so each new use is reviewed (a changed guard value that keeps the line count is the reviewer's to
# see: the entry's reason states each value). A hang-guard's reason gives the loaded CPU or wall time it was measured at and
# is at least 10x it; a Rust line that asserts on a time value fails even in a listed file. With no DIR argument the allow-list must exist. Comment lines are skipped.
dir=${1:-$(dirname "$0")}
strict=0
[ $# -gt 0 ] || strict=1
n=0
bad=0
for f in "$dir"/*.sh; do
    [ -f "$f" ] || continue
    n=$((n + 1))
    if [ "$(sed -n 1p "$f")" != '#!/bin/bash --posix' ]; then
        echo "lint-scripts: $f: the first line is not '#!/bin/bash --posix'" >&2
        bad=$((bad + 1))
    fi
    miss=$(awk '
        /^[ \t]*(#|$)/ { next }
        /^set -(eu|ue)$/ { eu = 1; next }
        /^set -o pipefail$/ { pf = 1; next }
        /^set -(euo|ueo) pipefail$/ { eu = pf = 1; next }
        /^set -[a-z]+$/ { next }
        { exit }
        END { if (!eu) printf " set-eu"; if (!pf) printf " pipefail" }' "$f")
    idiom=$({ grep -nE '(^|[^_[:alnum:]])grep[[:space:]][^|;]*&&[[:space:]]*(\{|(fail|die|err|exit)\b)|(^|[[:space:];({])(if|while|until|!)[[:space:]]+grep[[:space:]]' "$f" || [ $? -eq 1 ]; } | { grep -vE '^[0-9]+:[[:space:]]*#' || [ $? -eq 1 ]; })
    if [ -n "$idiom" ]; then
        echo "lint-scripts: $f uses grep as a verdict (exit 2 reads as no match; use grep_hits):" >&2
        printf '%s\n' "$idiom" >&2
        bad=$((bad + 1))
    fi
    if [ -n "$miss" ]; then
        echo "lint-scripts: $f lacks:$miss before its first command" >&2
        bad=$((bad + 1))
    fi
done
[ "$n" -gt 0 ] || { echo "lint-scripts: no *.sh in $dir" >&2; exit 1; }

allow=$dir/wallclock-allow.txt
if [ -f "$allow" ] || [ "$strict" -eq 1 ]; then
    [ -f "$allow" ] || { echo "lint-scripts: $allow is missing" >&2; exit 1; }
    root=$(cd "$dir/.." && pwd)
    sp='[[:space:];&|(]'
    rs_pat='(^|[^[:alnum:]_])(Instant|SystemTime)([^[:alnum:]_]|$)|\.elapsed\(\)|thread::sleep|recv_timeout|set_(read|write)_timeout|wait_timeout|Duration::|--max-time|/proc/loadavg|_rdtsc|Command::new\("timeout"\)|UNIX_EPOCH|clock_gettime'
    sh_pat="(^|$sp)(timeout[[:space:]]+(-|[0-9\$\"])|sleep[[:space:]]+[0-9\$\"]|hang[[:space:]]+[0-9\$\"]|front[[:space:]]+[0-9\$\"])|(^|[;&|(])[[:space:]]*time[[:space:]]+[^[:space:]]|ulimit[[:space:]]+-[A-Za-z]*t|date[[:space:]]+\+%s|EPOCH(SECONDS|REALTIME)|(^|[^[:alnum:]_])SECONDS=|\\\$\{?SECONDS|prlimit[[:space:]]|curl[[:space:]]([^|;]*[[:space:]])?-m[[:space:]]*[0-9]|/usr/bin/time|--max-time|time\.(time|monotonic|perf_counter|sleep)\("
    found=$(mktemp)
    # count FILE PATTERN: the non-comment lines of FILE matching PATTERN (grep exit 1 is no match; 2 is an error).
    count() {
        c=$({ grep -nE "$2" "$1" || [ $? -eq 1 ]; } | { grep -vE '^[0-9]+:[[:space:]]*(#|//)' || [ $? -eq 1 ]; } | wc -l | tr -d ' ')
        [ "$c" -eq 0 ] || printf '%s\t%s\n' "${1#"$root"/}" "$c" >> "$found"
    }
    for f in "$dir"/*.sh "$dir"/*.py "$root"/tools/*.py; do
        [ -f "$f" ] || continue
        [ "$(basename "$f")" != lint-scripts.sh ] || continue
        count "$f" "$sh_pat"
    done
    rs=
    for d in "$root/crates" "$root/tools"; do
        [ -d "$d" ] || continue
        rs="$rs
$(find "$d" -name '*.rs' -not -path '*/target/*' | sort)"
    done
    for f in $rs; do
        count "$f" "$rs_pat"
        asrt=$({ grep -nE 'assert[a-z_]*!?\(.*(elapsed|Instant|SystemTime)' "$f" || [ $? -eq 1 ]; } | { grep -vE '^[0-9]+:[[:space:]]*//' || [ $? -eq 1 ]; })
        if [ -n "$asrt" ]; then
            echo "lint-scripts: $f asserts on a time value (a gate counts operations or bytes):" >&2
            printf '%s\n' "$asrt" >&2
            bad=$((bad + 1))
        fi
    done
    sort -o "$found" "$found"
    mis=$(awk -F'\t' '
        FILENAME == ARGV[1] { if ($0 !~ /^[[:space:]]*(#|$)/) { if (NF < 4 || $4 == "" || $2 !~ /^(print-only|measurement|hang-guard|protocol-timer|poll|fixture|grace)(,(print-only|measurement|hang-guard|protocol-timer|poll|fixture|grace))*$/ || $3 !~ /^[0-9]+$/) printf "malformed entry: %s\n", $0; else want[$1] = $3 } next }
        { got[$1] = $2 }
        END {
            for (f in got) if (!(f in want)) printf "%s: %s time-source lines, not in the allow-list\n", f, got[f]; else if (want[f] != got[f]) printf "%s: %s time-source lines, the allow-list says %s\n", f, got[f], want[f]
            for (f in want) if (!(f in got)) printf "%s: in the allow-list but no time-source line\n", f
        }' "$allow" "$found" | sort)
    rm -f "$found"
    if [ -n "$mis" ]; then
        echo "lint-scripts: wall-clock sources do not match $allow (a gate or test must count operations or bytes):" >&2
        printf '%s\n' "$mis" >&2
        bad=$((bad + 1))
    fi
fi
[ "$bad" -eq 0 ] || exit 1
echo "lint-scripts: $n scripts have set -eu and pipefail"
