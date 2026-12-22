#!/bin/bash --posix
set -eu
set -o pipefail
# lint-scripts.sh [DIR]: every DIR/*.sh (default: this directory) must start with `#!/bin/bash --posix`: dash 0.5.12 has no
# pipefail, and plain bash drops `set -e` inside `$(..)` and runs $BASH_ENV; --posix bash is what /bin/sh is where the gates were
# written (docs/rca/2026-12-22-shellcheck.md). It must also have `set -eu` and
# `set -o pipefail` (or `set -euo pipefail`) among its leading `set` lines, before the first other
# command. Comments and blank lines are skipped. Also rejects grep used as a verdict (`grep .. && fail`,
# `if grep ..`, `! grep ..`, `while grep ..`): grep exits 2 on a missing file, which those read as "no match";
# use grep_hits (scripts/ct-lib.sh), or `grep .. || fail` for a required match. The rule reads each script twice: its lines, and the
# form bash prints for it (`declare -f`: continuation lines and lists joined, comments gone, a command per line) with quoted text
# and `$(..)` dropped, where grep anywhere in a condition, before `&&` or after `!` is a verdict. `| grep -q` is refused too:
# grep leaves at the first match, and the writer's SIGPIPE then fails the pipe under pipefail (use `| grep .. > /dev/null`). Fails closed: no *.sh file is a failure.
# ShellCheck, the version in tools/shellcheck-pin.txt (another version, or none, is a failure): no finding of any severity in
# those scripts, whatever ~/.shellcheckrc or $SHELLCHECK_OPTS says. A `# shellcheck` line is `source=scripts/..`, or `disable=SCn[,SCn..]`
# with ` # reason` after it, below the first command (above it, it covers the whole file). With no DIR argument, every other shell script
# under scripts/ and tools/ (a *.sh name or a shell's first line, `target` dirs apart) is held to all of this too.
# Wall-clock sources (rule 11: no gate or test passes or fails on elapsed time or machine load): a time source in a Rust file
# under crates/ or tools/, or a timeout/sleep/ulimit -t/date +%s/time.time in a script under DIR or a tools/*.py, must be listed
# in DIR/wallclock-allow.txt (tab-separated: path relative to DIR/.., kinds (comma-separated), exact number of matching lines, reason; kinds:
# print-only, measurement, hang-guard, protocol-timer, poll, fixture, grace). The patterns cover the guard forms too: timeout
# with any flag, `hang N`, `fhang N`, `front N`, ulimit -t in any flag spelling, $EPOCHSECONDS/$SECONDS, `time cmd`, prlimit, curl -m/--max-time; Rust also UNIX_EPOCH, clock_gettime and Command::new("timeout"). A stale entry
# or a changed count fails, so each new use is reviewed (a changed guard value that keeps the line count is the reviewer's to
# see: the entry's reason states each value). A hang-guard's reason gives the loaded CPU or wall time it was measured at and
# is at least 10x it; a Rust line that asserts on a time value fails even in a listed file. With no DIR argument the allow-list must exist. Comment lines are skipped.
dir=${1:-$(dirname "$0")}
strict=0
[ $# -gt 0 ] || strict=1
n=0
bad=0
die() { echo "lint-scripts: $*" >&2; exit 1; }
here=$(cd "$(dirname "$0")/.." && pwd)
more=
if [ "$strict" -eq 1 ]; then
    more=$(find "$here/scripts" "$here/tools" -name target -prune -o -type f -exec env LC_ALL=C awk '
        FNR == 1 { if (FILENAME ~ /\.sh$/ || /^#!.*[\/ ](ba|da|k|z)?sh([ \t]|$)/) print FILENAME; nextfile }' {} +) || die "cannot list the shell scripts"
fi
set --
for f in "$dir"/*.sh; do
    [ ! -f "$f" ] || set -- "$@" "$f"
done
while IFS= read -r f; do
    [ -z "$f" ] || [ "$(dirname "$f")" = "$(cd "$dir" && pwd)" ] || set -- "$@" "$f"
done <<EOF
$more
EOF
for f in "$@"; do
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
    dirv=$(awk '
        /^[ \t]*#[ \t]*shellcheck[ \t]/ {
            if ($0 ~ /^[ \t]*# shellcheck source=scripts\/[^ \t]+$/) next
            if ($0 !~ /^[ \t]*# shellcheck disable=SC[0-9]+(,SC[0-9]+)* # [^ \t]/) print FNR ": not a source= line, nor a disable=SCn with ` # reason`: " $0
            else if (!code) print FNR ": above the first command, so it covers the whole file: " $0
            next
        }
        /^[ \t]*(#|$)/ { next }
        { code = 1 }' "$f")
    if [ -n "$dirv" ]; then
        echo "lint-scripts: $f has a bad ShellCheck directive:" >&2
        printf '%s\n' "$dirv" >&2
        bad=$((bad + 1))
    fi
    idiom=$({ grep -nE '(^|[^_[:alnum:]])grep[[:space:]][^|;]*&&[[:space:]]*(\{|(fail|die|err|exit)\b)|(^|[[:space:];({])(if|while|until|!)[[:space:]]+grep[[:space:]]' "$f" || [ $? -eq 1 ]; } | { grep -vE '^[0-9]+:[[:space:]]*#' || [ $? -eq 1 ]; })
    if [ -n "$idiom" ]; then
        echo "lint-scripts: $f uses grep as a verdict (exit 2 reads as no match; use grep_hits):" >&2
        printf '%s\n' "$idiom" >&2
        bad=$((bad + 1))
    fi
    if ! bash --posix -n "$f" 2> /dev/null; then
        echo "lint-scripts: $f does not parse" >&2
        bad=$((bad + 1))
        continue
    fi
    cond=$({ echo 'lint_f() {'; cat "$f"; printf '\n}\ndeclare -f lint_f\n'; } | bash --posix | awk '
        {
            s = $0; o = q = ""; depth = 0; n = length(s)  # state per line: a heredoc or a string over lines misleads one line, not the rest
            for (i = 1; i <= n; i++) {
                c = substr(s, i, 1)
                if (depth > 0) { if (c == "(") depth++; else if (c == ")") depth--; continue }
                if (c == "\\" && q != "\047") { i++; continue }
                if (c == "$" && substr(s, i + 1, 1) == "(" && q != "\047") { depth = 1; i++; continue }
                if (q == "" && (c == "\"" || c == "\047")) { q = c; continue }
                if (q != "" && c == q) { q = ""; continue }
                if (q == "") o = o c
            }
            if (o ~ /(^|[^_[:alnum:]-])grep[ ]/ && (o ~ /(^|[ ;({])(if|elif|while|until|!) .*grep[ ]/ || o ~ /grep[ ][^|]*&& / || o ~ /[|] *grep[ ][^|]*-[A-Za-z]*q/)) print s
        }')
    if [ -n "$cond" ]; then
        echo "lint-scripts: $f reads grep's exit as a verdict, or pipes into grep -q:" >&2
        printf '%s\n' "$cond" >&2
        bad=$((bad + 1))
    fi
    if [ -n "$miss" ]; then
        echo "lint-scripts: $f lacks:$miss before its first command" >&2
        bad=$((bad + 1))
    fi
done
[ "$n" -gt 0 ] || { echo "lint-scripts: no *.sh in $dir" >&2; exit 1; }

pin=$(sed -n 's/^version //p' "$here/tools/shellcheck-pin.txt") || die "cannot read tools/shellcheck-pin.txt"
[ -n "$pin" ] || die "no version line in tools/shellcheck-pin.txt"
if ! got=$(shellcheck --version 2>&1); then
    echo "lint-scripts: ShellCheck $pin is needed and does not run (README.md, \"Install ShellCheck\"): $got" >&2
    bad=$((bad + 1))
elif got=$(printf '%s\n' "$got" | sed -n 's/^version: //p'); [ "$got" != "$pin" ]; then
    echo "lint-scripts: ShellCheck is version ${got:-unknown}, tools/shellcheck-pin.txt pins $pin (README.md, \"Install ShellCheck\")" >&2
    bad=$((bad + 1))
elif ! env -u SHELLCHECK_OPTS shellcheck --norc -x -P "$here" -f gcc -- "$@" >&2; then
    echo "lint-scripts: ShellCheck findings (above); fix the cause" >&2
    bad=$((bad + 1))
fi

allow=$dir/wallclock-allow.txt
if [ -f "$allow" ] || [ "$strict" -eq 1 ]; then
    [ -f "$allow" ] || { echo "lint-scripts: $allow is missing" >&2; exit 1; }
    root=$(cd "$dir/.." && pwd)
    sp='[[:space:];&|(]'
    rs_pat='(^|[^[:alnum:]_])(Instant|SystemTime)([^[:alnum:]_]|$)|\.elapsed\(\)|thread::sleep|recv_timeout|set_(read|write)_timeout|wait_timeout|Duration::|--max-time|/proc/loadavg|_rdtsc|Command::new\("timeout"\)|UNIX_EPOCH|clock_gettime'
    sh_pat="(^|$sp)(timeout[[:space:]]+(-|[0-9\$\"])|sleep[[:space:]]+[0-9\$\"]|f?hang[[:space:]]+[0-9\$\"]|front[[:space:]]+[0-9\$\"])|(^|[;&|(])[[:space:]]*time[[:space:]]+[^[:space:]]|ulimit[[:space:]]+-[A-Za-z]*t|date[[:space:]]+\+%s|EPOCH(SECONDS|REALTIME)|(^|[^[:alnum:]_])SECONDS=|\\\$\{?SECONDS|prlimit[[:space:]]|curl[[:space:]]([^|;]*[[:space:]])?-m[[:space:]]*[0-9]|/usr/bin/time|--max-time|time\.(time|monotonic|perf_counter|sleep)\("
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
echo "lint-scripts: $n scripts have set -eu and pipefail, and ShellCheck $pin finds nothing"
