#!/bin/bash --posix
set -eu
set -o pipefail
# gate-demos.sh: each cheap gate gets a canned bad input (a temp copy of a fixture in
# tools/gate-demos/ with one change applied) and must exit non-zero with its message; every fixture
# first passes unchanged, so a demo cannot fail for the wrong reason. Covers lint-scripts,
# check-quotes, the unannotated-MUST gate, the citation gate, the RFC-quantity gate (its git demos in throwaway repos), acceptance (many bad changes, including real-git runs), textgate (its repos made at run time), the cost-charge gate, crypto_cost's realloc count (a debug build of a workspace copy), the rlimit gate, the seed gate (tools/rlseeds.py) and the mutant registry (scripts/mutants.sh; its run demos call Verus
# on the fixture crate), --no-cheating after an unflagged build (quick.sh, rlimit-seeds.sh, rlimit-gate.sh, mutants.sh), the declassify and deps gates, ct-binary (against its real build), the test gate, the carryover gate, the conflict-marker gate and the requirements status gate (throwaway repos). Takes a few seconds, plus about a minute the first time vstd builds in target/mutants-demo (and a debug build in
# target/realloc-demo).
root=$(cd "$(dirname "$0")/.." && pwd)
fx=$root/tools/gate-demos
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
n=0
die() { echo "gate-demos: $*" >&2; exit 1; }
# expect_fail <name> <message> <cmd..>: <cmd> must exit non-zero and print <message>.
expect_fail() {
    name=$1 msg=$2
    shift 2
    rc=0
    out=$("$@" 2>&1) || rc=$?
    [ "$rc" -ne 0 ] || die "$name: the gate PASSED the bad input"
    printf '%s\n' "$out" | grep -F -- "$msg" >/dev/null || die "$name: failed (rc=$rc) without the message '$msg':
$out"
    echo "gate-demos: $name: fails as expected"
    n=$((n + 1))
}
# expect_pass <name> <cmd..>: the unchanged fixture passes.
expect_pass() {
    name=$1
    shift
    out=$("$@" 2>&1) || die "$name: the unchanged fixture fails:
$out"
    echo "gate-demos: $name: unchanged fixture passes"
}
# fresh <dir>: a clean copy of the fixture tree in $tmp/<dir>.
fresh() { rm -rf "${tmp:?}/$1"; cp -r "$fx/$1" "$tmp/$1"; }

# quick.sh's scope (tools/quick.py): a changed crate pulls in its dependents, and the paths pick the extra gates.
expect_pass "quick.py scope selftest" python3 -I "$root/tools/quick.py" selftest
: > "$tmp/noquick.json"
: > "$tmp/noquick.log"
expect_fail "quick.py check: a run with no results object" "0 Verus result objects" python3 -I "$root/tools/quick.py" check "$tmp/noquick" demo acc demo
# scope reads cargo metadata's own form: NUL-separated paths (one with a space), a dev-dependency counted as a dependent.
printf '{"packages": [{"name": "wire", "dependencies": []}, {"name": "h3", "dependencies": [{"name": "wire", "path": "/w", "kind": null}]}, {"name": "tls", "dependencies": [{"name": "wire", "path": "/w", "kind": "dev"}]}]}' > "$tmp/qmeta.json"
printf 'crates/wire/a b.rs\0docs/x.md\0' > "$tmp/qpaths"
sc=$(python3 -I "$root/tools/quick.py" scope "$tmp/qmeta.json" "$tmp/qpaths") || die "quick.py scope failed on cargo metadata's form"
[ "$sc" = "tls wire h3
ct" ] || die "quick.py scope: want crates [tls wire h3] (dependency order) and extra [ct], got:
$sc"
echo "gate-demos: quick.py scope: NUL-separated paths, a dev-dependent included"
# quick.sh's scope: a failing git diff or git ls-files is a failure, not an empty change set (a fake git fails that one command).
mkdir -p "$tmp/fakegit"
# shellcheck disable=SC2016 # the $ is for the stub script written here
printf '#!/bin/sh\n[ "$1" != "$FAKEGIT_FAIL" ] || exit 1\nexec %s "$@"\n' "$(command -v git)" > "$tmp/fakegit/git"
chmod +x "$tmp/fakegit/git"
expect_fail "quick.sh: git diff fails" "git diff against the merge-base failed" env PATH="$tmp/fakegit:$PATH" FAKEGIT_FAIL=diff QUICK_OUT="$tmp/quick" "$root/scripts/quick.sh"
expect_fail "quick.sh: git ls-files fails" "git ls-files (untracked files) failed" env PATH="$tmp/fakegit:$PATH" FAKEGIT_FAIL=ls-files QUICK_OUT="$tmp/quick" "$root/scripts/quick.sh"
# quick.sh cleans under cargo's own target dir: a cargo metadata that fails (a fake cargo) stops it before any Verus.
mkdir -p "$tmp/fakecargo"
# shellcheck disable=SC2016 # the $ is for the stub script written here
printf '#!/bin/sh\n[ "$1" != metadata ] || exit 1\nexec %s "$@"\n' "$(command -v cargo)" > "$tmp/fakecargo/cargo"
chmod +x "$tmp/fakecargo/cargo"
expect_fail "quick.sh: cargo metadata fails" "cargo metadata gave no target_directory" env PATH="$tmp/fakecargo:$PATH" QUICK_OUT="$tmp/quick" "$root/scripts/quick.sh" wire/varint

# lint-scripts: a script without pipefail; an empty directory.
fresh lint
expect_pass "lint-scripts" "$root/scripts/lint-scripts.sh" "$tmp/lint"
sed -i '/pipefail/d' "$tmp/lint/good.sh"
expect_fail "lint-scripts: script without pipefail" "lacks: pipefail" "$root/scripts/lint-scripts.sh" "$tmp/lint"
for sb in '#!/bin/sh' '#!/bin/bash' '#!/usr/bin/env bash'; do
    fresh lint
    sed -i "1s|.*|$sb|" "$tmp/lint/good.sh"
    expect_fail "lint-scripts: first line $sb" "the first line is not '#!/bin/bash --posix'" "$root/scripts/lint-scripts.sh" "$tmp/lint"
done
mkdir "$tmp/empty"
expect_fail "lint-scripts: no scripts" "no *.sh" "$root/scripts/lint-scripts.sh" "$tmp/empty"

# lint-scripts: a ShellCheck finding of the lowest severity, one that SHELLCHECK_OPTS or ~/.shellcheckrc would hide; a directive with
# no reason, for the whole file, or of another kind; ShellCheck missing, of another version, or printing no version.
fresh lint
# shellcheck disable=SC2016 # script text for the linter
printf 'v=$(pwd)\necho $v\n' >> "$tmp/lint/good.sh"
expect_fail "lint-scripts: an unquoted expansion" "[SC2086]" "$root/scripts/lint-scripts.sh" "$tmp/lint"
expect_fail "lint-scripts: a finding SHELLCHECK_OPTS excludes" "[SC2086]" env SHELLCHECK_OPTS="-e SC2086" "$root/scripts/lint-scripts.sh" "$tmp/lint"
mkdir -p "$tmp/schome"; echo 'disable=SC2086' > "$tmp/schome/.shellcheckrc"
expect_fail "lint-scripts: a finding ~/.shellcheckrc excludes" "[SC2086]" env HOME="$tmp/schome" "$root/scripts/lint-scripts.sh" "$tmp/lint"
for dv in '# shellcheck disable=SC2086' '# shellcheck disable=all # why' '#shellcheck disable=SC2086 # why' '# shellcheck shell=dash'; do
    fresh lint
    # shellcheck disable=SC2016 # script text for the linter
    printf 'v=$(pwd)\n%s\necho $v\n' "$dv" >> "$tmp/lint/good.sh"
    expect_fail "lint-scripts: directive $dv" "has a bad ShellCheck directive" "$root/scripts/lint-scripts.sh" "$tmp/lint"
done
fresh lint
# shellcheck disable=SC2016 # script text for the linter
printf 'v=$(pwd)\n# shellcheck disable=SC2086 # a word list\necho $v\n' >> "$tmp/lint/good.sh"
expect_pass "lint-scripts: a disable with its reason" "$root/scripts/lint-scripts.sh" "$tmp/lint"
sed -i '1a # shellcheck disable=SC2086 # a word list' "$tmp/lint/good.sh"
expect_fail "lint-scripts: a disable for the whole file" "above the first command" "$root/scripts/lint-scripts.sh" "$tmp/lint"
fresh lint
mkdir -p "$tmp/fakesc"
printf '#!/bin/sh\necho "version: 0.10.0"\n' > "$tmp/fakesc/shellcheck"; chmod +x "$tmp/fakesc/shellcheck"
expect_fail "lint-scripts: another ShellCheck version" "ShellCheck is version 0.10.0, tools/shellcheck-pin.txt pins" env PATH="$tmp/fakesc:$PATH" "$root/scripts/lint-scripts.sh" "$tmp/lint"
printf '#!/bin/sh\nexit 0\n' > "$tmp/fakesc/shellcheck"
expect_fail "lint-scripts: a ShellCheck that prints no version" "ShellCheck is version unknown" env PATH="$tmp/fakesc:$PATH" "$root/scripts/lint-scripts.sh" "$tmp/lint"
mkdir -p "$tmp/nosc"
for t in dirname sed awk grep env; do ln -s "$(command -v "$t")" "$tmp/nosc/$t"; done
expect_fail "lint-scripts: no ShellCheck" "is needed and does not run" env PATH="$tmp/nosc" "$root/scripts/lint-scripts.sh" "$tmp/lint"

# Every script's own first line and leading `set` lines, followed by a pipe whose early stage fails, or by a command substitution
# whose first command fails: each must exit non-zero there, run by path as the gates are (docs/rca/2026-12-22-shellcheck.md).
for f in "$root"/scripts/*.sh; do
    awk '/^[ \t]*(#|$)/ { print; next } /^set -/ { print; next } { exit }' "$f" > "$tmp/prologue"
    # shellcheck disable=SC2016 # the script run here expands it
    for body in 'false | cat' 'x=$(false; echo masked)'; do
        { cat "$tmp/prologue"; printf '%s\necho SURVIVED\n' "$body"; } > "$tmp/prologue.sh"
        chmod +x "$tmp/prologue.sh"
        rc=0
        out=$("$tmp/prologue.sh" 2>&1) || rc=$?
        { [ "$rc" -eq 1 ] && [ -z "$out" ]; } || die "${f##*/}: its prologue lets a failure in '$body' pass (rc=$rc): $out"
    done
done
echo "gate-demos: every script's prologue stops at a failed early pipe stage and in a command substitution"
n=$((n + 1))

# lint-scripts: grep read as a verdict (exit 2, a missing file, reads as "no match"); the grep_hits form passes.
fresh lint
printf 'grep -q x /nonexistent %s fail "found"\n' '&&' >> "$tmp/lint/good.sh"
expect_fail "lint-scripts: a verdict by and-list" "uses grep as a verdict" "$root/scripts/lint-scripts.sh" "$tmp/lint"
fresh lint
printf 'if grep -q x /nonexistent; then fail found; fi\n' >> "$tmp/lint/good.sh"
expect_fail "lint-scripts: grep as an if condition" "uses grep as a verdict" "$root/scripts/lint-scripts.sh" "$tmp/lint"
g=gr; g=${g}ep  # the demo's own lines must not trip the rule they test
for form in "! $g -q x /nonexistent" "while $g -q x /nonexistent" "until $g -q x /nonexistent" "$g -q x /nonexistent && { echo bad; exit 1; }"; do
    fresh lint
    printf '%s\n' "$form" >> "$tmp/lint/good.sh"
    expect_fail "lint-scripts: grep verdict form: $form" "uses grep as a verdict" "$root/scripts/lint-scripts.sh" "$tmp/lint"
done
# ... in the form bash gives the script (cat-C4: a line pattern missed each of these), and a pipe into grep -q
for form in 'if \\\n    grep -q x /nonexistent; then echo; fi' 'if true || grep -q x /nonexistent; then echo; fi' 'grep -q x /nonexistent \\\n    && bad=1' 'grep -q x /nonexistent &&\n    bad=1'; do
    fresh lint
    # shellcheck disable=SC2059 # the format holds the line breaks
    printf "$form\n" >> "$tmp/lint/good.sh"
    expect_fail "lint-scripts: grep verdict form: $form" "reads grep's exit as a verdict" "$root/scripts/lint-scripts.sh" "$tmp/lint"
done
fresh lint
printf 'echo x | grep -q x || exit 1\n' >> "$tmp/lint/good.sh"
expect_fail "lint-scripts: a pipe into grep -q" "pipes into grep -q" "$root/scripts/lint-scripts.sh" "$tmp/lint"
fresh lint
printf 'if true; then\n' >> "$tmp/lint/good.sh"
expect_fail "lint-scripts: a script that does not parse" "does not parse" "$root/scripts/lint-scripts.sh" "$tmp/lint"
fresh lint
printf 'grep_hits x /nonexistent %s fail "found"\ngrep -q x f || fail "missing"\n# grep x f %s fail\n' '&&' '&&' >> "$tmp/lint/good.sh"
expect_pass "lint-scripts: grep_hits form, grep .. || fail and a comment" "$root/scripts/lint-scripts.sh" "$tmp/lint"

# lint-scripts, wall-clock sources (rule 11): a time source in a test or script fails unless the allow-list names it with its
# kind and exact count; a Rust assert on a time value fails even when listed. $tmp/wl is a root with scripts/ and crates/.
wl() {  # wl <good|bad..>: a clean tree whose Rust test prints a timing, listed as print-only
    rm -rf "${tmp:?}/wl"; mkdir -p "$tmp/wl/scripts" "$tmp/wl/crates/x/tests"
    cp "$fx/lint/good.sh" "$tmp/wl/scripts/good.sh"
    printf 'fn t() {\n    let t0 = std::time::Instant::now();\n    println!("{:?}", t0.elapsed());\n}\n' > "$tmp/wl/crates/x/tests/t.rs"
    printf 'crates/x/tests/t.rs\tprint-only\t2\tprints a timing, no assert\n' > "$tmp/wl/scripts/wallclock-allow.txt"
}
lintwl() { "$root/scripts/lint-scripts.sh" "$tmp/wl/scripts"; }
wl
expect_pass "lint-scripts: a listed print-only timing" lintwl
printf '    assert!(t0.elapsed() < std::time::Duration::from_secs(2));\n' >> "$tmp/wl/crates/x/tests/t.rs"
expect_fail "lint-scripts: a wall-clock assert in a test" "asserts on a time value" lintwl
wl
printf 'fn u() { let _ = std::time::Instant::now(); }\n' > "$tmp/wl/crates/x/tests/u.rs"
expect_fail "lint-scripts: an unlisted time source in a test" "crates/x/tests/u.rs: 1 time-source lines, not in the allow-list" lintwl
wl
printf '    let _ = std::time::SystemTime::now();\n' >> "$tmp/wl/crates/x/tests/t.rs"
expect_fail "lint-scripts: a listed file gains a time source (count differs)" "crates/x/tests/t.rs: 3 time-source lines, the allow-list says 2" lintwl
wl
: > "$tmp/wl/scripts/wallclock-allow.txt"
expect_fail "lint-scripts: a timing with an empty allow-list" "crates/x/tests/t.rs: 2 time-source lines, not in the allow-list" lintwl
wl
printf 'crates/x/tests/gone.rs\tprint-only\t1\tstale\n' >> "$tmp/wl/scripts/wallclock-allow.txt"
expect_fail "lint-scripts: a stale allow-list entry" "crates/x/tests/gone.rs: in the allow-list but no time-source line" lintwl
wl
printf 'crates/x/tests/t.rs\tbogus\t2\tx\n' > "$tmp/wl/scripts/wallclock-allow.txt"
expect_fail "lint-scripts: an allow-list entry of an unknown kind" "malformed entry" lintwl
wl
printf 'timeout 150 cargo test\n' >> "$tmp/wl/scripts/good.sh"
expect_fail "lint-scripts: a wall-clock timeout in a script" "scripts/good.sh: 1 time-source lines, not in the allow-list" lintwl
printf 'scripts/good.sh\thang-guard\t1\tmeasured 5 s CPU, guard 150 s\n' >> "$tmp/wl/scripts/wallclock-allow.txt"
expect_pass "lint-scripts: a listed hang guard" lintwl
wl
printf '(ulimit -t 30 && exec true)\n# timeout 5 x\n' >> "$tmp/wl/scripts/good.sh"
expect_fail "lint-scripts: ulimit -t in a script (a comment is skipped)" "scripts/good.sh: 1 time-source lines" lintwl
wl
# shellcheck disable=SC2016 # the forms are script text for the linter
printf 'x=$(date +%%s)\n' >> "$tmp/wl/scripts/good.sh"
expect_fail "lint-scripts: date +%s in a script" "scripts/good.sh: 1 time-source lines" lintwl
# shellcheck disable=SC2016 # the forms are script text for the linter
for form in 'timeout -k 5 10 cargo test' 'timeout --signal=KILL 10 x' '(ulimit -St 10 && exec true)' 'hang 99999 cargo test' 'x=$EPOCHSECONDS' 'time cargo test' 'curl --max-time 10 u' 'front 150 check a b' 'x=$SECONDS' 'prlimit --cpu=10 cmd' 'curl -m 5 u'; do
    wl
    printf '%s\n' "$form" >> "$tmp/wl/scripts/good.sh"
    expect_fail "lint-scripts: the guard form $form" "scripts/good.sh: 1 time-source lines, not in the allow-list" lintwl
done
wl
printf 'fn c() { run("--max-time", "10"); }\n' > "$tmp/wl/crates/x/tests/c.rs"
expect_fail "lint-scripts: curl --max-time in a Rust test" "crates/x/tests/c.rs: 1 time-source lines, not in the allow-list" lintwl
wl
printf 'fn c() { let _ = std::fs::read_to_string("/proc/loadavg"); }\n' > "$tmp/wl/crates/x/tests/c.rs"
expect_fail "lint-scripts: a load-average read in a Rust test" "crates/x/tests/c.rs: 1 time-source lines, not in the allow-list" lintwl
for rsform in 'Command::new("timeout")' 'let _ = std::time::UNIX_EPOCH;' 'unsafe { libc::clock_gettime(0, p) };'; do
    wl
    printf 'fn c() { %s }\n' "$rsform" > "$tmp/wl/crates/x/tests/c.rs"
    expect_fail "lint-scripts: the Rust form $rsform" "crates/x/tests/c.rs: 1 time-source lines, not in the allow-list" lintwl
done
printf 'import time\nt = time.time()\n' > "$tmp/wl/scripts/m.py"
expect_fail "lint-scripts: time.time in a python script" "scripts/m.py: 1 time-source lines" lintwl

# ct-lib.sh's hang guard and step budget: a CPU limit stops a spinning command and ignores wall time; the step budget fails
# over its total and in no other way.
hg() { bash --posix -c 'set -eu; fail() { echo "ct-check: $*" >&2; exit 1; }; . "$1"; shift; hang "$@"' sh "$root/scripts/ct-lib.sh" "$@"; }
expect_pass "hang: a command under its CPU limit" hg 5 true
expect_pass "hang: a wall-clock wait is not CPU time" hg 1 sleep 2
hgrc() { rc=0; hg "$@" > /dev/null 2>&1 || rc=$?; echo "rc=$rc"; }
spin=$(hgrc 1 sh -c 'while :; do :; done')
case $spin in rc=137 | rc=152) echo "gate-demos: hang: a spinning command is stopped by its CPU limit ($spin)"; n=$((n + 1)) ;; *) die "hang: a spinning command: want rc=137 (SIGKILL) or rc=152 (SIGXCPU), got $spin" ;; esac
# ct-lib.sh's shipped build names the dumper `ct-driver` through PATH: an impostor earlier on PATH is passed over for the
# given driver dir, and a driver dir without one fails before cargo runs (a stub cargo here, which prints its args).
mkdir -p "$tmp/shp/drv" "$tmp/shp/imp" "$tmp/shp/none" "$tmp/shp/bin"
printf '#!/bin/sh\n' > "$tmp/shp/drv/ct-driver"; printf '#!/bin/sh\n' > "$tmp/shp/imp/ct-driver"
printf '#!/bin/sh\necho "cargo $*"\n' > "$tmp/shp/bin/cargo"
chmod +x "$tmp/shp/drv/ct-driver" "$tmp/shp/imp/ct-driver" "$tmp/shp/bin/cargo"
shp() { PATH="$tmp/shp/imp:$tmp/shp/bin:$PATH" bash --posix -c 'set -eu; root=$2; fail() { echo "ct-check: $*" >&2; exit 1; }; . "$1"; shipped "$3" o c "" build' sh "$root/scripts/ct-lib.sh" "$root" "$@"; }
expect_pass "shipped: the given driver dir's ct-driver" shp "$tmp/shp/drv"
out=$(shp "$tmp/shp/drv" 2>&1)
case $out in *"shipped: ct-driver is $tmp/shp/drv/ct-driver"*) echo "gate-demos: shipped: logs the resolved driver"; n=$((n + 1)) ;; *) die "shipped: no resolved-driver line: $out" ;; esac
expect_fail "shipped: a driver dir with no ct-driver (an impostor on PATH)" "ct-driver resolves to $tmp/shp/imp/ct-driver" shp "$tmp/shp/none"
# ct-lib.sh's shipped_check: the shipped config's package entries are the translate-crate set, each the profile's flags plus
# -Zalways-encode-mir, verus_builtin's the profile's cfg and -Zinline-mir=no; a drifted copy or a set mismatch fails.
sck() { (export root; bash --posix -c 'set -eu; fail() { echo "ct-check: $*" >&2; exit 1; }; . "$1"; shift; shipped_check "$@"' sh "$root/scripts/ct-lib.sh" "$@"); }
expect_pass "shipped_check: the tracked config and manifest" sck "$root/.cargo/shipped.toml" "$root/tools/ct-driver/manifest-parsers.txt"
printf 'translate-crate h3\n' | cat "$root/tools/ct-driver/manifest-parsers.txt" - > "$tmp/sck-man.txt"
expect_fail "shipped_check: a translate-crate crate with no package entry" "translate-crate crates" sck "$root/.cargo/shipped.toml" "$tmp/sck-man.txt"
awk '/^\[profile.release.package.wire\]/ { w = 1 } w && /-Aunused/ { sub(/"-Aunused", /, ""); w = 0 } { print }' "$root/.cargo/shipped.toml" > "$tmp/sck-drift.toml"
expect_fail "shipped_check: a package copy that dropped a profile flag" "package.wire] rustflags are not the profile's" sck "$tmp/sck-drift.toml" "$root/tools/ct-driver/manifest-parsers.txt"
sed 's/^rustflags = \["--cfg", "verus_keep_ghost", "-Zinline-mir=no"\]$/rustflags = ["--cfg", "verus_keep_ghost"]/' "$root/.cargo/shipped.toml" > "$tmp/sck-vb.toml"
expect_fail "shipped_check: verus_builtin without -Zinline-mir=no" "package.verus_builtin] rustflags" sck "$tmp/sck-vb.toml" "$root/tools/ct-driver/manifest-parsers.txt"
bg() { bash --posix -c 'set -eu; fail() { echo "ct-check: $*" >&2; exit 1; }; . "$1"; shift; budget "$@"' sh "$root/scripts/ct-lib.sh" "$@"; }
printf 'wire\t60\nh3\t7400\n' > "$tmp/bud.txt"
printf 'pass a steps=40\npass b panic\npass c steps=20\n' > "$tmp/rep.txt"
expect_pass "budget: a total at its budget" bg wire "$tmp/bud.txt" "$tmp/rep.txt"
printf 'pass a steps=40\npass c steps=21\n' > "$tmp/rep.txt"
expect_fail "budget: a total over its pin" "wire: the selftest took 61 MIR steps, $tmp/bud.txt pins 60" bg wire "$tmp/bud.txt" "$tmp/rep.txt"
printf 'pass a steps=40\npass c steps=19\n' > "$tmp/rep.txt"
expect_fail "budget: a total under its pin" "wire: the selftest took 59 MIR steps, $tmp/bud.txt pins 60" bg wire "$tmp/bud.txt" "$tmp/rep.txt"
printf 'pass a steps=40\npass c steps=20 \n' > "$tmp/rep.txt"
expect_fail "budget: a malformed pass line" "neither 'pass <path> steps=<n>' nor 'pass <path> panic'" bg wire "$tmp/bud.txt" "$tmp/rep.txt"
expect_fail "budget: a run with no budget line" "budget: no 'quic <steps>' line" bg quic "$tmp/bud.txt" "$tmp/rep.txt"
printf 'pass a panic\n' > "$tmp/rep.txt"
expect_fail "budget: a report with no steps line" "no 'pass .. steps=' line" bg wire "$tmp/bud.txt" "$tmp/rep.txt"
expect_fail "budget: a missing report" "budget: no" bg wire "$tmp/bud.txt" "$tmp/norep.txt"

# ct-check.sh's fixtures, cost and semconf stages (ct-lib.sh fixture_stage, cost_stage, semconf_stage), each on a report written from
# the tracked expected file: a lost verdict, a changed one, no expected file, a failed or missing vector, another step count. The
# coverage join is decided in verified code (ctmir::claim's `claim_ok`); here, a claim with no dumps is a failure.
# shellcheck disable=SC2329 # invoked by expect_pass and expect_fail
stg() { CT_OUT=$tmp/stg bash --posix -c 'set -euo pipefail; fail() { echo "ct-check: $*" >&2; exit 1; }; . "$1"; shift; "$@"' sh "$root/scripts/ct-lib.sh" "$@"; }
cfx=$root/tools/ct-fixtures; mkdir -p "$tmp/stg"
awk '$1 == "ok" { print "root", $2, "ok" } $1 == "reject" { n = split($3, k, ","); for (i = 1; i <= n; i++) print "reject", $2, k[i] }' "$cfx/expected.txt" > "$tmp/stg/fx"
sed 's/^bounded .*/& steps <= 5/' "$cfx/expected-cost.txt" > "$tmp/stg/cost"
fst() { stg fixture_stage fixtures "$cfx/manifest.txt" "$1" "${2:-$cfx/expected.txt}" "$tmp/stg/got"; }
cst() { stg cost_stage "cost fixtures" "$cfx/cost-manifest.txt" "$1" "$cfx/expected-cost.txt" "$tmp/stg/got"; }
expect_pass "ct-check fixtures stage" fst "$tmp/stg/fx"
sed 1d "$tmp/stg/fx" > "$tmp/stg/bad"
expect_fail "ct-check fixtures stage: a root with no verdict" "roots with no verdict" fst "$tmp/stg/bad"
sed 's/^reject \([^ ]*\) .*/root \1 ok/' "$tmp/stg/fx" > "$tmp/stg/bad"
expect_fail "ct-check fixtures stage: rejects that turned ok" "fixtures: verdicts differ from expected.txt" fst "$tmp/stg/bad"
expect_fail "ct-check fixtures stage: no expected file" "fixtures: no or empty" fst "$tmp/stg/fx" "$tmp/stg/none"
expect_pass "ct-check cost stage" cst "$tmp/stg/cost"
sed 1d "$tmp/stg/cost" > "$tmp/stg/bad"
expect_fail "ct-check cost stage: a cost-root with no verdict" "cost-root with no verdict" cst "$tmp/stg/bad"
sed 's/deg=1/deg=2/' "$tmp/stg/cost" > "$tmp/stg/bad"
expect_fail "ct-check cost stage: another degree" "cost fixtures: verdicts differ from expected-cost.txt" cst "$tmp/stg/bad"
printf 'semconf::a 1 => 2\nsemconf::b 1 => panic\n' > "$tmp/stg/vec"; printf 'semconf\t7\n' > "$tmp/stg/budget"
printf 'pass semconf::a steps=7\npass semconf::b panic\n' > "$tmp/stg/sem"
sst() { stg semconf_stage "$tmp/stg/vec" "$tmp/stg/budget" "$tmp/stg/$1"; }
expect_pass "ct-check semconf stage" sst sem
sed 's/^pass semconf::b.*/fail semconf::b fuel/' "$tmp/stg/sem" > "$tmp/stg/bad"
expect_fail "ct-check semconf stage: a failed vector" "semconf: vectors failed" sst bad
sed 2d "$tmp/stg/sem" > "$tmp/stg/bad"
expect_fail "ct-check semconf stage: a vector with no line" "semconf: 1 of 2 vectors passed" sst bad
sed 's/=7/=8/' "$tmp/stg/sem" > "$tmp/stg/bad"
expect_fail "ct-check semconf stage: another step count" "took 8 MIR steps" sst bad

# quick-lib.sh (quick.sh's gate bookkeeping): with cont=1 a failing early gate still lets an independent later gate run, a gate that
# needs the failed one is NOT REACHED, all appear in the summary, and the exit is non-zero; an all-passing run exits 0; without
# cont a failure ends the run.
qrun() {  # qrun <mode> <gates..>: sources quick-lib.sh in a fresh results dir and runs the gate lines given
    qm=$1
    shift
    bash --posix -c 'set -eu; out=$1; root=$2; cont=$3; fail() { echo "quick: $*" >&2; exit 1; }; mkdir -p "$out"; shift 3; . "$root/scripts/quick-lib.sh"; eval "$1"; summary' sh "$tmp/qout$qm" "$root" "$qm" "$@"
}
qf=$(qrun 1 'step early-fail false; step independent true; stepd early-fail needs-early true; stepd independent needs-independent true' 2>&1) && die "quick-lib: a run with a failed gate exited 0:
$qf"
for want in 'FAILED	early-fail' 'passed	independent' 'NOT REACHED	needs-early (needs early-fail)' 'passed	needs-independent' '4 gates: 2 passed, 1 failed, 1 not reached'; do
    printf '%s\n' "$qf" | grep -F -- "$want" > /dev/null || die "quick-lib: the summary lacks '$want':
$qf"
done
echo "gate-demos: quick-lib: a failing early gate still lets an independent later gate run, and all four appear in the summary"
n=$((n + 1))
expect_pass "quick-lib: every gate passes" qrun 1 'step a true; stepd a b true'
rm -rf "$tmp/qout0"
expect_fail "quick-lib: without cont a failing gate ends the run" "quick: early-fail failed" qrun 0 'step early-fail false; step later true'

# grep_hits (scripts/ct-lib.sh): 0 on a match, 1 on none, a failure on a missing file or a bad pattern.
gh() { bash --posix -c 'set -eu; fail() { echo "ct-check: $*" >&2; exit 1; }; . "$1"; shift; rc=0; grep_hits "$@" || rc=$?; echo "rc=$rc"' sh "$root/scripts/ct-lib.sh" "$@" ; }
printf 'a\nb\n' > "$tmp/gh.txt"
expect_pass "grep_hits: a match" gh a "$tmp/gh.txt"
rc=0; out=$(gh zzz "$tmp/gh.txt" 2>&1) || rc=$?
{ [ "$rc" -eq 0 ] && [ "$out" = "rc=1" ]; } || die "grep_hits: no match did not return 1 quietly: rc=$rc out=$out"
echo "gate-demos: grep_hits: no match returns 1 (not a failure)"
expect_fail "grep_hits: a missing file" "grep_hits: no $tmp/nonexistent" gh a "$tmp/nonexistent"
expect_fail "grep_hits: a missing file among others" "grep_hits: no $tmp/nonexistent" gh a "$tmp/gh.txt" "$tmp/nonexistent"
expect_fail "grep_hits: an invalid pattern (grep exit 2)" "grep failed (exit 2)" gh '(' "$tmp/gh.txt"
expect_fail "grep_hits: no file argument" "grep_hits: usage" gh a

# check-quotes: a quote altered by one word.
fresh quotes
expect_pass "check-quotes" "$root/scripts/check-quotes.sh" "$tmp/quotes/crates"
sed -i 's/integers are encoded/integers are NEVER encoded/' "$tmp/quotes/crates/demo/src/lib.rs"
expect_fail "check-quotes: altered quote" "quote not in section" "$root/scripts/check-quotes.sh" "$tmp/quotes/crates"

# aud-s1: a substring that says nothing, an edge inside a word, a keyword's clause cut short, and a short code line quoted in part
qdemo() {  # qdemo <name> <message> <section of RFC 9000> <quote>
    fresh quotes
    printf '//= https://www.rfc-editor.org/rfc/rfc9000#%s\n//# %s\npub const Y: u8 = 0;\n' "$3" "$4" >> "$tmp/quotes/crates/demo/src/lib.rs"
    expect_fail "check-quotes: $1" "$2" "$root/scripts/check-quotes.sh" "$tmp/quotes/crates"
}
qdemo "a bare MUST" "under 5 words" section-17.4 "MUST"
qdemo "a quote cut inside a word" "inside a word" section-17.4 "ndpoint that does not support this feature MUST disable it,"
qdemo "a MUST quoted without its rule" "stops before its clause ends" section-17.4 "endpoint that does not support this feature MUST"
# C20: a rule quoted without the words that limit it, the incident's own (the X25519 and X448 zero check) among them; a marker needs a reason.
qtls() {  # qtls <section of RFC 8446> <quote> [marker]
    fresh quotes
    printf '//= https://www.rfc-editor.org/rfc/rfc8446#%s\n//# %s\n%s\npub const Y: u8 = 0;\n' "$1" "$2" "${3:-}" >> "$tmp/quotes/crates/demo/src/lib.rs"
}
qzero="Implementations MUST check whether the computed Diffie-Hellman shared secret is the all-zero value and abort if so,"
qtls section-7.4.2 "$qzero"
expect_fail "check-quotes: a rule for two curves quoted for all" "scope left out of the quote" "$root/scripts/check-quotes.sh" "$tmp/quotes/crates"
qtls section-7.4.2 "$qzero" "// scope: For these curves: ok"
expect_fail "check-quotes: a scope marker without a reason" "scope left out of the quote" "$root/scripts/check-quotes.sh" "$tmp/quotes/crates"
qtls section-7.4.2 "$qzero" "// scope: For secp256r1: the only group negotiated here."
expect_fail "check-quotes: a marker naming another scope" "scope left out of the quote" "$root/scripts/check-quotes.sh" "$tmp/quotes/crates"
qtls section-7.4.2 "$qzero" "// scope: For these curves: the caller has checked the group."
expect_pass "check-quotes: a scope marker" "$root/scripts/check-quotes.sh" "$tmp/quotes/crates"
qtls section-2 "the server's share MUST be in the same group as one of the client's shares."
expect_fail "check-quotes: a condition cut off its sentence" "scope left out of the quote" "$root/scripts/check-quotes.sh" "$tmp/quotes/crates"
fresh quotes
printf '//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3\n//# *  If the packet is from a previously installed encryption level, it MUST NOT contain data that extends past the end of previously received data in that flow.\npub const Y: u8 = 0;\n' >> "$tmp/quotes/crates/demo/src/lib.rs"
expect_fail "check-quotes: a list item without its lead-in" "scope left out of the quote" "$root/scripts/check-quotes.sh" "$tmp/quotes/crates"
printf 'crates/demo/src/lib.rs\trfc9001#section-4.1.3\tWhen an endpoint receives a QUIC packet containing a CRYPTO frame from the network\tthe caller read the frame\n' > "$tmp/scopes"
expect_pass "check-quotes: the scope in the table" "$root/scripts/check-quotes.sh" "$tmp/quotes/crates" "$root/.duvet/specifications" "$tmp/scopes"
fresh quotes
expect_fail "check-quotes: a table line no quote needs" "no quote needs the line" "$root/scripts/check-quotes.sh" "$tmp/quotes/crates" "$root/.duvet/specifications" "$tmp/scopes"
qtls section-4.1.2 "In that case, the client MUST send the same ClientHello without modification, except as follows:"
expect_fail "check-quotes: a case left unnamed" "scope left out of the quote" "$root/scripts/check-quotes.sh" "$tmp/quotes/crates"
qdemo "part of a pseudocode line" "not whole lines" appendix-A.3 "largest_pn + 1"

fresh quotes
sed -i 's|^//= https|//=https|' "$tmp/quotes/crates/demo/src/lib.rs"
expect_fail "check-quotes: quote without a recognised citation" "not preceded by a recognised" "$root/scripts/check-quotes.sh" "$tmp/quotes/crates"
fresh quotes
sed -i '/^\/\//d' "$tmp/quotes/crates/demo/src/lib.rs"
expect_fail "check-quotes: no citations" "0 citations" "$root/scripts/check-quotes.sh" "$tmp/quotes/crates"

# the unannotated-MUST gate (tools/duvet_open.py, run by duvet.sh): a report of three MUSTs, the second quoted in part and listed.
dvf=$tmp/dv/crates/d/src/lib.rs
dvfresh() {
    rm -rf "$tmp/dv"; mkdir -p "$tmp/dv/.duvet" "$tmp/dv/crates/d/src"
    printf '[[specification]]\nsource = "https://x/rfc/rfc1"\n' > "$tmp/dv/.duvet/config.toml"
    printf '//= https://x/rfc/rfc1#section-1\n//= type=exception\n//= reason=Client-only.\n//# C MUST.\n' > "$dvf"
    printf 'rfc1#section-1\t2\n' > "$tmp/dv/open"; cp "$tmp/dv/open" "$tmp/dv/old"
    sp='"type": "SPEC", "level": "MUST", "target_path": "https://x/rfc/rfc1", "target_section": "section-1"'
    printf '{"annotations": [{%s, "line": 9, "comment": "C MUST."}, {%s, "line": 1, "comment": "A MUST."}, {%s, "line": 5, "comment": "B MUST."}],\n"statuses": {"0": {"spec": 7}, "1": {"spec": 7},\n"2": {"spec": 7, "incomplete": 3}}}\n' "$sp" "$sp" "$sp" > "$tmp/dv/r.json"
}
dvcap=1; dvold='{}'
dv() { sed "s|^MAX_OPEN = .*|MAX_OPEN = $dvcap|; s|^OLD_STYLE = .*|OLD_STYLE = $dvold|" "$root/tools/duvet_open.py" > "$tmp/duvet_open.py" && python3 -I "$tmp/duvet_open.py" check "$tmp/dv" "$tmp/dv/r.json" "$tmp/dv/open" "$tmp/dv/old"; }
dvfresh; expect_pass "duvet-open" dv
: > "$tmp/dv/open"; expect_fail "duvet-open: a MUST quoted in part and not listed" "unannotated MUST rfc1#section-1 2: B MUST." dv
dvfresh; sed -i 's/"0": {"spec": 7}/"0": {"spec": 7, "incomplete": 7}/' "$tmp/dv/r.json"; expect_fail "duvet-open: an unannotated MUST" "unannotated MUST rfc1#section-1 3: C MUST." dv
dvfresh; sed -i 's/, "incomplete": 3//' "$tmp/dv/r.json"; expect_fail "duvet-open: a listed MUST that is annotated" "stale: rfc1#section-1 2 is annotated" dv
dvfresh; printf 'rfc1#section-9\t1\n' >> "$tmp/dv/open"; expect_fail "duvet-open: a listed MUST that does not exist" "stale: rfc1#section-9 1 is no MUST" dv
dvfresh; : > "$tmp/dv/old"; expect_fail "duvet-open: a line the old list lacks" "the list only shrinks: rfc1#section-1 2 is new" dv
dvfresh; dvcap=0; expect_fail "duvet-open: more than the cap" "1 open MUSTs, the cap is 0" dv; dvcap=1
dvfresh; printf '[[specification]]\nsource = "https://x/rfc/rfc2"\n' >> "$tmp/dv/.duvet/config.toml"; expect_fail "duvet-open: a specification with no MUST in the report" "no MUST of https://x/rfc/rfc2" dv
dvfresh; sed -i '/reason=/d' "$dvf"; expect_fail "duvet-open: an exception without a reason" "an exception is its URL line" dv
dvfresh; echo '// vacuous: never enabled' >> "$dvf"; expect_fail "duvet-open: the old exception style" "(write \`//= type=exception\`" dv
dvfresh; dvold="{'crates/d/src/lib.rs': 1}"; expect_fail "duvet-open: a pinned old-style line that is gone" "0 \`// vacuous:\` lines, OLD_STYLE says 1" dv; dvold='{}'
dvfresh; sed -i 's/type=exception/type=todo/' "$dvf"; expect_fail "duvet-open: a todo is no annotation" "only type=exception" dv

# acceptance (through acceptance.sh, so the cross-count runs too). The fixture's one error fn carries
# its clause; each demo applies one bad change to a fresh copy.
acc() { "$root/scripts/acceptance.sh" --root "$tmp/acceptance" --baseline "$tmp/acceptance/baseline.txt" --old-baseline "$tmp/acceptance/old-baseline.txt"; }
lib=$tmp/acceptance/crates/demo/src/lib.rs
afresh() { fresh acceptance; cp "$tmp/acceptance/baseline.txt" "$tmp/acceptance/old-baseline.txt"; }
# addfn <text>: put <text> before the closing `} // verus!` of the fixture.
addfn() { sed -i 's/^} \/\/ verus!$//' "$lib"; printf '%s\n\n} // verus!\n' "$1" >> "$lib"; }
afresh
expect_pass "acceptance" acc
addfn 'pub fn fresh_err(n: u64) -> (r: Result<(), u64>)
    ensures
        r is Ok ==> n == 0,
{
    if n == 0 { Ok(()) } else { Err(1) }
}'
expect_fail "acceptance: new unannotated fn" "new error-returning fn without an allowed_ ensures clause" acc
echo "demo::fresh_err" >> "$tmp/acceptance/baseline.txt"
expect_fail "acceptance: line appended to the baseline" "baseline line not in the merge-base baseline" acc
# Scope (Task 16 ruling): an unannotated error fn in an analyser crate (ctmir) is out of scope; the same fn in any
# other crate is a protocol crate's and still fails.
afresh
mkdir -p "$tmp/acceptance/crates/ctmir/src"
printf 'use vstd::prelude::*;\n\nverus! {\n\npub fn an_err(n: u64) -> (r: Result<(), u64>)\n{\n    if n == 0 { Ok(()) } else { Err(1) }\n}\n\n} // verus!\n' > "$tmp/acceptance/crates/ctmir/src/lib.rs"
expect_pass "acceptance: an analyser crate (ctmir) is out of scope" acc
mv "$tmp/acceptance/crates/ctmir" "$tmp/acceptance/crates/quicx"
expect_fail "acceptance: the same fn in a protocol crate" "new error-returning fn without an allowed_ ensures clause" acc
# CIMPL-R6: a trait impl's fn carries the clause through its trait declaration's ensures (Verus holds the impl to it),
# and only then: an impl of a declaration without the clause still fails.
afresh
addfn 'pub trait DemoApi {
    fn go(&mut self, n: u64) -> (r: Result<(), u64>)
        ensures
            r is Err ==> allowed_demo_err(n, r->Err_0),
    ;
}

pub struct DemoS;

impl DemoApi for DemoS {
    fn go(&mut self, n: u64) -> (r: Result<(), u64>) {
        if n > 10 { Err(7) } else { Ok(()) }
    }
}'
expect_pass "acceptance: a trait impl carries its declaration's clause" acc
afresh
addfn 'pub trait DemoApi {
    fn go(&mut self, n: u64) -> (r: Result<(), u64>)
        ensures
            r is Ok ==> n <= 10,
    ;
}

pub struct DemoS;

impl DemoApi for DemoS {
    fn go(&mut self, n: u64) -> (r: Result<(), u64>) {
        if n > 10 { Err(7) } else { Ok(()) }
    }
}'
expect_fail "acceptance: a trait impl whose declaration lacks the clause" "the baseline only shrinks): demo::DemoS as DemoApi::go" acc
afresh
echo "demo::gone" >> "$tmp/acceptance/baseline.txt"
expect_fail "acceptance: stale baseline line" "stale baseline line, no such fn: demo::gone" acc
afresh
echo "demo::demo" >> "$tmp/acceptance/baseline.txt"
expect_fail "acceptance: baseline line for an annotated fn" "now carries the clause" acc
afresh
sed -i 's/    n > 10 \&\& c == 7/    true/' "$lib"
expect_fail "acceptance: allowed_ fn with body true" "vacuous allowed spec fn" acc
afresh
sed -i 's/    n > 10 \&\& c == 7/    match c { 7 => true, _ => true }/' "$lib"
expect_fail "acceptance: allowed_ fn, match with all arms true" "vacuous allowed spec fn" acc
afresh
sed -i 's/    n > 10 \&\& c == 7/    match c { 7 => c > n, _ => true }/' "$lib"
expect_fail "acceptance: allowed_ fn, catch-all arm true" "vacuous allowed spec fn" acc
afresh
sed -i 's/pub open spec fn allowed_demo_err/pub spec(checked) fn allowed_demo_err/; s/    n > 10 \&\& c == 7/    true/' "$lib"
expect_fail "acceptance: spec(checked) allowed_ fn with body true" "vacuous allowed spec fn" acc
# a `{` in a decreases clause is not the body (9r2 T4: the body was read from `decreases (if .. {`, as allowed_tp_err_from's was)
afresh
sed -i 's/^pub open spec fn allowed_demo_err(n: u64, c: u64) -> bool {$/pub open spec fn allowed_demo_err(n: u64, c: u64) -> bool\n    decreases (if n < 10 { 10 - n } else { 0 }),\n{/; s/    n > 10 \&\& c == 7/    true/' "$lib"
expect_fail "acceptance: allowed_ fn with body true after a decreases clause holding a brace" "vacuous allowed spec fn" acc
# rule 5's non-vacuity witness (9b3 final review A-I1): deleted, or ensuring no refused instance
afresh
sed -i '/^proof fn lemma_allowed_demo_err_rejects()$/,/^}$/d' "$lib"
expect_fail "acceptance: allowed_ fn without a non-vacuity witness" "allowed spec fn without a non-vacuity witness" acc
afresh
sed -i 's/^        !allowed_demo_err(0, 7),$/        allowed_demo_err(12, 7),/' "$lib"
expect_fail "acceptance: witness with no refused instance" "non-vacuity witness without a refused instance" acc
# a same-line `ensures .. {` body must not hide the next fn (it used to credit `a` with `hidden`'s clause)
afresh
addfn 'pub fn a(n: u64) -> (r: Result<(), u64>) ensures r is Ok ==> n == 0 {
    if n == 0 { Ok(()) } else { Err(1) }
}

pub fn hidden(n: u64) -> (r: Result<(), u64>)
    ensures
        r is Err ==> allowed_demo_err(n, r->Err_0),
{
    if n > 10 { Err(7) } else { Ok(()) }
}'
expect_fail "acceptance: same-line body brace" "error-returning fn without an allowed_ ensures clause (add the clause; the baseline only shrinks): demo::a" acc
# a field or an unrelated predicate named allowed_* is not the clause
afresh
addfn 'pub fn field_err(n: u64, s: S) -> (r: Result<(), u64>)
    ensures
        r is Err ==> s.allowed_any,
{
    if n == 0 { Ok(()) } else { Err(1) }
}'
expect_fail "acceptance: allowed_ field name is not the clause" "demo::field_err" acc
afresh
addfn 'pub open spec fn ack_only_allowed_spec(n: u64) -> bool { n > 0 }

pub fn other_err(n: u64) -> (r: Result<(), u64>)
    ensures
        r is Err ==> ack_only_allowed_spec(n),
{
    if n == 0 { Ok(()) } else { Err(1) }
}'
expect_fail "acceptance: ack_only_allowed_spec is not the clause" "demo::other_err" acc
# an alias of Result still counts
afresh
addfn 'pub type R<T> = Result<T, u64>;

pub fn alias_err(n: u64) -> (r: R<()>)
    ensures
        r is Ok ==> n == 0,
{
    if n == 0 { Ok(()) } else { Err(1) }
}'
expect_fail "acceptance: fn returning a Result alias" "demo::alias_err" acc
# a signature the parser cannot split is a failure, not a skip
afresh
addfn 'pub fn odd_err(n: u64) -> (r: Result<(), u64>) ensures r is Ok ==> match n { 0 => true, _ => false } {
    Ok(())
}'
expect_fail "acceptance: unsplittable signature" "acceptance: cannot parse" acc
# the independent fn-token count disagrees with the parser (an `fn` and its name on different lines)
afresh
addfn 'pub fn
split_name(n: u64) -> (r: u64)
    ensures
        r == n,
{
    n
}'
expect_fail "acceptance: cross-count mismatch" "independent scan counts" acc

# Error shapes and the clause's form (audit F6, QT-2). A stop bool, an Option<u64> code and a u64 code mapping are
# error paths like a Result; each must carry an allowed call conditioned on the error, its code an argument.
afresh
addfn 'pub fn stop_ok(n: u64, c: Conn) -> (r: bool)
    ensures
        !r ==> c.phase_spec() == 1,
        !r ==> allowed_demo_err(n, 7),
{
    n <= 10
}

pub fn code_ok(n: u64) -> (r: Option<u64>)
    ensures
        r matches Some(c) ==> allowed_demo_err(n, c),
{
    if n > 10 { Some(DEMO_ERROR) } else { None }
}

pub fn map_ok(n: u64) -> (r: u64)
    ensures
        allowed_demo_err(n, r),
{
    if n > 10 { DEMO_ERROR } else { n }
}

pub fn frame_of(n: u64) -> (r: u64)
    ensures
        r == n,
{
    if n > 10 { FRAME_DEMO } else { n }
}'
expect_pass "acceptance: well-formed stop, code and map clauses; a frame-type constant is no error" acc
# shape: (name, its fn, the message's fn)
shape_fail() { afresh; addfn "$2"; expect_fail "acceptance: $1" "new error-returning fn without an allowed_ ensures clause (add the clause; the baseline only shrinks): demo::$3" acc; }
shape_fail "stop shape without the clause" 'pub fn stop_bare(n: u64, c: Conn) -> (r: bool)
    ensures
        !r ==> c.phase_spec() == 1,
{
    n <= 10
}' stop_bare
shape_fail "stop shape, clause on success (r ==>)" 'pub fn stop_pol(n: u64, c: Conn) -> (r: bool)
    ensures
        !r ==> c.phase_spec() == 1,
        r ==> allowed_demo_err(n, 7),
{
    n <= 10
}' stop_pol
# the same stop read through the connection's view (quictls's glue), without and with the clause
shape_fail "stop shape through the view (v_phase_spec), no clause" 'pub fn stop_view_phase(n: u64, c: Conn) -> (r: bool)
    ensures
        !r ==> c.view().v_phase_spec() == 1,
{
    n <= 10
}' stop_view_phase
shape_fail "stop shape through the view (v_close_spec), no clause" 'pub fn stop_view_close(n: u64, c: Conn) -> (r: bool)
    ensures
        !r ==> c.view().v_close_spec() == 1,
{
    n <= 10
}' stop_view_close
afresh
addfn 'pub fn stop_view_ok(n: u64, c: Conn) -> (r: bool)
    ensures
        !r ==> c.view().v_phase_spec() == 1,
        !r ==> allowed_demo_err(n, 7),
{
    n <= 10
}'
expect_pass "acceptance: a stop through the view with the clause" acc
shape_fail "code shape without the clause" 'pub fn code_bare(n: u64) -> (r: Option<u64>)
    ensures
        r is Some ==> n > 10,
{
    if n > 10 { Some(DEMO_ERROR) } else { None }
}' code_bare
shape_fail "code shape, clause on None" 'pub fn code_none(n: u64) -> (r: Option<u64>)
    ensures
        r is None ==> allowed_demo_err(n, 7),
{
    if n > 10 { Some(DEMO_ERROR) } else { None }
}' code_none
shape_fail "code shape, bound code not passed" 'pub fn code_unbound(n: u64) -> (r: Option<u64>)
    ensures
        r matches Some(c) ==> allowed_demo_err(n, 7),
{
    if n > 10 { Some(DEMO_ERROR) } else { None }
}' code_unbound
shape_fail "map shape, call not reading the result" 'pub fn map_blind(n: u64) -> (r: u64)
    ensures
        allowed_demo_err(n, 7),
{
    if n > 10 { DEMO_ERROR } else { n }
}' map_blind
shape_fail "result, clause on Ok" 'pub fn res_pol(n: u64) -> (r: Result<(), u64>)
    ensures
        r is Ok ==> allowed_demo_err(n, 7),
{
    if n > 10 { Err(7) } else { Ok(()) }
}' res_pol
shape_fail "result, bound code not passed" 'pub fn res_unbound(n: u64) -> (r: Result<(), u64>)
    ensures
        r matches Err(c) ==> allowed_demo_err(n, 7),
{
    if n > 10 { Err(7) } else { Ok(()) }
}' res_unbound
shape_fail "result, is Err without its code" 'pub fn res_blind(n: u64) -> (r: Result<(), u64>)
    ensures
        r is Err ==> allowed_demo_err(n, 7),
{
    if n > 10 { Err(7) } else { Ok(()) }
}' res_blind
shape_fail "result, the call negated" 'pub fn res_neg(n: u64) -> (r: Result<(), u64>)
    ensures
        r is Err ==> !allowed_demo_err(n, r->Err_0),
{
    if n > 10 { Err(7) } else { Ok(()) }
}' res_neg
shape_fail "result, the call or true" 'pub fn res_or(n: u64) -> (r: Result<(), u64>)
    ensures
        r is Err ==> allowed_demo_err(n, r->Err_0) || true,
{
    if n > 10 { Err(7) } else { Ok(()) }
}' res_or
shape_fail "result, the call in the antecedent" 'pub fn res_ante(n: u64) -> (r: Result<(), u64>)
    ensures
        allowed_demo_err(n, r->Err_0) ==> r is Err,
{
    if n > 10 { Err(7) } else { Ok(()) }
}' res_ante
shape_fail "result, the call inside an if" 'pub fn res_if(n: u64) -> (r: Result<(), u64>)
    ensures
        r is Err ==> if n > 100 { allowed_demo_err(n, r->Err_0) } else { true },
{
    if n > 10 { Err(7) } else { Ok(()) }
}' res_if
# a predicate that holds of every code through a tautological disjunct
afresh
sed -i 's/    n > 10 \&\& c == 7/    n > 10 \&\& c == 7 || c == c/' "$lib"
expect_fail "acceptance: allowed_ fn with a disjunct c == c" "vacuous allowed spec fn" acc
afresh
sed -i 's/    n > 10 \&\& c == 7/    true || n > 10 \&\& c == 7/' "$lib"
expect_fail "acceptance: allowed_ fn with a disjunct true" "vacuous allowed spec fn" acc

# N1: a clause line ending in `{` with forall, whose body mentions an allowed_ name, followed by an impl, must not credit the fn.
afresh
addfn 'pub fn probe_err(n: u64) -> (r: Result<(), u64>) ensures forall|i: int| i == 0 ==> r is Ok ==> n == 0 {
    proof { assert(allowed_demo_err(n, 1) || !allowed_demo_err(n, 1)); }
    Ok(())
}
impl S {
    pub fn z(&self) {}
}'
expect_fail "acceptance: body read as clause text" "not indented under the fn" acc
# a defaulted generic in an alias declaration, a `use .. Result as ..` rename, an `ensures_` identifier
afresh
addfn 'pub type D<T = ()> = Result<T, u64>;

pub fn dflt_err(n: u64) -> (r: D)
    ensures
        r is Ok ==> n == 0,
{
    if n == 0 { Ok(()) } else { Err(1) }
}'
expect_fail "acceptance: alias with a defaulted generic" "demo::dflt_err" acc
afresh
sed -i '1i use std::result::Result as Ret;' "$lib"
expect_fail "acceptance: use .. Result as .." "renames an error type" acc
afresh
addfn 'pub fn sub_err(n: u64) -> (r: Result<(), u64>)
    requires
        ensures_ok(n) || allowed_demo_err(n, 1),
{
    if n == 0 { Ok(()) } else { Err(1) }
}'
expect_fail "acceptance: ensures_ok is not the ensures clause" "demo::sub_err" acc
afresh
echo "demo::dup" > "$tmp/acceptance/baseline.txt"; echo "demo::dup" >> "$tmp/acceptance/baseline.txt"; cp "$tmp/acceptance/baseline.txt" "$tmp/acceptance/old-baseline.txt"
expect_fail "acceptance: duplicate baseline line" "duplicate baseline lines" acc

# check-quotes without a spec dir
expect_fail "check-quotes: no spec dir" "check-quotes: no" "$root/scripts/check-quotes.sh" "$tmp/quotes/crates" "$tmp/nonexistent"

# acceptance.sh's real git path, in a throwaway repo: a branch that appends a baseline line; main appending one; no main.
gitrepo() {  # gitrepo <dir>: scripts and tools of the repo plus the acceptance fixture, one commit on main
    rm -rf "${tmp:?}/$1"; mkdir -p "$tmp/$1/tools"
    cp -r "$root/scripts" "$tmp/$1/scripts"; cp "$root/tools/acceptance.py" "$root/tools/ratchet_walk.py" "$tmp/$1/tools/"
    cp -r "$fx/acceptance/crates" "$tmp/$1/crates"; cp "$fx/acceptance/baseline.txt" "$tmp/$1/tools/acceptance-baseline.txt"
    git -C "$tmp/$1" init -q -b main
    git -C "$tmp/$1" add -A
    gitc "$1" commit -qm base
}
gitc() { d=$1; shift; git -C "$tmp/$d" -c user.email=d@d -c user.name=d -c commit.gpgsign=false "$@"; }
# textgate (scripts/textgate.sh, the verified crates/textgate) in a throwaway repo. Every bad file is made here at run time.
# shellcheck disable=SC2329 # invoked by expect_pass and expect_fail
tg() { "$root/scripts/textgate.sh" "$tmp/tg"; }
tgfresh() {
  rm -rf "${tmp:?}/tg"; mkdir -p "$tmp/tg/tools" "$tmp/tg/crates/quic/src"; git -C "$tmp/tg" init -q -b main
  printf 'a\nb\nc\n' > "$tmp/tg/T.md"; printf 'x\n========\n' > "$tmp/tg/h.md"; printf '# no rows\n' > "$tmp/tg/TRUSTED.md"
  printf '// assume(false), external_body: a comment names them\npub mod a;\npub const S: &str = "admit(";\n' > "$tmp/tg/crates/quic/src/lib.rs"
  printf 'pub fn f() -> char { %s }\n' "'\"'" > "$tmp/tg/crates/quic/src/a.rs"
  : > "$tmp/tg/tools/textgate-pins.txt"; git -C "$tmp/tg" add -A
  "$root/scripts/textgate.sh" --pins "$tmp/tg" > /dev/null || die "textgate demo: --pins failed"
  git -C "$tmp/tg" add -A; gitc tg commit -qm base
}
tga=$tmp/tg/crates/quic/src/a.rs
# C21, docs/rca/2026-12-01-conflict-markers-committed.md
tgfresh
expect_pass "textgate: a clean repo (an 8-character ======== rule is not a marker; a comment and a string are not code)" tg
gitc tg checkout -qb side; printf 'a\nB2\nc\n' > "$tmp/tg/T.md"; gitc tg commit -qam side
gitc tg checkout -q main; printf 'a\nB1\nc\n' > "$tmp/tg/T.md"; gitc tg commit -qam main
gitc tg -c merge.conflictStyle=diff3 merge -q side > /dev/null 2>&1 && die "textgate demo: the merge did not conflict"
expect_fail "textgate: an unmerged index" "unmerged" tg
gitc tg commit -qam "merge with the conflict left in" # b8ae403's escape: git commits a staged conflicted path
expect_fail "textgate: a merge committed with its conflict unresolved" "T.md:2: unresolved merge conflict marker" tg
for l in '||||||| base' '>>>>>>> side' '=======' '=======\r'; do
  tgfresh; printf 'a\nb\n%b\nc\n' "$l" > "$tmp/tg/T.md"
  expect_fail "textgate: a $l line alone" "T.md:3: unresolved merge conflict marker" tg
done
tgfresh; rm "$tmp/tg/T.md"
expect_fail "textgate: a tracked file that cannot be read" "a tracked file is missing, unreadable or not listed, at T.md" tg
rm -rf "$tmp/tg"; mkdir -p "$tmp/tg"
expect_fail "textgate: a root that is not a git repository" "no git repository" tg
git -C "$tmp/tg" init -q -b main; git -C "$tmp/tg" read-tree --empty
expect_fail "textgate: an empty file list" "git's index is unreadable, empty" tg
# the escape check: assume( whole and split, external_body on an exec fn and on a `spec(checked) fn` (mem-escape-checked)
for l in 'fn b() { assume(false); }' 'fn b() { assume\n(false); }' 'fn b() { assume/**/(false); }' '#[verifier::external_body]\npub fn b() {}' \
    '#[verifier::external_body]\npub spec(checked) fn b() -> int { 0 }' 'assume_specification[ f ](x: u8);' 'broadcast axiom fn b();' \
    '#[verifier::external]\nfn b() {}'; do
  tgfresh; printf '%b\n' "$l" >> "$tga"
  expect_fail "textgate: escape hatch $l" "unaccounted escape hatch" tg
done
tgfresh; printf '| crypto::x::f: a row | x | y | never (z) |\n' >> "$tmp/tg/TRUSTED.md"
expect_fail "textgate: a TRUSTED.md row for a trusted crypto fn" 'no crypto fn is trusted' tg
tgfresh; printf 'const S: &str = "open;\n' >> "$tga"
expect_fail "textgate: a file that does not lex" "a.rs:2: not lexed" tg
# where rustc's lexer and a plain scan part: a shebang that looks like a comment's start, a suffixed string literal
tgfresh; { printf '#!/*\n'; cat "$tga"; printf 'fn b() { assume(false); }\n// */\n'; } > "$tmp/tg/a.new"; mv "$tmp/tg/a.new" "$tga"
expect_fail "textgate: code after a #!/* first line" "a.rs:1: not lexed (a shebang" tg
tgfresh; printf 'm!(""r#"" { assume(false) } ""#);\n' >> "$tga"
expect_fail "textgate: a string literal with a suffix" "a.rs:2: not lexed" tg
# mem-ask-sites, docs/rca/2026-12-25-a-push-that-grows.md: a place that asks the allocator outside byteq's constructors
for l in 'fn b() { let v = vec![0u8; 9]; }' 'fn b(v: &mut Vec<u8>) { v.push(1); }' 'fn b() { let mut v = Vec::new(); v.push(1); }' \
    'fn b() { let v = Vec::<u8>::with_capacity(9); }' 'fn b() { let x = Box::new(1u8); }' 'fn b(s: &[u8]) { let v = slice_to_vec(s); }' \
    'fn b(v: &mut Vec<u8>) { v.reserve(9); }' 'fn b() { let c: CapVec<u8> = CapVec::new(9); }'; do
  tgfresh; printf '%s\n' "$l" >> "$tga"
  expect_fail "textgate: memory asked for past byteq, $l" "tools/textgate-pins.txt is not what crates/*/src/ holds" tg
done
tgfresh; printf 'fn b(c: &mut CapVec<u8>, d: CapVec<u8>) { let v: Vec<u8> = Vec::new(); let e = CapVec::new(0); c.push(1); }\n' >> "$tga"
expect_pass "textgate: an empty buffer, and a push on a CapVec" tg
asks=$(sed -n 's/^pub const MAX_ASKS: usize = \([0-9]*\);$/\1/p' "$root/crates/textgate/src/asks.rs")
tgfresh; for ((i = 0; i <= asks; i++)); do printf 'fn b%s() { let x = Box::new(1u8); }\n' "$i"; done >> "$tga"
"$root/scripts/textgate.sh" --pins "$tmp/tg" > /dev/null || die "textgate demo: --pins failed"
expect_fail "textgate: one place more than MAX_ASKS, each pinned" "more than MAX_ASKS" tg
# aud-s2: a module kept only as a macro's or an attribute's tokens (its pin line would stay)
for l in 'const _: \&str = stringify!(pub mod a;);' 'const _: \&str = stringify!{pub mod a;};' 'macro_rules! m { () => { pub mod a; } }' \
    '#[rustfmt::x(pub mod a;)] const X: u8 = 0;' 'x::verus! { pub mod a; }'; do
  tgfresh; sed -i "s/^pub mod a;\$/$l/" "$tmp/tg/crates/quic/src/lib.rs"
  expect_fail "textgate: a dropped module, $l" "lib.rs:2: \`mod\` inside a macro call" tg
done
tgfresh; sed -i 's/^pub mod a;$/verus! { pub mod a; }/' "$tmp/tg/crates/quic/src/lib.rs"
expect_pass "textgate: a mod inside verus! declares its module" tg
# aud-s2: a pub mod removed, commented out or put behind a cfg, a cfg on an item, a module read from another file
for l in 's/^pub mod a;$//' 's/^pub mod a;$/\/\/ pub mod a;/' 's/^pub mod a;$/#[cfg(any())]\npub mod a;/' \
    's/^pub const/#[cfg(test)]\npub const/' 's/^pub mod a;$/#[path = "b.rs"]\npub mod a;/' 's/^pub mod a;$/include!("a.rs");/'; do
  tgfresh; sed -i "$l" "$tmp/tg/crates/quic/src/lib.rs"
  expect_fail "textgate: module set, $l" "tools/textgate-pins.txt is not what crates/*/src/ holds" tg
done
# C17: a derived Debug that ships, and a test-support one that no pin line shows
tgfresh; printf '#[derive(Clone, Debug)]\npub struct K { k: [u8; 16] }\n' >> "$tga"
expect_fail "textgate: a shipped derive(Debug) in quic" "\`Debug\` derived in a shipped build" tg
tgfresh; printf '#[cfg_attr(all(), derive(Debug))]\npub struct K { k: [u8; 16] }\n' >> "$tga"
expect_fail "textgate: derive(Debug) behind a cfg_attr other than test-support" "\`Debug\` derived in a shipped build" tg
tgfresh; printf '#[cfg_attr(feature = "test-support", derive(Debug))]\npub struct K { k: [u8; 16] }\n' >> "$tga"
expect_fail "textgate: a test-support derive(Debug) not pinned" "tools/textgate-pins.txt is not what crates/*/src/ holds" tg
# C9: crates/os is not verified, so it may name no fn of shell or loader that has a requires (by method, path, `<S>::`, import or
# value) and implement no trait there that owes anything. A `;` in an array type or an assert's own `requires` ends or adds nothing.
tgo=$tmp/tg/crates/os/src/main.rs
tgofresh() {
  tgfresh; mkdir -p "$tmp/tg/crates/os/src" "$tmp/tg/crates/shell/src"
  cat > "$tmp/tg/crates/shell/src/lib.rs" <<'RS'
verus! {
pub trait Io { fn clock(&mut self) -> u64; fn wake(&mut self); }
pub trait Units { spec fn wf(&self) -> bool; fn tick(&mut self) ensures self.wf(); }
impl S {
    pub fn boot(a: [u8; 4]) -> (r: S) ensures r.n == 0, { assert(x) by (nonlinear_arith) requires y; S { n: 0 } }
    pub fn step(&mut self, a: [u8; 4], n: u64) -> (r: [u8; 2]) requires n < 9, { }
}
}
RS
  cat > "$tgo" <<'RS'
use shell::{Io, Units, S};
struct O;
impl Io for O { fn clock(&mut self) -> u64 { 0 } fn wake(&mut self) { } }
fn run<U: Units>(u: U) { }
fn main() { let mut s = S::boot([0; 4]); } // s.step(1)
RS
  git -C "$tmp/tg" add -A; "$root/scripts/textgate.sh" --pins "$tmp/tg" > /dev/null || die "textgate demo: --pins failed"
}
tgofresh
expect_pass "textgate: an adapter that calls a fn without a requires and implements a trait without a contract" tg
for l in 'fn g(s: S) { s.step([0; 4], 10); }' 'fn g(s: S) { S::step(s, [0; 4], 10); }' 'fn g(s: S) { <S>::r#step(s, [0; 4], 10); }' \
    'fn g() { h(S::step); }' 'use shell::step as other;'; do
  tgofresh; printf '%s\n' "$l" >> "$tgo"
  expect_fail "textgate: the adapter names a fn with a requires, $l" "nothing would check the contract of \`fn step\` here" tg
done
for l in 'impl Units for O { fn tick(&mut self) { } }' "impl<'a> shell::Units for O { }" 'use shell::Units as V;'; do
  tgofresh; printf '%s\n' "$l" >> "$tgo"
  expect_fail "textgate: the adapter implements a trait with a contract, $l" "nothing would check the contract of \`trait Units\` here" tg
done
# shellcheck disable=SC2016 # $n is the macro's own
for l in '#[verus_spec(r => requires n > 1)] fn f(n: u8) { }' 'macro_rules! d { ($n:ident) => { fn $n(a: u8) requires a > 1 { } } }'; do
  tgofresh; printf '%s\n' "$l" >> "$tmp/tg/crates/shell/src/lib.rs"
  expect_fail "textgate: a contract the scan cannot read, $l" "a contract crates/os must meet may hide here" tg
done
tgofresh; printf 'verus! { pub fn wide(n: u8) -> Foo<u8, {3}> requires n > 1, { } }\n' >> "$tmp/tg/crates/shell/src/lib.rs"; printf 'fn g() { shell::wide(0); }\n' >> "$tgo"
expect_fail "textgate: a requires after a const argument" "nothing would check the contract of \`fn wide\` here" tg
tgofresh; sed -i 's/fn clock(&mut self) -> u64;/fn clock(\&mut self) -> (r: u64) ensures r > 0;/' "$tmp/tg/crates/shell/src/lib.rs"
expect_fail "textgate: an ensures given to a trait the adapter implements" "nothing would check the contract of \`trait Io\` here" tg
# stub-gate (rule 8, docs/rca/2026-12-09-placeholder-vacuous-guarantee.md): a marked placeholder body is listed off main
# and fails on main or under --strict (verify.sh); a malformed marker fails in every mode. The marked files are made
# here at run time, so no tracked file under crates/ carries a marker.
stg() { "$root/scripts/stub-gate.sh" "$@" "$tmp/stg"; }
rm -rf "$tmp/stg"; mkdir -p "$tmp/stg/crates/d/src" "$tmp/stg/docs"; git -C "$tmp/stg" init -q -b main
printf '#id\towner\tstatus\tevidence\tsource\ttext\nsc-demo\tsc\topen\t-\t-\ta demo row\nsc-shut\tsc\tclosed\t-\t-\ta closed row\n' > "$tmp/stg/docs/carryovers.tsv"
printf 'pub fn f() -> u64 {\n    1\n}\n' > "$tmp/stg/crates/d/src/lib.rs"
git -C "$tmp/stg" add -A; gitc stg commit -qm base
expect_pass "stub-gate: no marker, on main" stg
gitc stg checkout -qb phase
printf '// SC-STUB: sc-demo\npub fn f() -> u64 {\n    0\n}\n' > "$tmp/stg/crates/d/src/lib.rs"; gitc stg commit -qam stub
expect_pass "stub-gate: a marked placeholder on a phase branch (listed as a warning)" stg
expect_fail "stub-gate: the same under --strict (verify.sh)" "main and verify.sh carry none" stg --strict
gitc stg checkout -q main; gitc stg merge -q --ff-only phase
expect_fail "stub-gate: the same on main" "main and verify.sh carry none" stg
gitc stg checkout -qb phase2
printf '// SC-STUB: sc-shut\npub fn f() -> u64 {\n    0\n}\n' > "$tmp/stg/crates/d/src/lib.rs"; gitc stg commit -qam closed
expect_fail "stub-gate: a marker citing a closed row" "sc-shut is no open row" stg
printf '// SC-STUB: sc-demo\n\npub fn f() -> u64 {\n    0\n}\n' > "$tmp/stg/crates/d/src/lib.rs"; gitc stg commit -qam gap
expect_fail "stub-gate: a marker not on the line before its fn" "the next line is no fn" stg
printf '// SC-STUB sc-demo\npub fn f() -> u64 {\n    0\n}\n' > "$tmp/stg/crates/d/src/lib.rs"; gitc stg commit -qam typo
expect_fail "stub-gate: a malformed marker (no colon)" "not \`// SC-STUB: <carryover id>\`" stg
# proof-callers (C30, docs/rca/2026-12-08-lemma-stale-premise.md): a proof fn no one calls fails unless listed with a
# reason (H34F6: lemma_pend_poll's premise went unsatisfiable while it had no caller).
pck() { python3 -I "$root/tools/proof_callers.py" "$tmp/pc"; }
rm -rf "$tmp/pc"; mkdir -p "$tmp/pc/crates/d/src" "$tmp/pc/tools"
printf 'proof fn lemma_a() requires true {}\nproof fn lemma_b() { lemma_a(); }\nproof fn lemma_x_rejects() {}\n' > "$tmp/pc/crates/d/src/lib.rs"
printf '# demo\nd::lemma_b\tthe demo top\n' > "$tmp/pc/tools/proof-uncalled.txt"
expect_pass "proof-callers: every uncalled proof fn listed (a _rejects witness exempt)" pck
printf 'proof fn lemma_a() requires true {}\nproof fn lemma_b() { /* lemma_a(); */ }\nproof fn lemma_x_rejects() {}\n' > "$tmp/pc/crates/d/src/lib.rs"
expect_fail "proof-callers: a lemma whose only call is commented out" "d::lemma_a: a proof fn with no caller" pck
printf 'proof fn lemma_a() requires true {}\nproof fn lemma_b() { lemma_a(); }\nproof fn lemma_c() { lemma_b(); }\n' > "$tmp/pc/crates/d/src/lib.rs"
expect_fail "proof-callers: a listed lemma that has a caller now" "d::lemma_b has a caller now" pck
# exec-callers (C9, docs/rca/2026-12-22-burst-never-reset.md): an API step called only by its own impl fails unless listed
# (RecoveryApi::burst_reset: proved, owed by the connection, called by nothing).
eck() { python3 -I "$root/tools/exec_callers.py" "$tmp/ec"; }
mkdir -p "$tmp/ec/crates/d/src" "$tmp/ec/tools"
printf '# demo\n' > "$tmp/ec/tools/exec-uncalled.txt"
printf 'pub trait Rec {\n    fn reset(&mut self);\n}\nimpl Rec for R {\n    fn reset(&mut self) { self.reset_b() }\n}\nfn on_datagram(r: &mut R) { r.reset(); }\n' > "$tmp/ec/crates/d/src/lib.rs"
expect_pass "exec-callers: every exec trait method has a caller" eck
printf 'pub trait Rec {\n    fn reset(&mut self);\n}\nimpl Rec for R {\n    fn reset(&mut self) { self.reset_b() }\n}\nfn on_datagram(r: &mut R) { /* r.reset(); */ }\n' > "$tmp/ec/crates/d/src/lib.rs"
expect_fail "exec-callers: a step only its own impl names" "d::Rec::reset" eck
# ask-sites (row mem-ask-sites): a buffer made and not reported, in a fn whose ensures speaks of the bytes, fails (frags' fill_b proved
# that its bytes stay within its units and counted none).
asc() { python3 -I "$root/tools/ask_sites.py" "$tmp/as"; }
asf() { cat > "$tmp/as/crates/d/src/lib.rs"; }
mkdir -p "$tmp/as/crates/d/src"
asf <<'RS'
fn quiet() -> Vec<u8> { vec![0; 9] }
fn a_b(n: usize, Tracked(bud): Tracked<&mut Budget>)
    ensures owed(*final(bud), 1) <= owed(*old(bud), 1),
{
    let v = vec![0u8; n];
    proof { Budget::ask_slots(bud, *old(bud), n as nat, 1); }
    let w = quiet();
    let x = quiet();
    proof { Budget::ask(bud, 2 * 9); let g = x@.push(1); }
}
fn silent(Tracked(bud): Tracked<&mut Budget>) { let v = vec![0u8; 7]; }
RS
expect_pass "ask-sites: every buffer of a fn with a clause reported" asc
asf <<'RS'
fn a_b(n: usize, Tracked(bud): Tracked<&mut Budget>)
    ensures owed(*final(bud), 1) <= owed(*old(bud), 1),
{
    let v = vec![0u8; n]; // Budget::ask(bud, 1)
}
RS
expect_fail "ask-sites: a buffer not reported" "d::a_b may allocate (std) and reports no bytes" asc
asf <<'RS'
fn deep() -> Vec<u8> { vec![1] }
fn quiet() -> Vec<u8> { deep() }
fn a_b(Tracked(bud): Tracked<&mut Budget>)
    ensures final(bud).asked() == old(bud).asked(),
{
    let w = quiet();
}
RS
expect_fail "ask-sites: a buffer made two calls down" "d::a_b may allocate (d::quiet) and reports no bytes" asc
asf <<'RS'
fn a_b(n: usize, Tracked(bud): Tracked<&mut Budget>)
    ensures owed(*final(bud), 1) <= owed(*old(bud), 1),
{
    let v = vec![0u8; n];
    let w = vec![0u8; n];
    proof { Budget::ask_slots(bud, *old(bud), n as nat, 1); }
}
RS
expect_fail "ask-sites: two buffers and one report" "reports no bytes" asc
asf <<'RS'
fn a_b(n: usize, Tracked(bud): Tracked<&mut Budget>)
    ensures owed(*final(bud), 1) <= owed(*old(bud), 1), ({ let g = n; g == n }),
{
    let v = quiet(n);
}
fn quiet(n: usize) -> Vec<u8>
    requires n matches 1 || ({ n > 1 }),
{
    vec![0u8; n]
}
pub const LEN: usize = 16;
RS
expect_fail "ask-sites: a buffer in a fn that a const follows" "d::a_b may allocate (d::quiet) and reports no bytes" asc
asf <<'RS'
fn a_b(n: usize, Tracked(bud): Tracked<&mut Budget>)
    ensures
        n == if n > 1 { n } else { n },
        final(bud).asked() <= old(bud).asked(),
{
    let v = vec![0u8; n];
}
RS
expect_fail "ask-sites: a buffer in a fn whose ensures has an if and else" "d::a_b may allocate (std) and reports no bytes" asc
asf <<'RS'
fn copy_in(s: &[u8], Tracked(rm): Tracked<Room>) -> Vec<u8> { slice_to_vec(s) }
fn a_b(s: &[u8], Tracked(bud): Tracked<&mut Budget>)
    ensures owed(*final(bud), 1) <= owed(*old(bud), 1),
{
    let v = copy_in(s, Tracked(bud.room(9)));
}
RS
expect_pass "ask-sites: a constructor that takes a Room" asc
asf <<'RS'
fn copy_in(s: &[u8], Tracked(rm): Tracked<Room>) -> Vec<u8> { let v = slice_to_vec(s); slice_to_vec(s) }
fn a_b(Tracked(bud): Tracked<&mut Budget>)
    ensures final(bud).asked() == old(bud).asked(),
{
}
RS
expect_fail "ask-sites: two buffers and one Room" "takes one Room and may allocate 2 times" asc
asf <<'RS'
fn a() {}
RS
expect_fail "ask-sites: no fn with a clause" "no fn whose ensures names the bytes asked" asc
# A call is resolved to its definition (tools/rust_names.py, docs/rca/2026-12-22-callers-bare-names.md): each case below
# passed while the gate matched bare names, or is a way of naming a fn that must still count.
pcf() { cat > "$tmp/pc/crates/d/src/lib.rs"; }
printf 'd::top\tthe demo top\n' > "$tmp/pc/tools/proof-uncalled.txt"
pcf <<'RS'
mod a { pub proof fn lemma_x() {} }
mod b { pub proof fn lemma_x() {} }
proof fn top() { a::lemma_x(); }
RS
expect_fail "proof-callers: an uncalled lemma whose name another module's called lemma has" "d::b::lemma_x: a proof fn with no caller" pck
printf 'd::top\tthe demo top\nd::lemma_x\twhy\n' > "$tmp/pc/tools/proof-uncalled.txt"
expect_fail "proof-callers: a listed key that names two lemmas" "d::lemma_x names 2 proof fns" pck
printf 'd::top\tthe demo top\nd::b::lemma_x\twhy\n' > "$tmp/pc/tools/proof-uncalled.txt"
expect_pass "proof-callers: the uncalled one of two listed by its path" pck
printf 'd::top\tthe demo top\n' > "$tmp/pc/tools/proof-uncalled.txt"
pcf <<'RS'
mod a { pub proof fn lemma_x() {} pub mod n { pub proof fn lemma_y() {} proof fn lemma_z() {} pub proof fn t() { lemma_z(); } } }
mod b { pub use crate::a::lemma_x as lemma_r; pub proof fn lemma_z() {} }
trait T { spec fn wf(&self) -> bool; proof fn lemma_t(&self) requires self.wf(); proof fn lemma_s() {} }
struct S { r: R }
struct R { x: u8 }
impl R { proof fn lemma_m(&self) {} proof fn lemma_w() {} }
impl S {
    proof fn lemma_m(&self) { let c = '"'; self.r.lemma_m(); R::lemma_w(); Self::lemma_w(); }
    proof fn lemma_w() { }
}
impl T for S { spec fn wf(&self) -> bool { true } proof fn lemma_t(&self) {} }
proof fn gen<X: T>(x: X) { x.lemma_t(); X::lemma_s(); }
spec fn f(n: nat) -> nat decreases n via lemma_via { n }
#[via_fn] proof fn lemma_via(n: nat) {}
proof fn top(s: S) {
    use crate::a::n::*;
    b::lemma_r(); { use crate::b::*; lemma_z(); }
    lemma_y::<>(); t(); <S>::lemma_m(&s); gen::<S>(s); f(1);
}
RS
expect_pass "proof-callers: globs, renames, Self, type paths, fields, trait bounds and via name their callee" pck
pcf <<'RS'
struct A { x: u8 }
struct B { x: u8 }
impl A { proof fn lemma_m(&self) {} }
impl B { proof fn lemma_m(&self) {} }
proof fn top() { let v = mk(); v.lemma_m(); }
RS
expect_fail "proof-callers: a method call on a receiver of no written type, two candidates" "1 calls may mean it but the text does not settle" pck
pcf <<'RS'
macro_rules! drop_it { ($($t:tt)*) => {}; }
proof fn lemma_x() {}
proof fn top() { drop_it! { lemma_x(); } }
RS
# shellcheck disable=SC2016 # backticks are the gate's own message
expect_fail "proof-callers: a call written only inside another macro's arguments" 'inside `drop_it!`' pck
pcf <<'RS'
mod a { pub proof fn lemma_x() {} }
use a::lemma_x;
proof fn top() { }
RS
expect_fail "proof-callers: a lemma imported and never called" "d::lemma_x: a proof fn with no caller" pck
pcf <<'RS'
proof fn lemma_x(n: nat) decreases n { if n > 0 { lemma_x((n - 1) as nat); } }
proof fn top() { }
RS
expect_fail "proof-callers: a lemma only its own recursion calls" "d::lemma_x: a proof fn with no caller" pck
pcf <<'RS'
proof fn lemma_x() {}
proof fn top() { use vstd::seq_lib::*; lemma_x(); }
RS
expect_fail "proof-callers: a name an inner outside glob may shadow" "an inner import from outside the workspace may give it" pck
# Reached from a root, not only called (docs/rca/2026-12-22-callers-cycles.md): each closed group below has a caller for every
# member and passed the gate until 2026-12-22.
pcf <<'RS'
proof fn lemma_a(n: nat) decreases n { if n > 0 { lemma_b((n - 1) as nat); } }
proof fn lemma_b(n: nat) decreases n { if n > 0 { lemma_a((n - 1) as nat); } }
proof fn top() { }
RS
expect_fail "proof-callers: a cycle of two nothing else calls" "2 proof fns that only each other call, so nothing uses them (call one where its statement is needed, or delete them): d::lemma_a, d::lemma_b" pck
pcf <<'RS'
proof fn lemma_a(n: nat) decreases n { if n > 0 { lemma_b((n - 1) as nat); lemma_leaf(); } }
proof fn lemma_b(n: nat) decreases n { if n > 0 { lemma_c((n - 1) as nat); } }
proof fn lemma_c(n: nat) decreases n { if n > 0 { lemma_a((n - 1) as nat); } }
proof fn lemma_leaf() { }
proof fn top() { }
RS
expect_fail "proof-callers: a cycle of three, and the lemma only it calls" "4 proof fns that only each other call, so nothing uses them (call one where its statement is needed, or delete them): d::lemma_a, d::lemma_b, d::lemma_c, d::lemma_leaf" pck
sed -i 's/^proof fn top() { }/proof fn top() { lemma_b(1); }/' "$tmp/pc/crates/d/src/lib.rs"
expect_pass "proof-callers: the same cycle, called from a listed proof" pck
sed -i 's/^proof fn top() .*/proof fn top() { }\nfn step() { proof { lemma_c(1); } }/' "$tmp/pc/crates/d/src/lib.rs"
expect_pass "proof-callers: the same cycle, called from an exec fn (no main: every exec fn ships)" pck
sed -i 's/^fn step() .*//' "$tmp/pc/crates/d/src/lib.rs"
# shellcheck disable=SC2016 # backticks are the document's own
printf 'What `d::lemma_a` proves.\n' > "$tmp/pc/TRUSTED.md"
expect_pass "proof-callers: the same cycle, cited in TRUSTED.md" pck
: > "$tmp/pc/TRUSTED.md"
mkdir -p "$tmp/pc/docs"; printf 'x\t1\topen\tfn:lemma_a\ts\tt\n' > "$tmp/pc/docs/carryovers.tsv"
expect_fail "proof-callers: the same cycle, named by an open carryover only" "4 proof fns that only each other call" pck
printf 'x\t1\tclosed\tfn:lemma_a\ts\tt\n' > "$tmp/pc/docs/carryovers.tsv"
expect_pass "proof-callers: the same cycle, the evidence of a closed carryover" pck
: > "$tmp/pc/docs/carryovers.tsv"; printf '| 1 | t | 1 | y | 2 | n | proved:x,lemma_b |\n' > "$tmp/pc/docs/requirements.md"
expect_pass "proof-callers: the same cycle, proved: evidence of a requirement" pck
: > "$tmp/pc/docs/requirements.md"
# With a main, an exec fn no main reaches is no root: what it alone uses fails unless named in tools/proof-unshipped.txt.
mkdir -p "$tmp/pc/crates/o/src"; printf 'fn main() { d::step(); }\n' > "$tmp/pc/crates/o/src/main.rs"
pcf <<'RS'
proof fn lemma_a() { }
proof fn lemma_v() { }
proof fn top() { }
fn used_as_value(x: u8) -> u8 { proof { lemma_v(); } x }
pub fn step() { each(used_as_value); }
pub fn each(f: fn(u8) -> u8) { }
pub fn twin() { proof { lemma_a(); } }
RS
expect_fail "proof-callers: a lemma only an exec fn no main reaches uses" "d::lemma_a: only exec fns that do not ship use it (d::twin)" pck
printf 'd::lemma_a\n' > "$tmp/pc/tools/proof-unshipped.txt"
expect_pass "proof-callers: the same lemma, named as open" pck
sed -i 's/{ each(used_as_value); }/{ each(used_as_value); twin(); }/' "$tmp/pc/crates/d/src/lib.rs"
cp -r "$tmp/pc" "$tmp/pcm"; over=$(($(sed -n 's/^MAX_UNSHIPPED = \([0-9]*\).*/\1/p' "$root/tools/proof_callers.py") + 1))
{ printf 'proof fn top() { }\npub fn step() { }\n'; seq -f 'proof fn l%g() { }' "$over"; echo 'pub fn twin() { proof {'; seq -f 'l%g();' "$over"; echo '} }'; } > "$tmp/pcm/crates/d/src/lib.rs"
seq -f 'd::l%g' "$over" > "$tmp/pcm/tools/proof-unshipped.txt"
expect_fail "proof-callers: one lemma more named as open than the cap" "proof-callers: tools/proof-unshipped.txt has $over lines, more than MAX_UNSHIPPED" python3 -I "$root/tools/proof_callers.py" "$tmp/pcm"
expect_fail "proof-callers: a lemma named as open that ships now" "d::lemma_a no longer hangs on unshipped exec fns alone" pck
# A requirement's `proved:` names an exec fn that ships, or one listed in tools/proved-unshipped.txt.
cp -r "$tmp/pc" "$tmp/pcp"; pckp() { python3 -I "$root/tools/proof_callers.py" "$tmp/pcp"; }
: > "$tmp/pcp/tools/proof-unshipped.txt"
printf 'proof fn top() { }\npub trait T { fn viat(&self); }\npub struct U;\nimpl T for U { fn viat(&self) { } }\npub fn step() { let u = U; u.viat(); }\npub fn twin() { }\n' > "$tmp/pcp/crates/d/src/lib.rs"
printf '| 1 | t | 1 | y | 2 | n | proved:step,T::viat |\n' > "$tmp/pcp/docs/requirements.md"
expect_pass "proof-callers: proved: names a fn that ships and a trait's fn whose impl does" pckp
printf '| 1 | t | 1 | y | 2 | n | proved:step,twin |\n' > "$tmp/pcp/docs/requirements.md"
expect_fail "proof-callers: proved: names an exec fn no main reaches" "docs/requirements.md:1: proved:twin is an exec fn that does not ship" pckp
printf 'twin\n' > "$tmp/pcp/tools/proved-unshipped.txt"
expect_pass "proof-callers: the same fn, listed as open" pckp
printf '| 1 | t | 1 | y | 2 | n | proved:step |\n' > "$tmp/pcp/docs/requirements.md"
expect_fail "proof-callers: a listed fn no row cites" "no row cites twin as an unshipped fn any more" pckp
printf 'proof fn top() {}\n' > "$tmp/pc/crates/d/src/lib.rs"; printf 'proof fn lemma_x() {}\n' > "$tmp/pc/crates/d/src/dead.rs"
expect_fail "proof-callers: a file no mod reaches" "no \`mod\` reaches this file" pck
gaccept() { "$tmp/$1/scripts/acceptance.sh"; }
gitrepo g1
gitc g1 checkout -qb feat
echo "demo::extra" >> "$tmp/g1/tools/acceptance-baseline.txt"
gitc g1 commit -qam grow
expect_fail "acceptance.sh git: branch appends a baseline line" "not in the merge-base baseline" gaccept g1
gitrepo g2
echo "demo::extra" >> "$tmp/g2/tools/acceptance-baseline.txt"
gitc g2 commit -qam grow
expect_fail "acceptance.sh git: main appends a baseline line (walk)" "ratchet-walk: tools/acceptance-baseline.txt: HEAD is outside the floor" gaccept g2
gitrepo g3
gitc g3 branch -m main trunk
expect_fail "acceptance.sh git: no main" "cannot resolve the merge-base" gaccept g3
gitrepo g4
gitc g4 checkout -qb feat
touch "$tmp/g4/x"; gitc g4 add x; gitc g4 commit -qm noop
expect_pass "acceptance.sh git: unchanged baseline on a branch" gaccept g4

# gates-wired (RCA docs/rca/2026-12-03-gate-unwired.md): a copy of scripts/ and tools/ passes; a new gate script that
# quick.sh and verify.sh do not run, a listed script that they do run, a listed path that is gone, and a line without a
# reason each fail.
gwfresh() { rm -rf "${tmp:?}/gw"; mkdir -p "$tmp/gw"; cp -r "$root/scripts" "$root/tools" "$tmp/gw/"; }
gw() { python3 -I "$root/tools/gates_wired.py" "$tmp/gw"; }
gwfresh
expect_pass "gates-wired: an unchanged copy" gw
gwo=orph; gwo=${gwo}an-gate.sh  # built here, so this file (copied with scripts/) does not name it
gwfresh; printf '#!/bin/sh\necho a gate nobody runs\n' > "$tmp/gw/scripts/$gwo"
expect_fail "gates-wired: a gate script run by neither quick.sh nor verify.sh" "scripts/$gwo is run by neither quick.sh nor verify.sh" gw
gwfresh; printf 'scripts/textgate.sh\tclaimed not a gate\n' >> "$tmp/gw/tools/gates-unwired.txt"
expect_fail "gates-wired: a listed script that quick.sh runs" "lists scripts/textgate.sh, which quick.sh or verify.sh runs" gw
gwfresh; printf 'tools/no_such.py\tgone\n' >> "$tmp/gw/tools/gates-unwired.txt"
expect_fail "gates-wired: a listed path that does not exist" "lists tools/no_such.py, which does not exist" gw
gwfresh; printf 'tools/extra.py\n' >> "$tmp/gw/tools/gates-unwired.txt"; : > "$tmp/gw/tools/extra.py"
expect_fail "gates-wired: a line without a reason" "not \`PATH<TAB>what it is" gw
gwfresh; sed -i '/gates-wired/d' "$tmp/gw/scripts/quick.sh" "$tmp/gw/scripts/verify.sh"
gwl=gates-wired; expect_fail "gates-wired: the lint itself unwired" "scripts/$gwl.sh is run by neither" gw

# cost-charge gate (scripts/cost-charge.sh, 9b1 D6a), on copies of the real avl.rs, frags.rs, ranges.rs, send_stream.rs
# (9b2 Task 8a: copied, so the gate's file list fails closed on neither), ring.rs (9b2 Task 9) and every byteq src/*.rs
# (byteq's fns taking the Budget are skipped since 9b4 Task 6a, their cost equalities are Verus's but a budget-less callee
# or loop they reach is not, carryover sc-budget-unticked; every other byteq fn is checked, 9b4 review I1):
# fill's while without its `work` invariant line (named by its line), a recursive exec fn returning no
# Ghost<nat>, fill's ensures not reading its cost, fill's charge deleted or made `+ 0`, take_run's in-loop charge deleted, open_up dropping gather's
# cost, merge binding rebuild's cost as a plain name, a quic fn dropping the cost of byteq's CapVec::push_slice on a
# receiver other than self (9b2 ruling 1; byteq's cost fns stay callees of the unconverted quic files, 9b4 Task 6a), a
# fn named insert in another impl of frags.rs asserting insert_w's cost (keyed by impl path), a byteq file with a fn and
# no verus! block (byteq's src/ is listed, not named), a new byteq file with an uncharged while, and a byteq fn taking
# the Budget with the same while (skipped), a
# `loop` and a `for`, a missing file; FD-7's template lane (T17A): a quic fn taking the Budget skipped like byteq's, and
# avl's split_b calling the unbudgeted `join` (its ghost cost unticked); 9b2 fix round 1 (I6), each passed by the tool before it, which read neither
# crypto_stream.rs nor the per-fn files (conn/, and quictls's server/ until the cutover moved these onto conn/close.rs's
# discard): crypto_stream.rs's retire dropping join2's cost, discard's retire cost stubbed to 0 behind `let _ =` (the
# call kept), discard's returned cost stubbed to `Ghost(0)`, crypto_drop dropping a retire's cost; fix round
# 2, each passed by 58b6149's tool: retire returning a literal `Ghost(1)`, `work = 0;` in discard's proof block, a second
# `let ghost mut work` in discard, a stale LITERAL_OK entry (bal's arm no longer literal); 9b2 Task 10d, each passed by
# the tool before it (which allowed validate_hs_path's drop and did not read pipeline.rs): validate_hs_path dropping
# discard's cost as a statement, refeed_one_rtt dropping on_datagram's cost (pipeline.rs, a per-fn file now), a stale
# not-a-cost exemption (transmit's `out.clear()` gone), `pipeline::receive` imported as `receive_datagram` (the rename
# that hid its call from the gate); fix round 1: on_acked_stream dropping on_frame_acked's cost (streams.rs's cost fns
# are callees now), a not-a-cost exemption whose target fn returns a cost; the real tree passes.
expect_pass "cost-charge: the real tree" "$root/scripts/cost-charge.sh" "$root"
ccq=$tmp/cost/crates/quic/src
ccb=$tmp/cost/crates/byteq/src
cfresh() {
  rm -rf "${tmp:?}/cost"; mkdir -p "$ccq" "$ccb"
  mkdir -p "$ccq/frags"; cp "$root"/crates/quic/src/frags/*.rs "$ccq/frags/"; cp "$root/crates/quic/src/crypto_stream.rs" "$ccq/"
  mkdir -p "$ccq/conn"; cp "$root"/crates/quic/src/conn/*.rs "$ccq/conn/"
  cp "$root/crates/quic/src/pipeline.rs" "$root/crates/quic/src/recv_stream.rs" "$ccq/"
  mkdir -p "$ccq/streams"; cp "$root"/crates/quic/src/streams/*.rs "$ccq/streams/"
  cp "$root/crates/quic/src/ack_track.rs" "$root/crates/quic/src/cid.rs" "$ccq/"
  cp "$root/crates/quic/src/ranges.rs" "$root/crates/quic/src/send_stream.rs" "$root/crates/quic/src/ring.rs" "$ccq/"
  cp "$root"/crates/byteq/src/*.rs "$ccb/"
  # Every TWIN_OTHER exemption's target file too (the gate reads it), whatever directory it is in (RCA
  # docs/rca/2026-12-08-cost-demo-twin-target.md).
  local f tw
  tw=$(python3 -I -c 'import sys; sys.path.insert(0, sys.argv[1]); import cost_charge; print("\n".join(sorted({v[0] for v in cost_charge.TWIN_OTHER.values()})))' "$root/tools") || die "cost-charge demo: cannot read TWIN_OTHER"
  for f in $tw; do
    mkdir -p "$(dirname "$tmp/cost/$f")"; cp "$root/$f" "$tmp/cost/$f"
  done
}
cc() { "$root/scripts/cost-charge.sh" "$tmp/cost"; }
cfresh
expect_pass "cost-charge: an unchanged copy" cc
sed -i '/^            work == 1 + n + j,$/d' "$ccq/frags/insert.rs"
wl=$(grep -n '^    while j < n$' "$ccq/frags/insert.rs" | cut -d: -f1)
[ -n "$wl" ] || die "cost-charge demo: fill's while not found in the copy"
expect_fail "cost-charge: a while whose invariant lacks work" "crates/quic/src/frags/insert.rs:$wl: while without an invariant naming work" cc
cfresh
sed -i 's|^} // verus!$|fn depth<V>(t: \&Tree<V>) -> (r: u64)\n    decreases *t,\n{\n    match t {\n        None => 0,\n        Some(b) => depth(\&b.left),\n    }\n}\n\n} // verus!|' "$ccb/avl.rs"
expect_fail "cost-charge: a recursive exec fn without a Ghost<nat> return" "depth recurses but returns no named Ghost<nat> cost" cc
cfresh
sed -i 's/^        r\.2@ == 2 \* n + 1,$/        true,/' "$ccq/frags/insert.rs"
expect_fail "cost-charge: a loop whose ensures do not read its cost" "fill loops but its ensures do not read its cost r.2@" cc
# once <ERE> <file>: the demo's sed anchor is exactly one line of the copy.
once() { [ "$(grep -cE -- "$1" "$2")" = 1 ] || die "cost-charge demo: '$1' is not exactly one line of $2"; }
fw=$(grep -n '^    while j < n$' "$ccq/frags/insert.rs" | cut -d: -f1)
[ -n "$fw" ] || die "cost-charge demo: fill's while not found in the copy"
cfresh
once '^            work = work \+ 1;$' "$ccq/frags/insert.rs"
sed -i '/^            work = work + 1;$/d' "$ccq/frags/insert.rs"
expect_fail "cost-charge: fill's while without its charge (review I1)" "crates/quic/src/frags/insert.rs:$fw: while whose body does not charge work" cc
cfresh
sed -i 's/^            work = work + 1;$/            work = work + 0;/' "$ccq/frags/insert.rs"
expect_fail "cost-charge: fill's charge made + 0" "crates/quic/src/frags/insert.rs:$fw: while whose body does not charge work" cc
cfresh
once '^            work = work \+ cp \+ cw \+ c \+ 2;$' "$ccq/frags/take.rs"
sed -i '/^            work = work + cp + cw + c + 2;$/d' "$ccq/frags/take.rs"
expect_fail "cost-charge: take_run's in-loop charge deleted (review I1)" "take_run drops the cost cp binds from pop_min" cc
cfresh
once '^        work = work \+ c0 \+ c3;$' "$ccq/frags/insert.rs"
sed -i 's/^        work = work + c0 + c3;$/        work = work + c0;/' "$ccq/frags/insert.rs"
expect_fail "cost-charge: open_up drops gather's cost" "open_up drops the cost c3 binds from gather" cc
cfresh
once '^    let \(t2, Ghost\(_p\), Ghost\(c2\)\) = rebuild\(' "$ccq/frags/insert.rs"
sed -i 's/^    let (t2, Ghost(_p), Ghost(c2)) = rebuild(/    let (t2, Ghost(_p), c2) = rebuild(/' "$ccq/frags/insert.rs"
expect_fail "cost-charge: merge binds rebuild's cost as a plain name" "merge does not bind the cost rebuild returns as Ghost(x)" cc
cfresh
once '^} // verus!$' "$ccq/frags/insert.rs"
sed -i 's|^} // verus!$|fn fill_demo(q: \&mut byteq::capvec::CapVec<u8>, s: \&[u8])\n    requires\n        old(q).wf(),\n        old(q)@.len() + s@.len() <= old(q).cap(),\n{\n    q.push_slice(s);\n}\n\n} // verus!|' "$ccq/frags/insert.rs"
expect_fail "cost-charge: a quic receiver call drops byteq's CapVec::push_slice cost (9b2 ruling 1; 9b4 Task 6a)" "fill_demo drops the cost push_slice returns" cc
cfresh
once '^} // verus!$' "$ccq/frags/insert.rs"
sed -i 's|^} // verus!$|struct DemoW;\n\nimpl DemoW {\n    fn insert(f: \&mut Frags, lo: u64, off: u64, data: \&[u8])\n        requires\n            old(f).wf(),\n            off + data@.len() <= VARINT_MAX,\n    {\n        let Ghost(c) = f.insert_w(lo, off, data);\n        proof {\n            assert(c >= 0);\n        }\n    }\n}\n\n} // verus!|' "$ccq/frags/insert.rs"
expect_fail "cost-charge: an insert in another impl of frags.rs is no wrapper (keyed by impl path)" "DemoW::insert binds the cost insert_w returns but returns no Ghost<nat> cost and is not a public wrapper" cc
cfresh
printf 'pub fn outside_demo() -> u8 {\n    0\n}\n' > "$ccb/outside_demo.rs"
expect_fail "cost-charge: a byteq file with a fn and no verus! block" "crates/byteq/src/outside_demo.rs: no verus! block" cc
cfresh
printf 'use vstd::prelude::*;\n\nverus! {\n\nfn spin_demo(n: u64) {\n    let mut i: u64 = 0;\n    while i < n\n        invariant\n            i <= n,\n        decreases n - i,\n    {\n        i = i + 1;\n    }\n}\n\n} // verus!\n' > "$ccb/spin_demo.rs"
expect_fail "cost-charge: a new byteq file with an uncharged while (src/ listed, not named; only budgeted fns are skipped, 9b4 review I1)" "crates/byteq/src/spin_demo.rs:7: while without an invariant naming work" cc
cfresh
printf 'use vstd::prelude::*;\nuse crate::budget::Budget;\n\nverus! {\n\nfn spin_demo(n: u64, Tracked(b): Tracked<&mut Budget>) {\n    let mut i: u64 = 0;\n    while i < n\n        invariant\n            i <= n,\n        decreases n - i,\n    {\n        i = i + 1;\n    }\n}\n\n} // verus!\n' > "$ccb/spin_demo.rs"
expect_pass "cost-charge: a byteq fn taking the Budget is skipped (Verus checks its cost equality)" cc
cfresh
once '^    let mut v: CapVec<u8> = CapVec::new\(n as usize\);$' "$ccq/frags/insert.rs"
sed -i 's/^    let mut v: CapVec<u8> = CapVec::new(n as usize);$/&\n    loop { break; }/' "$ccq/frags/insert.rs"
expect_fail "cost-charge: a loop" "\`loop\` in fill: only \`while\` loops are checked" cc
cfresh
sed -i 's/^    let mut v: CapVec<u8> = CapVec::new(n as usize);$/&\n    for _x in 0..1u8 {}/' "$ccq/frags/insert.rs"
expect_fail "cost-charge: a for" "\`for\` in fill: only \`while\` loops are checked" cc
cfresh
rm "$ccq/ring.rs"
expect_fail "cost-charge: a missing file" "cannot read crates/quic/src/ring.rs" cc
cfresh
printf 'use vstd::prelude::*;\nuse byteq::budget::Budget;\n\nverus! {\n\nfn spin_demo(n: u64, Tracked(b): Tracked<&mut Budget>) {\n    let mut i: u64 = 0;\n    while i < n\n        invariant\n            i <= n,\n        decreases n - i,\n    {\n        i = i + 1;\n    }\n}\n\n} // verus!\n' >> "$ccq/ring.rs"
expect_pass "cost-charge: a quic fn taking the Budget is skipped too (FD-7 T17A)" cc
cfresh
once '^                let c = join_n\(None, n, r, Tracked\(bud\)\);$' "$ccb/avl.rs"
sed -i 's/^                let c = join_n(None, n, r, Tracked(bud));$/                let (c, _) = join(None, n.key, n.val, r);/' "$ccb/avl.rs"
expect_fail "cost-charge: a budgeted fn calls an unbudgeted cost fn, its ghost cost unticked (FD-7 T17A)" "split_b takes the Budget but calls the cost fn join" cc
cfresh
once '^                work = work \+ cj;$' "$ccq/crypto_stream.rs"
sed -i 's/^                work = work + cj;$/                assert(cj >= 0);/' "$ccq/crypto_stream.rs"
expect_fail "cost-charge: retire drops join2's cost (crypto_stream.rs, I6)" "CryptoStream::retire drops the cost cj binds from join2" cc
cfresh
# (CUTOVER: the I6 demos on the deleted quictls::server retargeted to conn/close.rs's discard; QC-6b deleted discard, so
# they target ring.rs's Ring::insert_bytes, a checked fn binding a callee's cost and returning Ghost(work))
once '^            let Ghost\(c\) = self\.alloc_slots\(\);$' "$ccq/ring.rs"
sed -i 's/^            let Ghost(c) = self\.alloc_slots();$/            let _ = self.alloc_slots();\n            let ghost c: nat = 0;/' "$ccq/ring.rs"
expect_fail "cost-charge: insert_bytes's alloc_slots cost dropped behind let _ (I6)" "Ring::insert_bytes does not bind the cost alloc_slots returns as Ghost(x)" cc
cfresh
rl=$(awk '/fn insert_bytes\(/ { f = 1 } f && /^        Ghost\(work\)$/ { print NR; exit }' "$ccq/ring.rs")
[ -n "$rl" ] || die "cost-charge demo: insert_bytes's returned cost not found in the copy"
sed -i "${rl}s/Ghost(work)/Ghost(0)/" "$ccq/ring.rs"
expect_fail "cost-charge: insert_bytes's cost returned as Ghost(0) (I6)" "crates/quic/src/ring.rs:$rl: Ring::insert_bytes builds the literal cost Ghost(0)" cc
cfresh
# (QC-6b: the Ghost-cost conn fns and pipeline's unbudgeted chain are deleted, so these demos target ring.rs's
# Ring::insert_bytes and pipeline.rs's transmit_b; refeed_one_rtt's and on_acked_stream's dropped-cost demos
# went with their class: no conn or pipeline fn calls a Ghost-cost fn now)
il=$(awk '/fn insert_bytes\(/ { f = 1 } f && /^                work = work \+ c;$/ { print NR; exit }' "$ccq/ring.rs")
[ -n "$il" ] || die "cost-charge demo: insert_bytes's alloc_slots charge not found in the copy"
sed -i "${il}s/work = work + c;/assert(c >= 0);/" "$ccq/ring.rs"
expect_fail "cost-charge: insert_bytes drops alloc_slots's bound cost (per-fn, I6)" "Ring::insert_bytes drops the cost c binds from alloc_slots" cc
cfresh
once '^            let Ghost\(c\) = self\.fill_page\(pos, nxt, off, data\);$' "$ccq/ring.rs"
sed -i 's/^            let Ghost(c) = self\.fill_page(pos, nxt, off, data);$/            self.fill_page(pos, nxt, off, data);\n            let ghost c: nat = 0;/' "$ccq/ring.rs"
expect_fail "cost-charge: insert_bytes drops fill_page's cost (Task 10d item 2)" "Ring::insert_bytes drops the cost fill_page returns" cc
cfresh
once '^    out\.clear\(\);  // std' "$ccq/pipeline.rs"
sed -i 's/^    out\.clear();  \/\/ std.*$/    out.truncate(0);/' "$ccq/pipeline.rs"
expect_fail "cost-charge: a stale not-a-cost exemption (Task 10d)" "not-a-cost exemption for clear in transmit_b matches no call" cc
cfresh
once '^use super::\*;$' "$ccq/conn/rx.rs"
sed -i 's/^use super::\*;$/&\nuse byteq::avl::join as join_any;/' "$ccq/conn/rx.rs"
expect_fail "cost-charge: a cost fn imported under another name (Task 10d: receive as receive_datagram)" "renames the cost fn join" cc
cfresh
# (QC-6b: the fail-closed demo of a not-a-cost exemption whose target returns a cost has no target left: NOT_COSTS
# keeps only std's Vec::clear; it returns when a file-targeted entry does)
# retire's return (9b2 Task 10d: on_fill and on_crypto_c return Ghost(work) too, so the line is found inside retire)
rtl=$(awk '/fn retire\(/ { f = 1 } f && /^        Ghost\(work\)$/ { print NR; exit }' "$ccq/crypto_stream.rs")
[ -n "$rtl" ] || die "cost-charge demo: retire's Ghost(work) not found in the copy"
sed -i "${rtl}s/^        Ghost(work)$/        Ghost(1)/" "$ccq/crypto_stream.rs"
expect_fail "cost-charge: retire returns a literal Ghost(1) (crypto_stream.rs, fix round 2)" "CryptoStream::retire builds the literal cost Ghost(1)" cc
cfresh
il=$(awk '/fn insert_bytes\(/ { f = 1 } f && /^                work = work \+ c;$/ { print NR; exit }' "$ccq/ring.rs")
[ -n "$il" ] || die "cost-charge demo: insert_bytes's first charge not found in the copy"
sed -i "${il}s/\$/\n                work = 0;/" "$ccq/ring.rs"
expect_fail "cost-charge: insert_bytes zeroes work in a proof block (per-fn, fix round 2)" "Ring::insert_bytes assigns work other than as" cc
cfresh
sed -i "${il}s/\$/\n            }\n            let ghost mut work: nat = 0;\n            proof {/" "$ccq/ring.rs"
expect_fail "cost-charge: insert_bytes rebinds work after its charges (fix round 2)" "Ring::insert_bytes binds work again" cc
cfresh
once '^        \(mk\(l, k, v, r\), Ghost\(1\)\)$' "$ccb/avl.rs"
sed -i 's/^        (mk(l, k, v, r), Ghost(1))$/        (mk(l, k, v, r), Ghost(1nat + 0))/' "$ccb/avl.rs"
expect_fail "cost-charge: a stale literal-return exemption (fix round 2)" "literal-return exemption for bal matches no literal cost" cc
cfresh
once '^                    let Ghost\(c4\) = free\(l3\);$' "$ccq/ranges.rs"
fl=$(grep -n '^                    let Ghost(c4) = free(l3);$' "$ccq/ranges.rs" | cut -d: -f1)
sed -i 's/^                    let Ghost(c4) = free(l3);$/                    free(l3);/; s/^                        work = work + c3 + c4;$/                        work = work + c3;/' "$ccq/ranges.rs"
expect_fail "cost-charge: add's left-neighbour detach drops free's cost (ranges.rs, 9b2 Task 8a)" "crates/quic/src/ranges.rs:$fl: RangeSet::take_left drops the cost free returns" cc
cfresh
# the first match: the old close_slots (its budgeted twin, later in the file, has the same loop head)
sl=$(grep -n '^        while c < n && self.slots\[c\].1 <= b$' "$ccq/send_stream.rs" | head -n 1 | cut -d: -f1)
[ -n "$sl" ] || die "cost-charge demo: close_slots' while not found in the copy"
# close_slots' first charge, the one inside that while (the first `work = work + 1;` after it)
cl=$(awk -v w="$sl" 'NR > w && /^                work = work \+ 1;$/ { print NR; exit }' "$ccq/send_stream.rs")
[ -n "$cl" ] || die "cost-charge demo: close_slots' charge not found in the copy"
sed -i "${cl}d" "$ccq/send_stream.rs"
expect_fail "cost-charge: close_slots' while without its charge (send_stream.rs, 9b2 Task 8a, D15)" "crates/quic/src/send_stream.rs:$sl: while whose body does not charge work" cc
cfresh
once '^            let Ghost\(c\) = self\.take_page\(pos, nxt, &mut out\);$' "$ccq/ring.rs"
tl=$(grep -n '^            let Ghost(c) = self.take_page(pos, nxt, &mut out);$' "$ccq/ring.rs" | cut -d: -f1)
# deliver's charge of take_page's cost, the first `work = work + c + 1;` after that call
cl=$(awk -v w="$tl" 'NR > w && /^                work = work \+ c \+ 1;$/ { print NR; exit }' "$ccq/ring.rs")
[ -n "$cl" ] || die "cost-charge demo: deliver's take_page charge not found in the copy"
sed -i "${cl}s/work = work + c + 1;/work = work + 1;/" "$ccq/ring.rs"
expect_fail "cost-charge: deliver drops take_page's cost (ring.rs, 9b2 Task 9, D11)" "crates/quic/src/ring.rs:$tl: Ring::deliver drops the cost c binds from take_page" cc

# The no-realloc claim (spec "The bound", TRUSTED.md's Vec row): fill's fresh piece made by CapVec::new(0) instead of
# CapVec::new(n) must fail crypto_ooo_cost_linear on reallocs (under Verus it fails push's precondition). A copy of the
# workspace in target/realloc-demo (stable path, mtimes kept and frags.rs touched, so only quic rebuilds), its own target
# dir; two debug builds and runs, about half a minute after the first.
rd=$root/target/realloc-demo
rm -rf "$rd/ws"
mkdir -p "$rd/ws"
(cd "$root" && tar -cf - --exclude=target Cargo.toml Cargo.lock rust-toolchain.toml crates) | tar -C "$rd/ws" -xf - || die "realloc demo: cannot copy the workspace"
# the last run left a patched quic build, older than frags/insert.rs's restored mtime: touch it so cargo rebuilds quic.
touch "$rd/ws/crates/quic/src/frags/insert.rs"
rdt() { env CARGO_TARGET_DIR="$rd/target" cargo test --offline --locked -q --manifest-path "$rd/ws/Cargo.toml" -p quic --test crypto_cost; }
expect_pass "crypto_cost: an unchanged workspace copy" rdt
once '^    let mut v: CapVec<u8> = CapVec::new\(n as usize\);$' "$rd/ws/crates/quic/src/frags/insert.rs"
sed -i 's/^    let mut v: CapVec<u8> = CapVec::new(n as usize);$/    let mut v: CapVec<u8> = CapVec::new(0);/' "$rd/ws/crates/quic/src/frags/insert.rs"
# Since scaffold Task 15's fixed-buffer CapVec a piece cannot grow: a too-small one refuses the push (Verus refuses it too).
expect_fail "crypto_cost: fill's pieces made too small (CapVec::new(0))" "index out of bounds" rdt

# rlimit gate (tools/rl.py --gate): a quic fn at 8,000,001; a FAIL row; empty and rowless logs; a missing log; two JSON objects.
pin=$root/tools/verus-pin.txt
rl() { python3 -I "$root/tools/rl.py" --gate quic --pin "$pin" --max 8000000 "$tmp/rl.json"; }
fresh rlimit; cp "$tmp/rlimit/quic.json" "$tmp/rl.json"
expect_pass "rlimit-gate" rl
sed -i 's/"rlimit": 8000000/"rlimit": 8000001/' "$tmp/rl.json"
expect_fail "rlimit-gate: fn at 8,000,001" "quic::conn::edge at 8000001 is above 8000000" rl
cp "$tmp/rlimit/quic.json" "$tmp/rl.json"; sed -i 's/"rlimit": 120000, "success": true/"rlimit": 120000, "success": false/' "$tmp/rl.json"
expect_fail "rlimit-gate: FAIL row" "FAIL row" rl
cp "$tmp/rlimit/quic.json" "$tmp/rl.json"; sed -i 's/"errors": 0/"errors": 1/' "$tmp/rl.json"
expect_fail "rlimit-gate: errors in the run" "run not clean" rl
: > "$tmp/rl.json"
expect_fail "rlimit-gate: empty log" "0 verification-results objects" rl
echo '{"verification-results": {"success": true}}' > "$tmp/rl.json"
expect_fail "rlimit-gate: truncated results object" "unreadable results" rl
sed 's/"function-breakdown": \[[^]]*\]/"function-breakdown": []/' "$tmp/rlimit/quic.json" > "$tmp/rl.json"
expect_fail "rlimit-gate: no rows" "no per-fn rows" rl
{ cat "$tmp/rlimit/quic.json"; sed 's/quic::conn/tls::conn/g; s/tls::conn::small", "rlimit": 120000/tls::big", "rlimit": 11000000/' "$tmp/rlimit/quic.json"; } > "$tmp/rl.json"
expect_pass "rlimit-gate: a dependency's fn above the cap (its own object) is not the gated crate's" rl
sed 's/quic::conn::small", "rlimit": 120000/core::option::Option::take", "rlimit": 11000000/' "$tmp/rlimit/quic.json" > "$tmp/rl.json"
expect_fail "rlimit-gate: a blanket impl's fn named after its type, in the gated crate's object" "core::option::Option::take at 11000000 is above 8000000" rl
sed 's/quic::conn/tls::conn/g' "$tmp/rlimit/quic.json" > "$tmp/rl.json"
expect_fail "rlimit-gate: no fns of the gated crate" "no rows for fns of quic" rl
rm -f "$tmp/rl.json"
expect_fail "rlimit-gate: missing log" "cannot read" rl
cat "$tmp/rlimit/quic.json" "$tmp/rlimit/quic.json" > "$tmp/rl.json"
expect_pass "rlimit-gate: two clean result objects (a dependency built in the run)" rl
{ cat "$tmp/rlimit/quic.json"; sed 's/"rlimit": 120000, "success": true/"rlimit": 120000, "success": false/' "$tmp/rlimit/quic.json"; } > "$tmp/rl.json"
expect_fail "rlimit-gate: FAIL row in the second object" "FAIL row" rl

# F5: the log must come from the pinned Verus and a whole-crate run; the pin file must exist and parse.
cp "$tmp/rlimit/quic.json" "$tmp/rl.json"; sed -i 's/"version": "0.2026.10.04.426d8b0"/"version": "0.2026.10.05.0000000"/' "$tmp/rl.json"
expect_fail "rlimit-gate: wrong Verus version" "verus.version is '0.2026.10.05.0000000'" rl
cp "$tmp/rlimit/quic.json" "$tmp/rl.json"; sed -i 's/"commit": "426d8b01/"commit": "000000001/' "$tmp/rl.json"
expect_fail "rlimit-gate: wrong Verus commit" "verus.commit is" rl
cp "$tmp/rlimit/quic.json" "$tmp/rl.json"; sed -i 's/"toolchain": "1.98.1-/"toolchain": "1.98.0-/' "$tmp/rl.json"
expect_fail "rlimit-gate: wrong toolchain" "verus.toolchain is" rl
cp "$tmp/rlimit/quic.json" "$tmp/rl.json"; sed -i 's/"is-verifying-entire-crate": true/"is-verifying-entire-crate": false/' "$tmp/rl.json"
expect_fail "rlimit-gate: partial run" "is-verifying-entire-crate is not true" rl
cp "$tmp/rlimit/quic.json" "$tmp/rl.json"; sed -i 's/"toolchain": "1.98.1-/"toolchain": "1.98.10-/' "$tmp/rl.json"
expect_fail "rlimit-gate: toolchain prefix without the dash" "verus.toolchain is" rl
sed 's/^{"verus": {[^}]*}, /{/' "$tmp/rlimit/quic.json" > "$tmp/rl.json"
expect_fail "rlimit-gate: no verus object" "no verus object" rl
cp "$tmp/rlimit/quic.json" "$tmp/rl.json"; pin=$tmp/no-such-pin
expect_fail "rlimit-gate: missing pin file" "cannot read the pin file" rl
printf 'version 0.2026.10.04.426d8b0\n' > "$tmp/short-pin"; pin=$tmp/short-pin
expect_fail "rlimit-gate: pin file without commit and toolchain" "lacks a version, commit or toolchain" rl
pin=$root/tools/verus-pin.txt
expect_fail "rlimit-gate: no --pin" "no --pin FILE given" python3 -I "$root/tools/rl.py" --gate quic "$tmp/rl.json"

# Seed gate (tools/rlseeds.py, run by scripts/rlimit-seeds.sh; RCA docs/rca/2026-11-16-smt-order-fragility.md): a fn
# that verifies under seed 0 and fails or exceeds its cap or ceiling under another seed is caught. The fixture is the
# rlimit gate's log renamed to h3 (the ceilings file may not hold quic lines); seed 1's copy differs in one rlimit.
sed 's/quic::/h3::/g; s/"module": "quic"/"module": "h3"/' "$tmp/rlimit/quic.json" > "$tmp/rs-base.json"
rs1() { sed 's/"rlimit": 120000, "success": true/"rlimit": 120001, "success": true/' "$tmp/rs-base.json" > "$tmp/rs-1.json"; }
printf 'h3 h3::conn::edge 8000000\n' > "$tmp/rs-ceil.txt"
rs() { python3 -I "$root/tools/rlseeds.py" h3 --pin "$pin" --ceilings "$tmp/rs-ceil.txt" "$tmp/rs-0.json" "$tmp/rs-1.json"; }
cp "$tmp/rs-base.json" "$tmp/rs-0.json"; rs1
expect_pass "rlimit-seeds" rs
# the `near` report: a fn above 5,000,000, and one whose cost swings with the seed; a cheap one is not named
rs1; sed -i 's/"rlimit": 120001, "success": true/"rlimit": 3000001, "success": true/' "$tmp/rs-1.json"
near() { rs > "$tmp/rs-near"; }
near_has() { awk -v p="rlimit-seeds: near: h3::conn::$1" 'index($0, p) == 1 { f = 1 } END { exit !f }' "$tmp/rs-near"; }
near_not() { awk -v p="near: h3::conn::$1" 'index($0, p) { print "near names a cheap fn"; f = 1 } END { exit f }' "$tmp/rs-near"; }
near
expect_pass "rlimit-seeds: near names a dear fn" near_has 'poll_max_data takes 7630000 '
expect_pass "rlimit-seeds: near names a loose fn" near_has 'small takes 3000001 under seed 1, 120000 '
rs1
near
expect_pass "rlimit-seeds: near names the dear fn alone" near_has 'poll_max_data takes 7630000 '
expect_pass "rlimit-seeds: near leaves a cheap fn out" near_not small
cp "$tmp/rs-base.json" "$tmp/rs-1.json"
expect_fail "rlimit-seeds: identical runs (the seed had no effect)" "the seed option had no effect" rs
rs1; sed -i 's/"rlimit": 120001, "success": true/"rlimit": 12000000, "success": false/' "$tmp/rs-1.json"
expect_fail "rlimit-seeds: passes seed 0, FAIL row under seed 1" "seed 1: FAIL row h3::conn::small" rs
rs1; sed -i 's/"rlimit": 7630000/"rlimit": 8000001/' "$tmp/rs-1.json"
expect_fail "rlimit-seeds: over the cap under seed 1 only" "h3::conn::poll_max_data at 8000001 (seed 1) is above its cap" rs
# docs/rca/2026-12-25-verdict-before-report.md: the refusal is the last line of a log that takes both streams
rs_last() { local r=0; rs > "$tmp/rs-both" 2>&1 || r=$?; tail -n 1 "$tmp/rs-both"; return "$r"; }
expect_fail "rlimit-seeds: the refusal comes after the report" "(seed 1) is above its cap" rs_last
rs1; sed -i 's/h3::conn::small", "rlimit": 120001/core::option::Option::take", "rlimit": 8000001/' "$tmp/rs-1.json"
expect_fail "rlimit-seeds: a blanket impl's fn named after its type, over the cap" "core::option::Option::take at 8000001 (seed 1) is above its cap" rs
rs1; printf 'h3 h3::conn::edge 7999999\n' > "$tmp/rs-ceil.txt"
expect_fail "rlimit-seeds: over its ceiling line" "h3::conn::edge at 8000000 (seed 0) is above its ceiling 7999999" rs
printf 'h3 h3::conn::edge\n' > "$tmp/rs-ceil.txt"
expect_fail "rlimit-seeds: a malformed ceilings line" "malformed line" rs
printf 'h3 h3::conn::edge 8000000\n' > "$tmp/rs-ceil.txt"; sed -i 's/"errors": 0/"errors": 1/' "$tmp/rs-1.json"
expect_fail "rlimit-seeds: a seed's run not clean" "seed 1: run not clean" rs
rs1; sed -i 's/"verified": [0-9]*/"verified": 0/' "$tmp/rs-1.json"
expect_fail "rlimit-seeds: a seed that verified nothing" "seed 1: run not clean" rs
: > "$tmp/rs-1.json"
expect_fail "rlimit-seeds: an empty seed log" "seed 1: 0 verification-results objects" rs
# rlimit-seeds.sh itself, in a copy of the tree with a stub `cargo` (VERUS_HOME leads PATH): each seed's run prints the
# fixture (seed 1's perturbed); a non-zero exit under one seed fails the gate after every seed is read.
rsd=$tmp/rsd
mkdir -p "$rsd/scripts" "$rsd/tools" "$rsd/crates/h3/src" "$rsd/bin"
cp "$root/scripts/rlimit-seeds.sh" "$root/scripts/verus-features.sh" "$rsd/scripts/"; cp "$root/tools/rlseeds.py" "$root/tools/rlreplay.py" "$root/tools/verus-pin.txt" "$rsd/tools/"; printf '# fixture: no features\n' > "$rsd/tools/verus-features.txt"
: > "$rsd/tools/rlimit-ceilings.txt"
cp "$tmp/rs-base.json" "$rsd/fixture.json"
cat > "$rsd/bin/cargo" <<'STUB'
#!/bin/sh
case $1 in
    metadata) printf '{"target_directory": "%s/target"}\n' "$RSD" ;;
    clean) ;;
    verus)
        s=0
        l= p=
        for a in "$@"; do
            case $a in smt.random_seed=*) s=${a#*=} ;; esac
            [ "$p" != --log-dir ] || l=$a
            p=$a
        done
        if [ -n "${RSD_LOGS:-}" ]; then
            echo "$s" >> "$RSD/verus-runs"
            [ -z "$l" ] || python3 -I "$RSD_LOGS/mk.py" "$l" "$RSD/mk.json" "$RSD/fixture.json"
            sed "s/\"rlimit\": 1050/\"rlimit\": 1${s}50/g" "$RSD/mk.json"
            if [ "$s" = "${RSD_FAIL:-none}" ]; then exit 1; fi
            exit 0
        fi
        sed "s/\"rlimit\": 120000,/\"rlimit\": 12000$s,/" "$RSD/fixture.json"
        if [ "$s" = "${RSD_FAIL:-none}" ]; then exit 1; fi ;;
esac
STUB
chmod +x "$rsd/bin/cargo"
rsh() { env RSD="$rsd" RSD_FAIL="${1:-none}" VERUS_HOME="$rsd/bin" RS_OUT="$rsd/out" "$rsd/scripts/rlimit-seeds.sh" h3 3; }
expect_pass "rlimit-seeds.sh (stub cargo)" rsh
expect_fail "rlimit-seeds.sh: verus exits non-zero under seed 2 only" "verus exited non-zero under seed(s) 2" rsh 2
rs1; sed -i 's/h3::conn::small/h3::conn::smoll/' "$tmp/rs-1.json"; cp "$tmp/rs-base.json" "$tmp/rs-0.json"
expect_fail "rlimit-seeds: a fn with no row under seed 1" "seed 1: its rows are not seed 0's: 0 of h3::h3::conn::small, seed 0 has 1" rs
# the replayed seeds (tools/rlreplay.py): a tiny seed-0 run's logs and a stand-in Z3 (tools/gate-demos/rlreplay). Each way a
# replay could stand for a run it is not writes no result for the seed, which then goes to Verus.
rx=$fx/rlreplay
rpl=$tmp/rpl
rplfresh() { rm -rf "${rpl:?}"; mkdir -p "$rpl/l" "$rpl/o"; python3 -I "$rx/mk.py" "$rpl/l" "$rpl/o/seed-0.json" "$tmp/rs-base.json"; echo 0 > "$rpl/done"; }
rpl() { python3 -I "$root/tools/rlreplay.py" --logs "$rpl/l" --out "$rpl/o" --done "$rpl/done" --z3 "$rx/z3" --seeds 3; }
rplnone() { [ ! -e "$rpl/o/seed-1.json" ] && [ ! -e "$rpl/o/seed-2.json" ] || die "rlreplay: $1: a seed's file was written"; }
rplfresh
expect_pass "rlreplay" rpl
grep -F '"h3::conn::walk", "rlimit": 2500,' "$rpl/o/seed-2.json" > /dev/null || die "rlreplay: seed 2's own count is not in its file"
for m in "unknown:2|Z3 answered 'unknown'" "error:2|Z3 answered '(error" "short:2|not five per check" "exit:2|Z3 exited 1" "kill:2|Z3 exited -9"; do
    rplfresh
    expect_fail "rlreplay: under seed 2 only, ${m%%:*}" "${m#*|}" env STUB="${m%%|*}" python3 -I "$root/tools/rlreplay.py" --logs "$rpl/l" --out "$rpl/o" --done "$rpl/done" --z3 "$rx/z3" --seeds 3
    [ -e "$rpl/o/seed-1.json" ] && [ ! -e "$rpl/o/seed-2.json" ] || die "rlreplay: ${m%%:*}: not exactly seed 1 was written"
done
rplfresh
expect_fail "rlreplay: another Z3 than seed 0's" "does not give its recorded answers" env STUB=skew:0 python3 -I "$root/tools/rlreplay.py" --logs "$rpl/l" --out "$rpl/o" --done "$rpl/done" --z3 "$rx/z3" --seeds 3
rplnone "another Z3"
# rplbad <name> <message> <edit..>: the logs or the results after <edit> give no seed a file
rplbad() { name=$1 msg=$2; shift 2; rplfresh; "$@"; expect_fail "rlreplay: $name" "$msg" rpl; rplnone "$name"; }
# shellcheck disable=SC2016 # $1 is the inner sh's
rplbad "seed 0's Verus failed" "seed 0: Verus failed" sh -c 'echo 1 > "$1"' - "$rpl/done"
rplbad "seed 0's run not clean" "seed 0: run not clean" sed -i 's/"errors": 0/"errors": 1/' "$rpl/o/seed-0.json"
rplbad "a partial seed-0 run" "seed 0: run not clean" sed -i 's/"is-verifying-entire-crate": true/"is-verifying-entire-crate": false/' "$rpl/o/seed-0.json"
rplbad "a FAIL row in seed 0" "is not a success" sed -i 's/"rlimit": 2100, "success": true/"rlimit": 2100, "success": false/' "$rpl/o/seed-0.json"
rplbad "no log of one Z3 process" "5 checks logged, Verus counts 6 verified" rm "$rpl/l/bits__and.smt2" "$rpl/l/bits__and.smt_transcript"
rplbad "a transcript without its .smt2" "not the same names" rm "$rpl/l/spec.smt2"
rplbad "an empty transcript of a module with checks" "a query without an answer" cp /dev/null "$rpl/l/conn.smt_transcript"
rplbad "logs whose counts are not Verus's row" "0 ways to give the logs'" sed -i 's/"rlimit": 2100/"rlimit": 2101/' "$rpl/o/seed-0.json"
rplbad "one name's two rows that the logs cannot make" "0 ways to give the logs'" sed -i '0,/len", "rlimit": 1050/s//len", "rlimit": 1051/' "$rpl/o/seed-0.json"
rplbad "a fn in the logs with no row" "is not in both the logs and Verus's rows" sed -i 's/h3::conn::walk/h3::conn::wolk/' "$rpl/o/seed-0.json"
rplbad "a .smt2 that is not the text sent" "is not the text Z3 was sent" sed -i 's/^(declare-sort D 0)$/(declare-sort E 0)/' "$rpl/l/conn.smt2"
# shellcheck disable=SC2016 # $a is sed's last line
rplbad "a check in the .smt2 outside any fn" "a check that names no fn" sed -i '$a (check-sat)' "$rpl/l/conn.smt2"
rpltrunc() { awk '{ print } /^;;;<<<$/ && ++k == 40 { exit }' "$rpl/l/conn.smt_transcript" > "$tmp/rpl-cut"; cp "$tmp/rpl-cut" "$rpl/l/conn.smt_transcript"; }
rplbad "a transcript that lost its last check" "is not the text Z3 was sent" rpltrunc
rplbad "a check with no fn named" "with no fn and span before it" sed -i '0,/^;; Function-Def .*/s//;; Something else/' "$rpl/l/conn.smt2"
rplbad "a recorded answer not unsat" "Z3 answered 'unknown'" sed -i '0,/^unsat$/s//unknown/' "$rpl/l/conn.smt_transcript"
rplbad "no seed line" "not exactly one seed line" sed -i '/random_seed/d' "$rpl/l/conn.smt2" "$rpl/l/conn.smt_transcript"
rplbad "two seed lines" "not exactly one seed line" sed -i 's/^(set-option :smt.random_seed 0)$/&\n&/' "$rpl/l/conn.smt2" "$rpl/l/conn.smt_transcript"
# the whole script: seeds 1 and 2 are replayed (Verus runs once); a check unproved under seed 2 has Verus judge seed 2, whose
# exit fails the gate; a replayed count over the cap fails it; a replay that crashes fails it.
rshl() { : > "$rsd/verus-runs"; env RSD="$rsd" RSD_LOGS="$rx" STUB="$1" RSD_FAIL="$2" VERUS_Z3_PATH="$rx/z3" VERUS_HOME="$rsd/bin" RS_OUT="$rsd/out" "$rsd/scripts/rlimit-seeds.sh" h3 3; }
rshruns() { [ "$(tr '\n' ' ' < "$rsd/verus-runs")" = "$1" ] || die "rlimit-seeds.sh: Verus ran under seeds '$(tr '\n' ' ' < "$rsd/verus-runs")', not '$1'"; }
expect_pass "rlimit-seeds.sh: seeds 1 and 2 replayed" rshl none:9 none
rshruns "0 "
expect_fail "rlimit-seeds.sh: a check unproved in seed 2's replay" "verus exited non-zero under seed(s) 2" rshl unknown:2 2
rshruns "0 2 "
expect_fail "rlimit-seeds.sh: over the cap in seed 1's replay only" "(seed 1) is above its cap 8000000" rshl big:1 none
expect_fail "rlimit-seeds.sh: seed 0 fails, so Verus runs every seed" "verus exited non-zero under seed(s) 0" rshl none:9 0
rshruns "0 1 2 "
cp "$rsd/tools/rlreplay.py" "$tmp/rlreplay.py"; echo 'import sys; sys.exit(1)' > "$rsd/tools/rlreplay.py"
expect_fail "rlimit-seeds.sh: the replay crashes" "rlreplay.py crashed (exit 1)" rshl none:9 none
cp "$tmp/rlreplay.py" "$rsd/tools/rlreplay.py"

# clean-tree.sh (F5): an untracked file, a modified tracked file and a non-repo dir fail; a clean repo passes.
ct() { "$root/scripts/clean-tree.sh" "$tmp/ctree"; }
rm -rf "${tmp:?}/ctree"; mkdir "$tmp/ctree"; git -C "$tmp/ctree" init -q -b main; echo a > "$tmp/ctree/f"
git -C "$tmp/ctree" add f; gitc ctree commit -qm base
expect_pass "clean-tree" ct
echo b > "$tmp/ctree/new"
expect_fail "clean-tree: untracked file" "clean-tree: tree dirty (1 paths)" ct
rm "$tmp/ctree/new"; echo c >> "$tmp/ctree/f"
expect_fail "clean-tree: modified tracked file" "clean-tree: tree dirty (1 paths)" ct
rm -rf "${tmp:?}/ctree"; mkdir "$tmp/ctree"
expect_fail "clean-tree: not a repo" "clean-tree: git status failed" ct

# clean-tree.sh with a recorded HEAD (verify.sh's end-of-run check): a commit mid-run and an edit mid-run fail.
rm -rf "${tmp:?}/ctree"; mkdir "$tmp/ctree"; git -C "$tmp/ctree" init -q -b main; echo a > "$tmp/ctree/f"
git -C "$tmp/ctree" add f; gitc ctree commit -qm base
h0=$(git -C "$tmp/ctree" rev-parse HEAD)
cth() { "$root/scripts/clean-tree.sh" "$tmp/ctree" "$h0"; }
expect_pass "clean-tree: HEAD unchanged" cth
gitc ctree commit -q --allow-empty -m moved
expect_fail "clean-tree: HEAD moved during the run" "clean-tree: HEAD moved during the run" cth
h0=$(git -C "$tmp/ctree" rev-parse HEAD); echo c >> "$tmp/ctree/f"
expect_fail "clean-tree: tree dirtied during the run" "clean-tree: tree dirty (1 paths)" cth

# verify.sh's first steps (before any Verus step): a dirty tree, a Cargo.lock cargo would rewrite, cargo not on PATH.
vrepo() {  # vrepo <dir>: scripts, the pin and a one-crate workspace with its lock, committed
    rm -rf "${tmp:?}/$1"; mkdir -p "$tmp/$1/tools" "$tmp/$1/src"
    cp -r "$root/scripts" "$tmp/$1/scripts"; cp "$root/tools/verus-pin.txt" "$tmp/$1/tools/"; printf '# fixture: no features\n' > "$tmp/$1/tools/verus-features.txt"
    printf '[package]\nname = "d"\nversion = "0.1.0"\nedition = "2021"\n' > "$tmp/$1/Cargo.toml"; : > "$tmp/$1/src/lib.rs"
    (cd "$tmp/$1" && cargo metadata --format-version 1 > /dev/null 2>&1) || die "vrepo: cargo metadata failed on the fixture"
    git -C "$tmp/$1" init -q -b main; git -C "$tmp/$1" add -A; gitc "$1" commit -qm base
}
vfy() { "$tmp/$1/scripts/verify.sh"; }
vrepo v1; echo x > "$tmp/v1/untracked"
expect_fail "verify.sh: dirty tree stops the run" "clean-tree: tree dirty (1 paths)" vfy v1
vrepo v2; sed -i 's/version = "0.1.0"/version = "0.2.0"/' "$tmp/v2/Cargo.lock"; gitc v2 commit -qam stale
expect_fail "verify.sh: a Cargo.lock cargo would rewrite" "verify.sh: cargo metadata --locked failed" vfy v2
nocargo=$tmp/nocargo; mkdir -p "$nocargo"; for c in git sh sed dirname wc printf; do ln -sf "$(command -v $c)" "$nocargo/$c"; done
vnc() { env PATH="$nocargo" "$tmp/$1/scripts/verify.sh"; }
expect_fail "verify.sh: cargo not on PATH" "verify.sh: cargo metadata --locked failed" vnc v2
vrepo v3
expect_fail "verify.sh: cargo not on PATH, the lock fresh" "verify.sh: cargo metadata --locked failed" vnc v3
# VERIFY_DIRTY=1: the run goes on over a dirty tree, or one dirtied mid-run, and its last line vouches for no commit. Every
# gate but clean-tree.sh is a stub that prints the one line verify.sh reads.
vstub() {  # vstub <dir> <extra line of the last gate's stub>
    vrepo "$1"
    for g in "$tmp/$1"/scripts/*.sh; do
        case ${g##*/} in verify.sh | clean-tree.sh) continue ;; esac
        printf '#!/bin/sh\necho "ct-check: cost 1/1 bounded"\necho "declassify-gate: 1 declassify sites accounted"\necho "ct-binary: ok (1 fns)"\n' > "$g"
    done
    printf '%s\n' "$2" >> "$tmp/$1/scripts/interop.sh"
    for g in "$tmp/$1"/scripts/gen_*.py; do : > "$g"; done
    for g in sc_conn_view sc_rel citations doclint; do : > "$tmp/$1/tools/$g.py"; done
    printf 'target/\n' > "$tmp/$1/.gitignore"; git -C "$tmp/$1" add -A; gitc "$1" commit -qm stubs
}
vlast() { env VERIFY_DIRTY="$2" "$tmp/$1/scripts/verify.sh" 2>&1; }
vstub v4 :
expect_pass "verify.sh: a clean tree, every gate a passing stub" vlast v4 1
[ "${out##*$'\n'}" = "verify.sh: all crates verified, duvet ok, ct ok (1 declassify), cost 1/1, no escapes, binary ok (1 fns)" ] || die "verify.sh over stubs: unexpected last line: $out"
echo x > "$tmp/v4/untracked"
expect_pass "verify.sh: VERIFY_DIRTY=1 runs over a dirty tree" vlast v4 1
case $out in *"verify.sh: tree dirty, not a main-tip run"*"
verify.sh (DIRTY TREE, vouches for no commit): all crates verified"*) n=$((n + 1)) ;; *) die "verify.sh: VERIFY_DIRTY=1 did not say so: $out" ;; esac
# shellcheck disable=SC2016 # the stub expands it
vstub v5 'echo x > "$(dirname "$0")/../midrun"'
expect_fail "verify.sh: a tree dirtied mid-run" "clean-tree: tree dirty (1 paths)" vlast v5 0
# shellcheck disable=SC2016 # as above
vstub v5 'echo x > "$(dirname "$0")/../midrun"'
expect_pass "verify.sh: VERIFY_DIRTY=1, a tree dirtied mid-run" vlast v5 1
case $out in *"
verify.sh (DIRTY TREE, vouches for no commit): all crates verified"*) n=$((n + 1)) ;; *) die "verify.sh: a tree dirtied mid-run kept the clean line: $out" ;; esac

# rlimit ceilings ratchet (scripts/rlimit-ceilings.sh, in throwaway git repos like the acceptance.sh ones): an unlisted fn above 8M;
# a listed fn above its value; a raised value and a new line against history; a quic line; a stale line; a missing file; os with verus! (crates/server went with the cutover).
rcrepo() {  # rcrepo <dir>: scripts, rl.py, the ceilings fixture and os src, one commit on main, then branch feat
    rm -rf "${tmp:?}/$1"; mkdir -p "$tmp/$1/tools"
    cp -r "$root/scripts" "$tmp/$1/scripts"; cp "$root/tools/rl.py" "$root/tools/ratchet_walk.py" "$tmp/$1/tools/"; printf '# fixture: no features\n' > "$tmp/$1/tools/verus-features.txt"
    cp -r "$fx/rlimit/ceilings/crates" "$fx/rlimit/ceilings/logs" "$tmp/$1/"; cp "$fx/rlimit/ceilings/tools/rlimit-ceilings.txt" "$tmp/$1/tools/"
    git -C "$tmp/$1" init -q -b main
    git -C "$tmp/$1" add -A
    gitc "$1" commit -qm base
    gitc "$1" checkout -qb feat
    gitc "$1" commit -q --allow-empty -m feat
}
rceil() { "$tmp/$1/scripts/rlimit-ceilings.sh" "$tmp/$1" "$tmp/$1/logs"; }
rcrepo rc1
expect_pass "rlimit-ceilings" rceil rc1
: > "$tmp/rc1/tools/rlimit-ceilings.txt"
expect_fail "rlimit-ceilings: empty file with a fn above 8M" "is empty but 1 fns are above" rceil rc1
rm "$tmp/rc1/tools/rlimit-ceilings.txt"
expect_fail "rlimit-ceilings: missing file with a fn above 8M" "is missing but 1 fns are above" rceil rc1
rcrepo rc2
sed -i 's/11648578/11648577/' "$tmp/rc2/logs/tls.json"
expect_pass "rlimit-ceilings: fn below its ceiling" rceil rc2
sed -i 's/11648577/11648579/' "$tmp/rc2/logs/tls.json"
expect_fail "rlimit-ceilings: listed fn above its value" "exceeds its ceiling 11648578" rceil rc2
rcrepo rc3
sed -i 's/tls::flight::build_flight", "rlimit": 11648578/tls::flight::other", "rlimit": 8000001/' "$tmp/rc3/logs/tls.json"
expect_fail "rlimit-ceilings: unlisted fn above 8M" "unlisted fn above 8000000: tls::flight::other at 8000001" rceil rc3
rcrepo rc4
sed -i 's/11648578/11648579/' "$tmp/rc4/logs/tls.json" "$tmp/rc4/tools/rlimit-ceilings.txt"
expect_fail "rlimit-ceilings: raised value against the merge-base" "raised from 11648578 to 11648579" rceil rc4
rcrepo rc5
echo "tls tls::flight::extra 9000000" >> "$tmp/rc5/tools/rlimit-ceilings.txt"
sed -i 's/quic::conn::small", "rlimit": 120000/tls::flight::extra", "rlimit": 9000000/' "$tmp/rc5/logs/tls.json"
expect_fail "rlimit-ceilings: new line against the merge-base" "not in the merge-base file" rceil rc5
rcrepo rc6
echo "quic quic::conn::small 9000000" >> "$tmp/rc6/tools/rlimit-ceilings.txt"
sed -i 's/quic::conn::small", "rlimit": 120000/quic::conn::small", "rlimit": 9000000/' "$tmp/rc6/logs/tls.json"
expect_fail "rlimit-ceilings: a quic line" "quic/quictls have a hard 8000000 cap" rceil rc6
rcrepo rc7
sed -i 's/11648578/7999999/' "$tmp/rc7/logs/tls.json"
expect_fail "rlimit-ceilings: stale line (fn dropped below 8M)" "stale ceiling line" rceil rc7
rcrepo rc8
sed -i 's/tls::flight::build_flight/tls::flight::renamed/' "$tmp/rc8/logs/tls.json"
expect_fail "rlimit-ceilings: stale line (fn gone)" "delete the line" rceil rc8
rcrepo rc12
printf '#[verifier::external_body]\npub fn f() {}\n' >> "$tmp/rc12/crates/os/src/lib.rs"
expect_fail "rlimit-ceilings: os with #[verifier" "has proofs" rceil rc12
rcrepo rc13
printf '#![verifier::loop_isolation(false)]\n' >> "$tmp/rc13/crates/os/src/lib.rs"
expect_fail "rlimit-ceilings: os with #![verifier" "has proofs" rceil rc13
rcrepo rc16
printf 'verus! {\n}\n' >> "$tmp/rc16/crates/os/src/lib.rs"
expect_fail "rlimit-ceilings: os (the adapter) containing verus!" "crates/os is exempt as unverified code but has proofs" rceil rc16
rcrepo rc17
rm -r "$tmp/rc17/crates/os"
expect_fail "rlimit-ceilings: no os src" "crates/os/src is missing" rceil rc17
rcrepo rc15
cp "$tmp/rc15/logs/tls.json" "$tmp/rc15/logs/gone.json"
expect_fail "rlimit-ceilings: log of a crate that is not under crates/" "stale log" rceil rc15
rcrepo rc10
rm "$tmp/rc10/logs/tls.json"
expect_fail "rlimit-ceilings: no logs" "no JSON logs" rceil rc10
rcrepo rc11
gitc rc11 branch -m main trunk
expect_fail "rlimit-ceilings: no main" "cannot resolve the merge-base" rceil rc11

# citation gate (tools/citations.py, C1): the fixture crate has a predicate, a code-mapping spec fn and two close-code fns, each cited
# and (the close fns) named by a mutant row. cite: a predicate, a close-code fn and a mapping fn each with its citation stripped
# (also keeping only a `///` doc line, or a `//=` without a `//#` quote, with an exception or a quote of no rule); a blank line between citation and fn; no crates/; no
# codes.rs; no predicate; no close-code fn. closes: a close-code fn with no row; a row naming it only in the origin column;
# an empty or missing tsv; and a close of the matches spelling or through a close helper (aud-F7).
cfresh() { rm -rf "${tmp:?}/cit"; cp -r "$fx/citations" "$tmp/cit"; }
cit=$tmp/cit/crates/quic/src/conn.rs
cite() { python3 -I "$root/tools/citations.py" cite "$tmp/cit"; }
closes() { python3 -I "$root/tools/citations.py" closes "$tmp/cit" "$tmp/cit/tools/mutants.tsv"; }
cfresh
expect_pass "citations: cite (the uncited echo getter demo_info, helpers and sat_ witness are not close-code fns)" cite
expect_pass "citations: closes" closes
# strip_cite <fn-line pattern>: delete the //= and //# lines directly above the matching line (and its doc comment)
strip_cite() { awk -v pat="$1" '{ l[NR] = $0 } END { for (i = 1; i <= NR; i++) if (l[i] ~ pat) { j = i - 1; while (j > 0 && l[j] ~ /^(\/\/[=#]|\/\/\/|#\[)/) { if (l[j] ~ /^\/\/[=#]/) l[j] = "\001"; j-- } } for (i = 1; i <= NR; i++) if (l[i] != "\001") print l[i] }' "$cit" > "$cit.new"; mv "$cit.new" "$cit"; }
strip_cite '^pub open spec fn allowed_demo_err'
expect_fail "citations: predicate without a citation" "allowed_demo_err has no" cite
cfresh; strip_cite '^pub fn demo_close'
expect_fail "citations: close-code fn without a citation" "demo_close has no" cite
cfresh; strip_cite '^spec fn demo_code'
expect_fail "citations: code-mapping spec fn without a citation" "demo_code has no" cite
cfresh; strip_cite '^pub fn demo_map'
expect_fail "citations: a second close-code fn without a citation" "demo_map has no" cite
cfresh; sed -i '/^\/\/# /d' "$cit"
expect_fail "citations: citation lines without a quote" "has no" cite
cfresh; sed -i 's|^\(//= https://.*\)|\1\n//= type=exception\n//= reason=Client-only.|' "$cit"
expect_fail "citations: an exception is no citation of the rule" "allowed_demo_err has no" cite
cfresh; sed -i 's|^//# An endpoint MUST.*|//# This document defines the fields of|; s|^//# TRANSPORT_PARAMETER_ERROR.|//# a packet.|' "$cit"
expect_fail "citations: a quote that states no rule" "allowed_demo_err has no" cite
cfresh; sed -i 's|^/// A parameter the RFC rejects.|\n/// A parameter the RFC rejects.|' "$cit"
expect_fail "citations: a blank line between the citation and the predicate" "allowed_demo_err has no" cite
cfresh; strip_cite '^pub open spec fn allowed_demo_err_from'
expect_fail "citations: an allowed_*err_from predicate without a citation" "allowed_demo_err_from has no" cite
cfresh; sed -i 's/Some((false, TRANSPORT_PARAMETER_ERROR/Some((false, k/' "$cit"; strip_cite '^pub fn demo_close'
expect_fail "citations: close code a name bound outside the fn's parameters, no citation" "demo_close has no" cite
cfresh; sed -i 's/Some((false, TRANSPORT_PARAMETER_ERROR/Some((false, k/' "$cit"; sed -i '/^D1/d' "$tmp/cit/tools/mutants.tsv"
expect_fail "citations: close code a name bound outside the fn's parameters, no row" "close-code fn quic::conn::demo_close has no row" closes
cfresh; sed -i 's/^        r is None ==> c.close_spec() is None,/&\n        r matches Some((a, k, v)) ==> k == 0x0a,/' "$cit"
expect_fail "citations: an echo getter whose code is constrained elsewhere in its ensures, no citation" "demo_info has no" cite
cfresh; sed -i 's/Some((false, TRANSPORT_PARAMETER_ERROR/Some((false, self.code/' "$cit"; strip_cite '^pub fn demo_close'
expect_fail "citations: close code a field expression, fn without a citation" "demo_close has no" cite
cfresh; sed -i 's/(false, demo_code(n)/(false, crate::conn::demo_code(n)/' "$cit"; strip_cite '^spec fn demo_code'
expect_fail "citations: path-qualified code-mapping call, mapping fn without a citation" "demo_code has no" cite
cfresh; sed -i 's|^//= https://|//= http://|' "$cit"
expect_fail "citations: citation with an http URL" "has no" cite
cfresh; sed -i 's|^\(//= https://www.rfc-editor.org/rfc/rfc9000\)#section-7.4|\1|' "$cit"
expect_fail "citations: citation without a section" "has no" cite
cfresh; rm -r "$tmp/cit/crates"
expect_fail "citations: no crates/" "cannot scan crates/" cite
cfresh; rm "$tmp/cit/crates/quic/src/codes.rs"
expect_fail "citations: no codes.rs" "cannot scan crates/" cite
cfresh; sed -i 's/^pub open spec fn allowed_demo_err/pub open spec fn demo_pred/' "$cit"
expect_fail "citations: no allowed predicate" "no allowed_*err spec fn" cite
cfresh; sed -i 's/\.close_spec()/.phase_spec()/' "$cit"
expect_fail "citations: no close-code fn" "no close-code fn" cite
# a predicate of shell::host names its system call's standard instead; nowhere else, no call off the list, none its code does not use
csys() { cfresh; mkdir -p "$tmp/cit/crates/shell/src"; printf '%s\n' '//! demo' 'verus! {' '' "/// $2" 'pub open spec fn allowed_sys_err(c: Call) -> bool {' '    c matches Call::Open { fd, .. } && fd < 0' '}' '' '} // verus!' > "$tmp/cit/crates/shell/src/$1.rs"; }
csys host 'POSIX.1 open: the open that failed.'
expect_pass "citations: a shell::host predicate with its system call's standard" cite
csys other 'POSIX.1 open: the open that failed.'
expect_fail "citations: a system call's standard outside shell::host" "allowed_sys_err has no" cite
csys host 'POSIX.1 frobnicate: the call that failed.'
expect_fail "citations: a shell::host predicate with an unknown call" "allowed_sys_err has no" cite
csys host 'POSIX.1 read: the read that failed.'
expect_fail "citations: a shell::host predicate with a call its code does not name" "allowed_sys_err has no" cite
# aud-F7: the `matches` spelling, and a close whose code only the body shows, found as a caller of a close helper
cfresh; strip_cite '^pub fn demo_match'
expect_fail "citations: a close code pinned by the matches spelling, no citation" "demo_match has no" cite
cfresh; sed -i '/^D3/d' "$tmp/cit/tools/mutants.tsv"
expect_fail "citations: a close code pinned by the matches spelling, no row" "close-code fn quic::conn::demo_match has no row" closes
cfresh; strip_cite '^pub fn demo_literal'
expect_fail "citations: a close helper called with a literal code, no citation" "demo_literal has no" cite
cfresh; sed -i '/^D4/d' "$tmp/cit/tools/mutants.tsv"
expect_fail "citations: a close helper called with a literal code, no row" "close-code fn quic::conn::Conn::demo_literal has no row" closes
cfresh; sed -i '/final(self).close_spec() == Some((false, code/d' "$cit"
expect_fail "citations: a helper's caller that passes its parameter on but pins nothing" "demo_pass has no" cite
cfresh; sed -i 's/self.demo_shut(0, code)/self.demo_shut(0, code + 1)/' "$cit"
expect_fail "citations: a helper that changes the code it was given" "demo_pass has no" cite
cfresh; sed -i '/final(self).close_spec()/d' "$cit"
expect_fail "citations: no close helper" "no close helper" cite
cfresh; sed -i '/^D1/d' "$tmp/cit/tools/mutants.tsv"
expect_fail "citations: close-code fn with no mutant row" "close-code fn quic::conn::demo_close has no row" closes
cfresh; cp "$cit" "$tmp/cit/crates/quic/src/conn2.rs"
expect_fail "citations: a second close-code fn of a name one row covers" "close-code fn quic::conn2::demo_close has no row" closes
cfresh; sed -i 's/^D1\tquic\tconn\tdemo_close\t/D1\tquic\tconn\tdemo_other\t/; s/gate-demos$/gate-demos demo_close/' "$tmp/cit/tools/mutants.tsv"
expect_fail "citations: close-code fn named only in the origin column" "close-code fn quic::conn::demo_close has no row" closes
cfresh; sed -i 's/^D1\tquic\tconn\tdemo_close\t\(.*\)\tgate-demos$/D1\tquic\tconn\tdemo_other\t\1 demo_close\tgate-demos/' "$tmp/cit/tools/mutants.tsv"
expect_fail "citations: close-code fn named only in the regex column" "close-code fn quic::conn::demo_close has no row" closes
cfresh; : > "$tmp/cit/tools/mutants.tsv"
expect_fail "citations: empty tsv" "has no row" closes
rm "$tmp/cit/tools/mutants.tsv"
expect_fail "citations: no tsv" "cannot read" closes

# RFC-quantity gate (tools/rfc_quantity.py, C8). The fixture mirrors main's three predicates, its allowlist (digest qdig, one
# `root` digest per predicate) and open ratchet; bad/ holds the 9a originals verbatim: T6's recv_allowed_err (rfc_recv's
# running `high`), T4's duplicate rule (the `seen` mask), T3's crypto window (the read offset `s.reassembly().base()`).
# qredig re-pins every root and the allowlist (what a reviewer does after re-reviewing), so a demo can show that a read is
# still caught after the digests are updated; rqn runs with the re-pinned allowlist digest.
qx=$tmp/rfcq/crates/quic/src
qdig=0da54c9c5f4f47c80fbab6e5c85a8b51ee472036090c50d99aa00f4fbf9b83c6
rq() { python3 -I "$root/tools/rfc_quantity.py" --root "$tmp/rfcq" --allow-digest "$qdig" "$@"; }
qal=$tmp/rfcq/tools/rfc-quantity-allow.txt
qop=$tmp/rfcq/tools/rfc-quantity-open.txt
qadd() { sed -i '$d' "$qx/$1"; printf '%s\n\n} // verus!\n' "$2" >> "$qx/$1"; }  # qadd <file> <fn>: append a spec fn
qredig() {
    qroots=$(awk -F'\t' '$1 == "root" { print $2 }' "$qal")
    for r in $qroots; do
        d=$(rq --print-digest "$r")
        awk -F'\t' -v OFS='\t' -v r="$r" -v d="$d" '$1 == "root" && $2 == r { $3 = d } { print }' "$qal" > "$qal.n"; mv "$qal.n" "$qal"
    done
    qnow=$(rq --print-digest allowlist)
}
rqn() { python3 -I "$root/tools/rfc_quantity.py" --root "$tmp/rfcq" --allow-digest "$qnow" "$@"; }
RR=quic::recv_stream::recv_allowed_err
fresh rfcq
expect_pass "rfc-quantity" rq
fresh rfcq; cp "$tmp/rfcq/bad/t6-recv_stream.rs" "$qx/recv_stream.rs"
expect_fail "rfc-quantity: T6's original recv_allowed_err (0ae6d1c) reads the running high" "final_size_trigger (from recv_allowed_err) reads \`s.high\` (a struct field)" rq
fresh rfcq; cp "$tmp/rfcq/bad/t4-tp.rs" "$qx/tp.rs"
expect_fail "rfc-quantity: T4's original duplicate rule (7cd8b77) reads the seen mask" "allowed_tp_err_from reads \`seen\` (a name used other than" rq
fresh rfcq; cp "$tmp/rfcq/bad/t3-crypto_stream.rs" "$qx/crypto_stream.rs"
expect_fail "rfc-quantity: T3's original crypto window (b933571^) reads the read offset" "crypto_allowed_err reads \`s.reassembly()\` (a method" rq
# review probes A, B, H: one-token edits that change no list; each changes its root's digest, so the vouches are re-reviewed
fresh rfcq; sed -i 's/                            None => false,/                            None => true,/' "$qx/tp.rs"
expect_fail "rfc-quantity: probe A, allowed_tp_err_from's walk arm None => true (the code's model decides)" "re-review the vouches for quic::tp::allowed_tp_err_from" rq
fresh rfcq; sed -i 's/Some((t2, seen2)) => allowed_tp_err_from(b, s, ids.insert(id), t2, seen2)/Some((t2, len)) => len > 1 || allowed_tp_err_from(b, s, ids.insert(id), t2, len)/' "$qx/tp.rs"
expect_fail "rfc-quantity: probe B, the seen mask rebound as len" "re-review the vouches for quic::tp::allowed_tp_err_from" rq
fresh rfcq; sed -i 's/final_size_trigger(s, off + len, fin)/final_size_trigger(s, conn_room, fin)/' "$qx/recv_stream.rs"
expect_fail "rfc-quantity: probe H, conn_room passed as a callee's vouched end" "re-review the vouches for $RR" rq
fresh rfcq; qadd crypto_stream.rs 'pub open spec fn allowed_win_err(w: nat, offset: u64, len: nat) -> bool { crypto_window_exceeded(w, offset, len) }'
expect_fail "rfc-quantity: probe C, a new predicate inheriting a callee's vouches" "no \`root\` line for quic::crypto_stream::allowed_win_err" rq
# re-review probes: text a vouch rests on outside the walk (pins), callees of unfollowed fns, constants, attributes, aliases
fresh rfcq; sed -i 's/^        let ins = s.ins.push((off, data));$/        let ins = if data.len() > 0 { s.ins.push((off, data)) } else { s.ins };/' "$qx/recv_stream.rs"
expect_fail "rfc-quantity: probe N1b, recv_data (pinned) skips empty frames" "re-review the vouches for $RR" rq
fresh rfcq; sed -i 's/recv_allowed_err(old(self).rfc(), off as nat, /recv_allowed_err(old(self).rfc(), 0, /' "$qx/recv_stream.rs"
expect_fail "rfc-quantity: probe E1, on_data (pinned) passes 0 for the frame's offset" "re-review the vouches for $RR" rq
fresh rfcq; sed -i 's/^        self.ins@$/        self.ins@.skip(1)/' "$qx/crypto_stream.rs"
expect_fail "rfc-quantity: probe N1a, Reassembly::inserted (pinned, called by the unfollowed crypto_contiguous) drops a frame" "re-review the vouches for quic::crypto_stream::crypto_allowed_err" rq
fresh rfcq; sed -i 's/^    1u32 << (id as u32)$/    0u32/' "$qx/tp.rs"
expect_fail "rfc-quantity: probe N3, tp_bit (called by the unfollowed rfc_tp_apply) returns 0" "re-review the vouches for quic::tp::allowed_tp_err_from" rq
# A pinned spec fn's free callees join the digest (RCA 2026-12-03-rfcq-pin-callees): recv_inv's second conjunct moved into
# a part and re-pinned, then the part edited; before the fix only the part's name was hashed and the edit passed.
fresh rfcq; qadd recv_stream.rs 'pub open spec fn recv_inv_part(s: SpecRecv) -> bool { s.final_size is None ==> s.high == largest_received_offset(s.ins) }'
once '^    &&& s.final_size is None ==> s.high == largest_received_offset\(s.ins\)$' "$qx/recv_stream.rs"
sed -i 's/^    &&& s.final_size is None ==> s.high == largest_received_offset(s.ins)$/    \&\&\& recv_inv_part(s)/' "$qx/recv_stream.rs"; qredig
expect_pass "rfc-quantity: recv_inv (pinned) split into a part, re-pinned" rqn
sed -i 's/^pub open spec fn recv_inv_part(s: SpecRecv) -> bool { s.final_size is None ==> s.high == largest_received_offset(s.ins) }$/pub open spec fn recv_inv_part(s: SpecRecv) -> bool { true }/' "$qx/recv_stream.rs"
expect_fail "rfc-quantity: a pinned spec fn's part edited (pins' callees hashed)" "re-review the vouches for $RR" rqn
fresh rfcq; sed -i 's/^pub const MAX_CRYPTO_BUFFER: u64 = 16384;$/pub const MAX_CRYPTO_BUFFER: u64 = 0;/' "$qx/crypto_stream.rs"
expect_fail "rfc-quantity: probe N2, a constant the predicate names changes" "re-review the vouches for quic::crypto_stream::crypto_allowed_err" rq
fresh rfcq; sed -i 's/^pub open spec fn tp_server_only/#[verifier::external_body]\n&/' "$qx/tp.rs"
expect_fail "rfc-quantity: probe N5, an attribute above a reached fn" "re-review the vouches for quic::tp::allowed_tp_err_from" rq
fresh rfcq; sed -i 's/^use vstd::prelude::\*;$/&\nuse crate::crypto_stream::rfc_contiguous as rfc_vint;/' "$qx/tp.rs"
expect_fail "rfc-quantity: probe N4, a use .. as alias of a name the hashed text calls" "renames a name that the text" rq
fresh rfcq; printf 'pin\t%s\tquic::recv_stream::no_such_fn\n' "$RR" >> "$qal"
expect_fail "rfc-quantity: a pin line naming no fn" "names quic::recv_stream::no_such_fn, which is not a fn" rq
# constants are read from the crates' src/ only, items only, resolved from the reading file (RCA 2026-11-13-gate-scan-scope):
# a test's or an untracked example's same-named const (the 2026-11-13 and 2026-11-12 incidents) and a const generic
# parameter leave every digest unchanged; a bare name two modules define, imported by neither, fails closed; an explicit
# `use` picks one.
qdecoy='const A: u64 = 1;\nconst MAX_CRYPTO_BUFFER: u64 = 0;\nconst FINAL_SIZE_ERROR: u64 = 9;\nfn main() {}\n'
fresh rfcq; mkdir -p "$tmp/rfcq/crates/quic/tests"; printf '%b' "$qdecoy" > "$tmp/rfcq/crates/quic/tests/decoy.rs"
expect_pass "rfc-quantity: a test file's same-named consts change no digest" rq
fresh rfcq; mkdir -p "$tmp/rfcq/crates/quic/examples"; printf '%b' "$qdecoy" > "$tmp/rfcq/crates/quic/examples/decoy.rs"
expect_pass "rfc-quantity: an untracked example's same-named consts change no digest" rq
fresh rfcq; qadd tp.rs 'pub open spec fn demo_generic<const TP_PREFERRED_ADDRESS: usize, const N: usize>() -> bool { true }'
expect_pass "rfc-quantity: a const generic parameter is not read as a constant" rq
fresh rfcq; sed -i '/^pub const FLOW_CONTROL_ERROR: u64 = 0x03;$/d' "$qx/recv_stream.rs"
sed -i 's/^pub const MAX_CRYPTO_BUFFER: u64 = 16384;$/&\npub const FLOW_CONTROL_ERROR: u64 = 0x03;/' "$qx/crypto_stream.rs"
sed -i 's/^pub const TP_PREFERRED_ADDRESS: u64 = 0x0d;$/&\npub const FLOW_CONTROL_ERROR: u64 = 0x03;/' "$qx/tp.rs"
expect_fail "rfc-quantity: a bare constant two modules define, imported by neither" "reads the constant FLOW_CONTROL_ERROR, which names 2 definitions" rq
sed -i 's/^use vstd::prelude::\*;$/&\nuse crate::crypto_stream::FLOW_CONTROL_ERROR;/' "$qx/recv_stream.rs"
expect_pass "rfc-quantity: the same constant imported explicitly resolves to one definition" rq
# a constant's whole item is hashed: its first `;` outside brackets ends it (`[u8; 2]` does not)
fresh rfcq; sed -i 's/^pub const FLOW_CONTROL_ERROR: u64 = 0x03;$/&\npub const DEMO_ALPN: [u8; 2] = *b"h3";/' "$qx/recv_stream.rs"
sed -i 's/^    ||| c == FLOW_CONTROL_ERROR && flow_trigger(s, off + len, fin, conn_room)$/& \&\& DEMO_ALPN[0] == 0x68/' "$qx/recv_stream.rs"; qredig
sed -i 's/^pub const DEMO_ALPN: \[u8; 2\] = \*b"h3";$/pub const DEMO_ALPN: [u8; 2] = *b"h4";/' "$qx/recv_stream.rs"
expect_fail "rfc-quantity: an array constant's value changes (digests re-pinned)" "re-review the vouches for $RR" rqn
# `a::b::NAME` resolves through the path, to exactly one item: another crate's constant is hashed, not the reading
# file's same-named one, and a constant only that crate defines is hashed at all
fresh rfcq; mkdir -p "$tmp/rfcq/crates/aux/src"; printf 'pub const FLOW_CONTROL_ERROR: u64 = 0x03;\npub const AUX_ONLY: u64 = 7;\n' > "$tmp/rfcq/crates/aux/src/lib.rs"
sed -i 's/^    ||| c == FLOW_CONTROL_ERROR && flow_trigger(s, off + len, fin, conn_room)$/    ||| c == aux::FLOW_CONTROL_ERROR \&\& flow_trigger(s, off + len, fin, conn_room)/' "$qx/recv_stream.rs"; qredig
sed -i 's/^pub const FLOW_CONTROL_ERROR: u64 = 0x03;$/pub const FLOW_CONTROL_ERROR: u64 = 0x04;/' "$tmp/rfcq/crates/aux/src/lib.rs"
expect_fail "rfc-quantity: a path-qualified constant of another crate changes (digests re-pinned)" "re-review the vouches for $RR" rqn
fresh rfcq; mkdir -p "$tmp/rfcq/crates/aux/src"; printf 'pub const AUX_ONLY: u64 = 7;\n' > "$tmp/rfcq/crates/aux/src/lib.rs"
sed -i 's/^    ||| c == FLOW_CONTROL_ERROR && flow_trigger(s, off + len, fin, conn_room)$/& \&\& c != aux::AUX_ONLY/' "$qx/recv_stream.rs"; qredig
sed -i 's/= 7;/= 8;/' "$tmp/rfcq/crates/aux/src/lib.rs"
expect_fail "rfc-quantity: a path-qualified constant no import names changes (digests re-pinned)" "re-review the vouches for $RR" rqn
# associated constants: `Type::NAME` hashes exactly that impl's item; a bare name never resolves to one
fresh rfcq; printf 'pub struct DemoT {}\nimpl DemoT {\n    pub const DEMO_K: u64 = 3;\n}\n' >> "$qx/recv_stream.rs"
sed -i 's/^    ||| c == FLOW_CONTROL_ERROR && flow_trigger(s, off + len, fin, conn_room)$/& \&\& c != DemoT::DEMO_K/' "$qx/recv_stream.rs"; qredig
sed -i 's/^    pub const DEMO_K: u64 = 3;$/    pub const DEMO_K: u64 = 4;/' "$qx/recv_stream.rs"
expect_fail "rfc-quantity: an associated constant read as Type::NAME changes (digests re-pinned)" "re-review the vouches for $RR" rqn
# a type the gate cannot find (a generic parameter, a macro-made type) whose NAME is a constant of ours fails closed
fresh rfcq; printf 'pub trait DemoTr {\n    const DEMO_K: u64 = 3;\n}\n' >> "$qx/recv_stream.rs"
sed -i 's/^    ||| c == FLOW_CONTROL_ERROR && flow_trigger(s, off + len, fin, conn_room)$/& \&\& c != T::DEMO_K/' "$qx/recv_stream.rs"
expect_fail "rfc-quantity: T::NAME with T a generic parameter and NAME a trait constant of ours" "is no type the gate can find" rq
fresh rfcq
# shellcheck disable=SC2016 # $n is the Rust macro's
printf 'macro_rules! mk {\n    ($n:ident) => { pub struct $n {} impl $n { pub const DEMO_K: u64 = 3; } }\n}\nmk!(DemoQ);\n' >> "$qx/recv_stream.rs"
sed -i 's/^    ||| c == FLOW_CONTROL_ERROR && flow_trigger(s, off + len, fin, conn_room)$/& \&\& c != DemoQ::DEMO_K/' "$qx/recv_stream.rs"
expect_fail "rfc-quantity: Type::NAME with a macro-made Type and NAME a constant of ours" "is no type the gate can find" rq
fresh rfcq; sed -i '/^pub const FLOW_CONTROL_ERROR: u64 = 0x03;$/d' "$qx/recv_stream.rs"
sed -i 's/^pub const MAX_CRYPTO_BUFFER: u64 = 16384;$/&\npub const FLOW_CONTROL_ERROR: u64 = 0x03;/' "$qx/crypto_stream.rs"
sed -i 's/^use vstd::prelude::\*;$/&\nuse crate::crypto_stream::FLOW_CONTROL_ERROR;/' "$qx/recv_stream.rs"
printf 'pub struct DemoT {}\nimpl DemoT {\n    pub const FLOW_CONTROL_ERROR: u64 = 9;\n}\n' >> "$qx/recv_stream.rs"
expect_pass "rfc-quantity: a bare name with an associated and an imported constant resolves to the imported one" rq
# modules: an inline `mod a {}`'s constant is not the file's own; a #[cfg(test)] module, inline or a file, is not read
fresh rfcq; printf 'mod a {\n    pub const FLOW_CONTROL_ERROR: u64 = 9;\n}\n' >> "$qx/recv_stream.rs"
expect_pass "rfc-quantity: an inline module's constant is not the file's own" rq
fresh rfcq; sed -i '/^pub const FLOW_CONTROL_ERROR: u64 = 0x03;$/d' "$qx/recv_stream.rs"
sed -i 's/^pub const MAX_CRYPTO_BUFFER: u64 = 16384;$/&\npub const FLOW_CONTROL_ERROR: u64 = 0x03;/' "$qx/crypto_stream.rs"
printf '#[cfg(test)]\nmod tests {\n    pub const FLOW_CONTROL_ERROR: u64 = 9;\n}\n#[cfg(all(test, feature = "x"))]\nmod t2;\n' >> "$qx/tp.rs"
mkdir -p "$qx/tp"; printf 'pub const FLOW_CONTROL_ERROR: u64 = 8;\n' > "$qx/tp/t2.rs"
expect_pass "rfc-quantity: test modules (inline, and a file declared #[cfg(all(test, ..))]) are not read" rq
# `use a::{self}` imports `a`: `a::NAME` resolves through it
fresh rfcq; sed -i 's/^use vstd::prelude::\*;$/&\nuse crate::{crypto_stream::{self}};/' "$qx/recv_stream.rs"
sed -i 's/^    ||| c == FLOW_CONTROL_ERROR && flow_trigger(s, off + len, fin, conn_room)$/& \&\& c != crypto_stream::MAX_CRYPTO_BUFFER/' "$qx/recv_stream.rs"; qredig
sed -i 's/^pub const MAX_CRYPTO_BUFFER: u64 = 16384;$/pub const MAX_CRYPTO_BUFFER: u64 = 0;/' "$qx/crypto_stream.rs"
expect_fail "rfc-quantity: a constant read through a \`use a::{self}\` module changes (digests re-pinned)" "re-review the vouches for $RR" rqn
fresh rfcq; sed -i 's/^    ||| end > s.limit$/& || s.high > 0 \/\/ rfc-quantity: s.limit: the largest maximum stream data sent (RFC 9000 §19.10)/' "$qx/recv_stream.rs"
sed -i '/\ts\.limit\t/d' "$qop"; qredig
expect_fail "rfc-quantity: probe I, s.high on a line whose annotation names s.limit (digests re-pinned)" "flow_trigger (from recv_allowed_err) reads \`s.high\`" rqn
fresh rfcq; sed -i 's/||| tp_server_only(id)$/||| tp_server_only(id) || b@.foo > 0/' "$qx/tp.rs"; qredig
expect_fail "rfc-quantity: a field after a view (b@.foo)" "allowed_tp_err_from reads \`b@.foo\` (a struct field)" rqn
fresh rfcq; qadd recv_stream.rs 'impl SpecRecv { pub open spec fn len(&self) -> nat { 0 } }'
expect_fail "rfc-quantity: a spec method named like a vstd method" "a spec method named like a vstd method (len)" rq
fresh rfcq; sed -i 's/^    ||| end > s.limit$/& \/\/ rfc-quantity:/' "$qx/recv_stream.rs"
expect_fail "rfc-quantity: an annotation with an empty reason" "\`// rfc-quantity:\` needs \`READ: <why" rq
fresh rfcq; sed -i 's/^    ||| end > s.limit$/& \/\/ rfc-quantity: s.limit: the largest MAX_STREAM_DATA sent/' "$qx/recv_stream.rs"
expect_fail "rfc-quantity: an annotation citing no RFC section" "\`// rfc-quantity:\` needs \`READ: <why" rq
fresh rfcq; sed -i 's/^    ||| end > s.limit$/& \/\/ rfc-quantity: the largest maximum stream data sent (RFC 9000 §19.10)/' "$qx/recv_stream.rs"
expect_fail "rfc-quantity: an annotation naming no read" "\`// rfc-quantity:\` needs \`READ: <why" rq
fresh rfcq; sed -i 's/^    ||| end > s.limit$/& \/\/ rfc-quantity: s.limit: the largest maximum stream data sent (RFC 9000 §19.10)/' "$qx/recv_stream.rs"
expect_fail "rfc-quantity: an annotation changes its root's digest" "re-review the vouches for $RR" rq
sed -i '/\ts\.limit\t/d' "$qop"; qredig
expect_pass "rfc-quantity: a cited annotation vouches for the read it names (open line deleted, digests re-pinned)" rqn
fresh rfcq; sed -i 's/^    ||| end > s.limit$/& \/\/ rfc-quantity: s.high: the largest received offset (RFC 9000 §19.10)/' "$qx/recv_stream.rs"; qredig
expect_fail "rfc-quantity: an annotation naming a read its line does not make" "\`// rfc-quantity: s.high:\` names no read on its line" rqn
fresh rfcq; printf 'use vstd::prelude::*;\n\nverus! {\n\npub open spec fn other(n: nat) -> bool {\n    n > 0 // rfc-quantity:\n}\n\n} // verus!\n' > "$qx/other.rs"
expect_fail "rfc-quantity: an empty annotation in a file no predicate reaches" "other.rs:6: \`// rfc-quantity:\` needs" rq
fresh rfcq; sed -i 's/final_size_trigger(s, off + len, fin)/crate::recv_stream::final_size_trigger(s, off + len, fin)/' "$qx/recv_stream.rs"; qredig
expect_pass "rfc-quantity: a path-qualified call is followed (digests re-pinned)" rqn
sed -i 's/c == FINAL_SIZE_ERROR \&\& /&crate::recv_stream::peek(s) \&\& /' "$qx/recv_stream.rs"
qadd recv_stream.rs 'pub open spec fn peek(s: SpecRecv) -> bool { s.high > 0 }'; qredig
expect_fail "rfc-quantity: a path-qualified call to a helper reading a field" "peek (from recv_allowed_err) reads \`s.high\`" rqn
fresh rfcq; sed -i 's/c == FINAL_SIZE_ERROR \&\& /crate::tp::peek(s) \&\& /' "$qx/recv_stream.rs"
qadd recv_stream.rs 'pub open spec fn peek(s: SpecRecv) -> bool { true }'
qadd tp.rs 'pub open spec fn peek(s: crate::recv_stream::SpecRecv) -> bool { s.high > 0 }'; qredig
expect_fail "rfc-quantity: a module-qualified call reaches that module's fn, not the caller's namesake" "peek (from recv_allowed_err) reads \`s.high\`" rqn
fresh rfcq; qadd tp.rs 'pub open spec fn peek(s: SpecTp) -> bool { true }'; qadd crypto_stream.rs 'pub open spec fn peek(s: CryptoStream) -> bool { true }'
sed -i 's/c == FINAL_SIZE_ERROR \&\& /peek(s) \&\& /' "$qx/recv_stream.rs"
expect_fail "rfc-quantity: an unqualified call the caller's module does not define, two modules do" "calls peek, which names 2 spec fns" rq
fresh rfcq; sed -i 's/None => largest_received_offset(s.ins),/None => largest_received_offset(SpecRecv { limit: 0, ..s }.ins),/' "$qx/recv_stream.rs"
expect_fail "rfc-quantity: a struct update reads the fields it does not set" "credit_before (from recv_allowed_err) reads \`..s\` (a struct update" rq
fresh rfcq; sed -i 's/c == FINAL_SIZE_ERROR \&\& /s.code_spec() == 0 \&\& \&/' "$qx/recv_stream.rs"
expect_fail "rfc-quantity: a *_spec() accessor" "recv_allowed_err reads \`s.code_spec()\` (a method" rq
fresh rfcq; sed -i 's/c == FINAL_SIZE_ERROR \&\& /vstd::arithmetic::power2::pow2(len) > 0 \&\& &/' "$qx/recv_stream.rs"
expect_fail "rfc-quantity: a call of a fn outside the scanned verus! blocks" "reads \`vstd::arithmetic::power2::pow2(..)\` (a fn that is not" rq
fresh rfcq; qadd recv_stream.rs 'pub open spec fn dup(n: nat) -> bool { n > 0 }'; qadd tp.rs 'pub open spec fn dup(n: nat) -> bool { n > 0 }'
sed -i 's/^    c == CRYPTO_BUFFER_EXCEEDED \&\& /&dup(len) \&\& /' "$qx/crypto_stream.rs"
expect_fail "rfc-quantity: a callee name two modules define" "calls dup, which names 2 spec fns" rq
# the system call's own standard as the reason, for start-up's roots alone
qsys() {  # qsys <crate> <reason>: a predicate over one system call in <crate>'s host.rs, its one read vouched for by <reason>
    fresh rfcq; mkdir -p "$tmp/rfcq/crates/$1/src"
    printf 'use vstd::prelude::*;\n\nverus! {\n\npub open spec fn allowed_open_err(last: Call) -> bool {\n    last matches Call::Open { .. } // no Call::Bind\n}\n\n} // verus!\n' > "$tmp/rfcq/crates/$1/src/host.rs"
    printf 'root\t%s::host::allowed_open_err\t-\nname\t%s::host::allowed_open_err\t%s::host::allowed_open_err\tlast\t%s\n' "$1" "$1" "$1" "$2" >> "$qal"
    qredig
}
qsys shell "POSIX.1 open: the call that failed, with its result"
expect_pass "rfc-quantity: a start-up predicate vouched for by its system call's standard" rqn
qsys quic "POSIX.1 open: the call that failed, with its result"
expect_fail "rfc-quantity: a system call's standard outside shell::host" "is a reason only for the roots of shell::host" rqn
qsys shell "POSIX.1: the call that failed, with its result"
expect_fail "rfc-quantity: a POSIX reason that names no call" "cites no \`RFC N §x\` and names no call" rqn
qsys shell "POSIX.1 bind: the call that failed, with its result"
expect_fail "rfc-quantity: a POSIX reason naming a call the predicate does not speak of (a comment does)" "names POSIX.1 bind, a call shell::host::allowed_open_err does not speak of" rqn
qsys shell "Linux open(2): the call that failed, with its result"
expect_fail "rfc-quantity: a Linux reason for a call POSIX.1 defines" "names Linux open, which is no call of SYS_CALLS" rqn
qann() {  # qann <crate> <reason>: the same, by an annotation
    qsys "$1" "$2"; sed -i '/\tlast\t/d' "$qal"
    sed -i "s|// no Call::Bind|// rfc-quantity: last: $2|" "$tmp/rfcq/crates/$1/src/host.rs"; qredig
}
qann shell "POSIX.1 open: the call that failed, with its result"
expect_pass "rfc-quantity: a start-up read annotated with its system call's standard" rqn
qann quic "POSIX.1 open: the call that failed, with its result"
expect_fail "rfc-quantity: an annotation with a system call's standard outside shell::host" "allowed_open_err reads \`last\`" rqn
qann shell "POSIX.1 bind: the call that failed, with its result"
expect_fail "rfc-quantity: an annotation naming a call the predicate does not speak of" "names POSIX.1 bind, a call shell::host::allowed_open_err does not speak of" rqn
qsys shell "POSIX.1 open: the call that failed, with its result"
sed -i 's/Call::Open/Call::Close/' "$tmp/rfcq/crates/shell/src/host.rs"
expect_fail "rfc-quantity: a start-up predicate edited under its vouches" "re-review the vouches for shell::host::allowed_open_err" rqn
fresh rfcq; sed -i 's/allowed_/permitted_/g' "$qx"/*.rs
expect_fail "rfc-quantity: no predicate" "no allowed_*err spec fn found" rq
fresh rfcq; rm "$qal"
expect_fail "rfc-quantity: no allowlist" "cannot read the allowlist" rq
fresh rfcq; rm "$qop"
expect_fail "rfc-quantity: no open ratchet" "cannot read the open ratchet" rq
fresh rfcq; rm -r "$tmp/rfcq/crates"
expect_fail "rfc-quantity: no crates/" "cannot scan crates/" rq
fresh rfcq; sed -i '/^root\tquic::allowed_tp_err\t/d' "$qal"
expect_fail "rfc-quantity: a predicate without a root line" "no \`root\` line for quic::tp::allowed_tp_err:" rq
fresh rfcq; printf 'name\t%s\tquic::recv_stream::flow_trigger\tconn_room\tthe connection credit left (RFC 9000 §4.1)\n' "$RR" >> "$qal"
sed -i '/\tconn_room\t/d' "$qop"
expect_fail "rfc-quantity: the allowlist grows without ALLOW_DIGEST" "the allowlist's digest is not ALLOW_DIGEST" rq
fresh rfcq; sed -i '/\tquic::crypto_allowed_err\tc\t/d' "$qal"; sed -i 's/c == CRYPTO_BUFFER_EXCEEDED \&\& //' "$qx/crypto_stream.rs"
printf 'name\t%s\tquic::recv_stream::flow_trigger\tconn_room\tthe connection credit left (RFC 9000 §4.1)\n' "$RR" >> "$qal"; sed -i '/\tconn_room\t/d' "$qop"
expect_fail "rfc-quantity: the allowlist swaps a stale line for a new one (same count)" "the allowlist's digest is not ALLOW_DIGEST" rq
fresh rfcq; sed -i 's/c == CRYPTO_BUFFER_EXCEEDED \&\& //' "$qx/crypto_stream.rs"; qredig
expect_fail "rfc-quantity: a stale allowlist line" "stale allowlist line, vouches for no read or call: name	quic::crypto_stream::crypto_allowed_err	quic::crypto_stream::crypto_allowed_err	c" rqn
fresh rfcq; sed -i 's/(RFC 9000 §19.8)$/(the frame)/' "$qal"
expect_fail "rfc-quantity: an allowlist reason citing no RFC section" "the reason cites no" rq
fresh rfcq; sed -i 's/credit_before(s) + conn_room/credit_before(s)/' "$qx/recv_stream.rs"; qredig
expect_fail "rfc-quantity: a stale open line" "stale open line, no such read" rqn
fresh rfcq; sed -i 's/\ts\.final_size\t4\t/\ts.final_size\t5\t/' "$qop"
expect_fail "rfc-quantity: an open count that is not the current count" "open line count 5, but" rq
fresh rfcq; sed -i 's/\t9c\t/\tlater\t/' "$qop"
expect_fail "rfc-quantity: an open line without an owner phase" "OWNER-PHASE" rq
fresh rfcq; grep -v $'\tconn_room\t' "$qop" > "$tmp/rfcq/old-open.txt"
expect_fail "rfc-quantity: an open line absent from the merge-base's" "open line not in the merge-base open ratchet" rq --old-open "$tmp/rfcq/old-open.txt"
fresh rfcq; sed 's/\ts\.final_size\t4\t/\ts.final_size\t3\t/' "$qop" > "$tmp/rfcq/old-open.txt"
expect_fail "rfc-quantity: an open count above the merge-base's" "open line count 4 above the merge-base's 3" rq --old-open "$tmp/rfcq/old-open.txt"
# scripts/rfc-quantity.sh's real git path, in a throwaway repo: a branch and main each add a read with its open line; no main.
qrepo() {  # qrepo <dir>: scripts, the two python tools and the fixture, one commit on main
    rm -rf "${tmp:?}/$1"; mkdir -p "$tmp/$1/tools"
    cp -r "$root/scripts" "$tmp/$1/scripts"; cp "$root/tools/acceptance.py" "$root/tools/rfc_quantity.py" "$root/tools/ratchet_walk.py" "$tmp/$1/tools/"
    cp -r "$fx/rfcq/crates" "$tmp/$1/crates"; cp "$fx/rfcq/tools/"*.txt "$tmp/$1/tools/"
    git -C "$tmp/$1" init -q -b main
    git -C "$tmp/$1" add -A
    gitc "$1" commit -qm base
}
qgrow() {  # qgrow <dir>: flow_trigger reads s.high, and the open ratchet lists it
    sed -i 's/^    ||| end > s.limit$/&\n    ||| end > s.high/' "$tmp/$1/crates/quic/src/recv_stream.rs"
    printf 'quic::recv_stream::recv_allowed_err\tquic::recv_stream::flow_trigger\ts.high\t1\t9c\trfc_recv'"'"'s running high (RFC 9000 §19.10)\n' >> "$tmp/$1/tools/rfc-quantity-open.txt"
    gitc "$1" commit -qam grow
}
qgate() { "$tmp/$1/scripts/rfc-quantity.sh" --allow-digest "$qdig"; }
qrepo q1; gitc q1 checkout -qb feat; qgrow q1
expect_fail "rfc-quantity.sh git: a branch adds an open line" "open line not in the merge-base open ratchet" qgate q1
qrepo q2; qgrow q2
expect_fail "rfc-quantity.sh git: main adds an open line (walk)" "ratchet-walk: tools/rfc-quantity-open.txt: HEAD is outside the floor" qgate q2
qrepo q3; gitc q3 branch -m main trunk
expect_fail "rfc-quantity.sh git: no main" "cannot resolve the merge-base" qgate q3
qrepo q4; gitc q4 checkout -qb feat; touch "$tmp/q4/x"; gitc q4 add x; gitc q4 commit -qm noop
expect_pass "rfc-quantity.sh git: unchanged open ratchet on a branch" qgate q4

# the baseline history walk (tools/ratchet_walk.py, R5): growth spread over direct commits on main, for each of the three
# ratchet files, with the last commit not growing it (so the HEAD^1 comparison alone passes).
gitrepo g5
echo "demo::extra" >> "$tmp/g5/tools/acceptance-baseline.txt"; gitc g5 commit -qam grow
touch "$tmp/g5/x"; gitc g5 add x; gitc g5 commit -qm noop
expect_fail "acceptance.sh git: growth over two direct commits on main" "ratchet-walk: tools/acceptance-baseline.txt: HEAD is outside the floor" gaccept g5
rcrepo rc12; gitc rc12 checkout -q main; gitc rc12 merge -q feat
echo "tls tls::flight::extra 9000000" >> "$tmp/rc12/tools/rlimit-ceilings.txt"
sed -i 's/quic::conn::small", "rlimit": 120000/tls::flight::extra", "rlimit": 9000000/' "$tmp/rc12/logs/tls.json"
gitc rc12 commit -qam grow; touch "$tmp/rc12/x"; gitc rc12 add x; gitc rc12 commit -qm noop
expect_fail "rlimit-ceilings.sh git: growth over two direct commits on main" "ratchet-walk: tools/rlimit-ceilings.txt: HEAD is outside the floor" rceil rc12
rcrepo rc13; gitc rc13 checkout -q main; gitc rc13 merge -q feat
sed -i 's/11648578/11648579/' "$tmp/rc13/logs/tls.json" "$tmp/rc13/tools/rlimit-ceilings.txt"; gitc rc13 commit -qam raise
touch "$tmp/rc13/x"; gitc rc13 add x; gitc rc13 commit -qm noop
expect_fail "rlimit-ceilings.sh git: a raised value over two direct commits on main" "above its lowest earlier value 11648578" rceil rc13
qrepo q5; qgrow q5; touch "$tmp/q5/x"; gitc q5 add x; gitc q5 commit -qm noop
expect_fail "rfc-quantity.sh git: growth over two direct commits on main" "ratchet-walk: tools/rfc-quantity-open.txt: HEAD is outside the floor" qgate q5
# the walk itself, on a plain file: a shrink then a re-grow, a legitimate shrink, a deletion then a re-add, a shallow clone.
walk() { python3 -I "$root/tools/ratchet_walk.py" "$tmp/$1" "$2" "$3"; }
wrepo() {  # wrepo <dir> <file> <content>: one commit on main
    rm -rf "${tmp:?}/$1"; mkdir -p "$tmp/$1/$(dirname "$2")"; git -C "$tmp/$1" init -q -b main
    printf '%s\n' "$3" > "$tmp/$1/$2"; git -C "$tmp/$1" add -A; gitc "$1" commit -qm base
}
wrepo w1 f 'a
b'
printf 'a\n' > "$tmp/w1/f"; gitc w1 commit -qam shrink
expect_pass "ratchet-walk: a legitimate shrink" walk w1 f lines
printf 'a\nb\n' > "$tmp/w1/f"; gitc w1 commit -qam regrow
expect_fail "ratchet-walk: a shrink then a re-grow" "HEAD is outside the floor" walk w1 f lines
wrepo w2 f 'c 
c fn 9000000'
printf 'c fn 9000000\n' > "$tmp/w2/f"; gitc w2 commit -qam noop
expect_fail "ratchet-walk: an unreadable ceilings line" "unreadable ceilings line" walk w2 f ceilings
wrepo w3 f 'c fn 9000000'
printf 'c fn 8500000\n' > "$tmp/w3/f"; gitc w3 commit -qam shrink
expect_pass "ratchet-walk: a lowered ceiling" walk w3 f ceilings
git -C "$tmp/w3" rm -q f; gitc w3 commit -qm delete
printf 'c fn 8600000\n' > "$tmp/w3/f"; git -C "$tmp/w3" add f; gitc w3 commit -qm readd
expect_fail "ratchet-walk: a deletion then a re-add above the last copy" "above its lowest earlier value 8500000" walk w3 f ceilings
rm -rf "${tmp:?}/w4"; git clone -q --depth 1 "file://$tmp/w1" "$tmp/w4"
expect_fail "ratchet-walk: a shallow clone" "shallow" walk w4 f lines
wrepo w6 f 'a
b'
printf 'a\n' > "$tmp/w6/f"; gitc w6 commit -qam shrink
printf 'a\nb\n' > "$tmp/w6/f"
expect_fail "ratchet-walk: an uncommitted re-grow after a committed shrink" "the working tree is outside the floor" walk w6 f lines
wrepo w7 f 'c fn 9000000
c fn 8000001'
expect_fail "ratchet-walk: a duplicate ceilings key in a committed copy" "duplicate ceilings line" walk w7 f ceilings
# floor semantics: growth shrunk back before HEAD passes (a fast-forwarded WIP commit); growth beyond the floor fails.
wrepo w8 f 'a
b'
printf 'a\nb\nc\n' > "$tmp/w8/f"; gitc w8 commit -qam wip
printf 'a\n' > "$tmp/w8/f"; gitc w8 commit -qam fix
expect_pass "ratchet-walk: transient growth shrunk back (a fast-forward of a branch)" walk w8 f lines
printf 'a\nb\n' > "$tmp/w8/f"; gitc w8 commit -qam regrow
expect_fail "ratchet-walk: a shrink then a re-grow beyond the shrunk floor" "HEAD is outside the floor" walk w8 f lines
# no reset: a raised ceiling fails, and a commit message that looks like a trailer changes nothing.
wrepo w9 tools/c 'c fn 9000000'
printf 'c fn 9100000\n' > "$tmp/w9/tools/c"; printf 'x\n' > "$tmp/w9/Cargo.lock"; git -C "$tmp/w9" add -A
gitc w9 commit -qm "upgrade" -m "Ratchet-Reset: tools/c: measured values shift"
expect_fail "ratchet-walk: a raised ceiling fails whatever the commit message says" "above its lowest earlier value 9000000" walk w9 tools/c ceilings
# ids against a branch's base: a conflict marker that one of its commits had is no row; a row in the same commit is.
wids() { python3 -I "$root/tools/ratchet_walk.py" "$tmp/$1" f ids base; }
wrepo w10 f "$(printf 'a\topen')"
git -C "$tmp/w10" tag base
printf 'a\topen\n%s HEAD\nb\topen\n%s\n%s x\n' '<<<<<<<' '=======' '>>>>>>>' > "$tmp/w10/f"; gitc w10 commit -qam markers
printf 'a\topen\nb\topen\n' > "$tmp/w10/f"; gitc w10 commit -qam resolved
expect_pass "ratchet-walk: a conflict marker taken out again" wids w10
printf 'a\topen\n' > "$tmp/w10/f"; gitc w10 commit -qam lost
expect_fail "ratchet-walk: a row lost with the markers" "b was removed" wids w10
wrepo w5 f 'a'
expect_fail "ratchet-walk: a git error (path outside any repo)" "failed" walk w5/nonexistent f lines

# mutant registry (scripts/mutants.sh, C6), in throwaway git repos holding the acceptance fixture crate as crates/demo/src/acc.rs
# and the one-row registry of tools/gate-demos/mutants. check: a patch that no longer applies, a missing patch, an empty or
# missing tsv, a duplicate id, an orphan patch, a patch outside its row's crate, a bad regex, a wildcard fn, a patch
# that applies only at an offset, an allowed_*err predicate with no row or named only in a row's origin. Path-dependency
# patches and the loop-invariant kinds have their own fixture (mutants-dep, below). run (real Verus, seconds:
# MUTANTS_TARGET_DIR keeps vstd built across runs): the killed mutant (with its named test) passes; a mutant that still
# verifies, a named test that does not FAIL, one that fails unmutated, a misspelt test and a missing fn fail; a dirty
# crates/ is refused, and so is a Verus other than the pin's or none at all. Its parallel workers: two of them assemble the
# run file in tsv order; a bad MUTANTS_JOBS, a held output-dir lock, a worker outside its own session or not run's child,
# and a dead worker fail; a TERM leaves no worker process and no worktree. The verdict on canned Verus output: rlimit, no
# or two JSON objects, another fn checked, a non-matching error kind, another Verus version or commit, no verus object. The
# main gate (every commit at main's tip): passes after a --no-ff merge or a fast-forward with a fresh run file, and the fresh
# run there reproduces it; fails with none (also detached), crates/ or Cargo.toml changed after the run, a fast-forward
# without a run, main's own crates/ change in the merge, a fail line, a missing or extra id, an edited tsv or patch, a `#`
# line naming another Verus or none, or no main; on the branch, check only. A run file forged from git alone (audit F4)
# passes the gate but fails the fresh run. mutants.py same: equal, differing, missing and empty files.
pin_v=$(sed -n 's/^version //p' "$root/tools/verus-pin.txt"); pin_c=$(sed -n 's/^commit //p' "$root/tools/verus-pin.txt")
[ -n "$pin_v" ] && [ -n "$pin_c" ] || die "tools/verus-pin.txt lacks a version or commit line"
export MUTANTS_TARGET_DIR="${MUTANTS_DEMO_TARGET:-$root/target/mutants-demo}"
mrepo() {  # mrepo <dir>: scripts, tools/mutants.py and the fixture, one commit on main, then branch feat
    rm -rf "${tmp:?}/$1"; mkdir -p "$tmp/$1/tools"
    cp -r "$root/scripts" "$tmp/$1/scripts"; cp "$root/tools/mutants.py" "$root/tools/acceptance.py" "$root/tools/verus-pin.txt" "$tmp/$1/tools/"; printf '# fixture: no features\n' > "$tmp/$1/tools/verus-features.txt"
    cp -r "$fx/mutants/Cargo.toml" "$fx/mutants/Cargo.lock" "$fx/mutants/crates" "$root/rust-toolchain.toml" "$tmp/$1/"
    cp -r "$fx/mutants/tools/mutants.tsv" "$fx/mutants/tools/mutants-changes.txt" "$fx/mutants/tools/mutants" "$tmp/$1/tools/"
    cp "$fx/acceptance/crates/demo/src/lib.rs" "$tmp/$1/crates/demo/src/acc.rs"
    printf '/.worktrees/\n/target/\n' > "$tmp/$1/.gitignore"
    git -C "$tmp/$1" init -q -b main
    git -C "$tmp/$1" add -A
    gitc "$1" commit -qm base
    gitc "$1" checkout -qb feat
}
mut() { d=$1; shift; "$tmp/$d/scripts/mutants.sh" "$@"; }
mchg() {  # mchg <dir> <id>: record <id>'s patch's changed-lines digest, as a reviewed new mutant would
    printf '%s %s\n' "$2" "$(python3 -I "$root/tools/mutants.py" changes "$tmp/$1/tools/mutants/$2.patch")" >> "$tmp/$1/tools/mutants-changes.txt"
}
nowt() {  # nowt <dir> <name>: no mutants-* worktree left in $tmp/<dir> (a failing git worktree list is a failure)
    wl=$(git -C "$tmp/$1" worktree list --porcelain) || die "$2: git worktree list failed"
    case $wl in *"/mutants-"*) die "$2: worktree left behind:
$wl" ;; esac
}
# until_or_ended <pid> <cmd..>: poll <cmd> every 0.1 s until it passes (0) or process <pid> has ended (1). The wait is on
# state, never a time bound, so machine load cannot fail it. It has no clock guard of its own: the awaited `mutants.sh run`
# ends by itself (its Verus runs finish), and that is what ends this loop. `kill -0` sees an ended child only because the shell
# here is bash (every script's first line), which reaps background jobs; under dash an unreaped zombie would keep the loop going.
until_or_ended() { up=$1; shift; until "$@"; do kill -0 "$up" 2> /dev/null || return 1; sleep 0.1; done; }
# rlreplay.py starts on a log that stopped growing: one it replayed too early is replayed again when it is complete.
rplfresh; rm "$rpl/done"; cp "$rpl/l/conn.smt_transcript" "$tmp/rpl-full"
awk '{ print } /^;;;<<<$/ && ++k == 10 { exit }' "$tmp/rpl-full" > "$rpl/l/conn.smt_transcript"
STUB_LOG="$tmp/rpl-runs" rpl > "$tmp/rpl-early.log" 2>&1 &
rp=$!
rplran() { [ -e "$tmp/rpl-runs" ] && [ "$(wc -l < "$tmp/rpl-runs")" -ge 4 ]; }
until_or_ended "$rp" rplran || die "rlreplay: ended before its early replays: $(cat "$tmp/rpl-early.log")"
cp "$tmp/rpl-full" "$rpl/l/conn.smt_transcript"; echo 0 > "$rpl/done"
wait "$rp" || die "rlreplay: a log completed after its early replay: $(cat "$tmp/rpl-early.log")"
cp "$rpl/o/seed-2.json" "$tmp/rpl-2.json"; rplfresh; rpl > /dev/null
cmp "$rpl/o/seed-2.json" "$tmp/rpl-2.json" || die "rlreplay: an early replay of a log that grew stood"
echo "gate-demos: rlreplay: a log replayed before it was complete is replayed again"
mrepo m1
expect_pass "mutants check" mut m1 check
sed -i 's/if n > 10 { Err(7) }/if n > 10 { Err(9) }/' "$tmp/m1/crates/demo/src/acc.rs"
expect_fail "mutants check: patch that does not apply" "D-kill.patch does not apply" mut m1 check
mrepo m2
rm "$tmp/m2/tools/mutants/D-kill.patch"
expect_fail "mutants check: missing patch" "cannot read" mut m2 check
mrepo m2
sed -i '/^D-kill/d' "$tmp/m2/tools/mutants.tsv"; rm "$tmp/m2/tools/mutants/D-kill.patch"
expect_fail "mutants check: empty tsv" "has no rows" mut m2 check
rm "$tmp/m2/tools/mutants.tsv"
expect_fail "mutants check: no tsv" "mutants: no " mut m2 check
mrepo m2
sed -i 's/^D-kill.*/&\n&/' "$tmp/m2/tools/mutants.tsv"
expect_fail "mutants check: duplicate id" "duplicate id D-kill" mut m2 check
mrepo m2
cp "$fx/mutants/live.patch" "$tmp/m2/tools/mutants/D-live.patch"
expect_fail "mutants check: patch without a row" "patch without a row: D-live" mut m2 check
mrepo m2
sed -i 's#crates/demo/#crates/wire/#g' "$tmp/m2/tools/mutants/D-kill.patch"
expect_fail "mutants check: patch outside its row's crate" "outside crates/demo/ and its path dependencies (none)" mut m2 check
# 9b3 Task 12 fix round 2b (RCA docs/rca/2026-11-23-mutant-patch-absorbs-edit.md): each patch's changed lines are
# pinned in tools/mutants-changes.txt. A patch regenerated from a dirty tree (git apply, git diff, git checkout) carries
# the tree's other edit and the source loses it: check fails. Regenerated from a clean tree after lines moved: passes.
mrepo m2
printf '// an edit not yet committed\n' >> "$tmp/m2/crates/demo/src/acc.rs"
git -C "$tmp/m2" apply tools/mutants/D-kill.patch; git -C "$tmp/m2" diff -- crates/demo/src/acc.rs > "$tmp/m2/tools/mutants/D-kill.patch"
git -C "$tmp/m2" checkout -q -- crates/demo/src/acc.rs
expect_fail "mutants check: a patch regenerated from a dirty tree" "D-kill.patch: its changed lines differ from the ones recorded" mut m2 check
mrepo m2
sed -i '1i // a line that moves the mutation down' "$tmp/m2/crates/demo/src/acc.rs"; gitc m2 commit -qam moved
git -C "$tmp/m2" apply -C1 tools/mutants/D-kill.patch; git -C "$tmp/m2" diff -- crates/demo/src/acc.rs > "$tmp/m2/tools/mutants/D-kill.patch"
git -C "$tmp/m2" checkout -q -- crates/demo/src/acc.rs
expect_pass "mutants check: a patch regenerated from a clean tree after its lines moved" mut m2 check
mrepo m2
sed -i '/^D-kill /d' "$tmp/m2/tools/mutants-changes.txt"
expect_fail "mutants check: a row whose patch has no recorded changed lines" "no line for D-kill" mut m2 check
# 9b3 final review B-M4: a digest line whose row was deleted is a stale pin
mrepo m2
printf 'D-gone 0123456789abcdef\n' >> "$tmp/m2/tools/mutants-changes.txt"
expect_fail "mutants check: a recorded digest whose row was deleted" "a line for D-gone, which has no row" mut m2 check
mrepo m2
rm "$tmp/m2/tools/mutants-changes.txt"
expect_fail "mutants check: no tools/mutants-changes.txt" "cannot read" mut m2 check
mrepo m2
sed -i 's/postcondition not satisfied/postcondition (not/' "$tmp/m2/tools/mutants.tsv"
expect_fail "mutants check: regex that does not compile" "regex does not compile" mut m2 check
mrepo m2
sed -i 's/\tacc\tdemo\t/\tacc\tdemo*\t/' "$tmp/m2/tools/mutants.tsv"
expect_fail "mutants check: wildcard fn" "must be a plain path" mut m2 check
mrepo m2
sed -i '1i // one line more' "$tmp/m2/crates/demo/src/acc.rs"
expect_fail "mutants check: patch that applies only at an offset" "applies only with an offset" mut m2 check
mrepo m2
sed -i 's/^verus! {$/verus! {\npub open spec fn other_allowed_err(c: u64) -> bool { c == 9 }/' "$tmp/m2/crates/demo/src/acc.rs"
expect_fail "mutants check: an allowed_*err predicate with no row" "allowed predicate with no mutant row (name it in a row's fn or regex column): other_allowed_err" mut m2 check

mrepo m2
sed -i 's/^verus! {$/verus! {\npub open spec fn other_allowed_err(c: u64) -> bool { c == 9 }/' "$tmp/m2/crates/demo/src/acc.rs"
sed -i 's/^\(D-kill.*\)$/\1 other_allowed_err/' "$tmp/m2/tools/mutants.tsv"
expect_fail "mutants check: an allowed_*err predicate named only in a row's origin" "allowed predicate with no mutant row (name it in a row's fn or regex column): other_allowed_err" mut m2 check
mrepo m2
cp "$tmp/m2/crates/demo/src/acc.rs" "$tmp/m2/crates/demo/src/acc2.rs"
expect_fail "mutants check: two allowed_*err predicates of one name" "two allowed predicates of one name" mut m2 check

# sc-mutant-compile (docs/rca/2026-12-22-mutant-compile.md): a patch that applies but does not compile, beside one that
# does (the batch is halved to name it); run's own verdict for it, which is no kill.
mrepo m2
printf 'pub fn two() -> u64 { 2 }\npub fn three() -> u64 { 3 }\npub fn four() -> u64 { 4 }\npub fn five() -> u64 { 5 }\n' > "$tmp/m2/crates/demo/src/lib.rs.new"
cat "$tmp/m2/crates/demo/src/lib.rs" >> "$tmp/m2/crates/demo/src/lib.rs.new"; mv "$tmp/m2/crates/demo/src/lib.rs.new" "$tmp/m2/crates/demo/src/lib.rs"
gitc m2 commit -qam two; sed -i 's/{ 2 }/{ nosuch }/' "$tmp/m2/crates/demo/src/lib.rs"
git -C "$tmp/m2" diff > "$tmp/m2/tools/mutants/D-stale.patch"; git -C "$tmp/m2" checkout -q -- crates
mchg m2 D-stale; sed -i 's/^D-kill\(.*\)/&\nD-stale\1/' "$tmp/m2/tools/mutants.tsv"
expect_pass "mutants registry: the stale patch applies" mut m2 registry
expect_fail "mutants check: a patch that applies but does not compile" "D-stale.patch applies but does not compile" mut m2 check
gitc m2 add -A; gitc m2 commit -qm stale
expect_fail "mutants run: a patch that does not compile is no kill" "D-stale: DOES NOT COMPILE" mut m2 run D-stale

# run, for real: the fixture's mutant is killed (and the run file written); a mutant that still verifies; a dirty tree.
mrepo m3
expect_pass "mutants run: killed mutant" mut m3 run
grep -qx "crates $(git -C "$tmp/m3" rev-parse HEAD:crates)" "$tmp/m3/tools/mutants-last-run.txt" || die "mutants run: run file lacks the crates tree"
nowt m3 "mutants run"
[ "$(git -C "$tmp/m3" status --porcelain)" = "?? tools/mutants-last-run.txt" ] || die "mutants run: the caller's tree changed beyond the run file:
$(git -C "$tmp/m3" status --porcelain)"
echo "gate-demos: mutants run: caller's tree unchanged except tools/mutants-last-run.txt"
# run with two workers (MUTANTS_JOBS=2, one row each): both kills land in the run file in tsv order, no worktree left.
mrepo m3j
cp "$tmp/m3j/tools/mutants/D-kill.patch" "$tmp/m3j/tools/mutants/D-kill2.patch"
awk -F'\t' -v OFS='\t' '{ print } $1 == "D-kill" { $1 = "D-kill2"; print }' "$tmp/m3j/tools/mutants.tsv" > "$tmp/m3j.tsv"
mv "$tmp/m3j.tsv" "$tmp/m3j/tools/mutants.tsv"
mchg m3j D-kill2
git -C "$tmp/m3j" add -A
gitc m3j commit -qm two
mj() { MUTANTS_JOBS=2 mut m3j run; }
expect_pass "mutants run: two workers" mj
[ "$(awk '!/^#/ && $2 == "pass" { printf "%s ", $1 }' "$tmp/m3j/tools/mutants-last-run.txt")" = "D-kill D-kill2 " ] || die "mutants run: two workers: run file lacks D-kill and D-kill2 in order:
$(cat "$tmp/m3j/tools/mutants-last-run.txt")"
nowt m3j "mutants run: two workers"
echo "gate-demos: mutants run: two workers: both rows in tsv order, no worktree left"
# mutants.py assemble (the workers' result lines): a row with no line (a worker stopped early), two lines, a line for no row.
printf 'A\tc\nB\tc\n' > "$tmp/as.rows"
printf 'A pass a1\n' > "$tmp/as.0"
printf 'B nocompile b1\n' > "$tmp/as.1"
printf 'C pass c1\n' > "$tmp/as.2"
expect_pass "mutants.py assemble" python3 -I "$root/tools/mutants.py" assemble "$tmp/as.rows" "$tmp/as.1" "$tmp/as.0"
expect_fail "mutants.py assemble: a row with no line" "no result line for B" python3 -I "$root/tools/mutants.py" assemble "$tmp/as.rows" "$tmp/as.0"
expect_fail "mutants.py assemble: two lines for a row" "A has two result lines" python3 -I "$root/tools/mutants.py" assemble "$tmp/as.rows" "$tmp/as.0" "$tmp/as.0" "$tmp/as.1"
expect_fail "mutants.py assemble: a line for no row" "result lines for no row: C" python3 -I "$root/tools/mutants.py" assemble "$tmp/as.rows" "$tmp/as.0" "$tmp/as.1" "$tmp/as.2"
# run's workers: a bad MUTANTS_JOBS; another run (or a killed run's orphaned workers) holding the output dir's lock; a
# worker that is not a session leader, or not run's child; a run whose worker dies (a fake setsid that starts no session).
mrepo m7
expect_fail "mutants run: MUTANTS_JOBS=0" "MUTANTS_JOBS must be a positive integer, not '0'" env MUTANTS_JOBS=0 "$tmp/m7/scripts/mutants.sh" run
mkdir -p "$tmp/m7/target/mutants"
expect_fail "mutants run: another run holds the output dir" "still holds $tmp/m7/target/mutants/.lock" flock "$tmp/m7/target/mutants/.lock" "$tmp/m7/scripts/mutants.sh" run
expect_fail "mutants worker: not a session leader" "worker: not a session leader" mut m7 worker a b c
expect_fail "mutants worker: not started by run" "worker: not started by mutants.sh run" setsid -w "$tmp/m7/scripts/mutants.sh" worker a b c
mkdir -p "$tmp/fakesetsid"; printf '#!/bin/sh\nexec "$@"\n' > "$tmp/fakesetsid/setsid"; chmod +x "$tmp/fakesetsid/setsid"
expect_fail "mutants run: a worker dies" "1 of 1 mutant workers died" env PATH="$tmp/fakesetsid:$PATH" "$tmp/m7/scripts/mutants.sh" run
nowt m7 "mutants run: a worker dies"
# a worker that dies leaving a TERM-ignoring straggler in its group (a fake git fails the worker's reset after starting
# it): the run drains the dead worker's group, KILL included.
straggler="sh -c \"trap '' TERM; exec sleep 600\" < /dev/null > /dev/null 2>&1 &"
mkdir -p "$tmp/deadgit"
# shellcheck disable=SC2016 # the $ is for the stub script written here
printf '#!/bin/sh\ncase $3 in reset)\n    %s\n    ps -o sid= -p $$ | tr -d " " >> %s\n    exit 1 ;;\nesac\nexec %s "$@"\n' "$straggler" "$tmp/deadgit/sids" "$(command -v git)" > "$tmp/deadgit/git"
chmod +x "$tmp/deadgit/git"
expect_fail "mutants run: a worker dies leaving a TERM-ignoring straggler" "1 of 1 mutant workers died" env PATH="$tmp/deadgit:$PATH" "$tmp/m7/scripts/mutants.sh" run
ds=$(cat "$tmp/deadgit/sids") || die "mutants run: dead worker: the fake git recorded no session"
rc=0
pgrep -s "$ds" > /dev/null || rc=$?
[ "$rc" -eq 1 ] || die "mutants run: dead worker: its session $ds still has processes, or pgrep failed (rc=$rc):
$(ps -s "$ds" -o pid,args || true)"
nowt m7 "mutants run: a worker dies leaving a straggler"
echo "gate-demos: mutants run: a dead worker's straggler is killed"
# a run stopped by TERM while its worker runs Verus (rust_verify in its session), with a TERM-ignoring straggler beside it
# (a cargo wrapper starts one), and TERMed again while it stops: the worker's whole session is gone (the straggler only
# by KILL) and so are the worktrees.
mrepo mt
mkdir -p "$tmp/stragcargo"
printf '#!/bin/sh\n%s\nexec %s "$@"\n' "$straggler" "$(command -v cargo)" > "$tmp/stragcargo/cargo"
chmod +x "$tmp/stragcargo/cargo"
env PATH="$tmp/stragcargo:$PATH" "$tmp/mt/scripts/mutants.sh" run > "$tmp/mt.out" 2>&1 &
rp=$!
busy() { wp=$(pgrep -o -f "$tmp/mt/scripts/mutants.sh worker") && pgrep -s "$wp" -x rust_verify > /dev/null; }
until_or_ended "$rp" busy || { wait "$rp" || true; die "mutants run: TERM: the run ended before a worker ran Verus (rust_verify):
$(cat "$tmp/mt.out")"; }
kill -TERM "$rp"
# stop is draining once Verus is gone from the worker's session (the straggler holds the group for 10 s)
verus_gone() { ! pgrep -s "$wp" -x rust_verify > /dev/null; }
until_or_ended "$rp" verus_gone || true
kill -TERM "$rp" 2> /dev/null || true
rc=0
wait "$rp" || rc=$?
[ "$rc" -ne 0 ] || die "mutants run: TERM: the run exited 0"
rc=0
pgrep -s "$wp" > /dev/null || rc=$?
[ "$rc" -eq 1 ] || die "mutants run: TERM: the worker's session $wp still has processes, or pgrep failed (rc=$rc):
$(ps -s "$wp" -o pid,args || true)"
nowt mt "mutants run: TERM"
echo "gate-demos: mutants run: TERM mid-Verus, and again while stopping, stops the worker's whole session and removes the worktrees"
mrepo m4
cp "$fx/mutants/live.patch" "$tmp/m4/tools/mutants/D-live.patch"
printf 'D-live\tdemo\tacc\tdemo\t-\tpostcondition not satisfied\tgate-demos: n > 11 keeps the clause\n' >> "$tmp/m4/tools/mutants.tsv"
mchg m4 D-live
gitc m4 add -A; gitc m4 commit -qm live
expect_fail "mutants run: a mutant that still verifies" "the mutant still verifies acc::demo" mut m4 run D-live
nowt m4 "mutants run: after a failure"
mkdir -p "$tmp/fakeverus"; printf '#!/bin/sh\necho Verus\necho "  Version: 0.2025.01.01.0000000"\n' > "$tmp/fakeverus/verus"; chmod +x "$tmp/fakeverus/verus"
expect_fail "mutants run: another Verus on VERUS_HOME" "verus --version names 0.2025.01.01.0000000, tools/verus-pin.txt says $pin_v" env VERUS_HOME="$tmp/fakeverus" "$tmp/m4/scripts/mutants.sh" run
expect_fail "mutants run: no Verus at all (VERUS_HOME missing, none on PATH)" "verus --version failed" env VERUS_HOME="$tmp/noverus" PATH=/usr/bin:/bin "$tmp/m4/scripts/mutants.sh" run
mrepo m5
printf '// dirty\n' >> "$tmp/m5/crates/demo/src/acc.rs"
expect_fail "mutants run: uncommitted crates/" "uncommitted changes" mut m5 run
# run's tests branch and fn name: each row edit is committed (run uses HEAD), then one real run.
mrow() {  # mrow <dir> <sed expr on the D-kill row>: a fresh repo whose row is edited and committed
    mrepo "$1"; sed -i "/^D-kill/$2" "$tmp/$1/tools/mutants.tsv"; gitc "$1" commit -qam row
}
mrow m6 's/acc:demo_eleven_is_err7/acc:demo_three_is_ok/'
expect_fail "mutants run: a named test that still passes on the mutant" "test demo/acc:demo_three_is_ok did not print '... FAILED'" mut m6 run D-kill
mrow m6 's/acc:demo_eleven_is_err7/acc:demo_three_is_err/'
expect_fail "mutants run: a named test that fails unmutated" "unmutated: test demo/acc:demo_three_is_err did not print '... ok'" mut m6 run D-kill
mrow m6 's/acc:demo_eleven_is_err7/acc:demo_eleven_is_er7/'
expect_fail "mutants run: a misspelt test name" "test demo/acc:demo_eleven_is_er7 did not print '... ok'" mut m6 run D-kill
mrow m6 's/\tacc\tdemo\t/\tacc\tdemo2\t/'
expect_fail "mutants run: a fn name that is not in the module" "D-kill.clean.json: a VIR error, or not a --verify-function run" mut m6 run D-kill

# the run of record never takes an answer from a Z3 stand-in (tools/incr; its own tools/incr/selftest.sh is run by prepush.sh)
expect_fail "verify.sh: a stand-in for Z3" "VERUS_Z3_PATH is set" env VERUS_Z3_PATH="$root/tools/incr/z3.py" "$root/scripts/verify.sh"
# --no-cheating cannot ride on a cache: cargo verus does not fingerprint verus args, so after an unflagged build a bare
# flagged `cargo verus focus` finds the crate fresh and checks nothing. Each flagged script cleans the crate first, so
# after an unflagged build of a crate holding `assume(false)`, quick.sh, rlimit-seeds.sh, rlimit-gate.sh and mutants.sh
# each fail on the flag. The fixture: rlimit-gate.sh's crate names, each but os one trivial proof fn; quic gets
# the assume.
vh="${VERUS_HOME:-$HOME/.local/opt/verus/$pin_v/verus-x86-linux}"
nc=$tmp/nc
rm -rf "$nc"; mkdir -p "$nc/tools"
cp -r "$root/scripts" "$nc/scripts"; cp "$root/tools/quick.py" "$root/tools/rl.py" "$root/tools/rlseeds.py" "$root/tools/ratchet_walk.py" "$root/tools/verus-pin.txt" \
    "$nc/tools/"
cp -r "$root/tools/incr" "$nc/tools/incr"  # quick.sh runs Verus under it
: > "$nc/tools/rlimit-ceilings.txt"; printf '# fixture: no features\n' > "$nc/tools/verus-features.txt"
cp "$fx/mutants/Cargo.lock" "$root/rust-toolchain.toml" "$nc/"
printf '[workspace]\nmembers = ["crates/*"]\nresolver = "2"\n' > "$nc/Cargo.toml"
for c in wire byteq crypto ctcore ctmir h3 tls loader quic quictls shell textgate os; do
    mkdir -p "$nc/crates/$c/src"
    sed "s/^name = \"demo\"/name = \"$c\"/" "$fx/mutants/crates/demo/Cargo.toml" > "$nc/crates/$c/Cargo.toml"
    printf 'use vstd::prelude::*;\n\nverus! {\n\nproof fn p()\n    ensures\n        true,\n{\n}\n\n} // verus!\n' > "$nc/crates/$c/src/lib.rs"
done
printf 'use vstd::prelude::*;\n' > "$nc/crates/os/src/lib.rs"  # adapter code: rlimit-gate.sh fails an os with proofs
git -C "$nc" init -q -b main; git -C "$nc" add -A; gitc nc commit -qm base  # rlimit-ceilings.sh reads main
export CARGO_TARGET_DIR="$MUTANTS_TARGET_DIR/nc"
ncq() { "$nc/scripts/quick.sh" quic; }
ncs() { env RS_OUT="$nc/rs" "$nc/scripts/rlimit-seeds.sh" quic 1 || { cat "$nc/rs/quic/seed-0.err"; return 1; }; }
ncg() { env RL_OUT="$nc/rl" "$nc/scripts/rlimit-gate.sh" "$nc"; }
expect_pass "quick.sh: the flag fixture" ncq
expect_pass "rlimit-seeds.sh: the flag fixture" ncs
expect_pass "rlimit-gate.sh: the flag fixture" ncg
sed -i 's/^{$/{\n    assume(false);/' "$nc/crates/quic/src/lib.rs"
# ncb: the unflagged build that leaves quic fresh in focus's cache
ncb() { (cd "$nc/crates/quic" && PATH="$vh:$PATH" cargo verus focus) > "$nc/unflagged.log" 2>&1 || die "the unflagged build of the flag fixture failed: $(cat "$nc/unflagged.log")"; }
ncb
expect_fail "quick.sh: assume(false) after an unflagged build" "assume/admit not allowed with --no-cheating" ncq
ncb
expect_fail "rlimit-seeds.sh: assume(false) after an unflagged build" "assume/admit not allowed with --no-cheating" ncs
ncb
expect_fail "rlimit-gate.sh: assume(false) after an unflagged build" "assume/admit not allowed with --no-cheating" ncg
unset CARGO_TARGET_DIR
mrepo mnc
# in the lemma, on its own line 13, so D-kill.patch still applies exactly
sed -i '13s/^{$/{ assume(false);/' "$tmp/mnc/crates/demo/src/acc.rs"
grep -q '^{ assume(false);$' "$tmp/mnc/crates/demo/src/acc.rs" || die "mutants fixture: the assume(false) edit did not apply"
gitc mnc commit -qam assume
(cd "$tmp/mnc/crates/demo" && CARGO_TARGET_DIR="$MUTANTS_TARGET_DIR/w0" PATH="$vh:$PATH" cargo verus focus) > "$tmp/mnc.log" 2>&1 || die "the unflagged build of the mutants fixture failed: $(cat "$tmp/mnc.log")"
# its unmutated run fails, and the flag's message is in that run's log
mncr() { mut mnc run || { cat "$tmp/mnc/target/mutants/D-kill.clean.log"; return 1; }; }
expect_fail "mutants run: assume(false) after an unflagged build" "assume/admit not allowed with --no-cheating" mncr
nowt mnc "mutants run: assume(false)"

# a patch in a path dependency, and the loop-invariant kinds (tools/gate-demos/mutants-dep: crate top depends on dep).
# check: a dependency patch passes; a patch outside the row's crate and its path dependencies, and a row crate without a
# Cargo.toml, fail. run: the dependency patch is killed in top only after dep verifies whole on its own, and both loop-
# invariant kinds are kills; a dependency patch that breaks dep's own proof is refused, though top's fn fails on it too.
mdrepo() {  # mdrepo <dir>: as mrepo, with the mutants-dep fixture
    rm -rf "${tmp:?}/$1"; mkdir -p "$tmp/$1/tools"
    cp -r "$root/scripts" "$tmp/$1/scripts"; cp "$root/tools/mutants.py" "$root/tools/acceptance.py" "$root/tools/verus-pin.txt" "$tmp/$1/tools/"; printf '# fixture: no features\n' > "$tmp/$1/tools/verus-features.txt"
    cp -r "$fx/mutants-dep/Cargo.toml" "$fx/mutants-dep/Cargo.lock" "$fx/mutants-dep/crates" "$root/rust-toolchain.toml" "$tmp/$1/"
    cp -r "$fx/mutants-dep/tools/mutants.tsv" "$fx/mutants-dep/tools/mutants-changes.txt" "$fx/mutants-dep/tools/mutants" "$tmp/$1/tools/"
    printf '/.worktrees/\n/target/\n' > "$tmp/$1/.gitignore"
    git -C "$tmp/$1" init -q -b main
    git -C "$tmp/$1" add -A
    gitc "$1" commit -qm base
    gitc "$1" checkout -qb feat
}
mdrepo d1
expect_pass "mutants check: a patch in a path dependency" mut d1 check
expect_pass "mutants run: a dependency patch killed in the dependent crate, and both loop-invariant kinds" mut d1 run
mdrepo d2
sed -i 's/^X-before\ttop\t/X-before\tdep\t/' "$tmp/d2/tools/mutants.tsv"
expect_fail "mutants check: a patch outside the row's crate and its path dependencies" "outside crates/dep/ and its path dependencies (none)" mut d2 check
mdrepo d2
rm "$tmp/d2/crates/top/Cargo.toml"
expect_fail "mutants check: the row's crate has no Cargo.toml" "cannot read" mut d2 check
mdrepo d3
cp "$fx/mutants-dep/depbad.patch" "$tmp/d3/tools/mutants/X-depbad.patch"
printf 'X-depbad\ttop\tm\tquad\t-\tpostcondition not satisfied.*r == 4 \\* n\tgate-demos: double ensures 2n + 1, code unchanged\n' >> "$tmp/d3/tools/mutants.tsv"
mchg d3 X-depbad
gitc d3 add -A; gitc d3 commit -qm depbad
expect_fail "mutants run: a dependency patch that breaks the dependency's own proof" "the patched dependency dep does not verify on its own" mut d3 run X-depbad

# the verdict on canned Verus output (tools/mutants.py killed/clean): a passing kill first.
v=$tmp/verdict
vj() {  # vj <errors> <success> [extra fn]: a one-object Verus JSON with demo::acc::demo checked
    x=; [ -z "${3:-}" ] || x=", {\"function\": \"$3\", \"rlimit\": 5, \"success\": true}"
    printf '{"verus": {"version": "%s", "commit": "%s", "toolchain": "1.98.1-x86_64-unknown-linux-gnu"}, "verification-results": {"encountered-error": false, "encountered-vir-error": false, "verified": %s, "errors": %s, "is-verifying-entire-crate": false}, "times-ms": {"smt": {"smt-run-module-times": [{"function-breakdown": [{"function": "demo::acc::demo", "rlimit": 900, "success": %s}%s]}]}}}\n' \
        "${VJ_VERSION:-$pin_v}" "${VJ_COMMIT:-$pin_c}" "$((1 - $1))" "$1" "$2" "$x" > "$v.json"
}
vlog() { printf 'error: %s\n   --> crates/demo/src/acc.rs:11:9\n    |\n11  |         r is Err ==> allowed_demo_err(n, r->Err_0),\n' "$1" > "$v.log"; }
killed() { python3 -I "$root/tools/mutants.py" killed "$v" demo acc demo 'postcondition not satisfied.*allowed_demo_err'; }
vj 1 false; vlog "postcondition not satisfied"
expect_pass "mutants verdict" killed
printf 'error: function body check: Resource limit (rlimit) exceeded\n' >> "$v.log"
expect_fail "mutants verdict: rlimit is not a kill" "rlimit text" killed
vlog "possible arithmetic underflow/overflow"
expect_fail "mutants verdict: another error kind" "no postcondition/precondition/assertion/invariant block matches" killed
vlog "postcondition not satisfied"; printf 'error[E0425]: cannot find value m in this scope\n' >> "$v.log"
expect_fail "mutants verdict: a compile error beside a matching block" "does not compile, which is no kill" killed
vlog "postcondition not satisfied"; : > "$v.json"
expect_fail "mutants verdict: no JSON (cached build or compile error)" "does not compile, which is no kill" killed
vj 1 false; cat "$v.json" "$v.json" > "$v.2"; mv "$v.2" "$v.json"
expect_fail "mutants verdict: two JSON objects" "2 Verus result objects" killed
vj 1 false demo::acc::other
expect_fail "mutants verdict: another fn checked too" "want exactly demo::acc::demo" killed
# a method named by the module that declares its type, a sibling of its impl's (h3s_pump's impl H3ServerG)
vm() { python3 -I "$root/tools/mutants.py" killed "$v" quic h3s_pump H3ServerG::apply_one 'postcondition not satisfied.*allowed_demo_err'; }
vj 1 false; sed -i 's/demo::acc::demo/quic::h3s_glue::H3ServerG::apply_one/' "$v.json"
expect_pass "mutants verdict: a method under its type's module" vm
vj 1 false; sed -i 's/demo::acc::demo/quic::lifecycle::H3ServerG::apply_one/' "$v.json"
expect_fail "mutants verdict: a method under a module that does not declare its type" "want exactly quic::h3s_pump::H3ServerG::apply_one" vm
vj 0 true
expect_fail "mutants verdict: still verifies" "the mutant still verifies" killed
VJ_VERSION=0.2025.01.01.0000000 vj 1 false
expect_fail "mutants verdict: another Verus version" "verus.version is '0.2025.01.01.0000000', the pin says '$pin_v'" killed
VJ_COMMIT=0000000000000000000000000000000000000000 vj 1 false
expect_fail "mutants verdict: another Verus commit" "verus.commit is '0000000000000000000000000000000000000000'" killed
vj 1 false; sed -i 's/"verus": {[^}]*}, //' "$v.json"
expect_fail "mutants verdict: no verus object" "no verus object" killed
vj 1 false
expect_fail "mutants verdict: the unmutated fn fails" "unmutated acc::demo" python3 -I "$root/tools/mutants.py" clean "$v" demo acc demo

# quick.py check (quick.sh CRATE/MOD[/FN]) on the same canned output: a clean run of the fn, of its module, and with a
# dependency's own object beside it pass, as does an impl method's row named by its type's path; errors, a FAIL row,
# nothing verified, a VIR error, rlimit text, another Verus, and only another crate's rows fail.
qc() { python3 -I "$root/tools/quick.py" check "$v" demo acc "$@"; }
vj 0 true; : > "$v.log"
expect_pass "quick.py check: a clean fn run" qc demo
expect_pass "quick.py check: a clean module run" qc
sed 's/demo::acc::demo/dep::m::f/' "$v.json" > "$v.dep"; cat "$v.dep" >> "$v.json"
expect_pass "quick.py check: a dependency's object beside the crate's" qc demo
vj 1 false
expect_fail "quick.py check: errors" "1 errors" qc demo
vj 0 false
expect_fail "quick.py check: a FAIL row" "FAIL rows demo::acc::demo" qc demo
vj 0 true; sed -i 's/"verified": 1/"verified": 0/' "$v.json"
expect_fail "quick.py check: nothing verified" "no results object verified demo::acc::demo" qc demo
vj 0 true; sed -i 's/"encountered-vir-error": false/"encountered-vir-error": true/' "$v.json"
expect_fail "quick.py check: a VIR error" "encountered-vir-error True" qc demo
vj 0 true; printf 'error: Resource limit (rlimit) exceeded\n' > "$v.log"
expect_fail "quick.py check: rlimit text" "rlimit text" qc demo
: > "$v.log"; VJ_VERSION=0.2025.01.01.0000000 vj 0 true
expect_fail "quick.py check: another Verus version" "verus.version is '0.2025.01.01.0000000'" qc demo
vj 0 true; sed -i 's/demo::acc::demo/demo::Acc::demo/' "$v.json"
expect_pass "quick.py check: an impl method's row, named by its type's path (docs/rca/2026-12-06-quick-impl-rows.md)" qc
expect_pass "quick.py check: the same, one fn" qc Acc::demo
vj 0 true; sed -i 's/demo::acc::demo/dep::m::f/' "$v.json"
expect_fail "quick.py check: only another crate's rows (listed)" "no results object verified demo::acc::* (want >= 1 verified, with its row); its rows: dep::m::f" qc

# the main gate (mutants.sh verify at main's tip, merge or not), on m3's real run file.
mmerge() { gitc "$1" checkout -q main; gitc "$1" reset -q --hard "$mbase"; gitc "$1" merge -q --no-ff feat -m merge; }
mbranch() { gitc "$1" checkout -q feat; gitc "$1" reset -q --hard "$2"; }
mbase=$(git -C "$tmp/m3" rev-parse main)
gitc m3 add tools/mutants-last-run.txt; gitc m3 commit -qm "mutants run"
fresh_run=$(git -C "$tmp/m3" rev-parse HEAD)
expect_pass "mutants verify on the branch (check only, no run file needed there)" mut m3 verify
mmerge m3
expect_pass "mutants verify: merge --no-ff with a fresh run file" mut m3 verify
printf '%s\n' "$out" | grep -xF "mutants: fresh run at main's tip matches the committed run file (1 mutants)" > /dev/null || die "mutants verify at main's tip: no fresh-run line:
$out"
[ -z "$(git -C "$tmp/m3" status --porcelain)" ] || die "mutants verify at main's tip: the fresh run changed the tree"
echo "gate-demos: mutants verify: the fresh run at main's tip reproduces the honest run file and leaves the tree clean"
expect_fail "mutants verify at main's tip: no Verus (the fresh run cannot run)" "verus --version failed" env VERUS_HOME="$tmp/noverus" PATH=/usr/bin:/bin "$tmp/m3/scripts/mutants.sh" verify
gitc m3 checkout -q main; gitc m3 reset -q --hard "$mbase"; gitc m3 merge -q --ff-only feat
expect_pass "mutants verify: fast-forward to a branch tip with a fresh run file" mut m3 verify
mbranch m3 "$fresh_run"; gitc m3 rm -q tools/mutants-last-run.txt; gitc m3 commit -qm "no run file"; mmerge m3
expect_fail "mutants verify: merge without a run file" "git show HEAD:tools/mutants-last-run.txt failed" mut m3 verify
gitc m3 checkout -q --detach main
expect_fail "mutants verify: the same merge checked out detached (a CI checkout)" "git show HEAD:tools/mutants-last-run.txt failed" mut m3 verify
gitc m3 checkout -q main
mbranch m3 "$fresh_run"; printf '// later\n' >> "$tmp/m3/crates/demo/src/lib.rs"; gitc m3 commit -qam "crates change after the run"
expect_fail "mutants verify on a branch: crates changed after the run (shows before the merge)" "is stale" mut m3 verify
mmerge m3
expect_fail "mutants verify: stale run file (crates changed after the run)" "is stale" mut m3 verify
gitc m3 checkout -q main; gitc m3 reset -q --hard "$mbase"; gitc m3 merge -q --ff-only feat
expect_fail "mutants verify: fast-forward commit on main without a run" "is stale" mut m3 verify
mbranch m3 "$fresh_run"; gitc m3 checkout -q main; gitc m3 reset -q --hard "$mbase"
printf '// main moved\n' >> "$tmp/m3/crates/demo/src/lib.rs"; gitc m3 commit -qam "crates change on main"
gitc m3 merge -q --no-ff feat -m merge
expect_fail "mutants verify: main changed crates/ since the fork (merge tree differs from the run's)" "is stale" mut m3 verify
mbranch m3 "$fresh_run"; printf '# root manifest edit\n' >> "$tmp/m3/Cargo.toml"; gitc m3 commit -qam "Cargo.toml change after the run"; mmerge m3
expect_fail "mutants verify: root Cargo.toml changed after the run" "is stale" mut m3 verify
mbranch m3 "$fresh_run"; sed -i 's/^D-kill pass /D-kill fail /' "$tmp/m3/tools/mutants-last-run.txt"; gitc m3 commit -qam "fail line"; mmerge m3
expect_fail "mutants verify: a fail line" "D-kill did not pass" mut m3 verify
mbranch m3 "$fresh_run"; sed -i '/^D-kill /d' "$tmp/m3/tools/mutants-last-run.txt"; gitc m3 commit -qam "missing id"; mmerge m3
expect_fail "mutants verify: a missing id" "missing D-kill" mut m3 verify
mbranch m3 "$fresh_run"; echo "D-extra pass 0000" >> "$tmp/m3/tools/mutants-last-run.txt"; gitc m3 commit -qam "extra id"; mmerge m3
expect_fail "mutants verify: an extra id in the run file" "extra D-extra" mut m3 verify
mbranch m3 "$fresh_run"; sed -i 's/gate-demos: Err(8)/gate-demos: Err (8)/' "$tmp/m3/tools/mutants.tsv"; gitc m3 commit -qam "tsv edited"; mmerge m3
expect_fail "mutants verify: tsv changed after the run" "was written for another tools/mutants.tsv" mut m3 verify
mbranch m3 "$fresh_run"; sed -i 's/^index .*/index 0000000..1111111 100644/' "$tmp/m3/tools/mutants/D-kill.patch"; gitc m3 commit -qam "patch edited"; mmerge m3
expect_fail "mutants verify: patch edited after the run" "was run with another patch" mut m3 verify
mbranch m3 "$fresh_run"; sed -i 's/ under Verus [^;]*;/ under Verus 0.2025.01.01.0000000;/' "$tmp/m3/tools/mutants-last-run.txt"; gitc m3 commit -qam "other Verus"; mmerge m3
expect_fail "mutants verify: a run file naming another Verus" "names Verus 0.2025.01.01.0000000, the pin says $pin_v" mut m3 verify
mbranch m3 "$fresh_run"; sed -i '/^#/d' "$tmp/m3/tools/mutants-last-run.txt"; gitc m3 commit -qam "no # line"; mmerge m3
expect_fail "mutants verify: a run file naming no Verus" "names Verus none" mut m3 verify
gitc m3 checkout -q feat
gitc m3 branch -m main trunk
expect_fail "mutants verify: no main" "cannot resolve main" mut m3 verify
# audit F4: a run file computed from git alone (no mutant run) for a registry with a live mutant passes the gate; the fresh
# run at main's tip refuses it.
mrepo m7
cp "$fx/mutants/live.patch" "$tmp/m7/tools/mutants/D-live.patch"
printf 'D-live\tdemo\tacc\tdemo\t-\tpostcondition not satisfied\tgate-demos: n > 11 keeps the clause\n' >> "$tmp/m7/tools/mutants.tsv"
mchg m7 D-live
gitc m7 add -A; gitc m7 commit -qm live
{
    echo "# tools/mutants-last-run.txt: forged from git on 2026-11-09T00:00Z under Verus $pin_v; verify.sh's main gate reads it"
    echo "crates $(git -C "$tmp/m7" rev-parse HEAD:crates)"
    echo "tree $(python3 -I "$tmp/m7/tools/mutants.py" tree "$tmp/m7" HEAD)"
    echo "tsv $(git -C "$tmp/m7" rev-parse HEAD:tools/mutants.tsv)"
    ids=$(awk -F'\t' '!/^#/ && NF { print $1 }' "$tmp/m7/tools/mutants.tsv")
    for i in $ids; do
        echo "$i pass $(git -C "$tmp/m7" rev-parse "HEAD:tools/mutants/$i.patch")"
    done
} > "$tmp/m7/tools/mutants-last-run.txt"
gitc m7 add -A; gitc m7 commit -qm "forged run file"
gitc m7 checkout -q main; gitc m7 merge -q --no-ff feat -m merge
expect_pass "mutants gate: a run file forged from git passes the text gate alone" python3 -I "$tmp/m7/tools/mutants.py" gate "$tmp/m7"
expect_fail "mutants verify: a forged run file at main's tip (fresh run)" "the mutant still verifies acc::demo" mut m7 verify
# same: the committed file against a fresh run, `#` lines aside.
sd=$tmp/same; mkdir -p "$sd"
printf '# a\ncrates 1\nD-kill pass 2\n' > "$sd/a"; printf '# b\ncrates 1\nD-kill pass 2\n' > "$sd/b"
expect_pass "mutants same" python3 -I "$root/tools/mutants.py" same "$sd/a" "$sd/b"
printf '# b\ncrates 1\nD-kill fail 2\n' > "$sd/b"
expect_fail "mutants same: a differing line" "+D-kill fail 2" python3 -I "$root/tools/mutants.py" same "$sd/a" "$sd/b"
printf '# only a comment\n' > "$sd/b"
expect_fail "mutants same: a fresh file with no run lines" "$sd/b has no run lines" python3 -I "$root/tools/mutants.py" same "$sd/a" "$sd/b"
expect_fail "mutants same: no fresh file" "cannot read" python3 -I "$root/tools/mutants.py" same "$sd/a" "$sd/none"

# declassify gate (scripts/declassify-gate.sh ROOT REPORT GATEDIR): a report site with no TRUSTED.md row; counts that differ; a site
# listed twice; a line not in the `declassify <path> bb<k>` form; a row at another source position; a site line missing; a lost
# secret label; no report; an empty report; a report without sites.
dg() { "$root/scripts/declassify-gate.sh" "$tmp/dg" "$tmp/dg/report.txt" "$tmp/dg/gate"; }
fresh declassify; rm -rf "$tmp/dg"; mv "$tmp/declassify" "$tmp/dg"
expect_pass "declassify-gate" dg
sed -i 's/a::f bb1/a::f bb2/' "$tmp/dg/report.txt"
expect_fail "declassify-gate: report site with no TRUSTED.md row" "crypto::a::f bb2 has no TRUSTED.md ct-declassify row" dg
fresh declassify; rm -rf "$tmp/dg"; mv "$tmp/declassify" "$tmp/dg"
printf '| ct-declassify: crypto::a::g bb1: y | crates/crypto/src/a.rs:9 | demo | never |\n' >> "$tmp/dg/TRUSTED.md"
expect_fail "declassify-gate: extra TRUSTED.md row" "1 report sites but 2 TRUSTED.md ct-declassify rows" dg
sed -i '$d' "$tmp/dg/TRUSTED.md"
printf 'declassify crypto::a::f bb1\n' >> "$tmp/dg/report.txt"
expect_fail "declassify-gate: a site listed twice" "2 report sites but 1 TRUSTED.md ct-declassify rows" dg
fresh declassify; rm -rf "$tmp/dg"; mv "$tmp/declassify" "$tmp/dg"
printf 'declassify crypto::a::f bb3\nsite crypto::a::f bb3 crates/crypto/src/a.rs:4\n' >> "$tmp/dg/report.txt"
expect_fail "declassify-gate: a second call in a fn with a row, itself without one (an outcome proof does not replace the row)" "crypto::a::f bb3 has no TRUSTED.md ct-declassify row" dg
fresh declassify; rm -rf "$tmp/dg"; mv "$tmp/declassify" "$tmp/dg"
printf 'declassify crypto::a::f#1 crates/crypto/src/a.rs:2\n' >> "$tmp/dg/report.txt"
expect_fail "declassify-gate: a site keyed by file:line" "is not \`declassify <path> bb<k>\`" dg
fresh declassify; rm -rf "$tmp/dg"; mv "$tmp/declassify" "$tmp/dg"
sed -i 's/a.rs:2 /a.rs:3 /' "$tmp/dg/TRUSTED.md"
expect_fail "declassify-gate: row at another line" "report site positions and TRUSTED.md rows differ" dg
fresh declassify; rm -rf "$tmp/dg"; mv "$tmp/declassify" "$tmp/dg"
sed -i '/^site /d' "$tmp/dg/report.txt"
expect_fail "declassify-gate: site line missing" "report site positions and TRUSTED.md rows differ" dg
fresh declassify; rm -rf "$tmp/dg"; mv "$tmp/declassify" "$tmp/dg"
sed -i 's/secret=d,msg,salt/secret=msg,salt/' "$tmp/dg/report.txt"
expect_fail "declassify-gate: lost secret label" "rsa_pss_sign_inner lost its secret labels" dg
fresh declassify; rm -rf "$tmp/dg"; mv "$tmp/declassify" "$tmp/dg"
rm "$tmp/dg/report.txt"
expect_fail "declassify-gate: no report" "declassify-gate: no $tmp/dg/report.txt" dg
: > "$tmp/dg/report.txt"
expect_fail "declassify-gate: empty report" "is empty" dg
grep -v '^declassify ' "$fx/declassify/report.txt" > "$tmp/dg/report.txt"
expect_fail "declassify-gate: report without sites" "no declassify site in" dg
expect_fail "declassify-gate: no arguments" "usage: declassify-gate.sh" "$root/scripts/declassify-gate.sh"

# deps gate (scripts/deps-gate.sh ROOT META): a fake root with crates crypto and wire and a canned `cargo metadata`; dependencies of
# each kind added, removed, doubled or under another target, bad allow-lists, empty and missing metadata, a failing cargo; then
# Cargo.lock against the pins: a version bump, another source or checksum, a package added, removed or without a source;
# and the CT tools' locks (tools/ct-front, tools/ct-driver), a subset of the pins.
dpr=$tmp/dp/root; dpm=$tmp/dp/meta.json; dpi=registry+https://github.com/rust-lang/crates.io-index
dpg() { "$root/scripts/deps-gate.sh" "$dpr" "$dpm"; }
mkdir -p "$dpr/crates/crypto" "$dpr/crates/wire" "$dpr/tools/ct-front" "$dpr/tools/ct-driver"
: > "$dpr/crates/crypto/Cargo.toml"; : > "$dpr/crates/wire/Cargo.toml"
# dpmeta EDGE ..: canned metadata of the good root plus each `CRATE KIND[@TARGET] NAME VERSION` edge, less each `-CRATE KIND NAME VERSION`.
dpmeta() {
    python3 -I - "$@" > "$dpm" <<'PY' || die "deps-gate demo: cannot write the canned metadata"
import json, sys
edges = ['crypto normal vstd 0.1.0', 'crypto dev aes 0.9.3', 'wire normal vest_lib 0.2.2', 'wire normal vstd 0.1.0', 'wire build cc 1.6.0']
for a in sys.argv[1:]:
    edges.remove(a[1:]) if a[0] == '-' else edges.append(a)
src = 'registry+https://github.com/rust-lang/crates.io-index'
pk = {c: {'id': c, 'name': c, 'version': '0.1.0', 'source': None} for c in ('crypto', 'wire')}
deps = {c: {} for c in pk}
for e in edges:
    c, kind, name, ver = e.split()
    kind, _, target = kind.partition('@')
    i = name + '@' + ver
    pk[i] = {'id': i, 'name': name, 'version': ver, 'source': src}
    deps[c].setdefault(i, []).append({'kind': None if kind == 'normal' else kind, 'target': target or None})
nodes = [{'id': c, 'deps': [{'name': i, 'pkg': i, 'dep_kinds': k} for i, k in d.items()]} for c, d in deps.items()]
print(json.dumps({'packages': list(pk.values()), 'workspace_members': ['crypto', 'wire'], 'resolve': {'nodes': nodes}}))
PY
}
# dpallow LINE ..: the good allow-list plus LINEs.
dpallow() {
    printf '%s\n' 'crypto: vstd@0.1.0' 'crypto dev: aes@0.9.3' 'wire: vest_lib@0.2.2 vstd@0.1.0' 'wire build: cc@1.6.0' \
        "pin aes 0.9.3 $dpi a1" "pin cc 1.6.0 $dpi c1" "pin inout 0.2.5 $dpi i1" "pin vest_lib 0.2.2 $dpi e1" "pin vstd 0.1.0 $dpi f1" "$@" > "$dpr/tools/deps-allow.txt"
}
# dplock: a Cargo.lock that matches the good allow-list (inout is transitive only), and the tools' locks: ct-front has crypto and vstd.
dplock() {
    printf 'version = 4\n' > "$dpr/Cargo.lock"
    for p in crypto wire; do printf '\n[[package]]\nname = "%s"\nversion = "0.1.0"\n' "$p" >> "$dpr/Cargo.lock"; done
    for p in "aes 0.9.3 a1" "cc 1.6.0 c1" "inout 0.2.5 i1" "vest_lib 0.2.2 e1" "vstd 0.1.0 f1"; do
        # shellcheck disable=SC2086 # $p is a word list
        set -- $p
        printf '\n[[package]]\nname = "%s"\nversion = "%s"\nsource = "%s"\nchecksum = "%s"\n' "$1" "$2" "$dpi" "$3" >> "$dpr/Cargo.lock"
    done
    printf 'version = 4\n\n[[package]]\nname = "ct-driver"\nversion = "0.1.0"\n' > "$dpr/tools/ct-driver/Cargo.lock"
    printf 'version = 4\n\n[[package]]\nname = "ct-front"\nversion = "0.1.0"\n\n[[package]]\nname = "crypto"\nversion = "0.1.0"\n\n[[package]]\nname = "vstd"\nversion = "0.1.0"\nsource = "%s"\nchecksum = "f1"\n' "$dpi" > "$dpr/tools/ct-front/Cargo.lock"
}
dpallow; dpmeta; dplock
expect_pass "deps-gate" dpg
dpmeta "crypto normal vstd-extra 0.1.0"
expect_fail "deps-gate: crypto with a second dep" "crate crypto: normal deps" dpg
dpmeta "wire normal libc 0.2.191"
expect_fail "deps-gate: an extra dep in another crate" "crate wire: normal deps" dpg
dpmeta "wire normal vstd 0.2.0"
expect_fail "deps-gate: vstd listed twice" "crate wire: normal deps" dpg
dpmeta "-wire normal vest_lib 0.2.2"
expect_fail "deps-gate: a dep removed" "crate wire: normal deps" dpg
dpmeta "wire normal@cfg(windows) libc 0.2.191"
expect_fail "deps-gate: a dep of another target" "crate wire: normal deps" dpg
dpmeta "crypto dev rsa 0.10.0"
expect_fail "deps-gate: an extra dev-dependency" "crate crypto: dev deps" dpg
dpmeta "wire dev rsa 0.10.0"
expect_fail "deps-gate: a dev-dependency without a dev line" "crate wire: dev deps" dpg
dpmeta "-crypto dev aes 0.9.3"
expect_fail "deps-gate: a dev-dependency removed" "crate crypto: dev deps" dpg
dpmeta "wire build autocfg 1.5.1"
expect_fail "deps-gate: an extra build-dependency" "crate wire: build deps" dpg
dpmeta "crypto build cc 1.6.0"
expect_fail "deps-gate: a build-dependency without a build line" "crate crypto: build deps" dpg
dpmeta "wire normal cc 1.6.0"
expect_fail "deps-gate: a build-dependency made a normal one too" "crate wire: normal deps" dpg
dpmeta
dpallow; sed -i '/^wire: /d' "$dpr/tools/deps-allow.txt"
expect_fail "deps-gate: crate without a line" "crate wire has no line" dpg
dpallow 'gone: vstd'
expect_fail "deps-gate: line for a removed crate" "lists gone, which is not a crate" dpg
dpallow 'gone dev: vstd'
expect_fail "deps-gate: dev line for a removed crate" "lists gone, which is not a crate" dpg
dpallow 'crypto dev: aes'
expect_fail "deps-gate: two dev lines for a crate" "crate crypto has several dev lines" dpg
dpallow 'crypto test: aes'
expect_fail "deps-gate: a line of no known form" "cannot read the line" dpg
dpallow
# a coordinated bump: manifest, metadata and lock agree on the new version, and only the allow-list has the old one.
dpmeta "-wire normal vest_lib 0.2.2" "wire normal vest_lib 0.2.3"; sed -i 's/"0.2.2"/"0.2.3"/' "$dpr/Cargo.lock"
expect_fail "deps-gate: a coordinated version bump of a direct dep" "crate wire: normal deps 'vest_lib@0.2.3 vstd@0.1.0' differ" dpg
dpmeta "-crypto dev aes 0.9.3" "crypto dev aes 0.9.4"; dplock; sed -i 's/"0.9.3"/"0.9.4"/' "$dpr/Cargo.lock"
expect_fail "deps-gate: a coordinated version bump of a dev-dependency" "crate crypto: dev deps 'aes@0.9.4' differ" dpg
dpmeta; dplock; sed -i 's/"0.2.5"/"0.2.6"/' "$dpr/Cargo.lock"
expect_fail "deps-gate: a version bump of a transitive dep" "Cargo.lock has inout 0.2.6 from $dpi, which tools/deps-allow.txt does not pin" dpg
dplock; sed -i 's/"i1"/"i2"/' "$dpr/Cargo.lock"
expect_fail "deps-gate: another checksum" "inout 0.2.5: checksum i2 in Cargo.lock differs from the pinned i1" dpg
dplock; sed -i '/^checksum = "i1"/d' "$dpr/Cargo.lock"
expect_fail "deps-gate: a checksum removed" "inout 0.2.5: checksum - in Cargo.lock differs" dpg
dplock; sed -i '/^name = "inout"/,/^checksum/s|^source.*|source = "git+https://example.com/inout#0"|' "$dpr/Cargo.lock"
expect_fail "deps-gate: another source" "inout 0.2.5 from git+https://example.com/inout#0, which tools/deps-allow.txt does not pin" dpg
dplock; sed -i '/^name = "inout"/,/^checksum/{/^source/d;/^checksum/d}' "$dpr/Cargo.lock"
expect_fail "deps-gate: a path package outside crates/" "inout 0.2.5 without a source" dpg
dplock; printf '\n[[package]]\nname = "sneaky"\nversion = "1.0.0"\nsource = "%s"\nchecksum = "s1"\n' "$dpi" >> "$dpr/Cargo.lock"
expect_fail "deps-gate: a locked package without a pin" "Cargo.lock has sneaky 1.0.0" dpg
dplock; dpallow "pin gone 1.0.0 $dpi g1"
expect_fail "deps-gate: a pin for a package not locked" "pins gone 1.0.0" dpg
dpallow "pin inout 0.2.5 $dpi i2"
expect_fail "deps-gate: a package pinned twice" "pins inout 0.2.5 twice" dpg
dpallow "pin inout 0.2.5 $dpi"
expect_fail "deps-gate: a pin without a checksum" "cannot read the line" dpg
dpallow; sed -i 's|"source": "registry[^"]*"|"source": null|' "$dpm"
expect_fail "deps-gate: cargo resolves a package from another source" "from None, which tools/deps-allow.txt does not pin" dpg
dpmeta; rm "$dpr/Cargo.lock"
expect_fail "deps-gate: no Cargo.lock" "cannot read the packages of" dpg
dplock; sed -i '/^name = "vstd"/,/^source/s/"0.1.0"/"0.1.1"/' "$dpr/tools/ct-front/Cargo.lock"
expect_fail "deps-gate: a version bump in ct-front's lock" "tools/ct-front/Cargo.lock has vstd 0.1.1" dpg
dplock; sed -i 's/"f1"/"f2"/' "$dpr/tools/ct-front/Cargo.lock"
expect_fail "deps-gate: another checksum in ct-front's lock" "vstd 0.1.0: checksum f2 in tools/ct-front/Cargo.lock differs from the pinned f1" dpg
dplock; sed -i 's/"crypto"/"sneaky"/' "$dpr/tools/ct-front/Cargo.lock"
expect_fail "deps-gate: a path package in ct-front's lock" "tools/ct-front/Cargo.lock has sneaky 0.1.0 without a source" dpg
dplock; printf '\n[[package]]\nname = "sneaky"\nversion = "1.0.0"\nsource = "%s"\nchecksum = "s1"\n' "$dpi" >> "$dpr/tools/ct-driver/Cargo.lock"
expect_fail "deps-gate: a package without a pin in ct-driver's lock" "tools/ct-driver/Cargo.lock has sneaky 1.0.0" dpg
for t in ct-front ct-driver; do
    dplock; rm "$dpr/tools/$t/Cargo.lock"
    expect_fail "deps-gate: no lock for $t" "cannot read the packages of $dpr/tools/$t/Cargo.lock" dpg
done
dplock
mkdir "$dpr/crates/extra"; : > "$dpr/crates/extra/Cargo.toml"
expect_fail "deps-gate: a crate outside the workspace" "are not the crates under crates/" dpg
rm -r "$dpr/crates/extra"
: > "$dpm"
expect_fail "deps-gate: empty metadata" "empty cargo metadata output" dpg
rm "$dpm"
expect_fail "deps-gate: missing metadata" "cannot read $dpm" dpg
: > "$dpr/tools/deps-allow.txt"
expect_fail "deps-gate: empty allow-list" "no or empty" dpg
mkdir -p "$tmp/dp/bin"
dpallow
printf '#!/bin/sh\nexit 1\n' > "$tmp/dp/bin/cargo"; chmod +x "$tmp/dp/bin/cargo"
expect_fail "deps-gate: cargo metadata fails" "cargo metadata failed" env PATH="$tmp/dp/bin:$PATH" "$root/scripts/deps-gate.sh" "$dpr"
mkdir -p "$tmp/dp/none/crates" "$tmp/dp/none/tools"; cp "$dpr/tools/deps-allow.txt" "$tmp/dp/none/tools/"; dpmeta
expect_fail "deps-gate: no crate under crates/" "no crate under" "$root/scripts/deps-gate.sh" "$tmp/dp/none" "$dpm"
# a crate dir whose package has another name (the real cargo)
dpn=$tmp/dp/name; mkdir -p "$dpn/crates/wire/src" "$dpn/tools/ct-front" "$dpn/tools/ct-driver"; echo 'wire:' > "$dpn/tools/deps-allow.txt"
for t in ct-front ct-driver; do printf '[[package]]\nname = "%s"\nversion = "0.1.0"\n' "$t" > "$dpn/tools/$t/Cargo.lock"; done
printf '[workspace]\nmembers = ["crates/*"]\nresolver = "2"\n' > "$dpn/Cargo.toml"; : > "$dpn/crates/wire/src/lib.rs"
printf '[package]\nname = "wire"\nversion = "0.1.0"\nedition = "2021"\n' > "$dpn/crates/wire/Cargo.toml"
(cd "$dpn" && cargo generate-lockfile --offline -q) || die "deps-gate demo: cannot lock the fixture"
expect_pass "deps-gate: the package named as its dir" "$root/scripts/deps-gate.sh" "$dpn"
sed -i 's/"wire"/"wired"/' "$dpn/crates/wire/Cargo.toml"
(cd "$dpn" && cargo generate-lockfile --offline -q) || die "deps-gate demo: cannot lock the fixture"
expect_fail "deps-gate: a package named other than its dir" "the workspace members ['wired'] are not the crates" "$root/scripts/deps-gate.sh" "$dpn"

# ct-binary (scripts/ct-binary.sh --digests FILE: the real build, dump and checks against a canned digest file): one digest byte
# changed; one byte of an X line (code crypto calls in another rlib: byteq's wipes) changed; an objdump that
# lists no function; an objdump that fails; an objdump that lists nothing for byteq's unit; a missing digest file.
cb() { "$root/scripts/ct-binary.sh" --digests "$tmp/cb/digests.txt"; }
mkdir -p "$tmp/cb/bin" "$tmp/cb/bad"
cp "$root/docs/crypto-binary-digests.txt" "$tmp/cb/digests.txt"
expect_pass "ct-binary: the tracked digests as a canned file" cb
l=$(grep -n -m1 '^[0-9a-f]\{64\} ' "$tmp/cb/digests.txt" | cut -d: -f1)
c=$(sed -n "${l}s/^\(.\).*/\1/p" "$tmp/cb/digests.txt")
[ "$c" = 0 ] && r=1 || r=0
sed -i "${l}s/^./$r/" "$tmp/cb/digests.txt"
expect_fail "ct-binary: one digest byte differs" "object code differs from $tmp/cb/digests.txt" cb
cp "$root/docs/crypto-binary-digests.txt" "$tmp/cb/digests.txt"
l=$(grep -n -m1 '^X byteq [0-9a-f]\{64\} byteq::wipe::' "$tmp/cb/digests.txt" | cut -d: -f1)
c=$(sed -n "${l}s/^X byteq \(.\).*/\1/p" "$tmp/cb/digests.txt")
[ -n "$c" ] || die "ct-binary: docs/crypto-binary-digests.txt has no X line for byteq's wipes"
[ "$c" = 0 ] && r=1 || r=0
sed -i "${l}s/^X byteq ./X byteq $r/" "$tmp/cb/digests.txt"
expect_fail "ct-binary: the X digest of a byteq wipe differs" "object code differs from $tmp/cb/digests.txt" cb
# shellcheck disable=SC2016 # the $ is for the stub script written here
printf '#!/bin/sh\n[ "${1-}" = --version ] && echo "GNU objdump fake" || true\n' > "$tmp/cb/bin/objdump"; chmod +x "$tmp/cb/bin/objdump"
expect_fail "ct-binary: objdump lists no function" "no function in the disassembly" env PATH="$tmp/cb/bin:$PATH" "$root/scripts/ct-binary.sh" --digests "$root/docs/crypto-binary-digests.txt"
printf '#!/bin/sh\nexit 1\n' > "$tmp/cb/bin/objdump"
expect_fail "ct-binary: objdump fails" "objdump failed on" env PATH="$tmp/cb/bin:$PATH" "$root/scripts/ct-binary.sh" --digests "$root/docs/crypto-binary-digests.txt"
# ct-binary's imported anonymous constants (tools/ct_anon.py; docs/rca/2026-12-22-llvm-suffix-digests.md): an ar that edits the
# units it extracts from crypto's rlib. `suffix` changes every `.llvm.<number>` in both units; `byte` one byte of the first
# imported constant (a line number); `string` one byte of the string it points to; `gone` renames its definition.
mkdir -p "$tmp/cb/arbin"
ar_real=$(command -v ar) || die "ct-binary: no ar"
cat > "$tmp/cb/arbin/edit.py" <<'PY'
import glob, re, sys
sys.path.insert(0, sys.argv[1])
import ct_anon
mode, files = sys.argv[2], sorted(glob.glob('crypto-*.rcgu.o'))
units = [ct_anon.Unit(f) for f in files]
if mode == 'suffix':
    for u in units:
        d, n = re.subn(rb'(\.llvm\.[0-9]+)([0-9])\0', lambda m: m[1] + b'%d' % ((int(m[2]) + 1) % 10) + b'\0', u.d)
        assert n and len(d) == len(u.d)
        open(u.path, 'wb').write(d)
    sys.exit()
name = sorted(s[0] for u in units for s in u.syms if ct_anon.ANON.fullmatch(s[0]) and not s[3])[0]
u, sym = ct_anon.Units(units).find(name)
d, (sec, value) = bytearray(u.d), sym[3:5]
if mode == 'gone':
    assert name.encode() in u.d
    d = u.d.replace(name.encode() + b'\0', b'gone' + name[4:].encode() + b'\0')
elif mode == 'byte':
    d[u.sh[sec][4] + value + 16] ^= 1
elif mode == 'string':
    to = [u.syms[i >> 32] for o, i, a in u.rel[sec] if o == value][0]
    d[u.sh[to[3]][4] + to[4] + 20] ^= 1
else:
    sys.exit('no mode ' + mode)
assert d != u.d and len(d) == len(u.d)
open(u.path, 'wb').write(d)
PY
# shellcheck disable=SC2016 # the $ is for the stub script written here
printf '#!/bin/sh\nset -e\n"%s" "$@"\ncase "$1 $2" in "x "*/libcrypto-*.rlib) python3 -I "%s" "%s" "$CB_EDIT" ;; esac\n' "$ar_real" "$tmp/cb/arbin/edit.py" "$root/tools" > "$tmp/cb/arbin/ar"
chmod +x "$tmp/cb/arbin/ar"
cba() { env PATH="$tmp/cb/arbin:$PATH" CB_EDIT="$1" "$root/scripts/ct-binary.sh" --digests "$root/docs/crypto-binary-digests.txt"; }
cbd=$root/target/ct-binary/ct-binary
"$root/scripts/ct-binary.sh" --digests "$root/docs/crypto-binary-digests.txt" > /dev/null || die "ct-binary: the unedited build fails"
grep '^anon\.' "$cbd/imports" > "$tmp/cb/anon" || die "ct-binary: crypto imports no anonymous constant: the cases below would test nothing"
expect_pass "ct-binary: only the .llvm suffixes change" cba suffix
{ grep '^anon\.' "$cbd/imports" || [ $? -eq 1 ]; } > "$tmp/cb/anon2"
[ "$(wc -l < "$tmp/cb/anon")" -eq "$(wc -l < "$tmp/cb/anon2")" ] || die "ct-binary: the suffix edit lost an import"
[ -z "$(LC_ALL=C comm -12 "$tmp/cb/anon" "$tmp/cb/anon2")" ] || die "ct-binary: the suffix edit left an import's name as it was"
for e in byte string; do
    expect_fail "ct-binary: an imported constant's content changes ($e)" "object code differs from $root/docs/crypto-binary-digests.txt" cba "$e"
    d=$(diff "$root/docs/crypto-binary-digests.txt" "$cbd/digests" | sed -n 's/^[<>] \(I anon\.\)\{0,1\}.*/\1/p' | tr '\n' ' ') || true
    [ "$d" = "I anon. I anon. " ] || die "ct-binary: the $e edit moved more than one I anon line, or another line: $d"
done
expect_fail "ct-binary: an imported constant is defined nowhere" "has no definition in crypto's units" cba gone

# An objdump that lists nothing for byteq's unit (nm and objdump disagree on a cross-crate callee): the X line fails closed.
od=$(command -v objdump) || die "ct-binary: no objdump"
printf '#!/bin/sh\ncase "$*" in */dep/byteq/*) exit 0 ;; esac\nexec "%s" "$@"\n' "$od" > "$tmp/cb/bin/objdump"
expect_fail "ct-binary: byteq's wipes missing from their unit's dump" "is not one function in the disassembly of byteq's unit" env PATH="$tmp/cb/bin:$PATH" "$root/scripts/ct-binary.sh" --digests "$root/docs/crypto-binary-digests.txt"
rm "$tmp/cb/digests.txt"
expect_fail "ct-binary: missing digest file" "ct-binary: no $tmp/cb/digests.txt" cb
expect_fail "ct-binary: --digests without a file" "usage: ct-binary.sh" "$root/scripts/ct-binary.sh" --digests

# ct-binary's shape record (--shape, --prev-shape, --audit FILE: canned files; the build is the real one): a hand-edited shape
# file; the audit record with a retyped count, with the new header line, and without a changed fn's new listing line.
cbs() { "$root/scripts/ct-binary.sh" --digests "$root/docs/crypto-binary-digests.txt" "$@"; }
shp=$root/tools/ct-binary-shape.txt
mkdir -p "$tmp/cbs"
# the audit without its shape lines, so the lines a change needs are absent unless a case adds them
grep -v -e '^F ' -e ' | j[a-z]*$' "$root/docs/crypto-binary-audit.md" > "$tmp/cbs/audit" || [ $? -eq 1 ] || die "ct-binary: grep of the audit failed"
sed '1s/insns=[0-9]*/insns=0/' "$shp" > "$tmp/cbs/edited"
expect_fail "ct-binary: a hand-edited shape file" "the shape of the object code differs from $tmp/cbs/edited" cbs --shape "$tmp/cbs/edited" --prev-shape "$shp"
sed 's/^\(F crypto::p256::scalar_mult_ct insns=\)[0-9]*/\11/' "$shp" > "$tmp/cbs/prev"
hdr=$(grep '^F crypto::p256::scalar_mult_ct ' "$shp")
[ -n "$hdr" ] || die "ct-binary: the tracked shape file has no scalar_mult_ct header"
{ cat "$tmp/cbs/audit"; echo "$hdr"; } > "$tmp/cbs/audit-ok"
expect_pass "ct-binary: the changed fn's header in the record" cbs --prev-shape "$tmp/cbs/prev" --audit "$tmp/cbs/audit-ok"
{ cat "$tmp/cbs/audit"; printf '%s\n' "$hdr" | sed 's/jcc=[0-9]*/jcc=99/'; } > "$tmp/cbs/audit-bad"
expect_fail "ct-binary: a retyped count in the record" "are not in $tmp/cbs/audit-bad" cbs --prev-shape "$tmp/cbs/prev" --audit "$tmp/cbs/audit-bad"
awk '!d && $1 != "F" { d = 1; next } 1' "$shp" > "$tmp/cbs/prev2"
expect_fail "ct-binary: a listing line missing from the record" "are not in $tmp/cbs/audit" cbs --prev-shape "$tmp/cbs/prev2" --audit "$tmp/cbs/audit"

# ct-structure (scripts/ct-structure.sh DIR: ct-binary's structural rules), each on a fresh copy of the real build's split
# dump that the cb pass above left in target/ct-binary/ct-binary: a planted branch, cmov, setcc, loop and indirect jmp in
# pow_step_ct (straight); select_n inlined into pow_step_ct (calls, callers); a second select_n caller and a second
# pow_step_ct caller (callers); a dead clone's ninth pow_step_ct call in rsasp1, the exponent loop's fn (calls eq); scalar_in_range inlined
# into p256_ecdh (calls ge); a jcc between rsasp1's pow_step_ct calls, one between the byte load and the first call,
# no byte load, and no such call at all (nojcc-between); ct_mask's body changed (body); scalar_in_range defined twice
# (out); the scalar bit's branch in scalar_mult_ct (nojcc-between), a branch in sel_pt (straight) and ct_mask inlined into
# sel_pt (calls); an unknown rule kind; no dump dir.
cs() { "$root/scripts/ct-structure.sh" "$tmp/cs"; }
csfresh() { rm -rf "$tmp/cs"; mkdir -p "$tmp/cs"; cp -r "$root/target/ct-binary/ct-binary/syms" "$root/target/ct-binary/ct-binary/fn" "$tmp/cs/"; }
csfn() { k=$(awk -F'\t' -v s="$1" '$2 == s { print $1 }' "$tmp/cs/syms"); [ -n "$k" ] || die "ct-structure demo: no $1 in the dump"; echo "$tmp/cs/fn/$k"; }
# csre G: ct-structure.sh's relre (a call to G by symbol, or by its .text section when G is local to the caller's
# codegen unit), so a demo's edit follows the gate across codegen-unit splits; csdel G F deletes F's calls to G and dies
# when there are none, so a demo cannot pass by planting nothing.
csre() { m=${1#crypto::}; f=${m#*::}; m=${m%%::*}; printf '^R_X86_64_PLT32 (%s|\\.text\\._R[^ ]*_6crypto%s%s%s%s)-0x4$' "$1" "${#m}" "$m" "${#f}" "$f"; }
csdel() { grep -Eq "$(csre "$1")" "$2" || die "ct-structure demo: no call to $1 in $2"; grep -Ev "$(csre "$1")" "$2" > "$2.t"; mv "$2.t" "$2"; }
csget() { grep -E -m"$3" "$(csre "$1")" "$2" || die "ct-structure demo: no call to $1 in $2"; }
csfresh
expect_pass "ct-structure: the real build's dump" cs
f=$(csfn crypto::rsa::pow_step_ct)
sed -i '1a test %rcx,%rcx\njne 45 <crypto::rsa::pow_step_ct+0x45>' "$f"
expect_fail "ct-structure: a branch on the bit in pow_step_ct" "crypto::rsa::pow_step_ct is not straight-line (first: jne" cs
csfresh; f=$(csfn crypto::rsa::pow_step_ct)
sed -i '1a cmovne %rax,%rbx' "$f"
expect_fail "ct-structure: a cmov in pow_step_ct" "crypto::rsa::pow_step_ct is not straight-line (first: cmovne" cs
csfresh; sed -i '1a sete %al' "$(csfn crypto::rsa::pow_step_ct)"
expect_fail "ct-structure: a setcc in pow_step_ct" "crypto::rsa::pow_step_ct is not straight-line (first: sete" cs
csfresh; sed -i '1a loop 45 <crypto::rsa::pow_step_ct+0x45>' "$(csfn crypto::rsa::pow_step_ct)"
expect_fail "ct-structure: a loop in pow_step_ct" "crypto::rsa::pow_step_ct is not straight-line (first: loop" cs
csfresh; sed -i '1a jmp *%rax' "$(csfn crypto::rsa::pow_step_ct)"
expect_fail "ct-structure: an indirect jmp in pow_step_ct" "crypto::rsa::pow_step_ct is not straight-line (first: jmp *%rax" cs
csfresh; f=$(csfn crypto::rsa::pow_step_ct)
csdel crypto::bignum::select_n "$f"
expect_fail "ct-structure: select_n inlined into pow_step_ct" "crypto::rsa::pow_step_ct has 0 PLT32 calls to crypto::bignum::select_n" cs
expect_fail "ct-structure: select_n inlined into pow_step_ct (callers)" "the fns calling crypto::bignum::select_n are { }" cs
csfresh; csget crypto::bignum::select_n "$(csfn crypto::rsa::pow_step_ct)" 1 >> "$(csfn crypto::bignum::cond_sub)"
expect_fail "ct-structure: a second select_n caller" "the fns calling crypto::bignum::select_n are { crypto::bignum::cond_sub crypto::rsa::pow_step_ct }" cs
csfresh; csget crypto::rsa::pow_step_ct "$(csfn crypto::rsa::rsasp1)" 1 >> "$(csfn crypto::bignum::cond_sub)"
expect_fail "ct-structure: a second pow_step_ct caller" "the fns calling crypto::rsa::pow_step_ct are { crypto::bignum::cond_sub crypto::rsa::rsasp1 }" cs
csfresh; csdel crypto::p256::scalar_in_range "$(csfn crypto::p256::p256_ecdh)"
expect_fail "ct-structure: scalar_in_range inlined into p256_ecdh" "crypto::p256::p256_ecdh has 0 PLT32 calls to crypto::p256::scalar_in_range, the audit read 1 (ge)" cs
csfresh; sed -i 's/^neg /not /' "$(csfn crypto::bignum::ct_mask)"
expect_fail "ct-structure: ct_mask's body changed" "crypto::bignum::ct_mask's body is not mov neg ret" cs
csfresh; l=$(grep -P '\tcrypto::p256::scalar_in_range$' "$tmp/cs/syms" | sed 's/^[0-9]*/999/'); printf '%s\n' "$l" >> "$tmp/cs/syms"
expect_fail "ct-structure: scalar_in_range defined twice" "crypto::p256::scalar_in_range is not one out-of-line function" cs
# the base's own defect (docs/rca/2026-12-09-scalar-bit-branch.md): the select on the scalar bit lowered to a branch
csfresh; f=$(csfn crypto::p256::scalar_mult_ct)
l=$(grep -n -E -m1 "$(csre crypto::p256::window_ct)" "$f" | cut -d: -f1)
sed -i "${l}a bt %rax,%r12\nsetb %al\njae a0 <crypto::p256::scalar_mult_ct+0xa0>" "$f"
expect_fail "ct-structure: a branch on the scalar bit in scalar_mult_ct" "crypto::p256::scalar_mult_ct has a branch between its byte load and its last call to crypto::p256::window_ct (first: jae" cs
# the same defect in the table read: a branch on the window's bits
csfresh; sed -i '1a bt %rsi,%rdx\njae a0 <crypto::p256::lookup_ct+0xa0>' "$(csfn crypto::p256::lookup_ct)"
expect_fail "ct-structure: a branch on the window in lookup_ct" "crypto::p256::lookup_ct is not straight-line (first: jae" cs
csfresh; sed -i '1a test %rdi,%rdi\njne 20 <crypto::p256::sel_pt+0x20>' "$(csfn crypto::p256::sel_pt)"
expect_fail "ct-structure: a branch on the bit in sel_pt" "crypto::p256::sel_pt is not straight-line (first: jne" cs
csfresh; csdel crypto::bignum::ct_mask "$(csfn crypto::p256::sel_pt)"
expect_fail "ct-structure: ct_mask inlined into sel_pt" "crypto::p256::sel_pt has 0 PLT32 calls to crypto::bignum::ct_mask" cs
csfresh; f=$(csfn crypto::rsa::rsasp1)
l=$(csget crypto::rsa::pow_step_ct "$f" 1); printf '%s\n' "$l" >> "$f"
expect_fail "ct-structure: a ninth pow_step_ct call in rsasp1" "crypto::rsa::rsasp1 has 9 PLT32 calls to crypto::rsa::pow_step_ct, the audit read 8 (eq)" cs
csfresh; f=$(csfn crypto::rsa::rsasp1)
l=$(grep -n -E -m1 "$(csre crypto::rsa::pow_step_ct)" "$f" | cut -d: -f1)
sed -i "${l}a test %rcx,%rcx\nje 100 <crypto::rsa::rsasp1+0x100>" "$f"
expect_fail "ct-structure: a jcc between rsasp1's pow_step_ct calls" "crypto::rsa::rsasp1 has a branch between its byte load and its last call to crypto::rsa::pow_step_ct (first: je" cs
csfresh; f=$(csfn crypto::rsa::rsasp1)
l=$(grep -n -E -m1 "$(csre crypto::rsa::pow_step_ct)" "$f" | cut -d: -f1)
l=$(awk -v l="$l" 'NR < l && $1 == "movzbl" { k = NR } END { print k }' "$f")
sed -i "${l}a test \$0x80,%ecx\njne 100 <crypto::rsa::rsasp1+0x100>" "$f"
expect_fail "ct-structure: a branch on the byte before the first pow_step_ct call" "crypto::rsa::rsasp1 has a branch between its byte load and its last call to crypto::rsa::pow_step_ct (first: jne" cs
csfresh; f=$(csfn crypto::rsa::rsasp1)
l=$(grep -n -E -m1 "$(csre crypto::rsa::pow_step_ct)" "$f" | cut -d: -f1)
sed -i "1,${l}{/^movzbl /d}" "$f"
expect_fail "ct-structure: no byte load before rsasp1's first pow_step_ct call" "(first: no byte load (movzbl) before the first call)" cs
csfresh; f=$(csfn crypto::rsa::rsasp1)
csdel crypto::rsa::pow_step_ct "$f"
expect_fail "ct-structure: no pow_step_ct call in rsasp1" "(first: no call at all)" cs
csfresh; sed 's/^nojcc-between /bogus-kind /' "$root/scripts/ct-structure.sh" > "$tmp/cs-unknown.sh"
expect_fail "ct-structure: an unknown rule kind" "ct-structure: unknown rule bogus-kind" bash --posix "$tmp/cs-unknown.sh" "$tmp/cs"
expect_fail "ct-structure: no dump dir" "ct-structure: no $tmp/nosuch/syms" "$root/scripts/ct-structure.sh" "$tmp/nosuch"

# ct-inline-lint (scripts/ct-inline-lint.sh SRCDIR PATH..), on a copy of crates/crypto/src with ct-binary's list
# (ct-structure.sh --outline): select_n loses its #[inline(never)] (the 2026-11-16 codegen-unit escape); pow_step_ct loses
# it (the exponent loop's step, owner 2026-11-16 r2); rsasp1 loses it (the fn holding the exponent loop since F-SHL); a
# named fn that does not exist; no PATH.
# shellcheck disable=SC2046 # the outline is a word list
il() { "$root/scripts/ct-inline-lint.sh" "$tmp/il" $("$root/scripts/ct-structure.sh" --outline); }
rm -rf "$tmp/il"; cp -r "$root/crates/crypto/src" "$tmp/il"
expect_pass "ct-inline-lint: crypto's source" il
l=$(grep -n '^pub(crate) fn select_n(' "$tmp/il/bignum.rs" | cut -d: -f1)
l=$(awk -v l="$l" 'NR < l && /^#\[inline\(never\)\]$/ { k = NR } END { print k }' "$tmp/il/bignum.rs")
sed -i "${l}d" "$tmp/il/bignum.rs"
expect_fail "ct-inline-lint: select_n without #[inline(never)]" "crypto::bignum::select_n has no #[inline(never)]" il
rm -rf "$tmp/il"; cp -r "$root/crates/crypto/src" "$tmp/il"
l=$(grep -n '^fn pow_step_ct(' "$tmp/il/rsa.rs" | cut -d: -f1)
l=$(awk -v l="$l" 'NR < l && /^#\[inline\(never\)\]$/ { k = NR } END { print k }' "$tmp/il/rsa.rs")
sed -i "${l}d" "$tmp/il/rsa.rs"
expect_fail "ct-inline-lint: pow_step_ct without #[inline(never)]" "crypto::rsa::pow_step_ct has no #[inline(never)]" il
rm -rf "$tmp/il"; cp -r "$root/crates/crypto/src" "$tmp/il"
l=$(grep -n '^pub fn rsasp1(' "$tmp/il/rsa.rs" | cut -d: -f1)
l=$(awk -v l="$l" 'NR < l && /^#\[inline\(never\)\]$/ { k = NR } END { print k }' "$tmp/il/rsa.rs")
sed -i "${l}d" "$tmp/il/rsa.rs"
expect_fail "ct-inline-lint: rsasp1 (the exponent loop's fn) without #[inline(never)]" "crypto::rsa::rsasp1 has no #[inline(never)]" il
expect_fail "ct-inline-lint: a named fn that does not exist" "crypto::bignum::nosuch is defined 0 times" "$root/scripts/ct-inline-lint.sh" "$tmp/il" crypto::bignum::nosuch
expect_fail "ct-inline-lint: no PATH" "usage: ct-inline-lint.sh" "$root/scripts/ct-inline-lint.sh" "$tmp/il"

# test gate (scripts/test-gate.sh DIR LOG): a crate with a failing test; one that does not build; one with no test; a missing dir.
tg() { "$root/scripts/test-gate.sh" "$tmp/tg" "$tmp/tg.log"; }
fresh testgate-pass; rm -rf "$tmp/tg"; mv "$tmp/testgate-pass" "$tmp/tg"
expect_pass "test-gate" tg
fresh testgate-fail; rm -rf "$tmp/tg"; mv "$tmp/testgate-fail" "$tmp/tg"
expect_fail "test-gate: a failing test" "test-gate: cargo test failed" tg
fresh testgate-pass; rm -rf "$tmp/tg"; mv "$tmp/testgate-pass" "$tmp/tg"
printf 'fn broken( {\n' > "$tmp/tg/src/lib.rs"
expect_fail "test-gate: a crate that does not build" "test-gate: cargo test failed" tg
printf 'pub fn f() {}\n' > "$tmp/tg/src/lib.rs"
expect_fail "test-gate: no test runs" "cargo test passed no test" tg
rm -rf "$tmp/tg"
expect_fail "test-gate: missing dir" "no directory" tg
# --workspace runs per member: a member with tests whose tests are all ignored fails although another member passes.
# shellcheck disable=SC2329 # invoked by expect_pass and expect_fail
tw() { "$root/scripts/test-gate.sh" "$tmp/tw" "$tmp/tw.log" --workspace; }
rm -rf "${tmp:?}/tw"; mkdir -p "$tmp/tw/crates/a/src" "$tmp/tw/crates/b/src" "$tmp/tw/crates/os/src"
printf '[workspace]\nmembers = ["crates/a", "crates/b", "crates/os"]\nresolver = "2"\n' > "$tmp/tw/Cargo.toml"
for m in a b os; do printf '[package]\nname = "%s"\nversion = "0.0.0"\nedition = "2021"\n' "$m" > "$tmp/tw/crates/$m/Cargo.toml"; done
printf '#[test]\nfn t() {}\n' > "$tmp/tw/crates/a/src/lib.rs"
printf '#[test]\nfn t() {}\n' > "$tmp/tw/crates/b/src/lib.rs"
printf '#[test]\nfn t() {}\n' > "$tmp/tw/crates/os/src/lib.rs"
(cd "$tmp/tw" && cargo generate-lockfile --offline -q) || die "test-gate demo: cannot lock the workspace fixture"
mkdir -p "$tmp/tw/tools"; printf 'a 1\nb 1\nos 1\n' > "$tmp/tw/tools/test-floor.txt"
expect_pass "test-gate: --workspace, every member passes a test" tw
printf 'a 2\nb 1\nos 1\n' > "$tmp/tw/tools/test-floor.txt"
expect_fail "test-gate: --workspace, a crate below its floor" "crate a passed 1 tests, below its floor 2" tw
printf 'a 1\nos 1\n' > "$tmp/tw/tools/test-floor.txt"
expect_fail "test-gate: --workspace, a crate with tests and no floor line" "crate b has tests but no line in tools/test-floor.txt" tw
printf 'a 1\nb 1\nos 1\nz 1\n' > "$tmp/tw/tools/test-floor.txt"
expect_fail "test-gate: --workspace, a floor line naming no crate" "names z, which is not a crate" tw
: > "$tmp/tw/tools/test-floor.txt"
expect_fail "test-gate: --workspace, an empty floor file" "is missing or empty" tw
rm "$tmp/tw/tools/test-floor.txt"
expect_fail "test-gate: --workspace, no floor file" "is missing or empty" tw
printf 'a 1\nb 1\nos 1\n' > "$tmp/tw/tools/test-floor.txt"
printf '#[test]\n#[ignore]\nfn t() {}\n' > "$tmp/tw/crates/b/src/lib.rs"
expect_fail "test-gate: --workspace, a member whose tests are all ignored" "crate b has tests but passed no test" tw
# the required crate (os) with no tests at all
rm -rf "${tmp:?}/tw/crates/b"
printf 'pub fn f() {}\n' > "$tmp/tw/crates/os/src/lib.rs"
printf 'a 1\nos 1\n' > "$tmp/tw/tools/test-floor.txt"
printf '[workspace]\nmembers = ["crates/a", "crates/os"]\nresolver = "2"\n' > "$tmp/tw/Cargo.toml"
(cd "$tmp/tw" && cargo generate-lockfile --offline -q) || die "test-gate demo: cannot lock the workspace fixture"
expect_fail "test-gate: --workspace, the os crate with its tests deleted" "crate os has tests but passed no test" tw
rm -rf "$tmp/tw/crates/os"; printf '[workspace]\nmembers = ["crates/a"]\nresolver = "2"\n' > "$tmp/tw/Cargo.toml"
(cd "$tmp/tw" && cargo generate-lockfile --offline -q) || die "test-gate demo: cannot lock the workspace fixture"
expect_fail "test-gate: --workspace, the os crate missing" "required-tests crate os is missing" tw

# interop.sh with a fake curl and a fake cargo on PATH (no network, no client): a present client whose test fails; a cargo that
# ran no test; curl without HTTP3 and no quiche; a present curl that passes; a root with no interop.rs.
ifake=$tmp/ifake; mkdir -p "$ifake/bin" "$ifake/repo/crates/os/tests"
git -C "$ifake/repo" init -q -b main; : > "$ifake/repo/crates/os/tests/interop.rs"
printf '#!/bin/sh\necho "curl 9 HTTP3"\n' > "$ifake/bin/curl"
# the fake cargo "builds" the driver: an executable ct-driver under the --target-dir it is given
# shellcheck disable=SC2016 # the $ is for the stub script written here
printf '#!/bin/sh\nfor a; do [ "${prev-}" != --target-dir ] || td=$a; prev=$a; last=$a; done\ncase " $* " in *" --manifest-path "*ct-driver*) mkdir -p "$td/release"; printf "#!/bin/sh\\n" > "$td/release/ct-driver"; chmod +x "$td/release/ct-driver"; exit 0;; esac\ncase $FAKE in ok) echo "test $last ... ok";; fail) echo "test $last ... FAILED"; exit 101;; none) echo "running 0 tests";; esac\n' > "$ifake/bin/cargo"
chmod +x "$ifake/bin/curl" "$ifake/bin/cargo"
iop() { env -u QUICHE_CLIENT PATH="$ifake/bin:$PATH" FAKE="$1" "$root/scripts/interop.sh" "$ifake/repo"; }
expect_pass "interop: a present curl whose tests pass" iop ok
expect_fail "interop: a present curl whose test fails" "curl_fetches failed" iop fail
expect_fail "interop: a present curl whose test printed neither ok nor FAILED" "curl_fetches did not print ok" iop none
printf '#!/bin/sh\necho "curl 9"\n' > "$ifake/bin/curl"
out=$(iop fail 2>&1) || die "interop: curl without HTTP3 failed:
$out"
[ "$out" = "interop: curl skipped (no HTTP3), quiche skipped (no client)" ] || die "interop: unexpected skip line: $out"
echo "gate-demos: interop: no HTTP3 and no quiche passes and says skipped"
# quiche present: named by QUICHE_CLIENT, or at its place beside the main checkout
printf '#!/bin/sh\n' > "$ifake/quiche"
ioq() { env QUICHE_CLIENT="$ifake/quiche" PATH="$ifake/bin:$PATH" FAKE="$1" "$root/scripts/interop.sh" "$ifake/repo"; }
expect_fail "interop: a QUICHE_CLIENT that is not executable" "QUICHE_CLIENT $ifake/quiche is not executable" ioq ok
chmod +x "$ifake/quiche"
expect_pass "interop: a present quiche whose test passes" ioq ok
[ "${out##*$'\n'}" = "interop: curl skipped (no HTTP3), quiche ok" ] || die "interop: a present quiche: unexpected last line: $out"
expect_fail "interop: a present quiche whose test fails" "quiche_fetches failed" ioq fail
qd=$ifake/repo/.worktrees/ext-quiche/src/target/release; mkdir -p "$qd"; cp "$ifake/quiche" "$qd/quiche-client"
expect_fail "interop: quiche found beside the checkout, its test fails" "quiche_fetches failed" iop fail
rm "$ifake/repo/crates/os/tests/interop.rs"
expect_fail "interop: no interop.rs" "no crates/os/tests/interop.rs" iop ok

# carryovers.sh (C3; F3, F18, F19), on throwaway git repos of tools/gate-demos/carryovers: a bad row, owner, evidence or
# TRUSTED removal cell, an untracked-evidence citation, a deleted row (main across two commits; a branch), missing inputs.
corepo() {  # corepo <dir>: the fixture on main, its MERGESHA placeholders set to the first commit
    rm -rf "${tmp:?}/$1"; cp -r "$fx/carryovers" "$tmp/$1"
    git -C "$tmp/$1" init -q -b main; git -C "$tmp/$1" add -A; gitc "$1" commit -qm base
    sed -i "s/MERGESHA/$(git -C "$tmp/$1" rev-parse --short=12 HEAD)/" "$tmp/$1/docs/roadmap.md"; gitc "$1" commit -qam anchor
}
co() { "$root/scripts/carryovers.sh" "$tmp/$1"; }
cot=docs/carryovers.tsv
corepo co1
expect_pass "carryovers" co co1
sed -i 's/fn:good_fn/fn:no_such_fn/' "$tmp/co1/$cot"
# shellcheck disable=SC2016 # backticks are the gate's own message
expect_fail "carryovers: a closed row whose fn: does not resolve" 'no `fn no_such_fn` in a tracked .rs file' co co1
corepo co1; sed -i 's/fn:good_fn/fn:good/' "$tmp/co1/$cot"
# shellcheck disable=SC2016 # backticks are the gate's own message
expect_fail "carryovers: fn: matches a whole name only" 'no `fn good` in a tracked .rs file' co co1
corepo co1; printf '// fn good_fn: a comment names no fn\nmod m { fn good_fn() {} }\n' >> "$tmp/co1/crates/a/src/lib.rs"
expect_fail "carryovers: a closed row whose fn: two fns have" "evidence fn:good_fn: 2 fns have that name" co co1
sed -i 's/fn:good_fn/fn:a::m::good_fn/' "$tmp/co1/$cot"
expect_pass "carryovers: the same fn by its path" co co1
sed -i 's/fn:a::m::good_fn/fn:a::n::good_fn/' "$tmp/co1/$cot"
expect_fail "carryovers: a path no fn has" "evidence fn:a::n::good_fn: 0 fns of crates/*/src have that path" co co1
corepo co1; sed -i 's/doc:TRUSTED.md/doc:untracked.md/' "$tmp/co1/$cot"; : > "$tmp/co1/untracked.md"
expect_fail "carryovers: a closed row whose doc: is not tracked" "evidence doc:untracked.md is not a tracked path" co co1
corepo co1; sed -i 's/doc:TRUSTED.md/commit:deadbeef/' "$tmp/co1/$cot"
expect_fail "carryovers: a closed row whose commit: does not exist" "evidence commit:deadbeef is not a commit in HEAD's history" co co1
corepo co1; gitc co1 checkout -qb side; gitc co1 commit -q --allow-empty -m side
side=$(git -C "$tmp/co1" rev-parse --short=12 HEAD); gitc co1 checkout -q main; sed -i "s/doc:TRUSTED.md/commit:$side/" "$tmp/co1/$cot"
expect_fail "carryovers: a closed row whose commit: is on another branch only" "evidence commit:$side is not a commit in HEAD's history" co co1
corepo co1; sed -i "s/doc:TRUSTED.md/commit:$(git -C "$tmp/co1" rev-parse --short=12 HEAD)/" "$tmp/co1/$cot"
expect_pass "carryovers: a closed row whose commit: is in HEAD's history" co co1
corepo co1; sed -i 's/^a\t2\t/a\t9\t/' "$tmp/co1/$cot"
expect_fail "carryovers: an owner not in the roadmap" "owner 9 is not a phase of docs/roadmap.md" co co1
corepo co1; sed -i 's/| 2 | second | in progress |/| 2 | second | merged |/' "$tmp/co1/docs/roadmap.md"
expect_fail "carryovers: an open row owned by a merged phase" "a is open but its owner 2 is merged" co co1
corepo co1; sed -i 's/^a\t2\topen\t-/a\t2\tclosed\tdoc:TRUSTED.md/' "$tmp/co1/$cot"; sed -i 's/| 2 | second | in progress |/| 2 | second | merged |/' "$tmp/co1/docs/roadmap.md"
expect_fail "carryovers: a TRUSTED row naming a merged phase" "the removal cell names 2, which is merged" co co1
corepo co1; l=$(sed -n 2p "$tmp/co1/$cot"); printf '%s\n' "$l" >> "$tmp/co1/$cot"
expect_fail "carryovers: a duplicate id" "duplicate id a" co co1
corepo co1; printf 'e\t2\topen\t-\tdemo:5\n' >> "$tmp/co1/$cot"
expect_fail "carryovers: a row with 5 columns" "expected 6 non-empty tab-separated columns, got 5" co co1
corepo co1; sed -i 's/| 2 (the open phase) |/|  |/' "$tmp/co1/TRUSTED.md"
expect_fail "carryovers: a TRUSTED row with an empty removal cell" "the removal cell '' starts with neither roadmap ids nor" co co1
for cell in 'never' 'Phase 2' 'never ()'; do
    corepo co1; sed -i "s/| 2 (the open phase) |/| $cell |/" "$tmp/co1/TRUSTED.md"
    expect_fail "carryovers: a TRUSTED removal cell '$cell'" "the removal cell '$cell' starts with neither" co co1
done
corepo co1
# shellcheck disable=SC2016 # backticks are Markdown
printf -- '- **Evidence:** the run log `.worktrees/vt-x-evidence/log`.\n' >> "$tmp/co1/docs/rca/a.md"
expect_fail "carryovers: an RCA Evidence line citing a worktree evidence log" "docs/rca/a.md:4 cites '.worktrees/', an untracked path" co co1
corepo co1; printf -- '- **Evidence**: see vt-8d-evidence/t2/probe.txt.\n' >> "$tmp/co1/docs/rca/a.md"
expect_fail "carryovers: the other Evidence spelling, a bare evidence dir name" "docs/rca/a.md:4 cites 'vt-8d-evidence'" co co1
corepo co1; printf '/// steps from vt-8d-evidence/t2/core-steps.txt\n' >> "$tmp/co1/crates/a/src/lib.rs"
expect_fail "carryovers: a crates .rs comment citing an evidence dir" "crates/a/src/lib.rs:5 cites 'vt-8d-evidence'" co co1
# 9b3 Task 12 (the class of 9b3 Task 11 review I1): a carryover id cited in a crates/*/src comment names an open row;
# the longest token counts (closed cat-C9 is a prefix of open cat-C9-open), and an x- word is an id only after "carryover".
corows() { printf 'cat-C9-open\t2\topen\t-\tdemo:6\tan open row\ncat-C9\t1\tclosed\tdoc:TRUSTED.md\tdemo:7\ta closed row\nx-gate\t2\topen\t-\tdemo:8\tan x- row\n' >> "$tmp/co1/$cot"; }
corepo co1; corows; printf '// owned by carryover cat-C9-open (2); the x-coordinate is prose\n' >> "$tmp/co1/crates/a/src/lib.rs"
expect_pass "carryovers: a crates comment citing an open carryover id" co co1
corepo co1; corows; printf '// owned by carryover cat-C9-gone (2)\n' >> "$tmp/co1/crates/a/src/lib.rs"
expect_fail "carryovers: a crates comment citing a missing carryover id" "crates/a/src/lib.rs:5 cites carryover cat-C9-gone, which docs/carryovers.tsv does not have" co co1
corepo co1; corows; printf '// fixed under cat-C9.\n' >> "$tmp/co1/crates/a/src/lib.rs"
expect_fail "carryovers: a crates comment citing a closed carryover id" "crates/a/src/lib.rs:5 cites carryover cat-C9, a closed row" co co1
corepo co1; corows
# shellcheck disable=SC2016 # backticks are Markdown
printf '/// see carryover `x-gone`\n' >> "$tmp/co1/crates/a/src/lib.rs"
expect_fail "carryovers: a prose prefix cited after carryover" "crates/a/src/lib.rs:5 cites carryover x-gone, which docs/carryovers.tsv does not have" co co1
# a CT driver list's `# reason` citing a closed row (docs/rca/2026-12-08-taint-reason-stale.md)
corepo co1; corows; mkdir -p "$tmp/co1/tools/ct-driver"; printf 'exclude a::b  # the known gap, carryover cat-C9\n' > "$tmp/co1/tools/ct-driver/taint.txt"; git -C "$tmp/co1" add tools
expect_fail "carryovers: a CT driver reason citing a closed carryover id" "tools/ct-driver/taint.txt:1 cites carryover cat-C9, a closed row" co co1
# fix round 1 (review I3, M3): the plural cue, a list's later id, a known closed x- id with no cue, a block comment.
corepo co1; corows; printf '// carryovers: x-gone and cat-C9-open\n' >> "$tmp/co1/crates/a/src/lib.rs"
expect_fail "carryovers: the plural cue with a colon" "crates/a/src/lib.rs:5 cites carryover x-gone, which docs/carryovers.tsv does not have" co co1
corepo co1; corows
# shellcheck disable=SC2016 # backticks are Markdown
printf '// carryovers `cat-C9-open`, `x-gone`\n' >> "$tmp/co1/crates/a/src/lib.rs"
expect_fail "carryovers: a list's later x- id" "crates/a/src/lib.rs:5 cites carryover x-gone, which docs/carryovers.tsv does not have" co co1
corepo co1; corows; printf 'x-old\t1\tclosed\tdoc:TRUSTED.md\tdemo:9\ta closed x- row\n' >> "$tmp/co1/$cot"; printf '// as in x-old\n' >> "$tmp/co1/crates/a/src/lib.rs"
expect_fail "carryovers: a known closed x- id with no cue" "crates/a/src/lib.rs:5 cites carryover x-old, a closed row" co co1
corepo co1; corows; printf '/* owned by\n   carryover cat-C9-gone */\n' >> "$tmp/co1/crates/a/src/lib.rs"
expect_fail "carryovers: an id in a block comment's second line" "crates/a/src/lib.rs:6 cites carryover cat-C9-gone, which docs/carryovers.tsv does not have" co co1
corepo co1; sed -i '/^a\t/d' "$tmp/co1/$cot"; gitc co1 commit -qam "delete row a"
expect_fail "carryovers: main, a row deleted across two commits" "a was removed" co co1
corepo co1; gitc co1 checkout -qb feat; gitc co1 commit -q --allow-empty -m feat; sed -i '/^a\t/d' "$tmp/co1/$cot"
expect_fail "carryovers: a branch deleting a row of the merge-base" "a was removed (a floor line once present stays) against the merge-base" co co1
corepo co1; cp "$tmp/co1/$cot" "$tmp/co.tsv"; gitc co1 checkout -qb feat; printf 'brief\t2\topen\t-\tdemo:9\tnever done\n' >> "$tmp/co1/$cot"; gitc co1 commit -qam add
cp "$tmp/co.tsv" "$tmp/co1/$cot"; gitc co1 commit -qam drop
expect_fail "carryovers: a row one branch adds and deletes" "brief was removed" co co1
corepo co1; cp "$tmp/co1/$cot" "$tmp/co.tsv"; gitc co1 checkout -qb feat; printf '<<<<<<< HEAD\n' >> "$tmp/co1/$cot"; gitc co1 commit -qam marker
cp "$tmp/co.tsv" "$tmp/co1/$cot"; gitc co1 commit -qam unmarked
expect_pass "carryovers: a conflict marker a merge left and a later commit took out is no row" co co1
corepo co1; corows; mkdir -p "$tmp/co1/docs/areas"; : > "$tmp/co1/docs/areas/cat-x9.md"; gitc co1 add -A; printf '// docs/areas/cat-x9.md\n' >> "$tmp/co1/crates/a/src/lib.rs"
expect_pass "carryovers: a link to an area's page is no row" co co1
corepo co1; corows; printf '// docs/areas/cat-x9.md\n' >> "$tmp/co1/crates/a/src/lib.rs"
expect_fail "carryovers: a link to an area's page that is not there" "cites carryover cat-x9" co co1
corepo co1; sed -i 's/^a\t2\topen\t-/a\t2\tclosed\tdoc:TRUSTED.md/' "$tmp/co1/$cot"; gitc co1 commit -qam "close row a"
expect_pass "carryovers: main, a row closed rather than deleted" co co1
corepo co1; : > "$tmp/co1/$cot"
expect_fail "carryovers: an empty tsv" "the first line must be the header" co co1
corepo co1; sed -i '2,$d' "$tmp/co1/$cot"
expect_fail "carryovers: a tsv with a header only" "docs/carryovers.tsv has no rows" co co1
corepo co1; rm "$tmp/co1/docs/roadmap.md"
expect_fail "carryovers: a missing roadmap file" "cannot read docs/roadmap.md" co co1
corepo co1; sed -i '/^| [12] /d' "$tmp/co1/docs/roadmap.md"
expect_fail "carryovers: a roadmap table with no rows" "the phase table has no rows" co co1
corepo co1; rm "$tmp/co1/TRUSTED.md"
expect_fail "carryovers: a missing TRUSTED.md" "cannot read TRUSTED.md" co co1
# r9a2-plan-mut: a mutation a plan or ruling names is registered, or an open row owes it.
printf 'mutant:2-M1 is planned.\n' > "$tmp/plan.md"
comut() {  # comut <row status and evidence> <registry id> <id the plan names>
    corepo co1; sed "s/2-M1/$3/" "$tmp/plan.md" > "$tmp/co1/docs/plan.md"; mkdir -p "$tmp/co1/tools"
    printf 'cat-plan\t2\t%b\tdemo:8\tregister mutant:2-M1\n' "$1" >> "$tmp/co1/$cot"; printf '%s\tdemo\n' "$2" > "$tmp/co1/tools/mutants.tsv"
    git -C "$tmp/co1" add -A; gitc co1 commit -qm plan
}
comut 'open\t-' other 2-M1
expect_pass "carryovers: a planned mutation an open row owes" co co1
comut 'closed\tdoc:TRUSTED.md' 2-M1 2-M1
expect_pass "carryovers: a planned mutation in the registry" co co1
comut 'closed\tdoc:TRUSTED.md' other 2-M1
expect_fail "carryovers: a row closed with its mutation unregistered" "cat-plan: mutant:2-M1 is no row of tools/mutants.tsv" co co1
comut 'open\t-' other 2-M2
expect_fail "carryovers: a plan's mutation nobody owes" "docs/plan.md:1: mutant:2-M2 is no row of tools/mutants.tsv, nor named" co co1
comut 'open\t-' M1 M1
expect_fail "carryovers: a planned mutation without its phase" "mutant:M1 does not start with a roadmap id" co co1

# tools/comment_gate.py (COMMENT-FIX, docs/rca/2026-12-08-comment-deferral-template.md), run by carryovers.sh: the deferral
# template with no open row, a closed row as the reason, a stale exception reason, a front shift, "not proved" with no
# TRUSTED.md, and "accepted" about a file TRUSTED.md calls open work. Each is appended to the fixture; the unchanged
# fixture passes first.
cglib=crates/a/src/lib.rs
cgnew() {  # cgnew <dir> <path> <text>: a new tracked file
    mkdir -p "$(dirname "$tmp/$1/$2")"; printf '%s\n' "$3" > "$tmp/$1/$2"; git -C "$tmp/$1" add "$2"
}
corepo co1; corows; printf '// ponytail: a limit; carryover cat-C9-open owns the fix\n' >> "$tmp/co1/$cglib"
expect_pass "comment gate: a deferral comment citing an open row" co co1
for ph in 'ponytail: a limit' 'shortcut: a limit' 'raise if reordering is deep' 'if profiling shows it' 'accepted until retired' 'a sanity check accepted'; do
    corepo co1; corows; printf '// %s\n' "$ph" >> "$tmp/co1/$cglib"
    expect_fail "comment gate: '$ph' with no row" "with no open \`carryover <id>\` in the comment" co co1
done
corepo co1; corows; cgnew co1 tools/x.py '# shortcut: a limit; carryover cat-C9 (closed)'
expect_fail "comment gate: a closed row as the reason" "it cites only the closed row(s) cat-C9" co co1
corepo co1; corows; cgnew co1 tools/x.py 'def f():
    """A sanity check accepted until this script is retired."""'
expect_fail "comment gate: a docstring in tools" "tools/x.py:2: \`sanity check accepted\` with no open" co co1
corepo co1; corows; printf '//= type=exception\n//= reason=Phase 6 closes it.\n' >> "$tmp/co1/$cglib"
expect_fail "comment gate: an exception reason naming a phase with no row" "names Phase/TRUSTED/until/kernel but cites no open" co co1
corepo co1; corows; printf '//= type=exception\n//= reason=Phase 6 closes it (carryover cat-C9-open).\n' >> "$tmp/co1/$cglib"
expect_pass "comment gate: an exception reason citing an open row" co co1
corepo co1; corows; printf '//= type=exception\n//= reason=The kernel does it, TRUSTED.md "no such row".\n' >> "$tmp/co1/$cglib"
expect_fail "comment gate: an exception reason citing TRUSTED.md text that is absent" "names Phase/TRUSTED/until/kernel but cites no open" co co1
corepo co1; corows; printf '//= type=exception\n//= reason=The kernel does it, TRUSTED.md "Trusted items".\n' >> "$tmp/co1/$cglib"
expect_pass "comment gate: an exception reason citing TRUSTED.md text that exists" co co1
corepo co1; corows; cgnew co1 crates/quic/src/q.rs '    let x = self.q.remove(0);'
expect_fail "comment gate: a front shift in quic" "crates/quic/src/q.rs:1: \`remove(0)\` on exec code" co co1
corepo co1; corows; cgnew co1 crates/quic/src/q.rs '    let x = self.q.remove(0);'; mkdir -p "$tmp/co1/tools"; printf 'shift\tcrates/quic/src/q.rs\tself.q.remove(0)\tcat-C9-open\n' > "$tmp/co1/tools/comment-allow.txt"; git -C "$tmp/co1" add tools
expect_pass "comment gate: a front shift allowlisted against an open row" co co1
printf 'shift\tcrates/quic/src/q.rs\tself.q.remove(0)\tcat-C9\n' > "$tmp/co1/tools/comment-allow.txt"
expect_fail "comment gate: an allowlist line naming a closed row" "cat-C9 is not an open carryover row" co co1
printf 'shift\tcrates/quic/src/q.rs\tself.q.pop()\tcat-C9-open\n' > "$tmp/co1/tools/comment-allow.txt"
expect_fail "comment gate: an allowlist line matching nothing" "stale entry" co co1
corepo co1; corows; cgnew co1 crates/quic/src/q.rs '    let (a, b) = self.q.split_off(3);
    self.q.drain(..k);
    self.q.insert(0, x);'
expect_fail "comment gate: split_off, a bounded drain and insert(0) in quic" "crates/quic/src/q.rs:3: \`insert(0,\` on exec code" co co1
corepo co1; corows; cgnew co1 crates/quic/src/q.rs '    assert(s.remove(0) =~= t);'
expect_pass "comment gate: remove(0) in an assert is spec code" co co1
corepo co1; corows; printf '/// equal to the zeros (not proved; checked by a test)\n' >> "$tmp/co1/$cglib"
expect_fail "comment gate: not proved, checked by test, with no TRUSTED.md" "\`not proved\` with neither TRUSTED.md nor an open" co co1
corepo co1; corows; printf '/// equal to the zeros (not proved; TRUSTED.md, the zeros row)\n' >> "$tmp/co1/$cglib"
expect_pass "comment gate: not proved paired with TRUSTED.md" co co1
corepo co1; corows; printf '| the foo-gate | tools/foo_gate.py | Open work, not accepted | 2 (the open phase) |\n' >> "$tmp/co1/TRUSTED.md"; cgnew co1 tools/foo_gate.py '# This check is accepted as it is (carryover cat-C9-open).'
expect_fail "comment gate: a tool header saying accepted about open work" "says \`accepted\` about foo-gate, which TRUSTED.md lists as Open work" co co1
corepo co1; rm -rf "$tmp/co1/.git"
expect_fail "carryovers: not a git checkout" "is not a git checkout" co co1
corepo co1; git -C "$tmp/co1" branch -qm main trunk
expect_fail "carryovers: no main branch to compare with" "cannot resolve the merge-base of HEAD and main" co co1
# fix round 1: merged is anchored (I1), evidence only from crates/ and tools/ct-fixtures and test: needs #[test] (I2),
# every leading TRUSTED id (M2), Evidence continuation lines (M9).
corepo co1; sed -i 's/| 1 | first | merged |/| 1 | first | in progress |/' "$tmp/co1/docs/roadmap.md"; gitc co1 commit -qam unmerge
expect_fail "carryovers: main, a merged phase un-merged across two commits" "phase 1 is no longer merged (a phase once merged stays merged)" co co1
corepo co1; gitc co1 checkout -qb feat; gitc co1 commit -q --allow-empty -m feat
sed -i 's/| 1 | first | merged |/| 1 | first | unplanned |/' "$tmp/co1/docs/roadmap.md"
expect_fail "carryovers: a branch un-merging a phase of the merge-base" "phase 1 is no longer merged (a phase once merged stays merged) against the merge-base" co co1
corepo co1; sed -i 's/| first | merged | - | [0-9a-f]* |/| first | merged | - | deadbeef0 |/' "$tmp/co1/docs/roadmap.md"
expect_fail "carryovers: a merged phase naming no commit" "phase 1 is merged but its plan / merge cell names no commit that is an ancestor of HEAD" co co1
corepo co1; gitc co1 checkout -qb side; gitc co1 commit -q --allow-empty -m side; side=$(git -C "$tmp/co1" rev-parse --short=12 HEAD); gitc co1 checkout -q main
sed -i "s/| first | merged | - | [0-9a-f]* |/| first | merged | - | $side |/" "$tmp/co1/docs/roadmap.md"
expect_fail "carryovers: a merged phase naming a commit off HEAD's history" "phase 1 is merged but its plan / merge cell names no commit that is an ancestor of HEAD" co co1
corepo co1; gitc co1 checkout -qb phase-2; gitc co1 commit -q --allow-empty -m two; gitc co1 checkout -q main; gitc co1 merge -q --no-ff -m "Merge phase-2: demo" phase-2
expect_fail "carryovers: a Merge phase-2 commit while 2 is in progress" "merges phase-2, but docs/roadmap.md says 2 is in progress" co co1
corepo co1; gitc co1 checkout -qb phase-zz; gitc co1 commit -q --allow-empty -m zz; gitc co1 checkout -q main; gitc co1 merge -q --no-ff -m "Merge branch 'phase-zz'" phase-zz
expect_fail "carryovers: a merge of a branch that names no phase" "merges phase-zz, which names no phase of docs/roadmap.md" co co1
corepo co1; gitc co1 checkout -qb phase-2-lane; gitc co1 commit -q --allow-empty -m lane; gitc co1 checkout -q main; gitc co1 merge -q --no-ff -m "Merge phase-2-lane: an integration merge" phase-2-lane
expect_pass "carryovers: a lane merge (Merge phase-2-lane) while 2 is in progress" co co1
corepo co1; gitc co1 checkout -qb phase-2; gitc co1 commit -q --allow-empty -m two; gitc co1 checkout -qb phase-2-lane main
gitc co1 merge -q --no-ff -m "Merge branch 'phase-2' into phase-2-lane" phase-2
expect_pass "carryovers: a sync of phase-2 into a lane (git's default subject) while 2 is in progress" co co1
gitc co1 checkout -q main; gitc co1 merge -q --no-ff -m "Merge branch 'phase-2' into main" phase-2
expect_fail "carryovers: Merge branch 'phase-2' into main while 2 is in progress" "merges phase-2, but docs/roadmap.md says 2 is in progress" co co1
corepo co1; mkdir -p "$tmp/co1/tools/gate-demos/x"; printf 'fn only_fixture() {}\n' > "$tmp/co1/tools/gate-demos/x/lib.rs"; git -C "$tmp/co1" add -A
sed -i 's/doc:TRUSTED.md/fn:only_fixture/' "$tmp/co1/$cot"
# shellcheck disable=SC2016 # backticks are the gate's own message
expect_fail "carryovers: fn: evidence found only in a gate-demos fixture" 'no `fn only_fixture` in a tracked .rs file under crates/' co co1
corepo co1; sed -i 's/test:good_test/test:good_fn/' "$tmp/co1/$cot"
# shellcheck disable=SC2016 # backticks are the gate's own message
expect_fail "carryovers: a non-test fn cited as test:" 'no #[test] `fn good_fn`' co co1
corepo co1; sed -i 's/| 2 (the open phase) |/| 2, 9zz (two ids) |/' "$tmp/co1/TRUSTED.md"
expect_fail "carryovers: a TRUSTED cell whose second id is not a phase" "starts with neither roadmap ids nor" co co1
corepo co1; printf -- '- **Evidence:** the first line,\n  and a continuation naming .worktrees/x/log.\n' >> "$tmp/co1/docs/rca/a.md"
expect_fail "carryovers: an Evidence continuation line citing a worktree" "docs/rca/a.md:5 cites '.worktrees/'" co co1

# doclint (tools/doclint.py, C2) on a throwaway repo: a stale identifier, path and line (past the end; blank, in TRUSTED.md), an
# allow entry nothing needs, a missing document; an audit's name of a fn that a commit of the audit still had passes.
# shellcheck disable=SC2016 # backticks are Markdown
dlrepo() {
    rm -rf "${tmp:?}/dl"; mkdir -p "$tmp/dl/crates/a/src" "$tmp/dl/docs" "$tmp/dl/tools"
    printf 'pub fn good_fn() {}\npub fn old_fn() {}\n\n' > "$tmp/dl/crates/a/src/lib.rs"
    printf 'dep/x.rs is a file of a dependency: `dep/x.rs`; `good_fn` at a/src/lib.rs:1\n' > "$tmp/dl/TRUSTED.md"
    echo '`good_fn`' > "$tmp/dl/docs/requirements.md"; echo '`old_fn`' > "$tmp/dl/docs/audit-1.md"
    printf 'TRUSTED.md\tdep/x.rs\ta dependency\n' > "$tmp/dl/tools/doclint-allow.txt"
    git -C "$tmp/dl" init -q -b main; git -C "$tmp/dl" add -A; gitc dl commit -qm base
    sed -i '/old_fn/d' "$tmp/dl/crates/a/src/lib.rs"; gitc dl commit -qam gone
}
dl() { python3 -I "$root/tools/doclint.py" "$tmp/dl"; }
dlrepo
expect_pass "doclint" dl
# shellcheck disable=SC2016 # backticks are Markdown
for t in 'identifier `a::old_fn`' 'path `crates/a/src/gone.rs`' 'line `lib.rs:9`' 'line `lib.rs:2`'; do
    dlrepo; k=${t#*'`'}
    case $t in line*) echo "see ${k%'`'}" ;; *) echo "\`$k" ;; esac >> "$tmp/dl/TRUSTED.md"
    expect_fail "doclint: TRUSTED.md names a stale $t" "TRUSTED.md: $t is not in the tree" dl
done
dlrepo; printf 'TRUSTED.md\tgood_fn\tno need\n' >> "$tmp/dl/tools/doclint-allow.txt"
expect_fail "doclint: an allow entry nothing needs" "TRUSTED.md does not need 'good_fn'" dl
dlrepo; rm "$tmp/dl/docs/requirements.md"
expect_fail "doclint: no requirements.md" "cannot read docs/requirements.md" dl
dlrepo; : > "$tmp/dl/TRUSTED.md"
expect_fail "doclint: an empty TRUSTED.md" "TRUSTED.md names nothing" dl
# a step count quoted from the pins
dlsteps() {
    dlrepo; mkdir -p "$tmp/dl/tools/ct-driver"; echo 'run pass a::good_fn steps=7' > "$tmp/dl/tools/ct-driver/expected-steps.txt"
    echo "\`a::good_fn steps=$1\`" >> "$tmp/dl/TRUSTED.md"; git -C "$tmp/dl" add -A
}
dlsteps 7; expect_pass "doclint: a pinned step count" dl
dlsteps 8; expect_fail "doclint: a step count that is not the pin" "is not pinned in" dl

# requirements.sh (C1; F9), on throwaway git repos of tools/gate-demos/requirements: a ticked row that is not proved:,
# names that do not resolve, a row without a Status, open: ids that are not open phases, a bad false key, missing inputs.
rqrepo() {  # rqrepo <dir>: the fixture as a git repo
    rm -rf "${tmp:?}/$1"; cp -r "$fx/requirements" "$tmp/$1"
    git -C "$tmp/$1" init -q -b main; git -C "$tmp/$1" add -A; gitc "$1" commit -qm base
}
rq() { "$root/scripts/requirements.sh" "$tmp/$1"; }
rqm=docs/requirements.md
rqrepo rq1
expect_pass "requirements" rq rq1
sed -i 's/| ✅ done | proved:good_fn |/| ✅ done | tested:good_test; open:2 |/' "$tmp/rq1/$rqm"
expect_fail "requirements: a ticked row with tested: only" "ticked, but its Status 'tested:good_test; open:2' is not proved: alone" rq rq1
rqrepo rq1; sed -i 's/| ✅ done | proved:good_fn |/| ✅ done | proved:no_such_fn |/' "$tmp/rq1/$rqm"
# shellcheck disable=SC2016 # backticks are the gate's own message
expect_fail "requirements: a proved: fn that does not exist" 'no `fn no_such_fn` in a tracked .rs file' rq rq1
rqrepo rq1; cp "$tmp/rq1/crates/a/src/lib.rs" "$tmp/rq1/crates/a/src/dup.rs"; git -C "$tmp/rq1" add -A
expect_fail "requirements: a proved: name two fns have" "proved good_fn: 2 fns with an ensures have this name" rq rq1
rqrepo rq1; sed -i 's/| ✅ done | proved:good_fn |/| ✅ done | proved:no_ens |/' "$tmp/rq1/$rqm"
# shellcheck disable=SC2016 # backticks are the gate's own message
expect_fail "requirements: a proved: fn with no ensures" 'proved no_ens: no fn `no_ens` with an ensures' rq rq1
rqrepo rq1; sed -i 's/| tested:good_test; open:2 |/| tested:good_fn; open:2 |/' "$tmp/rq1/$rqm"
# shellcheck disable=SC2016 # backticks are the gate's own message
expect_fail "requirements: a tested: name that is not a #[test]" 'no #[test] `fn good_fn`' rq rq1
rqrepo rq1; sed -i 's/| ✅ done | proved:good_fn |/| ✅ done |/' "$tmp/rq1/$rqm"
expect_fail "requirements: a row with no status" "a row without 7 cells and a Status" rq rq1
rqrepo rq1; sed -i 's/| detection proved | proved:good_fn; open:2 |/| detection proved | proved:good_fn; open:9 |/' "$tmp/rq1/$rqm"
expect_fail "requirements: an open: id not in the roadmap" "open:9 is not a phase of docs/roadmap.md" rq rq1
rqrepo rq1; sed -i 's/| detection proved | proved:good_fn; open:2 |/| detection proved | proved:good_fn; open:1 |/' "$tmp/rq1/$rqm"
expect_fail "requirements: an open: id of a merged phase" "open:1 names a merged phase" rq rq1
rqrepo rq1; sed -i 's/| detection proved | proved:good_fn; open:2 |/| detection proved | proved:good_fn; open:3 |/' "$tmp/rq1/$rqm"
expect_fail "requirements: an open: phase with no req- carryover row" "open:3 has no open req-3 row" rq rq1
rqrepo rq1; sed -i 's/| detection proved | proved:good_fn; open:2 |/| detection proved | proved:good_fn; open:3 |/' "$tmp/rq1/$rqm"
printf 'r3\t3\topen\t-\tdocs/requirements.md:1\ta row citing requirements.md that is not req-3\n' >> "$tmp/rq1/docs/carryovers.tsv"
expect_fail "requirements: an open: phase whose only row is not req-" "open:3 has no open req-3 row" rq rq1
rqrepo rq1; sed -i 's/| tested:good_test; open:2 |/| tested:good_test |/' "$tmp/rq1/$rqm"
expect_fail "requirements: tested: without an open: owner" "tested: without open:" rq rq1
rqrepo rq1; sed -i 's/false (t2)/false (req-2)/' "$tmp/rq1/$rqm"
expect_fail "requirements: a false key that is not a TRUSTED.md carryover" "false (req-2): not an open docs/carryovers.tsv row whose source cites TRUSTED.md" rq rq1
rqrepo rq1; sed -i 's/| false (t2); open:2 |/| false (t2) |/' "$tmp/rq1/$rqm"
expect_fail "requirements: a false row without its owner" "false (t2) needs open:2" rq rq1
rqrepo rq1; sed -i 's/| N\/A (client-only) | | n\/a |/| N\/A (client-only) | | open:2 |/' "$tmp/rq1/$rqm"
expect_fail "requirements: an N/A row whose Status is not n/a" "needs Status n/a" rq rq1
rqrepo rq1; sed -i 's/ Notes | Status |/ Notes |/' "$tmp/rq1/$rqm"
expect_fail "requirements: a table without the Status column" "a table header that is not" rq rq1
rqrepo rq1; sed -i '/^|/d; /^## RFC/d' "$tmp/rq1/$rqm"
# shellcheck disable=SC2016 # backticks are the gate's own message
expect_fail "requirements: no table rows" 'no `| § | ...` table rows' rq rq1
rqrepo rq1; rm "$tmp/rq1/$rqm"
expect_fail "requirements: a missing requirements.md" "cannot read docs/requirements.md" rq rq1
rqrepo rq1; rm "$tmp/rq1/docs/carryovers.tsv"
expect_fail "requirements: a missing carryovers.tsv" "cannot read docs/carryovers.tsv" rq rq1
rqrepo rq1; rm "$tmp/rq1/docs/roadmap.md"
expect_fail "requirements: a missing roadmap" "cannot read docs/roadmap.md" rq rq1
rqrepo rq1; printf '\n| Sec | Topic | #MUST/MUST NOT | Server applies? | Phase | Notes | Status |\n|---|---|---|---|---|---|---|\n| 7 | hidden | 1 | yes | 2 | ✅ done | tested:good_test |\n' >> "$tmp/rq1/$rqm"
expect_fail "requirements: a second table with a | Sec | header and a ticked row" "a table row outside a requirements table carries a tick or a Status item" rq rq1
rqrepo rq1; sed -i 's/^| § | Topic/| Sec | Topic/' "$tmp/rq1/$rqm"
expect_fail "requirements: an RFC table whose header is renamed" "a table header that is not" rq rq1
rqrepo rq1; printf '\n## RFC 2\n\nNo table here.\n' >> "$tmp/rq1/$rqm"
expect_fail "requirements: an RFC section without its table" "'## RFC 2' has 0 tables with the Status header, not 1" rq rq1
rqrepo rq1; rm -rf "$tmp/rq1/.git"
expect_fail "requirements: not a git checkout (git did not run)" "git ls-files -z failed" rq rq1
# cat-C4: a row or a whole RFC section deleted, on a branch (the merge-base's copy) and on main (its history)
rqrepo rq2; gitc rq2 checkout -qb feat; gitc rq2 commit -q --allow-empty -m work
expect_pass "requirements: on a branch" rq rq2
sed -i '/^| 6 | half proved/d' "$tmp/rq2/$rqm"
expect_fail "requirements: a row deleted on a branch" "RFC 1 §6 was removed" rq rq2
gitc rq2 checkout -q -- docs
printf '\n## RFC 2\n\n| § | Topic | #MUST/MUST NOT | Server applies? | Phase | Notes | Status |\n|---|---|---|---|---|---|---|\n| 1 | a | 1 | no | N/A (client-only) | | n/a |\n| 1 | b | 1 | no | N/A (client-only) | | n/a |\n' >> "$tmp/rq2/$rqm"
expect_pass "requirements: a new RFC section" rq rq2
gitc rq2 commit -qam rfc2; gitc rq2 checkout -q main; gitc rq2 merge -q --ff-only feat
sed -i '/^| 1 | b |/d' "$tmp/rq2/$rqm"
expect_fail "requirements: one of a section's two rows deleted on main" "RFC 2 §1 at 1, below its highest earlier value 2" rq rq2
sed -i '/^## RFC 2/,$d' "$tmp/rq2/$rqm"
expect_fail "requirements: a whole RFC section deleted" "RFC 2 §1 was removed" rq rq2

# Verus's feature table (tools/verus-features.txt): byteq's `root` (shipped via crates/shell) must be verified, else
# budget::mint ships unverified and E9's `Features:` check fails (docs/rca/2026-12-06-byteq-root-unverified.md).
vf() { "$root/scripts/verus-features.sh" "$@"; }
[ "$(vf byteq)" = "--features root" ] || die "verus-features: byteq is not verified with root"
[ "$(vf wire)" = "--features byteq/root" ] || die "verus-features: a direct dependent of byteq does not get byteq/root"
[ "$(vf os)" = "-p os -p byteq --features root" ] || die "verus-features: os (byteq only through other crates) does not get root"
[ -z "$(vf ctcore)" ] || die "verus-features: ctcore gets features"
expect_pass "verus runners all use the feature table" vf --check
expect_fail "verus features: --check with no script to read" "cannot read $tmp/nosuch/scripts/*.sh" vf --check "$tmp/nosuch"
vfs() { rm -rf "${tmp:?}/vf"; mkdir -p "$tmp/vf/scripts" "$tmp/vf/tools" "$tmp/vf/crates/byteq"; cp "$root"/scripts/*.sh "$tmp/vf/scripts/"; cp "$root/tools/verus-features.txt" "$tmp/vf/tools/"; }
for f in quick rlimit-gate rlimit-seeds mutants rfcq-shadow; do
    vfs
    # shellcheck disable=SC2016 # $vf is text of the scripts the sed edits
    sed -i 's/cargo verus focus \$vf /cargo verus focus /' "$tmp/vf/scripts/$f.sh"
    expect_fail "verus features: $f.sh verifies byteq without root" "ignores tools/verus-features.txt" "$tmp/vf/scripts/verus-features.sh" --check "$tmp/vf"
done
vfs; rm "$tmp/vf/tools/verus-features.txt"
expect_fail "verus features: no table (fails closed)" "verus-features.txt missing" "$tmp/vf/scripts/verus-features.sh" byteq
vfs; echo "gone root" >> "$tmp/vf/tools/verus-features.txt"
expect_fail "verus features: a table line for a non-crate" "bad line" "$tmp/vf/scripts/verus-features.sh" byteq

# quic's generated conn view (tools/sc_conn_view.py): an opaque accessor's unfold and bridge reveal it; any other
# verifier attribute on a vocabulary accessor is refused (docs/rca/2026-12-07-conn-view-opaque.md).
cvfresh() { rm -rf "${tmp:?}/cv"; mkdir -p "$tmp/cv"; cp -r "$root/crates/quic/src/conn" "$root/crates/quic/src/api_spec" "$root/crates/quic/src/api" "$tmp/cv/"; }
cv() { python3 -I "$root/tools/sc_conn_view.py" "$tmp/cv/conn" "$tmp/cv/api_spec"; }
cvfresh
expect_pass "conn view: the tree's vocabulary" cv
grep -A12 'fn lemma_unfold_v_read_same' "$tmp/cv/api_spec/conn_vocab/unfold.rs" | grep -F 'reveal(SpecConn::v_read_same)' > /dev/null \
    || die "conn view: the opaque v_read_same's unfold does not reveal it"
cvfresh; sed -i 's/^    #\[verifier::opaque\]$/    #[verifier::opaque]\n    #[verifier::rlimit(8)]/' "$tmp/cv/conn/mod.rs"
expect_fail "conn view: an unmodelled verifier attribute on an accessor" "which the generated lemmas do not model" cv
cvfresh; printf 'verus! {\npub open spec fn read_same() -> bool { true }\n}\n' >> "$tmp/cv/conn/timers.rs"
expect_fail "conn view: two spec fns of a transcribed name" "more than one spec fn named read_same" cv
# SAT-OPEN: every ConnApi relation has a sat witness from a Closing view and, unless its requires excludes Open, from an
# Open one (docs/rca/2026-12-07-sat-open-vacuous.md).
cvfresh; sed -i '/conn_step_stream_release(w.zs, w.zr, 0)/d' "$tmp/cv/api/conn.rs"
expect_fail "conn view: a ConnApi relation with no Open-state sat witness" "conn_step_stream_release has no Open-state witness" cv
cvfresh; sed -i '/&&& conn_step_stream_release(z, z, 0)/d' "$tmp/cv/api/conn.rs"
expect_fail "conn view: a ConnApi relation with no Closing sat witness" "conn_step_stream_release has no witness in conn_sat" cv
cvfresh; sed -i 's/!(old(self).view().v_phase_spec() is Open),/true,/' "$tmp/cv/api/conn.rs"
expect_fail "conn view: an op whose requires allows Open needs an Open witness" "conn_step_crypto_drop has no Open-state witness" cv

# The generated step relations (tools/sc_rel.py --check; docs/rca/2026-12-07-sc-rel-stale.md): the tree's two files (h3's; the
# cutover deleted the old glue the other two were read from) are what the
# generator writes, and a hand edit of one, or of a source ensures relation it reads, fails.
srfresh() {
    rm -rf "${tmp:?}/sr"; mkdir -p "$tmp/sr/tools" "$tmp/sr/crates"
    cp -r "$root/tools/sc_rel" "$root/tools/sc_rel.py" "$root/tools/sc_vrename.py" "$tmp/sr/tools/"
    for c in h3 quic quictls; do mkdir -p "$tmp/sr/crates/$c"; cp -r "$root/crates/$c/src" "$tmp/sr/crates/$c/"; done
}
sr() { python3 -I "$tmp/sr/tools/sc_rel.py" --check; }
srfresh
expect_pass "sc_rel: the tree's generated relations" sr
echo '    &&& true' >> "$tmp/sr/crates/h3/src/api_spec/h3_step.rs"
expect_fail "sc_rel: a hand-edited generated file" "differs from" sr
srfresh; sed -i 's/^        &&& new.goaways() == old.goaways()$/        \&\&\& new.goaways() == new.goaways()/' "$tmp/sr/crates/h3/src/conn/mod.rs"
expect_fail "sc_rel: a source ensures relation changed" "differs from" sr
# ... and every output-returning H3Api fn states its write-length bound in its ensures (docs/rca/2026-12-07-h3-write-len-comment.md)
srfresh; sed -i '/h3_writes_le(outs_view(r.1@), h3_body_write_max/d' "$tmp/sr/crates/h3/src/api.rs"
expect_fail "sc_rel: an output-returning H3Api fn without a write-length ensures" "H3Api::send_body returns CapVec<Output> but its ensures state no" sr
srfresh; sed -i 's|^\( *\)h3_writes_le(outs_view(r@), h3_answer_write_max()),|\1// h3_writes_le(outs_view(r@), h3_answer_write_max()),|' "$tmp/sr/crates/h3/src/api.rs"
expect_fail "sc_rel: a write-length bound only in a comment" "H3Api::on_stream_data returns CapVec<Output> but its ensures state no" sr
srfresh; printf 'verus! {\npub open spec fn rejected_id() -> bool { true }\n}\n' > "$tmp/sr/crates/h3/src/conn/zz.rs"
expect_fail "sc_rel: a second spec fn of a copied name" "more than one spec fn rejected_id" sr

# The other generators' --check modes (docs/rca/2026-12-09-generated-check-unwired.md): the QPACK
# tables and their summaries, the P-256 group constants. Each tree passes; a hand edit of a generated block fails.
gnfresh() {
    rm -rf "${tmp:?}/gn"; mkdir -p "$tmp/gn/scripts" "$tmp/gn/crates/h3" "$tmp/gn/crates/crypto/src"
    cp "$root/scripts/gen_tables.py" "$root/scripts/gen_static_sum.py" "$root/scripts/static_sum.rs.in" \
        "$root/scripts/gen_p256_group.py" "$root/scripts/p256_pratt.json" "$tmp/gn/scripts/"
    cp -r "$root/crates/h3/src" "$root/crates/h3/rfc" "$tmp/gn/crates/h3/"
    cp -r "$root/crates/crypto/src/p256_group" "$tmp/gn/crates/crypto/src/"
}
gt() { python3 -I "$tmp/gn/scripts/gen_tables.py" --check; }
gs() { python3 -I "$tmp/gn/scripts/gen_static_sum.py" --check; }
gnfresh
expect_pass "gen_tables: the tree's QPACK tables" gt
expect_pass "gen_static_sum: the tree's static-table summaries" gs
sed -i '$a // hand edit' "$tmp/gn/crates/h3/src/qpack/static_table.rs"
expect_fail "gen_tables: a hand-edited static table" "static_table.rs is not what" gt
gnfresh; sed -i '0,/af: false/s/af: false/af: true/' "$tmp/gn/crates/h3/src/qpack/static_sum.rs"
expect_fail "gen_static_sum: a hand-edited summary" "static_sum.rs is not what" gs
gnfresh; sed -i '$a // hand edit' "$tmp/gn/crates/crypto/src/p256_group/chain.rs"
expect_fail "gen_p256_group: a hand-edited constant file" "stale: " python3 -I "$tmp/gn/scripts/gen_p256_group.py" --check

# The secret-reach check (ct-front taint=..., crates/ctmir/src/taint_vd.rs) over a canned dump of tools/ct-fixtures/taint: the
# passing input, then one change each: a reached fn not excluded that indexes by a secret, a root's public parameter
# reached, a stale exclusion and public entry, an exclusion naming a root, a source that names no node, a call through a
# fn pointer, a write into a static, an entry without a reason; a needless exclusion (its fn's flows are clean), a branch
# on a root's result with no `verdict` entry, a `verdict` naming a root whose result is no bool and one naming no root, an
# excluded callee whose result a branch then reads (an excluded call's result is tainted), a branch on the variant of an
# excluded callee's enum result (a variant is no public shape), a division and a shift of a secret; a std fn branching on a
# secret (followed like any fn, so unclean), a branch on a secret after an `assume` (it hides nothing), a secret copied by
# `copy_nonoverlapping` then branched on, a copy of a secret count, a pointer made from an exposed address; a `length`
# entry naming no struct, one naming a field that is no length's type, and one no tainted read relies on; a secret written
# into a length field (`Vec::set_len`, with a `length` entry for `Vec`'s `len`); a secret written through a pointer into a
# static that a fn the reach does not analyse returns, and through one a fn with no body returns (crates/ctmir/src/
# taint_org.rs); a `fresh` entry naming no fn, and one the check passes without; by kind (crates/ctmir/src/taint_kind.rs):
# a branch on an enum's public tag beside its secret payload passes and one on the payload fails, a secret punned into
# an enum's tag by a transmute and by `copy_nonoverlapping` then branched on fails, a secret written through a borrow
# into the fn's own local then branched on fails, a branch on the address of a buffer holding a secret passes, a secret
# read back through a union as an enum then branched on fails, and the drop of an enum whose payload alone is secret
# passes while one whose variant an excluded callee set from a secret fails in its drop glue, and a secret tag written
# through the pointer a followed callee returned fails (docs/rca/2026-12-08-taint-kind-args-back.md), a secret or a secret
# tag a `Drop` impl writes through a borrow it holds fails (docs/rca/2026-12-22-taint-drop-back.md), a secret byte
# written into a union's byte field and read as its bool then branched on fails (docs/rca/2026-12-08-taint-pun-write.md),
# a branch on a `verdict` root's accept bit beside its secret payload passes and fails without the entry
# (crates/ctmir/src/taint_acc.rs), and a branch on a root's result variant passes when the root's arguments hold no
# secret tag and fails when one does (taint_kind's `root_fn` rule); by the heap model
# (crates/ctmir/src/sem_heap.rs, taint_heap.rs): a secret written into a fresh block with no `fresh` entry passes, an
# allocation of a secret size and a `write_bytes` of a secret byte over a `Vec`'s length fail at the call, and a `fresh`
# entry for a modeled fn is needless. Then
# the ratchet (scripts/taint-ratchet.sh): an exclude, public, length, fresh or verdict count above its pin, and one below it.
ctf_dir=${CT_TARGET_DIR:-$root/target/ct}/front
env -u RUSTFLAGS -u CARGO_TARGET_DIR cargo build --release --locked -q --manifest-path "$root/tools/ct-front/Cargo.toml" \
    --target-dir "$ctf_dir" || die "ct-front build failed"
tf() {
    tf_rc=0
    rm -f "$tmp/taint/out.txt"
    "$ctf_dir/release/ct-front" "taint=$tmp/taint/taint.txt,$tmp/taint/manifest.txt" "$tmp/taint/mir-ct_taint.json" "$tmp/taint/out.txt" || tf_rc=$?
    [ ! -f "$tmp/taint/out.txt" ] || cat "$tmp/taint/out.txt"
    return $tf_rc
}
mkdir -p "$tmp/noclaim"
expect_fail "ct-check coverage stage: a claim with no dumps" "ct-front: $tmp/noclaim/shipped/" "$ctf_dir/release/ct-front" claim "$root" "$tmp/noclaim"
fresh taint
expect_pass "taint" tf
sed -i '/^exclude ct_taint::decode /d' "$tmp/taint/taint.txt"
expect_fail "taint: a reached fn neither a root nor excluded" "fail unlisted ct_taint ct_taint::decode" tf
fresh taint; sed -i '/^public /d' "$tmp/taint/taint.txt"
expect_fail "taint: a root's public parameter reached" "fail root-param locals 1 2 ct_taint ct_taint::check" tf
fresh taint; echo 'exclude ct_taint::unreached  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: an exclusion nothing reaches" "fail stale-exclude ct_taint::unreached" tf
fresh taint; echo 'exclude ct_taint::check  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: an exclusion that names a root" "fail stale-exclude ct_taint::check" tf
fresh taint; echo 'public ct_taint::unreached y  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a public entry that names no node" "fail stale-public ct_taint::unreached" tf
fresh taint; echo 'source ct_taint::load nosuch  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a source that names no node" "fail source-not-found ct_taint::load" tf
fresh taint; echo 'source ct_taint::via_ptr x  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a secret passed to a call through a fn pointer" "fail site-unresolved-call bb0 ct_taint ct_taint::via_ptr" tf
fresh taint; echo 'source ct_taint::leak_static x  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a secret written into a static" "fail site-static-arg bb0 ct_taint ct_taint::leak_static" tf
fresh taint; sed -i 's/^\(exclude ct_taint::decode\) .*/\1/' "$tmp/taint/taint.txt"
expect_fail "taint: an entry without a reason" "an entry without a # reason" tf
fresh taint; echo 'secret ct_taint::load f  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: an unknown kind" "unknown kind" tf
fresh taint; echo 'exclude ct_taint::gate  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: an exclusion whose fn's flows are clean" "fail needless-exclude ct_taint::gate" tf
fresh taint; sed -i '/^verdict /d' "$tmp/taint/taint.txt"
expect_fail "taint: a branch on a root's result with no verdict entry" "fail unlisted ct_taint ct_taint::gate" tf
fresh taint; echo 'verdict ct_taint::check  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a verdict naming a root whose result is no bool" "fail stale-verdict ct_taint::check" tf
fresh taint; echo 'verdict ct_taint::is_empty  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a verdict naming no root" "fail stale-verdict ct_taint::is_empty" tf
fresh taint; echo 'exclude ct_taint::is_empty  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a branch on an excluded callee's result" "fail unlisted ct_taint ct_taint::gate" tf
fresh taint; printf 'source ct_taint::on_pick f  # demo\nexclude ct_taint::pick  # demo\n' >> "$tmp/taint/taint.txt"
expect_fail "taint: a branch on the variant an excluded callee computes" "fail unlisted ct_taint ct_taint::on_pick" tf
fresh taint; echo 'source ct_taint::div_by x  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a division of a secret" "fail unlisted ct_taint ct_taint::div_by" tf
fresh taint; echo 'source ct_taint::shift_by x  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a shift by a secret amount" "fail unlisted ct_taint ct_taint::shift_by" tf
fresh taint; echo 'source ct_taint::std_max x  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a std fn branching on a secret" "fail unlisted ct_taint <u64 as std::cmp::Ord>::max" tf
fresh taint; echo 'source ct_taint::assume_then_branch x  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a branch on a secret after an assume" "fail unlisted ct_taint ct_taint::assume_then_branch" tf
fresh taint; echo 'source ct_taint::copy_branch f  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a secret copied by copy_nonoverlapping, then branched on" "fail unlisted ct_taint ct_taint::copy_branch" tf
fresh taint; echo 'source ct_taint::copy_by x  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a copy_nonoverlapping of a secret count" "unclean bb3 ct_taint std::ptr::copy_nonoverlapping" tf
fresh taint; sed -i '0,/"Cast":\["IntToInt"/s//"Cast":["PointerWithExposedProvenance"/' "$tmp/taint/mir-ct_taint.json"
expect_fail "taint: a pointer made from an exposed address" "fail site-exposed-pointer" tf
fresh taint; echo 'length nosuch::S 1  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a length entry naming no struct" "fail stale-length nosuch::S 1" tf
fresh taint; echo 'length std::vec::Vec 0  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a length entry naming a field that is no length" "fail stale-length std::vec::Vec 0" tf
fresh taint; echo 'length std::vec::Vec 1  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a length entry no tainted read relies on" "fail needless-length std::vec::Vec 1" tf
fresh taint; printf 'source ct_taint::secret_len x  # demo\nlength std::vec::Vec 1  # demo\n' >> "$tmp/taint/taint.txt"
expect_fail "taint: a secret written into a length field" "fail site-length-write bb3 ct_taint std::vec::Vec::set_len" tf
fresh taint; echo 'source ct_taint::leak_cell x  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a secret written through a pointer into a static an unanalysed fn returns" "fail site-global-pointer _2 ct_taint ct_taint::leak_cell" tf
fresh taint; echo 'source ct_taint::leak_ext x  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a secret written through a pointer a fn with no body returns" "fail site-global-pointer _2 ct_taint ct_taint::leak_ext" tf
fresh taint; echo 'fresh nosuch::f  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a fresh entry naming no fn" "fail stale-fresh nosuch::f" tf
fresh taint; echo 'fresh ct_taint::ext_buf  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a fresh entry the check passes without" "fail needless-fresh ct_taint::ext_buf" tf
fresh taint; echo 'source ct_taint::tag_ok x  # demo' >> "$tmp/taint/taint.txt"
expect_pass "taint: a branch on an enum's public tag beside its secret payload" tf
fresh taint; echo 'source ct_taint::payload_branch x  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a branch on an enum's secret payload" "fail unlisted ct_taint ct_taint::payload_branch" tf
fresh taint; echo 'source ct_taint::pun_tag x  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a secret transmuted into an enum, then a branch on its tag" "fail unlisted ct_taint ct_taint::pun_tag" tf
fresh taint; echo 'source ct_taint::cno_tag x  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a secret copied by a copy of another pointee type into an enum, then a branch on its tag" "fail unlisted ct_taint ct_taint::cno_tag" tf
fresh taint; echo 'source ct_taint::via_borrow x  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a secret written through a borrow into a local, then branched on" "fail unlisted ct_taint ct_taint::via_borrow" tf
fresh taint; echo 'source ct_taint::addr_ok x  # demo' >> "$tmp/taint/taint.txt"
expect_pass "taint: a branch on the address of a buffer holding a secret" tf
fresh taint; echo 'source ct_taint::union_tag x  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a secret written into a union and read as an enum, then a branch on its tag" "fail unlisted ct_taint ct_taint::union_tag" tf
fresh taint; echo 'source ct_taint::drop_ok x  # demo' >> "$tmp/taint/taint.txt"
expect_pass "taint: a drop of an enum whose payload alone is secret" tf
fresh taint; printf 'source ct_taint::drop_tag x  # demo\nexclude ct_taint::set_opt  # demo\n' >> "$tmp/taint/taint.txt"
expect_fail "taint: a drop of an enum whose variant an excluded callee set from a secret" "fail unlisted ct_taint std::ptr::drop_glue::<std::option::Option<ct_taint::D>>" tf
fresh taint; echo 'source ct_taint::back_tag x  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a secret tag written through the pointer a followed callee returned" "fail unlisted ct_taint ct_taint::back_tag" tf
fresh taint; echo 'source ct_taint::drop_orig n  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a secret a Drop impl originates and writes through the borrow it holds, then branched on" "fail unlisted ct_taint ct_taint::drop_orig" tf
fresh taint; echo 'source ct_taint::drop_back x  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a secret tag a Drop impl writes through the borrow it holds, then branched on" "fail unlisted ct_taint ct_taint::drop_back" tf
fresh taint; echo 'source ct_taint::union_bool x  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a secret byte written into a union's byte field and read as its bool, then branched on" "fail unlisted ct_taint ct_taint::union_bool" tf
fresh taint; printf 'source ct_taint::acc_gate x  # demo\nverdict ct_taint::split  # demo\n' >> "$tmp/taint/taint.txt"
expect_pass "taint: a branch on a verdict root's accept bit beside its secret payload" tf
fresh taint; echo 'source ct_taint::acc_gate x  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a branch on a root's accept bit beside its secret payload, with no verdict entry" "fail unlisted ct_taint ct_taint::acc_gate" tf
fresh taint; echo 'source ct_taint::root_tag x  # demo' >> "$tmp/taint/taint.txt"
expect_pass "taint: a branch on the variant of a root's result whose arguments hold no secret tag" tf
fresh taint; printf 'source ct_taint::root_tag_in f  # demo\nexclude ct_taint::pick  # demo\n' >> "$tmp/taint/taint.txt"
expect_fail "taint: a branch on the variant of a root's result whose argument's variant is secret" "fail unlisted ct_taint ct_taint::root_tag_in" tf
fresh taint; echo 'source ct_taint::heap_ok x  # demo' >> "$tmp/taint/taint.txt"
expect_pass "taint: a secret written into a block the heap model's allocator hands out, with no fresh entry" tf
fresh taint; echo 'source ct_taint::alloc_secret x  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: an allocation of a secret size" "fail site-heap-call bb1 ct_taint std::alloc::alloc" tf
fresh taint; printf 'source ct_taint::wb_len x  # demo\nlength std::vec::Vec 1  # demo\n' >> "$tmp/taint/taint.txt"
expect_fail "taint: write_bytes of a secret byte over a Vec's length" "fail site-heap-call bb6 ct_taint std::ptr::write_bytes" tf
# a pointer to secret bytes viewed as one to a `length` struct (taint::pun_ok, sc-ct-taint-len-pun)
fresh taint; printf 'source ct_taint::elem_ok v  # demo\nlength std::vec::Vec 1  # demo\n' >> "$tmp/taint/taint.txt"
expect_pass "taint: the length of an element of a Vec of secret buffers" tf
fresh taint; printf 'source ct_taint::elem_bad v  # demo\nlength std::vec::Vec 1  # demo\n' >> "$tmp/taint/taint.txt"
expect_fail "taint: a Vec<u8>'s secret bytes viewed as a Vec" "fail site-length-write bb1 ct_taint ct_taint::elem_bad" tf
fresh taint; printf 'source ct_taint::pun_len x  # demo\nlength std::vec::Vec 1  # demo\n' >> "$tmp/taint/taint.txt"
expect_fail "taint: a secret viewed as a Vec's length through a pointer cast" "fail site-length-write bb0 ct_taint ct_taint::pun_len" tf
fresh taint; printf 'source ct_taint::pun_slice x  # demo\nlength std::vec::Vec 1  # demo\n' >> "$tmp/taint/taint.txt"
expect_fail "taint: secret bytes viewed as a slice of Vecs" "fail site-length-write bb0 ct_taint ct_taint::pun_slice" tf
fresh taint; echo 'fresh alloc::alloc::__rust_alloc  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a fresh entry for a fn the heap model has a row for" "fail needless-fresh alloc::alloc::__rust_alloc" tf
# the shapes the CT-PROVE9 deep tables' holes missed (the tables are gone; the shipped test fails each, and a later rule must):
# a secret written through the pointer a callee returns via its own local, and a copy of memory an excluded fn's result
# points at (docs/rca/2026-12-09-taint-deep-exit-links.md); a fn reached only through an excluded fn that branches on the
# secret (docs/rca/2026-12-09-taint-deep-excluded-context.md)
fresh taint; echo 'source ct_taint::exit_link x  # demo' >> "$tmp/taint/taint.txt"
expect_fail "taint: a secret written through the pointer a callee returns via its own local, then branched on" "fail unlisted ct_taint ct_taint::exit_link" tf
fresh taint; printf 'source ct_taint::cut_copy x  # demo\nexclude ct_taint::ext_ref  # demo\n' >> "$tmp/taint/taint.txt"
expect_fail "taint: a branch on a copy of memory an excluded fn's result points at" "fail unlisted ct_taint ct_taint::cut_copy" tf
fresh taint; printf 'source ct_taint::via_excl x  # demo\nexclude ct_taint::pass_on  # demo\n' >> "$tmp/taint/taint.txt"
expect_fail "taint: a fn reached only through an excluded fn branches on the secret it is handed" "fail unlisted ct_taint ct_taint::branchy" tf
# taint-ratchet.sh over a copy of the tree's taint file and pins
tr_fresh() { rm -rf "$tmp/ratchet"; mkdir -p "$tmp/ratchet/tools/ct-driver"; cp "$root/tools/ct-driver/taint.txt" "$root/tools/ct-driver/taint-ratchet.txt" "$tmp/ratchet/tools/ct-driver/"; }
trr() { "$root/scripts/taint-ratchet.sh" "$tmp/ratchet"; }
tr_fresh
expect_pass "taint-ratchet" trr
echo 'exclude demo::new_claim  # demo' >> "$tmp/ratchet/tools/ct-driver/taint.txt"
expect_fail "taint-ratchet: an exclude line added" "above the pin" trr
tr_fresh; echo 'public demo::f x  # demo' >> "$tmp/ratchet/tools/ct-driver/taint.txt"
expect_fail "taint-ratchet: a public line added" "above the pin" trr
tr_fresh; echo 'length demo::S 0  # demo' >> "$tmp/ratchet/tools/ct-driver/taint.txt"
expect_fail "taint-ratchet: a length line added" "above the pin" trr
tr_fresh; echo 'fresh demo::f  # demo' >> "$tmp/ratchet/tools/ct-driver/taint.txt"
expect_fail "taint-ratchet: a fresh line added" "above the pin" trr
tr_fresh; echo 'verdict demo::f  # demo' >> "$tmp/ratchet/tools/ct-driver/taint.txt"
expect_fail "taint-ratchet: a verdict line added (6 above the pin 5)" "6 verdict lines in taint.txt, above the pin 5" trr
tr_fresh; sed -i '0,/^exclude /{/^exclude /d}' "$tmp/ratchet/tools/ct-driver/taint.txt"
expect_fail "taint-ratchet: an exclude line dropped, its pin not lowered" "lower the pin to" trr

echo "gate-demos: $n demos, all fail as expected"
