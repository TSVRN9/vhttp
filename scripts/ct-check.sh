#!/bin/bash --posix
# Constant-time and step-bound checks through the verified front end. Builds tools/ct-driver (the
# decision-free MIR dumper) and tools/ct-front (I/O around the verified ctmir::pipeline), then
# dumps each run's crates (scripts/ct-zarr.py checks every dump) and runs ct-front over the dumps. Every
# dump build is the shipped build's configuration (ct-lib.sh `shipped`, .cargo/shipped.toml), and the
# crypto, parser and E9 real-tree dumps come from the shipped build itself (`-p shell -p os`, run `shipped`):
# the fixtures' verdicts against tools/ct-fixtures/expected.txt; E9's fixtures against tools/ct-fixtures/e9/expected-erase.txt;
# the shipped build's claims (`ct-front claim`, decided in verified code, ctmir::claim: the selftests, the step bounds, the CT
# roots of crypto and of the glue crates, E9 over the real tree, the secret-reach check, their pins under tools/ct-driver and
# the coverage join); the fixtures' step bounds against their expected-cost.txt; the relative-cost fixtures
# (tools/ct-fixtures/rel) against expected-cost-rel.txt; every shipped fn that takes the Budget against
# tools/ct-driver/expected-budget.txt; the negative control (--cfg ct_negative; exactly its one reject); and
# the semconf conformance check: its native vectors (tools/ct-fixtures/semconf) are regenerated and diffed against
# vectors.txt, and every vector must pass ct-front's verified selftest (which runs ctmir::sem through the verified evaluator)
# within a MIR step budget; finally every dump must parse and decode with no `Unknown` (ctmir's `dumps` tests). What this
# script still decides is about tests of the checker (fixtures, controls, semconf), how the dumps are built and, not yet moved to
# claim (sc-budget-unticked), the budget verdicts' comparison and cap. Every ct-front
# run is under a CPU-time hang guard and must exit 0 and write its report into a freshly emptied run dir. Target
# dirs live under CT_TARGET_DIR (default $root/target/ct), one subdir per run; dumps and reports
# under $CT_OUT/<run>.
set -eu
set -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" # rust-toolchain.toml pins rustc 1.98.1, the one ct-driver links against
CT_TARGET_DIR=${CT_TARGET_DIR:-$root/target/ct}
CT_OUT=${CT_OUT:-$CT_TARGET_DIR/out}
# Every cargo call passes --target-dir; nothing inherits a target dir or the driver's RUSTFLAGS.
unset CARGO_TARGET_DIR RUSTFLAGS
fail() { echo "ct-check: $*" >&2; exit 1; }

. "$root/scripts/ct-lib.sh"
driver=$(ct_driver "$CT_TARGET_DIR/driver") || exit 1
cargo build --release --locked -q --manifest-path "$root/tools/ct-front/Cargo.toml" --target-dir "$CT_TARGET_DIR/front" \
    || fail "ct-front build failed"
front_bin=$CT_TARGET_DIR/front/release/ct-front
# fhang <cpu-secs> <cmd>..: `hang` under an address-space cap too (RLIMIT_AS, CT_FRONT_KIB, default 6 GiB: below vrun's
# 7G scope), so no ct-front run can take the machine's memory, whoever runs the gate; an over-cap run fails its allocation.
front_kib=${CT_FRONT_KIB:-6291456}
fhang() {
    fh=$1
    shift
    (ulimit -v "$front_kib" && hang "$fh" "$@")
}

# dump <run> <crates> <cargo args..>: a fresh dump build (ct-lib.sh `shipped`) of each of the
# comma-separated <crates> (cargo skips fresh crates, and CT_* are not cargo inputs, so clean them first); empties
# $CT_OUT/<run>, fails unless each crate's mir-<crate>.json exists and passes ct-zarr.py. With $zarr set (a
# comma-separated list), only those crates' dumps get the ct-zarr diagnostic: the shipped run's os dump is read by
# E9 alone, which lowers no body, and the glue runs (tls, quictls) lower only their roots' bodies, where the translator's
# own `ul_arr` rejects apply (ct-zarr is a diagnostic over every body; tls's ServerHandshake::proceed holds a `[T; 0]`
# local that no root reaches).
dump() {
    run=$1 crates=$2
    shift 2
    td=$CT_TARGET_DIR/$run
    rm -rf "${CT_OUT:?}/$run"
    for c in $(printf '%s' "$crates" | tr ',' ' '); do
        cargo clean --release -q --target x86_64-unknown-linux-gnu -p "$c" "$@" --target-dir "$td" # the shipped config builds for this target (build-std)
    done
    shipped "$driver" "$CT_OUT/$run" "$crates" build --release --locked -q "$@" --target-dir "$td" \
        || fail "$run: dump build failed"
    for c in $(printf '%s' "$crates" | tr ',' ' '); do
        f=$CT_OUT/$run/mir-$c.json
        [ -f "$f" ] || fail "$run: no $f"
        case ",${zarr:-$crates}," in *",$c,"*) ;; *) continue ;; esac
        python3 -I "$root/scripts/ct-zarr.py" "$f" >&2 || fail "$run: $f holds a unit-like array site (above)"
    done
}

# front <cpu-secs> <mode> <dump> <out> <manifest>..: ct-front under a CPU-time hang guard (hang, ct-lib.sh; <cpu-secs> is at
# least 10x the loaded CPU time measured for that run, never a gate: the gates are the exact step counts); fails unless it exits 0 and writes <out> (an Err writes no out-file, and <out> is
# removed first).
front() {
    secs=$1 mode=$2 d=$3 o=$4
    shift 4
    rm -f "$o"
    fhang "$secs" "$front_bin" "$mode" "$d" "$o" "$@" || fail "ct-front $mode $d failed (or hit its $secs s CPU hang guard)"
    [ -f "$o" ] || fail "ct-front $mode $d wrote no $o"
}

ct=$root/tools/ct-driver
fx=$root/tools/ct-fixtures
cm=$ct/manifest.txt
pm=$ct/manifest-parsers.txt
# The shipped config's per-package copies (-Zalways-encode-mir for the translate-crate crates) cannot drift.
shipped_check "$root/.cargo/shipped.toml" "$pm"
dump fixtures ct_fixtures --manifest-path "$fx/Cargo.toml"
dump e9fix e9fix,shell,e9up,e9cfg,e9pmuse,e9vkg,e9attrm,e9passok,e9passbad,e9cfgeval,revp_aliasconst,revp_callconst,revp_callfn,revp_cfg,revp_derive,revp_env,revp_ext,revp_nest,revp_pm,revp_tgt,rp_aliasstatic,rp_attrm_local,rp_bscfg,rp_cfgattrtt,rp_cfgeval_v,rp_cfgtt,rp_passwrap,e9erase --manifest-path "$fx/e9/Cargo.toml"
# E9's argument witnesses (review round 4, I4-1): rp_argfile compiled through an `@file` of arguments, e9cattr with an
# injected `-Zcrate-attr` (cargo rustc: the flag reaches that crate's compile only); both under the shipped config
# (a subshell: an assignment before a shell function call outlives the call in POSIX sh)
# shellcheck disable=SC2030 # the change is meant to stay in the subshell
(export RUSTFLAGS="@$fx/e9/e9-argfile.txt"; dump e9arg rp_argfile --manifest-path "$fx/e9/Cargo.toml") || fail "e9arg: dump failed"
rm -rf "${CT_OUT:?}/e9cattr"
cargo clean --release -q --target x86_64-unknown-linux-gnu -p e9cattr --manifest-path "$fx/e9/Cargo.toml" --target-dir "$CT_TARGET_DIR/e9cattr"
shipped "$driver" "$CT_OUT/e9cattr" e9cattr rustc --release --locked -q -p e9cattr --manifest-path "$fx/e9/Cargo.toml" \
    --target-dir "$CT_TARGET_DIR/e9cattr" -- '-Zcrate-attr=cfg_attr(debug_assertions,allow(unused))' || fail "e9cattr: dump build failed"
[ -f "$CT_OUT/e9cattr/mir-e9cattr.json" ] || fail "e9cattr: no dump"
# The shipped build: crypto's, the parsers' and E9's real-tree dumps (every workspace crate of -p shell -p os) come from it.
zarr=crypto,wire,byteq,h3,quic
dump shipped "$shipped_crates" -p shell -p os
unset zarr
shp=$CT_OUT/shipped
# The executables that build produced, from cargo's own artifact messages: the same build again, which re-checks every
# unit's fingerprint and runs no compiler for a fresh one (so no dump is rewritten). The asm step reads exactly these, never
# whatever the directory holds (docs/rca/2026-12-13-ctasm-stale-executable.md: a leftover binary of an old layout changed
# the verdict).
shipped "$driver" "$shp" "$shipped_crates" build --release --locked -q -p shell -p os --target-dir "$CT_TARGET_DIR/shipped" \
    --message-format=json > "$shp/artifacts.json" || fail "shipped: the artifact listing build failed"
python3 -I -c '
import json, sys
for l in open(sys.argv[1]):
    m = json.loads(l)
    if m.get("reason") == "compiler-artifact" and m.get("executable"):
        print(m["executable"])' "$shp/artifacts.json" | LC_ALL=C sort -u > "$shp/executables.txt" \
    || fail "shipped: reading cargo's artifact messages failed"
[ -s "$shp/executables.txt" ] || fail "shipped: the build produced no executable"
while IFS= read -r x; do [ -f "$x" ] || fail "shipped: cargo names $x, which is missing"; done < "$shp/executables.txt"
while IFS= read -r x; do shipped_mem_check "$x"; done < "$shp/executables.txt"
rm -rf "${CT_OUT:?}/crypto" "${CT_OUT:?}/parsers"
mkdir -p "$CT_OUT/crypto" "$CT_OUT/parsers"
# The negative control: RUSTFLAGS is appended after the shipped profile's rustflags (it replaces only [build] rustflags,
# which no config here sets).
# shellcheck disable=SC2031 # a fresh assignment; e9arg's subshell value above is not wanted here
export RUSTFLAGS='--cfg ct_negative'
dump negative crypto -p crypto
unset RUSTFLAGS
# No gate here reads a clock (rule 11). The selftests are gated by exact MIR step counts: each vector's `pass` line against
# tools/ct-driver/expected-steps.txt and each run's total against tools/ct-driver/step-budget.txt (ctmir::claim; semconf's: ct-lib.sh
# `budget`). The crypto selftest runs every vector on ctmir::sem through the verified evaluator (p256_ecdsa_sign is
# 1.5e8 MIR steps), 8.3e8 steps in all. The CPU limits are hang guards only (`hang`, RLIMIT_CPU: waiting is not counted, and
# the 10x margin below covers load inflating CPU time), each at least 10x the CPU time measured under load 10-20 for its run:
# the other fronts take at most 3 s of CPU (t=300), `ct-front claim` 234 s, the crypto selftest most of it (cg=3000),
# semconf under 1 s (60), the ctmir eval/interp tests 76 s including a cold build (800) and eval_probe 48 s (600).
t=300
cg=3000
# The asm stage (ct-front over the linked executable, in runs of a few roots each, `asm_run`): `ta` holds for one run. The
# longest root, check_nodes, takes 1400 to 2000 s of CPU with other runs beside it (2026-12-23).
ta=6000

front $t check "$CT_OUT/fixtures/mir-ct_fixtures.json" "$CT_OUT/fixtures/report-ct_fixtures.txt" "$fx/manifest.txt"
fixture_stage fixtures "$fx/manifest.txt" "$CT_OUT/fixtures/report-ct_fixtures.txt" "$fx/expected.txt" "$CT_OUT/fixtures/verdicts.txt"
n=$(wc -l < "$fx/expected.txt" | tr -d ' ')
echo "ct-check: fixtures $n/$n"

# E9 (Task 16, FD-6): the verified clause over the e9 fixtures' dumps (e9fix; e9up, whose fns e9fix reaches only
# through a vtable, a constant's or a static's fn pointer; shell; e9cfg, the source lex's refusals, one `e9-lex` line
# each; the expansion and argument witnesses e9pmuse, e9vkg, e9attrm, e9passok, e9passbad, e9cfgeval; the review's
# probes revp_*; the macro crates e9mac, e9pm, revmac, revmac2 are externals outside the workspace) under
# tools/ct-fixtures/e9/e9-crates.txt (members, their source directories and every other crate of the compilations).
# ct-front exits 3 when the report holds a failure (E9 incomplete), 0 when E9 holds everywhere, 1 when there
# is no report. The fixtures hold failures by design, so: exit 3, and the fixtures' lines (each once: two dumps can blame
# one instance) equal tools/ct-fixtures/e9/expected.txt; a stub is never a root. Then the completeness witness: shell
# alone (e9-shell.txt) exits 0. Every dump is the shipped build's configuration, Verus's Erase mode (Task 16 lane C), so
# the Verus attributes and the spec stubs are in it: e9erase's witnesses under e9-crates-erase.txt give
# tools/ct-fixtures/e9/expected-erase.txt, and the real tree's E9 (the shipped dumps of os and its 8 crates under
# tools/ct-driver/e9-crates.txt) gives tools/ct-driver/expected-e9.txt, both below.
r=$CT_OUT/e9fix/e9.txt
rm -f "$r"
e9rc=0
e9dumps=$(printf '%s' "e9fix,shell,e9up,e9cfg,e9pmuse,e9vkg,e9attrm,e9passok,e9passbad,e9cfgeval,revp_aliasconst,revp_callconst,revp_callfn,revp_cfg,revp_derive,revp_env,revp_ext,revp_nest,revp_pm,revp_tgt,rp_aliasstatic,rp_attrm_local,rp_bscfg,rp_cfgattrtt,rp_cfgeval_v,rp_cfgtt,rp_passwrap" | tr ',' '\n' | grep -v '^e9fix$' | sed "s|.*|$CT_OUT/e9fix/mir-&.json|")
e9dumps="$e9dumps $CT_OUT/e9arg/mir-rp_argfile.json $CT_OUT/e9cattr/mir-e9cattr.json"
# shellcheck disable=SC2086 # $e9dumps is the list of dump paths (no spaces)
fhang $t "$front_bin" "e9=$fx/e9/e9-crates.txt" "$CT_OUT/e9fix/mir-e9fix.json" "$r" $e9dumps || e9rc=$?
[ "$e9rc" -eq 3 ] && [ -f "$r" ] || fail "e9 fixtures: ct-front exited $e9rc (3 expected: the fixtures hold failures)"
grep_hits '(e9fix|shell|e9up|e9cfg|e9pmuse|e9vkg|e9attrm|e9passok|e9passbad|e9cfgeval|e9cattr|e9erase|e9mac|e9pm|revp_[a-z]+|rp_[a-z_]+|revmac2?)(::|/)' "$r" | LC_ALL=C sort -u > "$CT_OUT/e9fix/e9-fixtures.txt" || fail "e9: no fixture line"
diff -u "$fx/e9/expected.txt" "$CT_OUT/e9fix/e9-fixtures.txt" || fail "e9 fixtures: lines differ from tools/ct-fixtures/e9/expected.txt"
grep_hits '^e9 e9fix::neg_stub_root ' "$r" >&2 && fail "e9: a ghost stub was reported as a root"
front $t "e9=$fx/e9/e9-shell.txt" "$CT_OUT/e9fix/mir-shell.json" "$CT_OUT/e9fix/e9-shell.txt"
# A member listed as external (e9up, whose source is under a member-dir) is a hard error: exit 1, no report.
rm -f "$CT_OUT/e9fix/e9-bad.txt"
e9rc=0
# shellcheck disable=SC2046,SC2086 # as above, less e9up's
fhang $t "$front_bin" "e9=$fx/e9/e9-bad-external.txt" "$CT_OUT/e9fix/mir-e9fix.json" "$CT_OUT/e9fix/e9-bad.txt" \
    $(printf '%s\n' $e9dumps | grep -v '/mir-e9up.json$') 2> "$CT_OUT/e9fix/e9-bad.err" || e9rc=$?
{ [ "$e9rc" -eq 1 ] && [ ! -f "$CT_OUT/e9fix/e9-bad.txt" ] && grep_hits "under a member-dir: e9up" "$CT_OUT/e9fix/e9-bad.err" > /dev/null; } \
    || fail "e9: an external under a member-dir was not refused (exit $e9rc)"
# The budget marker's crate (carryover fd6-marker-crate): a crate named byteq whose root source is not crates/byteq (here
# an external at another path, added to e9fix's crate table) is a hard error: exit 1, no report.
python3 -I -c 'import json, sys
d = json.load(open(sys.argv[1]))
d["e9"]["crates"].append({"name": "byteq", "src": "/elsewhere/byteq/src/lib.rs"})
json.dump(d, open(sys.argv[2], "w"), separators=(",", ":"), ensure_ascii=False)' "$CT_OUT/e9fix/mir-e9fix.json" "$CT_OUT/e9fix/mir-e9fix-byteq.json" || fail "e9: writing the byteq witness dump failed"
{ cat "$fx/e9/e9-crates.txt"; echo "external byteq"; } > "$CT_OUT/e9fix/e9-crates-byteq.txt"
rm -f "$CT_OUT/e9fix/e9-byteq.txt"
e9rc=0
# shellcheck disable=SC2086 # as above
fhang $t "$front_bin" "e9=$CT_OUT/e9fix/e9-crates-byteq.txt" "$CT_OUT/e9fix/mir-e9fix-byteq.json" "$CT_OUT/e9fix/e9-byteq.txt" \
    $e9dumps 2> "$CT_OUT/e9fix/e9-byteq.err" || e9rc=$?
{ [ "$e9rc" -eq 1 ] && [ ! -f "$CT_OUT/e9fix/e9-byteq.txt" ] && grep_hits "a crate named byteq is not crates/byteq/src/lib\.rs \(the budget marker's crate\), .*: byteq\$" "$CT_OUT/e9fix/e9-byteq.err" > /dev/null; } \
    || fail "e9: a crate named byteq outside crates/byteq was not refused (exit $e9rc)"
n=$(wc -l < "$fx/e9/expected.txt" | tr -d ' ')
echo "ct-check: e9 fixtures $n/$n"
# The Erase-mode witnesses (e9erase: escapes, derives after an escape, attributes a stub may carry).
r=$CT_OUT/e9fix/e9-erase.txt
rm -f "$r"
e9rc=0
fhang $t "$front_bin" "e9=$fx/e9/e9-crates-erase.txt" "$CT_OUT/e9fix/mir-e9fix.json" "$r" "$CT_OUT/e9fix/mir-shell.json" \
    "$CT_OUT/e9fix/mir-e9up.json" "$CT_OUT/e9fix/mir-e9erase.json" "$CT_OUT/e9fix/mir-revp_derive.json" \
    "$CT_OUT/e9fix/mir-e9vkg.json" || e9rc=$?
[ "$e9rc" -eq 3 ] && [ -f "$r" ] || fail "e9 erase fixtures: ct-front exited $e9rc (3 expected: the fixtures hold failures)"
grep_hits '(e9fix|shell|e9up|e9erase|revp_derive|e9vkg|e9mac|e9pm|revmac2?)(::|/)' "$r" | LC_ALL=C sort -u > "$CT_OUT/e9fix/e9-erase-fixtures.txt" || fail "e9 erase: no fixture line"
diff -u "$fx/e9/expected-erase.txt" "$CT_OUT/e9fix/e9-erase-fixtures.txt" || fail "e9 erase fixtures: lines differ from tools/ct-fixtures/e9/expected-erase.txt"
n=$(wc -l < "$fx/e9/expected-erase.txt" | tr -d ' ')
echo "ct-check: e9 erase fixtures $n/$n"
# Args, the refusal of a compile whose arguments differ from the shipped build's: e9vkg dumped again with an extra
# `--cfg ct_negative` (an allowed key, but no shipped or Verus compile passes it), alone under e9-args.txt.
export RUSTFLAGS='--cfg ct_negative'
dump e9args e9vkg -p e9vkg --manifest-path "$fx/e9/Cargo.toml"
unset RUSTFLAGS
r=$CT_OUT/e9args/e9.txt
rm -f "$r"
e9rc=0
fhang $t "$front_bin" "e9=$fx/e9/e9-args.txt" "$CT_OUT/e9args/mir-e9vkg.json" "$r" || e9rc=$?
[ "$e9rc" -eq 3 ] && [ -f "$r" ] && [ "$(grep -v ' ok$' "$r" | LC_ALL=C sort)" = "e9 e9vkg::vkg Args
e9-at e9vkg::vkg Args" ] || fail "e9 args: want exactly e9vkg::vkg Args (exit 3), got exit $e9rc: $(cat "$r" 2>/dev/null)"
echo "ct-check: e9 args witness"
# The feature witnesses (ctmir::e9_feat, carryover fd6-feature-cfg): e9feat (a `cfg(feature = "x")` fn, a
# `cfg_attr(feature = "x", ..)`, a `cfg!(feature = "x")`) dumped under the shipped config with `--features x`, with none
# and with `--features test-support`, and recorded (ct-lib.sh `vrun`) the same three ways; also dumped with x set through
# RUSTFLAGS as `--cfg=feature="x"`, and as the spaced `feature = "x"` (rustc reads it as feature x). Each run's manifest is
# tools/ct-fixtures/e9/e9-feat.txt plus record sets (or none). Equal features: E9 holds (exit 0), with the gated fn
# exactly when x is on. Unequal either way, unequal in one of two records, or no record: `Features`; test-support
# shipped: `DevFeature`; a non-canonical `--cfg` value shipped, or an `@file` in a record: `CfgArg` (each a hard error:
# exit 1, no report, the reason on stderr).
fw() {
    fw_r=e9feat-$1 fw_a=
    [ "$1" = none ] || fw_a="--features $1"
    fdump "$1" "$fw_a"
    vrun "$driver" "$CT_OUT/$fw_r/vrun" "$CT_TARGET_DIR/e9feat-vrun" e9feat "$fw_a" "$fx/e9/e9feat"
}
# fdump <name> <cargo args>: e9feat's shipped dump into $CT_OUT/e9feat-<name> (CARGO_ENCODED_RUSTFLAGS as the caller sets it)
fdump() {
    rm -rf "${CT_OUT:?}/e9feat-$1"
    cargo clean --release -q --target x86_64-unknown-linux-gnu -p e9feat --manifest-path "$fx/e9/Cargo.toml" --target-dir "$CT_TARGET_DIR/e9feat"
    # shellcheck disable=SC2086 # $2 is a word list
    shipped "$driver" "$CT_OUT/e9feat-$1" e9feat build --release --locked -q -p e9feat $2 --manifest-path "$fx/e9/Cargo.toml" \
        --target-dir "$CT_TARGET_DIR/e9feat" || fail "e9feat-$1: dump build failed"
    [ -f "$CT_OUT/e9feat-$1/mir-e9feat.json" ] || fail "e9feat-$1: no dump"
}
# fe <shipped> <recorded[+recorded..] | norec | argfile> <exit> <text>: E9 over e9feat's <shipped> dump and those record
# sets (argfile: one hand-written record whose argument is an @file) exits <exit>, and its report (exit 0) or stderr
# (exit 1) holds a line matching <text>.
fe() {
    fe_m=$CT_OUT/e9feat-$1/run-$2.txt fe_r=$CT_OUT/e9feat-$1/e9-$2.txt
    cp "$fx/e9/e9-feat.txt" "$fe_m"
    case $2 in
        norec) ;;
        argfile) printf 'verus-args e9feat\t@%s\n' "$fx/e9/e9-argfile.txt" >> "$fe_m" ;;
        *) for fe_s in $(printf '%s' "$2" | tr '+' ' '); do cat "$CT_OUT/e9feat-$fe_s/vrun"/*.txt >> "$fe_m"; done ;;
    esac
    rm -f "$fe_r"
    fe_rc=0
    fhang $t "$front_bin" "e9=$fe_m" "$CT_OUT/e9feat-$1/mir-e9feat.json" "$fe_r" 2> "$fe_r.err" || fe_rc=$?
    [ "$fe_rc" -eq "$3" ] || fail "e9 features: shipped $1, recorded $2: ct-front exited $fe_rc, not $3: $(cat "$fe_r.err")"
    if [ "$3" -eq 0 ]; then fe_f=$fe_r; else fe_f=$fe_r.err; [ ! -f "$fe_r" ] || fail "e9 features: shipped $1, recorded $2: a report"; fi
    grep_hits "$4" "$fe_f" > /dev/null || fail "e9 features: shipped $1, recorded $2: no line matching $4 in $fe_f"
}
fw x
fw none
fw test-support
(export CARGO_ENCODED_RUSTFLAGS='--cfg=feature="x"'; fdump cfgeq "") || fail "e9feat-cfgeq: dump failed"
(CARGO_ENCODED_RUSTFLAGS=$(printf '%s\037%s' --cfg 'feature = "x"'); export CARGO_ENCODED_RUSTFLAGS; fdump spaced "") || fail "e9feat-spaced: dump failed"
fdiff='^ct-front: e9: Features: a Verus-configuration compile and the shipped compile of this crate pass different feature values: e9feat$'
fe x x 0 '^e9 e9feat::gated ok$'
fe none none 0 '^e9 e9feat::kept ok$'
grep_hits '^e9 e9feat::gated ' "$CT_OUT/e9feat-none/e9-none.txt" > /dev/null && fail "e9 features: e9feat::gated without feature x"
fe x none 1 "$fdiff"
fe none x 1 "$fdiff"
fe x x+none 1 "$fdiff"
fe cfgeq none 1 "$fdiff"
fe x norec 1 '^ct-front: e9: Features: no Verus-configuration record \(verus-args line\) of member e9feat$'
fe test-support test-support 1 '^ct-front: e9: DevFeature: the shipped compile enables the dev-only feature test-support in crate e9feat$'
fe spaced x 1 '^ct-front: e9: CfgArg: the shipped compile passes a --cfg value not in canonical form .* in crate e9feat$'
fe none argfile 1 '^ct-front: e9: CfgArg: a Verus-configuration record holds an @file argument or a --cfg value not in canonical form .*: e9feat$'
echo "ct-check: e9 feature witnesses 10/10"
# The shipped build's claims, all decided by verified code (ctmir::claim, whose `claim_ok` states them): which dumps are read
# and which reports are made from them (the selftests, the step bounds, the CT checks of crypto and of the glue, E9 and the
# secret-reach check), that they equal the pins under tools/ct-driver, and the coverage join (every CT root and every
# bounded cost root has a vector that completes). This script builds its three generated inputs: E9's run manifest, i.e.
# tools/ct-driver/e9-crates.txt plus the Verus-configuration record (ctmir::e9_feat; ct-lib.sh `vrun`) of every crate
# directory scripts/rlimit-gate.sh verifies, with the cargo features of tools/verus-features.txt, as every Verus invocation in
# scripts/ passes (scripts/verus-features.sh; FD-5's byteq `root` must change both together); and the `label` lines of the
# crates crypto and the glue call (ct_labels). ct-front writes the reports under $CT_OUT and prints the summary; it exits 0 only when
# every claim holds, and 1 with the reason (and the reports it had) otherwise.
vrun "$driver" "$CT_OUT/vrun" "$CT_TARGET_DIR/vrun" "$(for d in crates/*/; do printf '%s,' "$(basename "$d")"; done)" @table crates/*/
cat "$ct/e9-crates.txt" "$CT_OUT/vrun"/*.txt > "$CT_OUT/shipped/e9-run.txt"
rm -rf "${CT_OUT:?}/crypto" "${CT_OUT:?}/parsers" "${CT_OUT:?}/glue" "${CT_OUT:?}/taint.txt" "${CT_OUT:?}/shipped/e9.txt"
mkdir -p "$CT_OUT/crypto" "$CT_OUT/parsers" "$CT_OUT/glue"
ct_labels "$shp/mir-byteq.json" > "$CT_OUT/crypto/labels-byteq.txt"
ct_labels "$shp/mir-byteq.json" "$shp/mir-crypto.json" > "$CT_OUT/glue/labels-crypto.txt"
ct_labels "$shp/mir-byteq.json" "$shp/mir-crypto.json" "$shp/mir-tls.json" > "$CT_OUT/glue/labels-crypto-tls.txt"
fhang $cg "$front_bin" claim "$root" "$CT_OUT" || fail "the shipped build's claims do not hold (above; or ct-front hit its $cg s CPU hang guard)"

# The fixtures' step bounds.
r=$CT_OUT/fixtures/cost-ct_fixtures.txt
front $t cost "$CT_OUT/fixtures/mir-ct_fixtures.json" "$r" "$fx/manifest.txt" "$fx/cost-manifest.txt"
cost_stage "cost fixtures" "$fx/cost-manifest.txt" "$r" "$fx/expected-cost.txt" "$CT_OUT/fixtures/cost-verdicts.txt"
n=$(wc -l < "$fx/expected-cost.txt" | tr -d ' ')
echo "ct-check: cost fixtures $n/$n"

# The relative-cost fixtures (Task 16, FD-6): their own workspace (vstd and crates/byteq with `root`, whose tick and mint
# bodies are encoded and translated), so ct_fixtures' dump does not move. The whole report, sorted, against
# expected-cost-rel.txt, exactly: k1/k0 and every refusal's payload (review M7). Then the same dump in CT mode under
# manifest-ct.txt (the SecretTick witness) against expected-rel-ct.txt.
rx=$fx/rel
dump rel ct_rel --manifest-path "$rx/Cargo.toml"
r=$CT_OUT/rel/costrel-ct_rel.txt
front $t costrel "$CT_OUT/rel/mir-ct_rel.json" "$r" "$rx/manifest.txt"
cost_no_missing "$rx/manifest.txt" "$r"
got=$CT_OUT/rel/costrel-verdicts.txt
LC_ALL=C sort "$r" > "$got"
diff -u "$fx/expected-cost-rel.txt" "$got" || fail "costrel fixtures: lines differ from expected-cost-rel.txt"
n=$(wc -l < "$fx/expected-cost-rel.txt" | tr -d ' ')
r=$CT_OUT/rel/report-ct_rel.txt
front $t check "$CT_OUT/rel/mir-ct_rel.json" "$r" "$rx/manifest-ct.txt"
fixture_stage "rel CT fixture" "$rx/manifest-ct.txt" "$r" "$fx/expected-rel-ct.txt" "$CT_OUT/rel/verdicts.txt"
echo "ct-check: costrel fixtures $n/$n, rel CT fixture $(wc -l < "$fx/expected-rel-ct.txt" | tr -d ' ')"
# The wrong-marker fixtures (review R2, R3), each a byteq stub in its own workspace: rel-bad's `budget::tick` has
# another signature (refused), rel-nested's `::budget::tick` is nested in a fn (no marker). Each whole report against
# expected-cost-<dir>.txt.
for w in rel-bad rel-nested; do
    c=ct_$(printf '%s' "$w" | tr '-' '_')
    dump "$w" "byteq,$c" --manifest-path "$fx/$w/Cargo.toml"
    r=$CT_OUT/$w/costrel-$c.txt
    front $t costrel "$CT_OUT/$w/mir-$c.json" "$r" "$fx/$w/manifest.txt"
    cost_no_missing "$fx/$w/manifest.txt" "$r"
    LC_ALL=C sort "$r" > "$CT_OUT/$w/costrel-lines.txt"
    diff -u "$fx/expected-cost-$w.txt" "$CT_OUT/$w/costrel-lines.txt" || fail "$w fixtures: lines differ from expected-cost-$w.txt"
done
echo "ct-check: wrong-marker fixtures $(cat "$fx/expected-cost-rel-bad.txt" "$fx/expected-cost-rel-nested.txt" | wc -l | tr -d ' ')"
# The turn-root fixture (fd6-mint-turn): a crate named `shell` whose `server::Server::turn` mints once outside a cycle, in
# its own workspace. The whole report against expected-cost-rel-turn.txt: it is a `cost-rel` line, not `MintOutsideTurn`.
dump rel-turn shell --manifest-path "$fx/rel-turn/Cargo.toml"
r=$CT_OUT/rel-turn/costrel-shell.txt
front $t costrel "$CT_OUT/rel-turn/mir-shell.json" "$r" "$fx/rel-turn/manifest.txt"
cost_no_missing "$fx/rel-turn/manifest.txt" "$r"
LC_ALL=C sort "$r" > "$CT_OUT/rel-turn/costrel-lines.txt"
diff -u "$fx/expected-cost-rel-turn.txt" "$CT_OUT/rel-turn/costrel-lines.txt" || fail "rel-turn fixture: lines differ from expected-cost-rel-turn.txt"
echo "ct-check: turn-root fixture $(wc -l < "$fx/expected-cost-rel-turn.txt" | tr -d ' ')"

# The coverage control: the same run without one budgeted fn's cost-root must be refused, naming it (budget_cover::uncovered):
# rel_alloc takes `Tracked<&mut Budget>`; the rel_held_* take it behind a reference, in a tuple and in a struct's field.
for f in rel_alloc rel_held_ref rel_held_tuple rel_held_field; do
    u=$CT_OUT/rel/uncovered-$f
    grep -v "^cost-root ct_rel::$f\$" "$rx/manifest.txt" > "$u.manifest"
    if hang $t "$front_bin" costrel "$CT_OUT/rel/mir-ct_rel.json" "$u.txt" "$u.manifest" 2> "$u.log"; then
        fail "costrel: $f takes the Budget, is no cost-root and was accepted"
    fi
    grep -qF "a fn that takes the Budget is no cost-root: ct_rel::$f" "$u.log" || fail "costrel: the run without $f failed for another reason: $(cat "$u.log")"
done

# Every shipped fn that takes the Budget (carryover sc-budget-unticked), as a relative-cost root over the shipped dumps.
# The verified pipeline refuses a crate with a budgeted item that is no cost-root (budget_cover::budget_covered), so a new
# one must be added to expected-budget.txt, whose lines are both the roots and their pinned verdicts: `cost-rel <path>`
# (its ticks pay its steps, `cost_rel_mir`: an unticked loop or a budget-less callee's work makes it `none .. Unpaid*`),
# or `none <path> <kind>`: `Unresolved` and `Unsupported` are bodies the MIR model does not cover (sc-budget-roots), and
# `Unpaid*` work no tick pays. The unpaid lines are capped at three, today's count: tick the work, never raise the cap.
xb=$ct/expected-budget.txt
b=$CT_OUT/budget
rm -rf "${b:?}"
mkdir -p "$b"
{ echo 'translate-crate verus_builtin'; sed -nE 's/^cost-rel (.*)$/cost-root \1/p; s/^none (.*) [A-Za-z]+$/cost-root \1/p' "$xb"; } > "$b/manifest.txt"
[ "$(grep -c '^cost-root ' "$b/manifest.txt")" -eq "$(wc -l < "$xb")" ] || fail "expected-budget.txt: a line is neither 'cost-rel PATH' nor 'none PATH KIND'"
# one front per crate, side by side (quic's is the longest, 95 s of CPU)
pids=
for c in byteq wire h3 quic quictls tls shell; do
    front 1500 costrel "$shp/mir-$c.json" "$b/$c.txt" "$pm" "$b/manifest.txt" &
    pids="$pids $!"
done
bad=0
for p in $pids; do wait "$p" || bad=1; done
[ "$bad" -eq 0 ] || fail "budget: a costrel run failed (above)"
cat "$b/byteq.txt" "$b/wire.txt" "$b/h3.txt" "$b/quic.txt" "$b/quictls.txt" "$b/tls.txt" "$b/shell.txt" | sed -E 's/^(cost-rel .*) k1=[0-9]+ k0=[0-9]+$/\1/; s/^(none .*) (Unsupported|Unresolved) .*$/\1 \2/' | LC_ALL=C sort > "$b/verdicts.txt"
diff -u "$xb" "$b/verdicts.txt" || fail "budget: verdicts differ from expected-budget.txt (a cost-rel line that became Unpaid has work no tick pays: tick it)"
nu=$(grep -c ' Unpaid[A-Za-z]*$' "$xb" || true)
[ "$nu" -le 3 ] || fail "budget: $nu unpaid fns, at most 3 allowed"
echo "ct-check: budget $(grep -c '^cost-rel ' "$xb")/$(wc -l < "$xb" | tr -d ' ') budgeted fns paid by their ticks ($nu unpaid)"

# The secret-reach check's fixtures (tools/ct-fixtures/taint; the shipped dumps' own run is one of claim's): the passing input
# exits 0, and with one exclusion dropped (a fn that indexes by a secret) ct-front must exit 3 naming that fn (the live
# negative control; scripts/gate-demos.sh demos the other failures).
tx=$fx/taint
dump taintfx ct_taint --manifest-path "$tx/Cargo.toml"
# taintrun <out> <taint file> <manifests, comma-separated> <dump>..: ct-front's taint mode under the hang guard; sets $trc.
taintrun() {
    tr_o=$1 tr_f=$2 tr_m=$3
    shift 3
    tr_d=$1
    shift
    rm -f "$tr_o"
    trc=0
    fhang $t "$front_bin" "taint=$tr_f,$tr_m" "$tr_d" "$tr_o" "$@" || trc=$?
    [ -f "$tr_o" ] || fail "taint: ct-front exited $trc and wrote no $tr_o"
}
taintrun "$CT_OUT/taintfx/taint-ok.txt" "$tx/taint-ok.txt" "$tx/manifest.txt" "$CT_OUT/taintfx/mir-ct_taint.json"
[ "$trc" -eq 0 ] || { cat "$CT_OUT/taintfx/taint-ok.txt" >&2; fail "taint fixtures: the passing input exited $trc (above)"; }
sed '/^exclude ct_taint::decode /d' "$tx/taint-ok.txt" > "$CT_OUT/taintfx/taint-unlisted-in.txt"
taintrun "$CT_OUT/taintfx/taint-unlisted.txt" "$CT_OUT/taintfx/taint-unlisted-in.txt" "$tx/manifest.txt" "$CT_OUT/taintfx/mir-ct_taint.json"
[ "$trc" -eq 3 ] || fail "taint fixtures: an unlisted reached fn exited $trc (3 expected)"
grep_hits '^fail unlisted ct_taint ct_taint::decode$' "$CT_OUT/taintfx/taint-unlisted.txt" > /dev/null \
    || fail "taint fixtures: an unlisted reached fn was not reported"
# The reviewed entries (`exclude`, `public`, `length`, `fresh`, `verdict`) only fall: their counts equal tools/ct-driver/taint-ratchet.txt's pins.
"$root/scripts/taint-ratchet.sh" "$root" || fail "taint: an exclude, public, length, fresh or verdict count is off its pin (above)"
# Negative control: crypto::ct_negative::secret_branch (compiled only with --cfg ct_negative) is
# the one reject, as SecretSwitch; every manifest.txt root stays ok.
report=$CT_OUT/negative/report-crypto.txt
front $t check "$CT_OUT/negative/mir-crypto.json" "$report" "$cm" "$CT_OUT/crypto/labels-byteq.txt" "$ct/manifest-negative.txt"
rj=$(grep '^reject ' "$report" || true)
case $rj in
    "reject crypto::ct_negative::secret_branch SecretSwitch "*) ;;
    *) fail "negative: expected one SecretSwitch reject of secret_branch, got: ${rj:-none}" ;;
esac
[ "$(printf '%s\n' "$rj" | wc -l)" -eq 1 ] || fail "negative: more than one reject: $rj"
got=$CT_OUT/negative/verdicts.txt
verdicts "$report" > "$got"
no_missing "$cm" "$got"
echo "ct-check: negative control rejected"

# Semantics conformance (8c): semconf's vectors come from native runs (its tests/vectors.rs) and must
# equal the committed vectors.txt, so a native change shows up; then its dump runs through
# ct-front's verified selftest, and every vector must pass.
sc=$fx/semconf
cargo test --release --locked -q --manifest-path "$sc/Cargo.toml" --target-dir "$CT_TARGET_DIR/semconf-native" > /dev/null \
    || fail "semconf: native vector run failed"
diff -u "$sc/vectors.txt" "$CT_TARGET_DIR/semconf-native/semconf-vectors.txt" || fail "semconf: native vectors differ from vectors.txt"
dump semconf semconf --manifest-path "$sc/Cargo.toml"
got=$CT_OUT/semconf/selftest-semconf.txt
# A `=> panic` vector passes only when the MIR run panics (running out of fuel, 2^32 blocks per
# activation, is a `fail`); the whole run takes well under a second (a 60 s CPU hang guard), and its steps
# are budgeted.
front 60 "selftest=$sc/vectors.txt" "$CT_OUT/semconf/mir-semconf.json" "$got" "$sc/manifest.txt"
semconf_stage "$sc/vectors.txt" "$ct/step-budget.txt" "$got"

# The evaluator's and the selftest's own tests (tiny.json fixtures; not part of verify.sh's proofs),
# then eval_probe over the crypto dump: sha256 and p256_public_key on mir_eval must take the step
# counts expected-steps.txt pins (eval_probe asserts the steps). The CPU limits are hang guards (`hang`).
hang 800 cargo test --release --locked -q -p ctmir --test eval --test interp --target-dir "$CT_TARGET_DIR/ctmir-tests" > "$CT_OUT/ctmir-tests.log" 2>&1 \
    || { cat "$CT_OUT/ctmir-tests.log" >&2; fail "ctmir: the eval/interp tests failed (or hit their CPU hang guard)"; }
hang 600 env CT_DUMP_DIR="$CT_OUT" cargo test --release --locked -q -p ctmir --test eval --target-dir "$CT_TARGET_DIR/ctmir-tests" \
    -- --ignored --exact eval_probe > "$CT_OUT/eval-probe.log" 2>&1 \
    || { cat "$CT_OUT/eval-probe.log" >&2; fail "ctmir: eval_probe (MIR steps equal the pins) failed (or hit its CPU hang guard)"; }
grep -q '^test result: ok. 1 passed' "$CT_OUT/eval-probe.log" || { cat "$CT_OUT/eval-probe.log" >&2; fail "ctmir: eval_probe did not run exactly one passing test"; }

# Every dump above parses with the verified reader and decodes with no `Unknown` variant (a
# rustc_public variant the schema does not mirror): ctmir's `dumps` tests over $CT_OUT.
n=$(find "$CT_OUT" -name 'mir-*.json' | wc -l | tr -d ' ')
CT_DUMP_DIR=$CT_OUT cargo test --release --locked -q -p ctmir --test json --test schema --target-dir "$CT_TARGET_DIR/ctmir-tests" \
    -- --ignored --exact --nocapture dumps > "$CT_OUT/dumps-test.log" 2>&1 || { cat "$CT_OUT/dumps-test.log" >&2; fail "dumps: a dump does not parse or holds an Unknown"; }
k=$(grep -c ' 0 with Unknown$' "$CT_OUT/dumps-test.log" || true)
[ "$k" -eq "$n" ] || fail "dumps: $k of $n dumps decoded with no Unknown"
echo "ct-check: dumps $k/$n"

# CT-ASM (docs/design/ct-asm.md, CTASM-R15/R20): the verified ctasm::pipeline::asm_pipeline (ensures asm_report_sound) over
# each executable of the shipped build, with every glue and crypto dump and both manifests: one line per manifest root,
# `asm-root <path> ok stack=<d>`, `asm-root <path> absent` or `reject <path> <why>`; ct-front exits 3 on any reject line.
# A reject is allowed only for a root of tools/ct-asm-pending.txt (`<path>\t<task>`, the task that removes it);
# a listed root must still reject in some executable and be a manifest root (a stale line fails), and verify.sh fails
# while the file has a line.
pend=${CT_ASM_PENDING:-$root/tools/ct-asm-pending.txt}
a=$CT_OUT/asm
rm -rf "${a:?}"
mkdir -p "$a"
awk -F '\t' '!/^#/ && (NF != 2 || $2 !~ /^(A10a|A10b|A10c|A10d|A11|DOM-SHIFT|DOM-LEN|DOM-ELEM|STMT-[1-5]|INF-REG)$/) { print "malformed: " $0; bad = 1 } END { exit bad }' "$pend" >&2 \
    || fail "asm: $pend: a line is not <root path><TAB><A10a|A10b|A10c|A10d|A11|DOM-SHIFT|DOM-LEN|DOM-ELEM|STMT-1..5|INF-REG>"
grep -v '^#' "$pend" | cut -f1 | LC_ALL=C sort > "$a/pending.txt"
[ -z "$(LC_ALL=C uniq -d "$a/pending.txt")" ] || fail "asm: $pend lists a root twice"
cat "$cm" "$pm" | awk '$1 == "root" { print $2 }' | LC_ALL=C sort -u > "$a/roots.txt"
x=$(LC_ALL=C comm -23 "$a/pending.txt" "$a/roots.txt")
[ -z "$x" ] || fail "asm: $pend lists roots no manifest names (remove the lines): $x"
# `runs` runs of ct-front, `lanes` at a time, run j of them over every `runs`-th root from the j-th: the judge reads the same
# image, claims and dumps for each and a root's verdict reads no other root's, so the runs together say what one run over all
# roots says. Fewer runs than roots, since each reads every dump first (3 s of CPU); more than lanes, so that one long root
# holds up few others. Each run's manifests are the two manifests less the other runs' roots, and the lines the runs print
# must be one for each root.
lanes=$(nproc)
runs=12
mkdir -p "$a/m"
awk '$1 != "root"' "$cm" > "$a/m/cm"
awk '$1 != "root"' "$pm" > "$a/m/pm"
[ -s "$a/m/cm" ] && [ -s "$a/m/pm" ] || { fail "asm: a manifest holds nothing but roots"; }
asm_run() { # EXE OUT, the roots in OUT.roots: infer allocates many small vectors, and a deep thread cache keeps them off malloc's locked paths (25 to 43 % less CPU)
    arc=0
    { cat "$a/m/cm"; sed 's/^/root /' "$2.roots" | grep -Fxf - "$cm" || true; } > "$2.cm"
    { cat "$a/m/pm"; sed 's/^/root /' "$2.roots" | grep -Fxf - "$pm" || true; } > "$2.pm"
    GLIBC_TUNABLES=glibc.malloc.tcache_count=65000 fhang $ta "$front_bin" "asm=$1,$2.cm,$2.pm" "$shp/mir-crypto.json" "$2.txt" "$shp/mir-tls.json" \
        "$shp/mir-quictls.json" "$shp/mir-quic.json" "$shp/mir-loader.json" "$shp/mir-byteq.json" 2> "$2.err" || arc=$?
    { [ "$arc" -eq 0 ] || [ "$arc" -eq 3 ]; } && [ -f "$2.txt" ] || { cat "$2.err" >&2; echo "asm $1 $(tr '\n' ' ' < "$2.roots"): ct-front exited $arc and wrote no report (above)" >&2; return 1; }
}
nx=0
# shellcheck disable=SC2013 # the paths have no spaces
for x in $(cat "$shp/executables.txt"); do
    nx=$((nx + 1))
    d=$a/m/$(basename "$x")
    mkdir "$d"
    k=0 up=0
    while [ "$k" -lt "$runs" ]; do
        k=$((k + 1))
        awk -v n="$runs" -v k="$k" 'NR % n == k % n' "$a/roots.txt" > "$d/$k.roots"
        [ -s "$d/$k.roots" ] || continue
        if [ "$up" -ge "$lanes" ]; then wait -n || fail "asm: a run failed (above)"; up=$((up - 1)); fi
        up=$((up + 1))
        asm_run "$x" "$d/$k" < /dev/null &
    done
    while [ "$up" -gt 0 ]; do wait -n || fail "asm: a run failed (above)"; up=$((up - 1)); done
    o=$a/report-$(basename "$x").txt
    cat "$d"/*.txt | LC_ALL=C sort -k2,2 > "$o"
    awk '{ print $2 }' "$o" | cmp -s - "$a/roots.txt" || fail "asm $x: the report's lines are not one for each manifest root"
done
[ "$nx" -gt 0 ] || fail "asm: no executable in $shp/executables.txt"
cat "$a"/report-*.txt | awk '$1 == "reject" { print $2 }' | LC_ALL=C sort -u > "$a/rejected.txt"
x=$(LC_ALL=C comm -23 "$a/rejected.txt" "$a/pending.txt")
[ -z "$x" ] || { grep -h '^reject ' "$a"/report-*.txt >&2; fail "asm: roots rejected (above) that $pend does not list: $x"; }
x=$(LC_ALL=C comm -13 "$a/rejected.txt" "$a/pending.txt")
[ -z "$x" ] || fail "asm: roots $pend lists that no executable rejects now (remove their lines): $x"
# An `absent` root must be one no code of the shipped build can run (a reachable root with no symbol is a symbol the
# matching missed, never `absent`): the verified ctmir::reach::reach_pipeline (ensures reach_report_sound) over E9's dumps
# (os's bin and every shipped crate) walks from every entry fn, extern indicator and static along rustc's collector edges
# and same-named or same-symbol instances, and prints `reach <path> unreached` for each listed root it never reaches.
cat "$a"/report-*.txt | awk '$1 == "asm-root" && $3 == "absent" { print $2 }' | LC_ALL=C sort -u > "$a/absent.txt"
# shellcheck disable=SC2046 # the dump paths have no spaces
fhang $t "$front_bin" "reach=$a/absent.txt" "$shp/mir-os-bin.json" "$a/reach.txt" $(for c in $(printf '%s' "$shipped_crates" | tr ',' ' '); do
    printf '%s ' "$shp/mir-$c.json"; done) || fail "asm: reach: ct-front exited non-zero (above)"
awk '$1 == "reach" && $3 == "unreached" && NF == 3 { print $2 }' "$a/reach.txt" | LC_ALL=C sort -u > "$a/unreached.txt"
x=$(LC_ALL=C comm -23 "$a/absent.txt" "$a/unreached.txt")
[ -z "$x" ] || fail "asm: roots with no symbol in the image that code of the shipped build can run (the symbol matching missed them): $x"
# The roots cover the labels: the verified ctmir::reach_cover::cover_pipeline (ensures cover_report_sound) walks the same
# edges stopped at the roots and prints `open <path>` for every fn with a `#[ct::secret(..)]` label that code of the
# shipped build runs outside them. So a labelled fn is a root, below one, or never run, and no hand-written list says so.
# shellcheck disable=SC2046 # the dump paths have no spaces
fhang $t "$front_bin" "cover=$a/roots.txt" "$shp/mir-os-bin.json" "$a/cover.txt" $(for c in $(printf '%s' "$shipped_crates" | tr ',' ' '); do
    printf '%s ' "$shp/mir-$c.json"; done) || fail "asm: cover: ct-front exited non-zero (above)"
[ ! -s "$a/cover.txt" ] || { cat "$a/cover.txt" >&2; fail "asm: secret-labelled fns the shipped build runs outside the roots (above): name the outermost a root in tools/ct-driver/manifest*.txt"; }
ok=$(cat "$a"/report-*.txt | awk '$1 == "asm-root" && $3 == "ok" { print $2 }' | LC_ALL=C sort -u | wc -l | tr -d ' ')
ab=$(wc -l < "$a/absent.txt" | tr -d ' ')
pn=$(wc -l < "$a/pending.txt" | tr -d ' ')
echo "ct-check: asm: $ok roots ok, $ab absent, $pn pending"
