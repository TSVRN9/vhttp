#!/bin/bash --posix
set -eu
set -o pipefail
# ct-lib.sh: the report readers of ct-check.sh and the shipped build (sourced; the sourcer defines fail, CT_OUT and root).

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
# `pass <path> panic`; a panic vector adds no steps. Fails if <run> has no line, <report> is missing or
# holds no steps line. semconf's run only: the crates' runs are ctmir::claim's.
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

# verdicts <report>: one line per root, `ok <path>` or `reject <path> <K1,K2,..>` (kinds sorted
# and unique), sorted.
verdicts() {
    { awk '$1 == "root" && $3 == "ok" { print "ok", $2 }' "$1"
      awk '$1 == "reject" { print $2, $3 }' "$1" | LC_ALL=C sort -u |
          awk '{ if ($1 in k) k[$1] = k[$1] "," $2; else k[$1] = $2 } END { for (p in k) print "reject", p, k[p] }'
    } | LC_ALL=C sort
}

# no_missing <manifest> <verdicts file>: every manifest root has a verdict line.
no_missing() {
    awk '{ print $2 }' "$2" | LC_ALL=C sort -u > "$2.paths"
    missing=$(awk '$1 == "root" { print $2 }' "$1" | LC_ALL=C sort | LC_ALL=C comm -23 - "$2.paths")
    [ -z "$missing" ] || fail "roots with no verdict: $missing"
}

# ct_labels <dump>..: a manifest `label` line per fn of the dumps whose own ct:: attributes label it (`label <path>
# secret(..) public(..)`), for a run of a crate that calls those fns: a foreign fn has no items entry in the caller's dump,
# so its attributes reach the caller's run only so. Not a policy premise: the caller's run translates each such body and
# checks it under these labels (an ArgLabel or a leak in the body rejects), so a wrong line can only fail the run.
ct_labels() {
    python3 -I - "$@" <<'PY' || fail "ct_labels: failed on $* (above)"
import json, re, sys
out = []
for f in sys.argv[1:]:
    for it in json.load(open(f))['items']:
        sec = pub = None
        for a in it.get('attrs', []):
            m = re.fullmatch(r'#\[ct::(secret|public)\(([A-Za-z0-9_, ]*)\)\]\s*', a)
            if not m:
                if a.lstrip().startswith('#[ct::'):
                    sys.exit('ct_labels: %s: unexpected attribute %r' % (it['name'], a))
                continue
            names = ','.join(n.strip() for n in m.group(2).split(',') if n.strip())
            if m.group(1) == 'secret':
                sec = names
            else:
                pub = names
        if sec is None and pub is None:
            continue
        parts = ['label', it['name']] + (['secret(%s)' % sec] if sec is not None else []) + (['public(%s)' % pub] if pub is not None else [])
        out.append(' '.join(parts))
for l in sorted(set(out)):
    print(l)
PY
}

# cost_verdicts <report>: its lines without coefficients, atoms, a first error's text or a
# `CalleeNone` or `Validator` index (the closure's own numbering), sorted.
cost_verdicts() {
    sed -E 's/^(bounded .* deg=[012]) steps <= (.*)$/\1 \2/
            s/^(none .* (Unsupported|Unresolved)) .*$/\1/
            s/ (CalleeNone|Validator)\([0-9]+\)$/ \1/' "$1" |
        awk '$1 == "bounded" { print $1 " " $2 " " $3; next } { print }' | LC_ALL=C sort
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

# The verdicts of ct-check.sh's fixture stages, each over a report ct-front wrote (gate-demos.sh gives each a bad one).
# fixture_stage <name> <manifest> <report> <expected> <got>: the CT verdicts equal <expected>, one per root of <manifest>.
fixture_stage() {
    [ -s "$4" ] || fail "$1: no or empty $4"
    verdicts "$3" > "$5"
    no_missing "$2" "$5"
    diff -u "$4" "$5" || fail "$1: verdicts differ from ${4##*/}"
}
# cost_stage <name> <cost manifest> <report> <expected> <got>: the cost verdicts equal <expected>, one per cost-root.
cost_stage() {
    [ -s "$4" ] || fail "$1: no or empty $4"
    cost_no_missing "$2" "$3"
    cost_verdicts "$3" > "$5"
    diff -u "$4" "$5" || fail "$1: verdicts differ from ${4##*/}"
}
# semconf_stage <vectors> <step budget> <selftest report>: every vector passes, in the pinned steps, and none is missing.
semconf_stage() {
    grep_hits -v '^pass ' "$3" >&2 && fail "semconf: vectors failed (above)"
    budget semconf "$2" "$3"
    v=$(grep -c '^semconf::' "$1") || fail "semconf: no vector in $1"
    p=$(grep -c '^pass ' "$3") || fail "semconf: no pass line in $3"
    [ "$p" -eq "$v" ] || fail "semconf: $p of $v vectors passed"
    echo "ct-check: semconf $p/$v"
}

# The shipped build (design §6.9): Verus's Erase-mode compile with -Zinline-mir=no, its flags in .cargo/shipped.toml (named
# with --config only, since profile rustflags need nightly cargo), under tools/ct-driver as the workspace wrapper, so one
# rustc invocation per crate writes both the object code and the MIR dump. ct-check, ct-binary and interop build with it.
# The workspace crates of `-p shell -p os` (os's bin is the shipped binary since the cutover; shell's byteq `root` is in the shipped build), each dumped:
# shellcheck disable=SC2034 # read by the scripts that source this file
shipped_crates=byteq,crypto,h3,loader,os,quic,quictls,shell,tls,wire

# ct_driver <target-dir>: builds tools/ct-driver (linked against the pinned toolchain's rustc_private) into <target-dir> and
# prints the directory that holds the `ct-driver` binary. Needs $root.
ct_driver() {
    [ $# -eq 1 ] || fail "ct_driver: usage: ct_driver TARGET_DIR"
    cdsr=$(rustc --print sysroot) || fail "rustc --print sysroot failed"
    RUSTC_BOOTSTRAP=1 RUSTFLAGS="-L $cdsr/lib -C link-args=-Wl,-rpath,$cdsr/lib" \
        cargo build --release --locked -q --manifest-path "${root:?}/tools/ct-driver/Cargo.toml" --target-dir "$1" \
        || fail "driver build failed"
    [ -x "$1/release/ct-driver" ] || fail "driver build wrote no $1/release/ct-driver"
    echo "$1/release"
}

# shipped_check <shipped.toml> <manifest-parsers.txt>: every flag that shapes what the analysis sees is in the shipped config,
# so its per-package copies must not drift (a package entry replaces the profile's rustflags): the package entries other
# than verus_builtin's are exactly the manifest's `translate-crate` crates, each one's rustflags exactly the profile's plus
# -Zalways-encode-mir, and verus_builtin's exactly the profile's `--cfg verus_keep_ghost` and `-Zinline-mir=no`; and a panic aborts.
shipped_check() {
    [ $# -eq 2 ] || fail "shipped_check: usage: shipped_check SHIPPED_TOML MANIFEST"
    python3 -I - "$1" "$2" "$root" <<'PY' || fail "shipped_check: $1 and $2 disagree (above)"
import os, re, sys, tomllib
cfg, man, root = sys.argv[1], sys.argv[2], sys.argv[3]
rel = tomllib.load(open(cfg, 'rb'))['profile']['release']
want = {m.group(1) for m in re.finditer(r'(?m)^[ \t]*translate-crate[ \t]+([^\s#]+)', open(man).read())}
pk = {k: v for k, v in rel.get('package', {}).items() if k != 'verus_builtin'}
bad = []
if set(pk) != want:
    bad.append('%s: per-package entries %s, translate-crate crates %s' % (cfg, sorted(pk), sorted(want)))
# verus_builtin registers its tools and features itself: it keeps only the profile's cfg and -Zinline-mir=no.
vb = rel.get('package', {}).get('verus_builtin', {}).get('rustflags')
if vb != [f for f in rel['rustflags'] if f in ('--cfg', 'verus_keep_ghost', '-Zinline-mir=no')]:
    bad.append("%s: [profile.release.package.verus_builtin] rustflags are not the profile's --cfg verus_keep_ghost and -Zinline-mir=no" % cfg)
# A panic runs no cleanup (ctmir::cost_ctl follows no unwind edge).
if rel.get('panic') != 'abort':
    bad.append('%s: [profile.release] does not set panic = "abort"' % cfg)
for k, v in sorted(pk.items()):
    if v.get('rustflags') != rel['rustflags'] + ['-Zalways-encode-mir']:
        bad.append("%s: [profile.release.package.%s] rustflags are not the profile's plus -Zalways-encode-mir" % (cfg, k))
for b in bad:
    print('shipped_check: ' + b, file=sys.stderr)
sys.exit(1 if bad else 0)
PY
}

# shipped <driver dir> <out> <crates> <cargo subcommand> <args..>: cargo with the shipped build's configuration and
# ct-driver as the workspace wrapper, dumping each of the comma-separated <crates> to <out>/mir-<crate>.json. The wrapper is named `ct-driver`, found through PATH with <driver dir> put
# first: cargo hashes the wrapper's path into every crate's -C metadata, so an absolute path would make the object code
# (and ct-binary's digests) depend on where the driver was built. Fails unless the name resolves to <driver dir>'s binary
# (no other ct-driver on PATH may stand in for the dumper). A caller may set shp_config to another config (cover_config's); the resolved path goes to stderr, the build log. Its variables
# are shp_*: a sourced fn shares the caller's globals.
shipped() {
    [ $# -ge 4 ] || fail "shipped: usage: shipped DRIVER_DIR OUT CRATES SUBCOMMAND [ARGS..]"
    shp_dir=$1 shp_out=$2 shp_crates=$3
    shift 3
    shp_path=$(PATH=$shp_dir:$PATH command -v ct-driver) || fail "shipped: no ct-driver in $shp_dir"
    [ "$shp_path" = "$shp_dir/ct-driver" ] || fail "shipped: ct-driver resolves to $shp_path, not $shp_dir/ct-driver"
    echo "shipped: ct-driver is $shp_path" >&2
    PATH=$shp_dir:$PATH RUSTC_BOOTSTRAP=1 RUSTC_WORKSPACE_WRAPPER=ct-driver CT_CRATES=$shp_crates CT_OUT=$shp_out \
        cargo --config "${shp_config:-$root/.cargo/shipped.toml}" "$@"
}

# ct_front <driver dir> <target dir> <out>: builds tools/ct-front once, under the dumper, so that <out>/ct-front (a copy: a later
# plain build of it reuses the target dir) is the binary whose MIR is <out>/mir-ct_front-bin.json. <out> is emptied first. The
# crate keeps its inline calls (-Zinline-mir=no), as every dumped crate does, and is cleaned first: CT_* are no cargo inputs.
ct_front() {
    [ $# -eq 3 ] || fail "ct_front: usage: ct_front DRIVER_DIR TARGET_DIR OUT"
    cf_m=${root:?}/tools/ct-front/Cargo.toml
    cf_path=$(PATH=$1:$PATH command -v ct-driver) || fail "ct_front: no ct-driver in $1"
    [ "$cf_path" = "$1/ct-driver" ] || fail "ct_front: ct-driver resolves to $cf_path, not $1/ct-driver"
    rm -rf "${3:?}"
    cargo clean --release -q -p ct-front --manifest-path "$cf_m" --target-dir "$2" || fail "ct_front: cargo clean failed"
    PATH=$1:$PATH RUSTC_BOOTSTRAP=1 RUSTC_WORKSPACE_WRAPPER=ct-driver CT_CRATES=ct_front CT_OUT=$3 \
        cargo rustc --release --locked -q --manifest-path "$cf_m" --target-dir "$2" -- -Zinline-mir=no || fail "ct-front build failed"
    [ -f "$3/mir-ct_front-bin.json" ] || fail "ct_front: no $3/mir-ct_front-bin.json"
    cp "$2/release/ct-front" "$3/ct-front"
}

# forward_stage <ct-front> <reviewed file> <report> <dump>..: what the bodies of the adapters' <dump>s do is what the reviewed file
# says (ct-front fwd=, ctmir::fwd); prints the difference if not, and fails too when a body is one the model does not read. A
# fn with no body in any of the dumps fails, so a missing dump of a crate's bodies cannot pass.
forward_stage() {
    [ $# -ge 4 ] || fail "forward_stage: usage: forward_stage CT_FRONT REVIEWED REPORT DUMP.."
    fw_bin=$1 fw_pin=$2 fw_r=$3 fw_d=$4
    shift 4
    rm -f "$fw_r" "$fw_r.want"
    fw_rc=0
    hang 60 "$fw_bin" "fwd=$fw_pin" "$fw_d" "$fw_r" "$@" || fw_rc=$?
    if [ "$fw_rc" -eq 3 ] && [ -f "$fw_r" ]; then
        sed '/^#/d' "$fw_pin" > "$fw_r.want"
        diff -u "$fw_r.want" "$fw_r" >&2 || true
        fail "forward: the adapters do not do what ${fw_pin##*/} says (above)"
    fi
    [ "$fw_rc" -eq 0 ] && [ -s "$fw_r" ] || fail "forward: ct-front fwd= failed (exit $fw_rc, or hit its CPU hang guard)"
    echo "ct-check: forward $(grep -c '^fn ' "$fw_r") adapter fns as reviewed"
}

# cover_config <shipped.toml> <out>: the shipped config, and for every crate of the server without an entry of its own there one
# with the profile's rustflags plus -Zalways-encode-mir. The flag is to change which MIR a dump holds, never what it is (TRUSTED.md, the
# dump's row; cover_same compares what the builds generate). The shipped build does without it, so the coverage report reads a dump
# of a build of its own.
cover_config() {
    [ $# -eq 2 ] || fail "cover_config: usage: cover_config SHIPPED_TOML OUT"
    python3 -I - "$1" "$shipped_crates" > "$2" <<'PY' || fail "cover_config: failed"
import json, sys, tomllib
text = open(sys.argv[1]).read()
rel = tomllib.loads(text)['profile']['release']
print(text)
for k in sys.argv[2].split(','):
    if k not in rel.get('package', {}):
        print('[profile.release.package.%s]\nrustflags = %s' % (k, json.dumps(rel['rustflags'] + ['-Zalways-encode-mir'])))
PY
}

# cover_same <shipped dump> <cover dump>: the two builds generate the same fn instances for the binary.
cover_same() {
    [ $# -eq 2 ] || fail "cover_same: usage: cover_same SHIPPED_DUMP COVER_DUMP"
    python3 -I - "$1" "$2" <<'PY' || fail "cover: the coverage build is not the shipped one (above)"
import json, sys
def gen(p):
    d = json.load(open(p))
    ids = {x['id']: x for x in d['insts']}
    return sorted((ids[r['inst']]['name'], str(ids[r['inst']]['kind']), len(r['uses'])) for r in d['e9']['mono'])
a, b = gen(sys.argv[1]), gen(sys.argv[2])
if not a or a != b:
    print('cover: fn instances generated for only one of the two builds:', sorted(set(a) ^ set(b))[:10], file=sys.stderr)
    sys.exit(1)
print('ct-check: cover, the two builds generate the same %d fn instances' % len(a))
PY
}

# cover_stage <ct-front> <reviewed file> <report> <dump> <manifest>..: the fn instances the binary's <dump> shows it calling that
# the MIR model does not hold are the ones the reviewed file names (ct-front cover=, ctmir::cover); prints the difference if not.
cover_stage() {
    [ $# -ge 5 ] || fail "cover_stage: usage: cover_stage CT_FRONT REVIEWED REPORT DUMP MANIFEST.."
    cv_bin=$1 cv_pin=$2 cv_r=$3 cv_d=$4
    shift 4
    rm -f "$cv_r" "$cv_r.want"
    cv_rc=0
    hang 300 "$cv_bin" "cover=$cv_pin" "$cv_d" "$cv_r" "$@" || cv_rc=$?
    if [ "$cv_rc" -eq 3 ] && [ -f "$cv_r" ]; then
        sed '/^#/d' "$cv_pin" > "$cv_r.want"
        diff -u "$cv_r.want" "$cv_r" >&2 || true
        fail "cover: the fns outside the MIR model are not the ones ${cv_pin##*/} names (above; bring a new one inside, or name it there with the reason)"
    fi
    [ "$cv_rc" -eq 0 ] && [ -f "$cv_r" ] || fail "cover: ct-front cover= failed (exit $cv_rc, or hit its CPU hang guard)"
    echo "ct-check: cover, $(grep -c '^out ' "$cv_r") fn instances the binary runs are outside the MIR model, each named"
}

# vrun <driver dir> <out> <target dir> <packages> <cargo args> <dir>..: the Verus-configuration record that E9's feature
# check reads (ctmir::e9_feat, carryover fd6-feature-cfg). Verus's own compile cannot be recorded in place (cargo-verus
# makes `verus` cargo's RUSTC_WRAPPER, and it refuses a workspace wrapper), so in each <dir> this runs the cargo command
# cargo-verus runs there for `cargo verus verify`/`focus` (`cargo check`, as `cargo verus verify -v` prints it) with the
# same cargo feature flags (<cargo args>,
# a word list, or `@table`: per directory, what tools/verus-features.txt gives its crate), one directory at a time (a multi-package selection
# unifies features differently), with ct-driver as the workspace wrapper writing each rustc invocation's arguments as a
# `verus-args` line into a new file of <out> (CT_VARGS). <out> is emptied and the comma-separated <packages> are cleaned
# in <target dir> first: cargo runs no rustc for a fresh unit, so without the clean a member would leave no record. The
# wrapper resolves as in `shipped`. cargo's output goes to <out>.log; fails if no record was written. Its variables are vr_*.
# The trust in what it records: TRUSTED.md row "E9's Verus-configuration record".
vrun() {
    [ $# -ge 6 ] || fail "vrun: usage: vrun DRIVER_DIR OUT TARGET_DIR PACKAGES CARGO_ARGS DIR.."
    vr_dir=$1 vr_out=$2 vr_td=$3 vr_pk=$4 vr_args=$5
    shift 5
    # rustflags from the caller's environment would reach these compiles and not Verus's
    [ -z "${RUSTFLAGS-}" ] && [ -z "${CARGO_ENCODED_RUSTFLAGS-}" ] || fail "vrun: RUSTFLAGS or CARGO_ENCODED_RUSTFLAGS is set"
    vr_path=$(PATH=$vr_dir:$PATH command -v ct-driver) || fail "vrun: no ct-driver in $vr_dir"
    [ "$vr_path" = "$vr_dir/ct-driver" ] || fail "vrun: ct-driver resolves to $vr_path, not $vr_dir/ct-driver"
    rm -rf "${vr_out:?}"
    mkdir -p "$vr_out"
    for vr_p in $(printf '%s' "$vr_pk" | tr ',' ' '); do
        (cd "$1" && cargo clean -q -p "$vr_p" --target-dir "$vr_td") || fail "vrun: cargo clean -p $vr_p failed"
    done
    : > "$vr_out.log"
    for vr_d in "$@"; do
        vr_a=$vr_args
        # "@table": the cargo features Verus passes for this crate (tools/verus-features.txt), as every runner in scripts/ does
        [ "$vr_args" != @table ] || vr_a=$("$root/scripts/verus-features.sh" "$(basename "$vr_d")") || fail "vrun: verus-features.sh failed"
        # shellcheck disable=SC2086 # $vr_a is a word list
        (cd "$vr_d" && PATH=$vr_dir:$PATH RUSTC_BOOTSTRAP=1 RUSTC_WORKSPACE_WRAPPER=ct-driver CT_VARGS=$vr_out \
            cargo check --locked -q $vr_a --target-dir "$vr_td") 2>> "$vr_out.log" \
            || { cat "$vr_out.log" >&2; fail "vrun: cargo check in $vr_d failed"; }
    done
    [ -n "$(ls "$vr_out")" ] || fail "vrun: no record in $vr_out"
}
