#!/bin/sh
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

# The shipped build (design §6.9): Verus's Erase-mode compile with -Zinline-mir=no, its flags in .cargo/shipped.toml (named
# with --config only, since profile rustflags need nightly cargo), under tools/ct-driver as the workspace wrapper, so one
# rustc invocation per crate writes both the object code and the MIR dump. ct-check, ct-binary and interop build with it.
# The workspace crates of `-p server`, each dumped:
shipped_crates=byteq,crypto,h3,quic,quictls,server,tls,wire

# ct_driver <target-dir>: builds tools/ct-driver (linked against the pinned toolchain's rustc_private) into <target-dir> and
# prints the directory that holds the `ct-driver` binary. Needs $root.
ct_driver() {
    [ $# -eq 1 ] || fail "ct_driver: usage: ct_driver TARGET_DIR"
    cdsr=$(rustc --print sysroot) || fail "rustc --print sysroot failed"
    RUSTC_BOOTSTRAP=1 RUSTFLAGS="-L $cdsr/lib -C link-args=-Wl,-rpath,$cdsr/lib" \
        cargo build --release --locked -q --manifest-path "$root/tools/ct-driver/Cargo.toml" --target-dir "$1" \
        || fail "driver build failed"
    [ -x "$1/release/ct-driver" ] || fail "driver build wrote no $1/release/ct-driver"
    echo "$1/release"
}

# shipped_check <shipped.toml> <manifest-parsers.txt>: every flag that shapes what the analysis sees is in the shipped config,
# so its per-package copies must not drift (a package entry replaces the profile's rustflags): the package entries other
# than verus_builtin's are exactly the manifest's `translate-crate` crates under $root/crates (a registry crate keeps rustc's
# own encoding), each one's rustflags exactly the profile's plus
# -Zalways-encode-mir, and verus_builtin's exactly the profile's `--cfg verus_keep_ghost` and `-Zinline-mir=no`.
shipped_check() {
    [ $# -eq 2 ] || fail "shipped_check: usage: shipped_check SHIPPED_TOML MANIFEST"
    python3 -I - "$1" "$2" "$root" <<'PY' || fail "shipped_check: $1 and $2 disagree (above)"
import os, re, sys, tomllib
cfg, man, root = sys.argv[1], sys.argv[2], sys.argv[3]
rel = tomllib.load(open(cfg, 'rb'))['profile']['release']
want = {m.group(1) for m in re.finditer(r'(?m)^[ \t]*translate-crate[ \t]+([^\s#]+)', open(man).read())}
# workspace crates only: a registry crate (vest_lib) keeps rustc's own encoding
want = {c for c in want if os.path.isdir(os.path.join(root, 'crates', c))}
pk = {k: v for k, v in rel.get('package', {}).items() if k != 'verus_builtin'}
bad = []
if set(pk) != want:
    bad.append('%s: per-package entries %s, translate-crate crates %s' % (cfg, sorted(pk), sorted(want)))
# verus_builtin registers its tools and features itself: it keeps only the profile's cfg and -Zinline-mir=no.
vb = rel.get('package', {}).get('verus_builtin', {}).get('rustflags')
if vb != [f for f in rel['rustflags'] if f in ('--cfg', 'verus_keep_ghost', '-Zinline-mir=no')]:
    bad.append("%s: [profile.release.package.verus_builtin] rustflags are not the profile's --cfg verus_keep_ghost and -Zinline-mir=no" % cfg)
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
# (no other ct-driver on PATH may stand in for the dumper); the resolved path goes to stderr, the build log.
shipped() {
    [ $# -ge 4 ] || fail "shipped: usage: shipped DRIVER_DIR OUT CRATES SUBCOMMAND [ARGS..]"
    sd=$1 so=$2 sc=$3
    shift 3
    sp=$(PATH=$sd:$PATH command -v ct-driver) || fail "shipped: no ct-driver in $sd"
    [ "$sp" = "$sd/ct-driver" ] || fail "shipped: ct-driver resolves to $sp, not $sd/ct-driver"
    echo "shipped: ct-driver is $sp" >&2
    PATH=$sd:$PATH RUSTC_BOOTSTRAP=1 RUSTC_WORKSPACE_WRAPPER=ct-driver CT_CRATES=$sc CT_OUT=$so \
        cargo --config "$root/.cargo/shipped.toml" "$@"
}
