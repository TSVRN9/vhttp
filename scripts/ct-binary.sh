#!/bin/sh
# Binary gate on crates/crypto (docs/crypto-binary-audit.md, "Gate"): build the server as it
# ships (the shipped invocation, scripts/ct-lib.sh `shipped`: .cargo/shipped.toml under
# tools/ct-driver), disassemble the rlib's units per the audit's recipe, normalise each function, and
# diff a sha256 per function against docs/crypto-binary-digests.txt. Code crypto calls in another workspace rlib is
# hashed from that rlib (X lines), and every symbol crypto imports is listed (I lines). The structural checks
# (scripts/ct-structure.sh) pin the RSA exponent loop, ct_mask and scalar_in_range; no other workspace rlib may define
# a crypto:: symbol. Every fn the structural checks name carries #[inline(never)] in its source
# (scripts/ct-inline-lint.sh), so the structure read is the source's, not the codegen-unit partition's. It detects change, not leaks: a digest change needs a fresh read of every
# changed symbol before `--update`. Target dir: $root/target/ct-binary, wiped whenever the content
# stamp of the workspace sources, the cargo config or the driver changes; the dump and the
# per-function text stay in its ct-binary/, the shipped build's MIR dumps in its mir/.
set -eu
set -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
tracked=docs/crypto-binary-digests.txt
audit=docs/crypto-binary-audit.md
T=$root/target/ct-binary
recipe="per $audit's recipe (\"Gate\", update protocol)"
die() { echo "ct-binary: $*; the gate failed closed, see $audit (\"Gate\") for what to re-read" >&2; exit 1; }
fail() { die "$@"; }
. "$root/scripts/ct-lib.sh"
update=0
# --digests FILE: compare against FILE instead of the tracked file (scripts/gate-demos.sh feeds it a
# canned one); the build, the dump and the structural checks are unchanged, and --update refuses it.
cmp_to=$tracked
case "${1-}" in
    --update) [ $# -eq 1 ] || die "usage: ct-binary.sh [--update | --digests FILE]"; update=1 ;;
    --digests) [ $# -eq 2 ] || die "usage: ct-binary.sh [--update | --digests FILE]"; cmp_to=$2 ;;
    "") ;;
    *) die "usage: ct-binary.sh [--update | --digests FILE]" ;;
esac
# The fns the structural checks name (scripts/ct-structure.sh's rules); each must carry #[inline(never)] in its source.
outline=$("$root/scripts/ct-structure.sh" --outline) || die "ct-structure.sh --outline failed"
[ -n "$outline" ] || die "ct-structure.sh --outline printed no fn"
# shellcheck disable=SC2086 # $outline is a word list
"$root/scripts/ct-inline-lint.sh" "$root/crates/crypto/src" $outline || die "a structurally checked fn lacks #[inline(never)] (above)"
for t in cargo rustc ar objdump nm sha256sum awk sed diff find xargs git paste; do
    command -v "$t" >/dev/null || die "missing tool: $t"
done
# The gate builds the shipped invocation only; anything inherited that would change codegen or the dumper is refused
# (CT_TARGET_DIR and CT_OUT are verify.sh's output dirs, not driver inputs).
bad=$({ env | grep -E '^(RUSTFLAGS|CARGO_ENCODED_RUSTFLAGS|CARGO_BUILD_[A-Z_]*|CARGO_PROFILE_[A-Z_]*|CARGO_TARGET_[A-Z0-9_]*_RUSTFLAGS|CARGO_UNSTABLE_[A-Z_]*|CARGO_INCREMENTAL|RUSTC|RUSTC_WRAPPER|RUSTC_WORKSPACE_WRAPPER|CT_[A-Z0-9_]*)=' | grep -vE '^CT_(TARGET_DIR|OUT)=' || [ $? -eq 1 ]; } | cut -d= -f1)
[ -z "$bad" ] || die "refusing to build with" $bad "set: the gate checks the shipped build"

# Content stamp: cargo trusts mtimes for path packages, so a source change that keeps an old
# mtime would leave a stale rlib. Any change to the workspace's non-test sources, the cargo config (.cargo: the shipped
# flags) or the driver (it runs rustc in-process, and cargo does not fingerprint a wrapper's content) wipes the dir.
files=$(find crates Cargo.toml Cargo.lock rust-toolchain.toml .cargo tools/ct-driver -path 'crates/*/tests' -prune -o \
    -path 'crates/*/target' -prune -o -path 'tools/ct-driver/target' -prune -o -type f -print) || die "find failed"
files=$(printf '%s\n' "$files" | LC_ALL=C sort) || die "sort failed"
sums=$(printf '%s\n' "$files" | xargs -d '\n' sha256sum) || die "sha256sum of the sources failed"
stamp=$(printf '%s\n' "$sums" | sha256sum)
[ "$(cat "$T/ct-binary.stamp" 2>/dev/null || true)" = "$stamp" ] || rm -rf "$T"
drv=$(ct_driver "$T/driver") || exit 1
rm -rf "$T/mir" # the dumper never overwrites a dump: a crate cargo recompiles writes a fresh one
shipped "$drv" "$T/mir" "$shipped_crates" build --release --locked -q -p server -p shell -p os --target-dir "$T" \
    || die "the shipped build failed"
printf '%s\n' "$stamp" > "$T/ct-binary.stamp"
# rlib_of CRATE: the one rlib the build wrote for workspace crate CRATE (-p server leaves them in deps/; the stamp wipes
# the dir on any input change, so a second one is a stale build).
rlib_of() {
    set -- "$T"/release/deps/lib"$1"-*.rlib
    [ $# -eq 1 ] && [ -f "$1" ] || die "expected one rlib, found: $*"
    echo "$1"
}

x=$T/ct-binary
rm -rf "$x"
mkdir -p "$x/fn" "$x/dep"
# members RLIB DIR: extract RLIB's units into DIR and print them; anything but the rmeta files
# and .rcgu.o units fails (an object a build script added would ship unhashed).
members() {
    [ -f "$1" ] || die "no $1"
    l=$(ar t "$1") || die "ar t failed on $1"
    o=$(printf '%s\n' "$l" | { grep -vxE 'lib\.rmeta|lib\.rmeta-link|[^/]+\.rcgu\.o' || [ $? -eq 1 ]; })
    [ -z "$o" ] || die "$1 has members other than lib.rmeta and .rcgu.o units: $o"
    mkdir -p "$2"
    (cd "$2" && ar x "$1") || die "ar x failed on $1"
    printf '%s\n' "$l" | { grep 'rcgu\.o$' || [ $? -eq 1 ]; }
}
rlib=$(rlib_of crypto) || exit 1
units=$(members "$rlib" "$x") || exit 1
nunits=$(printf '%s\n' "$units" | { grep -c . || [ $? -eq 1 ]; })
[ "$nunits" -gt 0 ] || die "no .rcgu.o member in $rlib"
: > "$x/dump"
for m in $units; do
    objdump -dr --no-show-raw-insn -C "$x/$m" >> "$x/dump" || die "objdump failed on $m"
done
v=$(objdump --version) || die "objdump --version failed"
objver=$(printf '%s\n' "$v" | sed -n 1p)
[ -n "$objver" ] || die "objdump --version printed nothing"

# splitfns DUMP DIR: normalise DUMP into DIR/norm and write DIR/syms (ordinal TAB symbol) and DIR/fn/<ordinal>.
# Normalise: drop file and section headers (they carry paths and mangled crate hashes), each
# line's offset column and objdump's `# ...` comments; strip `.llvm.N` suffixes, the per-unit
# hash in `anon.<hash>.N` and `.Lanon.<hash>.N`, and the function ordinal in `.LCPI<k>_N`;
# squeeze blanks. Opcodes, operands (function-relative jump targets included) and relocations stay.
splitfns() {
    mkdir -p "$2/fn"
    sed -E 's/\.llvm\.[0-9]+//g; s/(\.L)?anon\.[0-9a-f]{32}\./\1anon./g; s/\.LCPI[0-9]+_/.LCPI_/g' \
        "$1" > "$2/norm" || die "sed failed on $1"
    : > "$2/syms"
    awk -v d="$2/fn" '
        /^[0-9a-f]+ <.*>:$/ { n++; f = d "/" n; s = $0; sub(/^[0-9a-f]+ </, "", s); sub(/>:$/, "", s)
            printf "%s\t%s\n", n, s > (d "/../syms"); printf "" > f; next }
        /file format|^Disassembly of section / { f = ""; next }
        f == "" || /^[ \t]*$/ { next }
        { sub(/^[ \t]+[0-9a-f]+:[ \t]+/, ""); sub(/[ \t]+#.*$/, ""); gsub(/[ \t]+/, " "); print > f }' \
        "$2/norm" || die "awk failed on $2/norm"
}
splitfns "$x/dump" "$x"
[ -s "$x/syms" ] || die "no function in the disassembly of $rlib"
(cd "$x/fn" && sha256sum -- *) > "$x/sums" || die "sha256sum failed"

errs=0
err() { echo "ct-binary: $*" >&2; errs=$((errs + 1)); }
# Dependents: no other workspace rlib may define a crypto:: symbol (crypto code copied into its
# units, which this gate does not hash); their `U crypto::` references are tracked below.
: > "$x/refs"
: > "$x/defs"
ndep=0
for c in $(printf '%s' "$shipped_crates" | tr ',' ' '); do
    [ "$c" != crypto ] || continue
    r=$(rlib_of "$c") || exit 1
    ndep=$((ndep + 1))
    us=$(members "$r" "$x/dep/$c") || exit 1
    for m in $us; do
        nm -C "$x/dep/$c/$m" > "$x/dep/$c/$m.nm" || die "nm failed on $m"
        awk -v c="$c" -v m="$m" -v defs="$x/defs" '{ sub(/^[0-9a-f]* +/, ""); t = $1; s = substr($0, length(t) + 2) }
            t == "T" || t == "W" { printf "%s\t%s\t%s\n", c, m, s >> defs }
            s ~ /(^|[^A-Za-z0-9_])crypto::/ { print (t == "U" ? "U" : "D"), c, s }' \
            "$x/dep/$c/$m.nm" >> "$x/refs" || die "reading nm output of $m failed"
    done
done
if grep_hits '^D ' "$x/refs" > /dev/null; then
    sed -n 's/^D /  /p' "$x/refs" >&2
    err "the symbols above are crypto:: code defined in another crate's units, which the gate does not hash: re-read them where they are $recipe, or make them calls"
fi
# Both below would leave --update writing a digests file with no U block.
[ "$ndep" -gt 0 ] ||
    err "no workspace rlib besides libcrypto's in $T/release/deps: the dependents' calls into crypto are unchecked, re-read tls's callers of crypto $recipe"
grep -q '^U tls ' "$x/refs" ||
    err "tls references no crypto:: symbol (or tls's rlib is missing): every call into crypto became inlined code, re-read tls's callers of crypto $recipe"

# Imports: every symbol crypto's units reference but do not define (I lines), so a new out-of-line callee anywhere
# shows as a diff. One a workspace rlib defines (T or W) is crypto's code living in that rlib's unit: hash it from there
# with the same normalisation (X lines; none today). Toolchain imports stay unhashed.
for m in $units; do
    nm -C "$x/$m" || die "nm failed on $m"
done | awk '$1 == "U" { sub(/^[ \t]*U[ \t]+/, ""); print }' | LC_ALL=C sort -u > "$x/imports" || die "reading crypto's imports failed"
[ -s "$x/imports" ] || die "crypto's units import no symbol: nm saw nothing"
: > "$x/xdigests"
tab=$(printf '\t')
awk -F'\t' 'NR == FNR { u[$0] = 1; next } $3 in u' "$x/imports" "$x/defs" | LC_ALL=C sort -u > "$x/xhits" ||
    die "matching crypto's imports against the workspace rlibs failed"
while IFS=$tab read -r c m s; do
    d=$x/xdep/$c/$m
    if [ ! -d "$d" ]; then
        mkdir -p "$d"
        objdump -dr --no-show-raw-insn -C "$x/dep/$c/$m" > "$d/dump" || die "objdump failed on $m"
        splitfns "$d/dump" "$d"
    fi
    k=$(awk -F'\t' -v s="$s" '$2 == s { print $1 }' "$d/syms")
    [ "$(printf '%s\n' "$k" | grep -c .)" -eq 1 ] || die "$s, which crypto calls, is not one function in the disassembly of $c's unit $m"
    h=$(sha256sum < "$d/fn/$k") || die "sha256sum failed"
    echo "X $c ${h%% *} $s" >> "$x/xdigests"
done < "$x/xhits"

{
    echo "# crates/crypto object code, one sha256 per normalised function (scripts/ct-binary.sh)."
    echo "# Rewrite only with --update, after a fresh read $recipe."
    echo "units $nunits"
    echo "objdump $objver"
    awk 'NR == FNR { h[$2] = $1; next } { t = index($0, "\t"); print h[substr($0, 1, t - 1)], substr($0, t + 1) }' \
        "$x/sums" "$x/syms" | LC_ALL=C sort -k2
    { grep '^U ' "$x/refs" || [ $? -eq 1 ]; } | LC_ALL=C sort -u
    LC_ALL=C sort -u "$x/xdigests"
    sed 's/^/I /' "$x/imports"
} > "$x/digests"
fns=$(grep -c '^[0-9a-f]\{64\} ' "$x/digests" || true)
[ "$fns" -eq "$(wc -l < "$x/syms")" ] || die "$(wc -l < "$x/syms") functions but $fns digests"

if [ "$update" -eq 0 ] && [ -f "$cmp_to" ]; then
    grep -qx "units $nunits" "$cmp_to" ||
        err "$nunits units in $rlib, $cmp_to records another count: inlining moved, re-read every function $recipe"
    grep -qxF "objdump $objver" "$cmp_to" ||
        err "objdump is now '$objver', $cmp_to records another: digests may move with no code change; follow update protocol step 7 in $audit (build the commit that last wrote $tracked, cmp its whole .rcgu.o units, relocations included, against this build's in $x; identical: re-digest with --update and record the new objdump line and md5 in Gate records; otherwise re-read every changed symbol $recipe)"
fi
# Structural checks, in every mode (scripts/ct-structure.sh); a failure blocks --update.
"$root/scripts/ct-structure.sh" "$x" || err "the structural checks above failed: the shape the audit read moved; --update cannot clear it (update protocol step 5)"

if [ "$update" -eq 1 ]; then
    [ "$errs" -eq 0 ] || die "structural checks failed; $tracked not written"
    if [ -f "$tracked" ]; then diff "$tracked" "$x/digests" >&2 || true; fi
    cp "$x/digests" "$tracked"
    echo "ct-binary: wrote $tracked ($fns fns). Every changed symbol above needs a fresh read $recipe, recorded in the audit with its date and commit, in the same commit." >&2
    exit 0
fi
[ -f "$cmp_to" ] || die "no $cmp_to (run --update after a fresh read $recipe)"
diff "$cmp_to" "$x/digests" >&2 ||
    err "object code differs from $cmp_to (diff above: < tracked, > built; dump in $x/dump): re-read every changed symbol, and for a removed U line the dependent's caller, $recipe, then run scripts/ct-binary.sh --update"
# A digests change must come with its recorded read: the last commit touching the digests file
# also touches the audit doc, and an uncommitted change to it comes with one to the audit doc.
last=$(git log -1 --format=%H -- "$tracked") || die "git log failed"
if [ -n "$last" ]; then
    git show --name-only --format= "$last" | grep -xF "$audit" >/dev/null ||
        err "commit $last changes $tracked but not $audit: record the read of every changed symbol there $recipe"
fi
git diff --quiet HEAD -- "$tracked" || ! git diff --quiet HEAD -- "$audit" ||
    err "$tracked has uncommitted changes but $audit has none: record the read of every changed symbol there $recipe"
[ "$errs" -eq 0 ] || exit 1
echo "ct-binary: ok ($fns fns)"
