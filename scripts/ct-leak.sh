#!/bin/bash --posix
# Two leak checks on crypto as it ships (docs/crypto-binary-audit.md, "Leak checks"); tools/ct_leak.py judges both.
#   ir (cat-C14): no branch or address in the LLVM IR takes a value derived from crypto::bignum::ct_mask.
#   memcheck (mem-binary-ct): tools/ct-memcheck runs the secret entry points under valgrind with the secrets marked
#   undefined; every jump, conditional move or address of the object code that depends on one is reported.
# Each report is an error unless its source line is in tools/ct-leak-allow.txt. Both run on one build: crypto with
# -Csave-temps and line tables added, every function of whose rlib must disassemble as the plain shipped build's does
# (crate hashes and constant names apart), or it is another build and the script fails.
# Needs valgrind and rustc's llvm-dis (rust-toolchain.toml's llvm-tools). Checks, not premises: no TRUSTED row rests on them.
set -eu
set -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
die() { echo "ct-leak: $*" >&2; exit 1; }
[ $# -eq 0 ] || die "usage: ct-leak.sh"
bin=$(rustc --print sysroot)/lib/rustlib/x86_64-unknown-linux-gnu/bin
[ -x "$bin/llvm-dis" ] || die "no $bin/llvm-dis: rustup component add llvm-tools"
command -v valgrind > /dev/null || die "missing tool: valgrind"
export RUSTC_BOOTSTRAP=1
mkdir -p target
T=$(mktemp -d "$root/target/ct-leak.XXXXXX")
trap 'rm -rf "$T"' EXIT
# Every crypto CT root is run by the harness: by its name, or through the one that calls it (sha256_block by sha256,
# rsa_pss_sign_inner by rsa_pss_sha256_sign).
sed -n 's/^root crypto::\([a-z0-9_:]*\).*/\1/p' tools/ct-driver/manifest.txt > "$T/roots"
[ -s "$T/roots" ] || die "no crypto root in tools/ct-driver/manifest.txt"
while read -r r; do
    case ${r##*::} in
        sha256_block) f=sha256 ;;
        rsa_pss_sign_inner) f=rsa_pss_sha256_sign ;;
        *) f=${r##*::} ;;
    esac
    grep -qw "$f" tools/ct-memcheck/main.rs || die "the CT root crypto::$r is not run by tools/ct-memcheck/main.rs"
done < "$T/roots"

# The fixtures first: a checker that finds nothing must not pass.
rustc --crate-name crypto --crate-type lib --edition 2021 -Copt-level=3 -Ccodegen-units=1 -Cdebuginfo=line-tables-only \
    --emit=llvm-ir -o "$T/neg.ll" tools/ct-leak-fixtures/neg.rs || die "the fixture did not build"
printf 'mask crypto::bignum::branches 1\nmask crypto::bignum::indexes 1\nmask crypto::bignum::selects_by_and 1\n' > "$T/neg-allow"
if python3 -I tools/ct_leak.py ir "$T/neg-allow" "$root/tools/ct-leak-fixtures" "$T/neg.ll" > "$T/neg.out" 2>&1; then
    die "the checker passed the leaking fixture"
fi
for want in 'reaches a br: allow br crypto::bignum::branches ' 'reaches a load-address: allow load-address crypto::bignum::indexes '; do
    grep -qF "$want" "$T/neg.out" || die "the fixture's finding '$want' is missing: $(cat "$T/neg.out")"
done
[ "$(grep -c . "$T/neg.out")" -eq 2 ] || die "the fixture has other findings: $(cat "$T/neg.out")"

# shipped_build DIR [cargo --config..]: the shipped invocation's flags (.cargo/shipped.toml) into DIR.
shipped_build() {
    d=$1
    shift
    cargo --config .cargo/shipped.toml "$@" build --release --locked -q -p shell -p os --target-dir "$d" > "$d.log" 2>&1 ||
        { cat "$d.log" >&2; die "the build failed"; }
}
shipped_build "$T/plain"
shipped_build "$T/ir" --config 'profile.release.package.crypto.rustflags=["-Csave-temps","-Cdebuginfo=line-tables-only"]'

# dis TARGETDIR OUT: the functions of libcrypto's units, relocations included, names made independent of the flags.
dis() {
    set -- "$1" "$2" "$1"/release/deps/libcrypto-*.rlib
    [ $# -eq 3 ] && [ -f "$3" ] || die "expected one libcrypto rlib in $1"
    mkdir "$2.d"
    (cd "$2.d" && ar x "$3")
    for f in "$2.d"/*.rcgu.o; do
        objdump -dr --no-show-raw-insn -C "$f"
    done | sed -E 's/^[ \t]*[0-9a-f]+:[ \t]*//; s/[ \t]+#.*//; s/\.llvm\.[0-9]+//g; s/(\.L)?(anon\.[0-9a-f]{32}\.[0-9]+|anon\.[0-9]+|alloc_[0-9a-f]+)/K/g;
        s/\.LCPI[0-9]+_/.LCPI_/g; s/Cs[0-9A-Za-z]{8,}_/CsH_/g' |
        python3 -I -c '
import re, sys
fns, cur = {}, None
for line in sys.stdin:
    m = re.match(r"[0-9a-f]+ <(.*)>:$", line.strip())
    if m:
        cur = fns.setdefault(m.group(1), [])
        cur.append("== " + m.group(1))
    elif "file format" in line or line.startswith("Disassembly"):
        cur = None
    elif cur is not None and line.strip():
        cur.append(line.strip())
if not fns:
    sys.exit("no function")
print("\n".join(l for k in sorted(fns) for l in fns[k]))' > "$2"
}
dis "$T/plain" "$T/plain.dis"
dis "$T/ir" "$T/ir.dis"
diff "$T/plain.dis" "$T/ir.dis" > "$T/dis.diff" ||
    { head -40 "$T/dis.diff" >&2; die "the IR build's object code is not the shipped one's"; }

units=$(find "$T/plain.dis.d" -name '*.rcgu.o' | wc -l)
n=0
for f in "$T"/ir/release/deps/crypto-*.rcgu.thin-lto-after-pm.bc; do
    [ -f "$f" ] || die "no optimised bitcode (thin-lto-after-pm.bc) of crypto"
    "$bin/llvm-dis" -o "$T/u$n.ll" "$f"
    n=$((n + 1))
done
[ "$n" -eq "$units" ] || die "$n bitcode units, $units object units"
rc=0
python3 -I tools/ct_leak.py ir tools/ct-leak-allow.txt "$root/crates/crypto/src" "$T"/u*.ll || rc=1

# The memory check, on the same rlibs (line tables, object code the shipped one's).
deps=$T/ir/release/deps
set -- "$deps"/libcrypto-*.rlib
rustc --edition 2021 -Copt-level=3 -Cdebuginfo=line-tables-only -o "$T/ct-memcheck" tools/ct-memcheck/main.rs \
    -L "dependency=$deps" --extern "crypto=$1" || die "the memory-check harness did not build"
"$T/ct-memcheck" || die "the harness fails outside valgrind"
# The control: a jump and an address on marked bytes, both of which must be reported.
v=0
valgrind --error-exitcode=9 "$T/ct-memcheck" leak > "$T/leak.log" 2>&1 || v=$?
two=$(sed -n '/ERROR SUMMARY: 2 errors from 2 contexts/p' "$T/leak.log")
if [ "$v" -ne 9 ] || [ -z "$two" ]; then
    cat "$T/leak.log" >&2
    die "memcheck did not report the deliberate leaks: the marks do not take"
fi
valgrind --error-limit=no --read-inline-info=yes --num-callers=12 --xml=yes --xml-file="$T/run.xml" "$T/ct-memcheck" \
    > "$T/run.log" 2>&1 || { cat "$T/run.log" >&2; die "valgrind failed"; }
python3 -I tools/ct_leak.py memcheck tools/ct-leak-allow.txt "$root/crates/crypto/src" "$T/run.xml" || rc=1
exit $rc
