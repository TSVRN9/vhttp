#!/bin/bash --posix
set -eu
set -o pipefail
# x86-inventory.sh: regenerates docs/x86/inventory.md, the facts about the shipped machine code the x86-64 model is designed
# from. Not a gate. Builds the shipped server as scripts/ct-binary.sh does (scripts/ct-lib.sh `shipped`), in target/x86-inventory;
# relinks it with a linker map, which must give the same binary byte for byte; tools/x86_inventory.py reads the binary,
# the map, crypto's rlib and the shared libraries the binary loads on this host.
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
T=$root/target/x86-inventory
fail() { echo "x86-inventory: $*" >&2; exit 1; }
. "$root/scripts/ct-lib.sh"
for t in cargo rustc ar objdump nm readelf c++filt strings ldd cmp python3; do
    command -v "$t" > /dev/null || fail "missing tool: $t"
done
bad=$({ env | grep -E '^(RUSTFLAGS|CARGO_ENCODED_RUSTFLAGS|CARGO_BUILD_[A-Z_]*|CARGO_PROFILE_[A-Z_]*|CARGO_TARGET_[A-Z0-9_]*_RUSTFLAGS|CARGO_UNSTABLE_[A-Z_]*|CARGO_INCREMENTAL|RUSTC|RUSTC_WRAPPER|RUSTC_WORKSPACE_WRAPPER)=' || [ $? -eq 1 ]; } | cut -d= -f1 | paste -sd ' ' -)
[ -z "$bad" ] || fail "refusing to build with $bad set: the inventory is of the shipped build"
drv=$(ct_driver "$T/driver") || exit 1
# The driver never overwrites a dump. Only the object code is read here; the dumps are a by-product of the same rustc runs.
rm -rf "$T/mir" "$T/mir-map" "$T/x"
mkdir -p "$T/x/crypto"
shipped "$drv" "$T/mir" "$shipped_crates" build --release --locked -q -p shell -p os --target-dir "$T" 2> "$T/x/build.log" \
    || { cat "$T/x/build.log" >&2; fail "the shipped build failed"; }
cp "$T/release/os" "$T/x/os"
shipped "$drv" "$T/mir-map" "$shipped_crates" rustc --release --locked -q -p os --bin os --target-dir "$T" \
    -- "-Clink-arg=-Wl,-Map=$T/os.map" 2> "$T/x/map.log" || { cat "$T/x/map.log" >&2; fail "the relink with a map failed"; }
cmp "$T/x/os" "$T/release/os" || fail "the relink with a map changed the binary"
[ -s "$T/os.map" ] || fail "no $T/os.map"
# The crypto rlib is the one the link read (the map names it), not whichever a glob finds.
rlib=$(sed -nE 's#^.* (/.*/libcrypto-[0-9a-f]+\.rlib)\(.*$#\1#p' "$T/os.map" | LC_ALL=C sort -u)
[ -f "$rlib" ] || fail "the map names not exactly one crypto rlib: $rlib"
(cd "$T/x/crypto" && ar x "$rlib")
mkdir -p docs/x86
python3 -I tools/x86_inventory.py "$T/x/os" "$T/os.map" "$T/x/crypto" > "$T/x/inventory.md" || fail "tools/x86_inventory.py failed"
cp "$T/x/inventory.md" docs/x86/inventory.md
echo "x86-inventory: wrote docs/x86/inventory.md"
