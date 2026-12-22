#!/bin/sh
set -eu
set -o pipefail
# x86-mir.sh [std] [dump]: the MIR of the whole server, `core` and `alloc` included, and how much of what `main` reaches
# ctmir::sem_eff gives a meaning to (docs/x86/mir.md §8, §9). Not a gate. The executable is the static one without libc, from `rt_start`,
# and the dump is written by the build that makes it (scripts/static-build.sh dump, target/static/mir). With `dump`, stops there.
# With `std`, the std build's, from `main`, in target/x86-mir-std: a second build with the shipped build's flags and the standard
# library from the pinned toolchain's rust-src, every crate with -Zalways-encode-mir and panic `abort`.
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" # rust-toolchain.toml pins the rustc that ct-driver links against
T=$root/target/x86-mir
cfg=static
[ "${1:-}" != std ] || { cfg=std; T=$T-std; shift; }
fail() { echo "x86-mir: $*" >&2; exit 1; }
[ $# -eq 0 ] || [ "$*" = dump ] || fail "usage: x86-mir.sh [std] [dump]"
unset CARGO_TARGET_DIR RUSTFLAGS
mkdir -p "$T"
if [ $cfg = static ]; then
    "$root/scripts/static-build.sh" dump 2> "$T/static.log" || { cat "$T/static.log" >&2; fail "the static build failed"; }
    d=$root/target/static/mir/mir-os_static-bin.json image=$root/target/static/mir/image.txt
else
. "$root/scripts/ct-lib.sh"
lock=$(rustc --print sysroot)/lib/rustlib/src/rust/library/Cargo.lock
[ -f "$lock" ] || fail "no $lock (rustup component add rust-src)"
drv=$(ct_driver "$T/driver") || exit 1

# The build's configuration. A package entry replaces the profile's rustflags, so each entry repeats them: those of
# shipped.toml with -Zalways-encode-mir added, and for the standard library's crates only the two MIR flags, without overflow
# checks, as the precompiled `std` has none.
python3 -I - "$root/.cargo/shipped.toml" "$lock" > "$T/whole.toml" <<'PY' || fail "cannot write $T/whole.toml"
import json, sys, tomllib
rel = tomllib.load(open(sys.argv[1], 'rb'))['profile']['release']
std = sorted({p['name'].replace('-', '_') for p in tomllib.load(open(sys.argv[2], 'rb'))['package']})
enc = '-Zalways-encode-mir'
def flags(fs):
    return 'rustflags = ' + json.dumps([f for f in fs if f != enc] + [enc])
print('[unstable]\nprofile-rustflags = true\nbuild-std = ["std", "panic_abort"]\n')
print('[profile.release]\npanic = "abort"\n' + flags(rel['rustflags']))
for k, v in rel['package'].items():
    print('\n[profile.release.package.%s]\n%s' % (k, flags(v['rustflags'])))
for k in std:
    if k in rel['package']:
        sys.exit('%s is both a shipped package entry and a crate of the standard library' % k)
    print('\n[profile.release.package.%s]\noverflow-checks = false\n%s' % (k, flags(['-Zinline-mir=no'])))
PY
# The driver never overwrites a dump, and cargo does not know that a dump is missing: its crate is always built again.
rm -rf "$T/wmir"
touch crates/os/src/main.rs
PATH=$drv:$PATH RUSTC_BOOTSTRAP=1 RUSTC_WORKSPACE_WRAPPER=ct-driver CT_LAYOUTS=all CT_CRATES=os CT_OUT=$T/wmir \
    cargo --config "$T/whole.toml" build --release --locked --target x86_64-unknown-linux-gnu -q -p os --target-dir "$T/whole" \
    2> "$T/whole.log" || { cat "$T/whole.log" >&2; fail "the build with the standard library from source failed"; }
d=$T/wmir/mir-os-bin.json image=
fi
[ -s "$d" ] || fail "no $d"
[ $# -eq 0 ] || exit 0

# The measurement (tools/mir-subset): prints how many functions are reached, how many are in the subset, and the reasons the
# others are not, with counts; target/x86-mir/subset.txt has the reasons of each function.
cargo build --release --locked -q --manifest-path "$root/tools/mir-subset/Cargo.toml" --target-dir "$T/subset" || fail "mir-subset build failed"
"$T/subset/release/mir-subset" "$d" "$T/subset.txt" ${image:+"$image"} || fail "mir-subset failed"
