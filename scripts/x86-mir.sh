#!/bin/sh
set -eu
set -o pipefail
# x86-mir.sh [std] [dump]: the MIR of the whole server, `core` and `alloc` included, and how much of what `main` reaches
# ctmir::sem_eff gives a meaning to (docs/x86/mir.md §8). Not a gate. Builds the executable with the shipped build's flags
# (.cargo/shipped.toml) and the standard library from the pinned toolchain's rust-src, as the shipped build differs from it:
# every crate has -Zalways-encode-mir, so each body is in the metadata the dump of its crate reads, and panic is `abort`. The dump
# (CT_LAYOUTS=all, tools/ct-driver/src/dump.rs) is target/x86-mir/wmir/mir-os_static-bin.json. With `dump`, stops there.
# The executable is the static one without libc (.cargo/static.toml, docs/x86/runtime.md), from `rt_start`. With `std`, the
# std build's, from `main`, in target/x86-mir-std.
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" # rust-toolchain.toml pins the rustc that ct-driver links against
T=$root/target/x86-mir
cfg=static
[ "${1:-}" != std ] || { cfg=std; T=$T-std; shift; }
fail() { echo "x86-mir: $*" >&2; exit 1; }
[ $# -eq 0 ] || [ "$*" = dump ] || fail "usage: x86-mir.sh [std] [dump]"
. "$root/scripts/ct-lib.sh"
unset CARGO_TARGET_DIR RUSTFLAGS
lock=$(rustc --print sysroot)/lib/rustlib/src/rust/library/Cargo.lock
[ -f "$lock" ] || fail "no $lock (rustup component add rust-src)"
drv=$(ct_driver "$T/driver") || exit 1
mkdir -p "$T"

# The build's configuration. A package entry replaces the profile's rustflags, so each entry repeats them: those of
# shipped.toml with -Zalways-encode-mir added, and for the standard library's crates only the two MIR flags, without overflow
# checks, as the precompiled `std` has none. The static build compiles core and alloc with the profile's own flags.
python3 -I - "$root/.cargo/shipped.toml" "$lock" $cfg > "$T/whole.toml" <<'PY' || fail "cannot write $T/whole.toml"
import json, sys, tomllib
rel = tomllib.load(open(sys.argv[1], 'rb'))['profile']['release']
std = sorted({p['name'].replace('-', '_') for p in tomllib.load(open(sys.argv[2], 'rb'))['package']})
enc = '-Zalways-encode-mir'
def flags(fs):
    return 'rustflags = ' + json.dumps([f for f in fs if f != enc] + [enc])
static = sys.argv[3] == 'static'
print('[unstable]\nprofile-rustflags = true\n' + ('' if static else 'build-std = ["std", "panic_abort"]\n'))
print('[profile.release]\npanic = "abort"\n' + flags(rel['rustflags']))
for k, v in rel['package'].items():
    print('\n[profile.release.package.%s]\n%s' % (k, flags(v['rustflags'])))
for k in [] if static else std:
    if k in rel['package']:
        sys.exit('%s is both a shipped package entry and a crate of the standard library' % k)
    print('\n[profile.release.package.%s]\noverflow-checks = false\n%s' % (k, flags(['-Zinline-mir=no'])))
PY

opts='' pkg=os crate=os
[ $cfg = std ] || { opts='--config .cargo/static.toml'; crate=os_static; pkg='rt --bin os-static --no-default-features --features exe,nostd'; }
# The driver never overwrites a dump, and cargo does not know that a dump is missing: its crate is always built again.
rm -rf "$T/wmir"
touch crates/os/src/main.rs crates/rt/src/main.rs
PATH=$drv:$PATH RUSTC_BOOTSTRAP=1 RUSTC_WORKSPACE_WRAPPER=ct-driver CT_LAYOUTS=all CT_CRATES=$crate CT_OUT=$T/wmir \
    cargo --config "$T/whole.toml" $opts build --release --locked --target x86_64-unknown-linux-gnu -q -p $pkg --target-dir "$T/whole" \
    2> "$T/whole.log" || { cat "$T/whole.log" >&2; fail "the build with the standard library from source failed"; }
d=$T/wmir/mir-$crate-bin.json
[ -s "$d" ] || fail "no $d"
[ $# -eq 0 ] || exit 0

# The measurement (tools/mir-subset): prints how many functions are reached, how many are in the subset, and the reasons the
# others are not, with counts; target/x86-mir/subset.txt has the reasons of each function.
cargo build --release --locked -q --manifest-path "$root/tools/mir-subset/Cargo.toml" --target-dir "$T/subset" || fail "mir-subset build failed"
"$T/subset/release/mir-subset" "$d" "$T/subset.txt" || fail "mir-subset failed"
