//! The secret-reach check's fixtures, built only by `scripts/ct-check.sh` under ct-driver. Each
//! `taint-*.txt` beside this crate declares a source here; `taint-ok.txt` lists every fn its
//! source reaches and must pass, and each other file must fail with the line it names.
use std::sync::atomic::{AtomicU64, Ordering};

/// What `leak_static` writes a secret into.
pub static SINK: AtomicU64 = AtomicU64::new(0);

/// The source (`taint-ok.txt`): `f` is secret but for its header byte `f[0]`, which `n` holds.
#[inline(never)]
pub fn load(f: &[u8; 8]) -> u64 {
    let n = f[0] as u64;
    let k = decode(f);
    check(&k, n)
}

/// Reached from `load`: an exclusion in `taint-ok.txt`, dropped in `taint-unlisted.txt`.
#[inline(never)]
fn decode(f: &[u8; 8]) -> [u64; 2] {
    [f[1] as u64 | (f[2] as u64) << 8, f[3] as u64 ^ f[4] as u64]
}

/// The root (`manifest.txt`): `k` secret, `n` public.
#[inline(never)]
pub fn check(k: &[u64; 2], n: u64) -> u64 {
    k[0] ^ k[1] ^ n
}

/// A call through a fn pointer (`taint-fnptr.txt`): the reach cannot follow it.
#[inline(never)]
pub fn via_ptr(x: u64, g: fn(u64) -> u64) -> u64 {
    g(x)
}

/// A secret written into a static (`taint-static.txt`): the reach does not track statics.
#[inline(never)]
pub fn leak_static(x: u64) {
    SINK.store(x, Ordering::Relaxed)
}

/// No source reaches it (`taint-stale.txt` excludes it).
#[inline(never)]
pub fn unreached(x: u64) -> u64 {
    x.rotate_left(3)
}
