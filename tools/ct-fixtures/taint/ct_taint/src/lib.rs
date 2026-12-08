//! The secret-reach check's fixtures, built only by `scripts/ct-check.sh` under ct-driver. Each
//! `taint-*.txt` beside this crate declares a source here; `taint-ok.txt` lists every fn its
//! source reaches and must pass, and each other file must fail with the line it names.
use std::sync::atomic::{AtomicU64, Ordering};

/// What `leak_static` writes a secret into.
pub static SINK: AtomicU64 = AtomicU64::new(0);

/// The source (`taint-ok.txt`): `f` is secret but for its header byte `f[0]`, which `n` holds.
/// Its flows are clean (it indexes `f` by constants only), so it needs no entry.
#[inline(never)]
pub fn load(f: &[u8; 8]) -> u64 {
    let n = f[0] as u64;
    let k = decode(f);
    gate(&k, n)
}

/// Reached from `load`: it indexes a table by a secret, so it needs its exclusion in `taint-ok.txt`
/// (dropped in the negative control).
#[inline(never)]
fn decode(f: &[u8; 8]) -> [u64; 2] {
    let t = [1u64, 2, 3, 4];
    [t[(f[1] & 3) as usize] | (f[2] as u64) << 8, f[3] as u64 ^ f[4] as u64]
}

/// Followed (no entry): it branches on `is_empty`'s result (a length, public) and on the verdict of
/// the root `valid` (`taint-ok.txt`'s `verdict` entry); a demo's source adds a branch on `pick`'s variant.
#[inline(never)]
fn gate(k: &[u64; 2], n: u64) -> u64 {
    if is_empty(k) {
        return n;
    }
    if valid(k) { check(k, n) } else { n }
}

/// A branch on the variant an excluded fn computes from a secret (a demo's source, with `pick`
/// excluded): the variant is secret, so this fn is not clean.
#[inline(never)]
pub fn on_pick(f: &[u8; 8]) -> u64 {
    match pick(f) {
        Some(x) => x,
        None => 0,
    }
}

/// A secret's variant: `None` when a secret byte is zero (excluded in the demo).
#[inline(never)]
fn pick(f: &[u8; 8]) -> Option<u64> {
    if f[1] == 0 { None } else { Some(f[2] as u64) }
}

/// Followed: its result is a length (public), so a caller's branch on it is clean.
#[inline(never)]
fn is_empty(k: &[u64]) -> bool {
    k.len() == 0
}

/// A root (`manifest.txt`) returning an accept bit: `k` secret.
#[inline(never)]
pub fn valid(k: &[u64; 2]) -> bool {
    (k[0] ^ k[1]) != 0
}

/// The root (`manifest.txt`): `k` secret, `n` public.
#[inline(never)]
pub fn check(k: &[u64; 2], n: u64) -> u64 {
    k[0] ^ k[1] ^ n
}

/// A division of a secret (a demo's source): not clean.
#[inline(never)]
pub fn div_by(x: u64) -> u64 {
    x / 7
}

/// A shift by a secret amount (a demo's source): not clean.
#[inline(never)]
pub fn shift_by(x: u64) -> u64 {
    1u64 << (x & 63)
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
