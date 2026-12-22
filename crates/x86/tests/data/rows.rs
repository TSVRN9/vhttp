// The source of rows.json: the lib.rs of a scratch crate `rows` (edition 2021, own [workspace], panic = "abort"), dumped by hand the way
// scripts/eff-check.sh does: RUSTC_WORKSPACE_WRAPPER=<ct-driver> RUSTC_BOOTSTRAP=1 CT_LAYOUTS=all CT_CRATES=rows CT_OUT=<dir>
// RUSTFLAGS="-Zinline-mir=no -Cno-vectorize-loops -Cno-vectorize-slp" cargo build --release. The code in tv_rows.rs is that build's.
#![no_std]
pub struct P { pub a: u64, pub b: u32, pub c: bool }
#[inline(never)]
pub fn put(p: &mut P, x: u64) -> u64 { let o = p.a; p.a = x; p.b = p.b.wrapping_add(1); o }
#[inline(never)]
pub fn two(p: &mut P, q: &mut u64) { let r = &mut *q; *r = p.a; p.c = *r == 0; }
#[inline(never)]
pub fn swap(p: &mut (u64, u64)) { let t = p.0; p.0 = p.1; p.1 = t; }
#[inline(never)]
pub fn cond(p: &mut P, x: u32) { if x > p.b { p.b = x; p.c = true; } }
#[inline(never)]
pub fn set(a: &mut [u8; 16], i: usize, v: u8) { if i < 16 { a[i] = v; } }
#[inline(never)]
pub fn via(p: &mut P, x: u64) -> u64 { let o = put(p, x); o ^ p.a }
#[inline(never)]
pub fn local(x: u64, y: u64) -> u64 { let mut t = (x, y); swap(&mut t); t.0.wrapping_sub(t.1) }
#[inline(never)]
pub fn both(p: &mut P, x: u64) -> u64 { let mut q = x; two(p, &mut q); q ^ p.c as u64 }
#[inline(never)]
pub fn adds(p: &mut P, q: &mut u64) { *q = q.wrapping_add(p.a); p.c = *q == 0; }
#[inline(never)]
pub fn both2(p: &mut P, x: u64) -> u64 { let mut q = x; adds(p, &mut q); q ^ p.c as u64 }

/// Too large for registers: rustc copies it with `memcpy`.
pub struct Wide { a: u64, b: u32, c: bool, d: u64, e: [u64; 18], f: u64 }

/// `memcpy` between two references.
#[inline(never)] pub fn copy(p: &mut Wide, q: &Wide) -> u64 { p.a = q.a; p.b = q.b; p.c = q.c; p.d = q.d; p.e = q.e; p.f = q.f; p.d }

/// `memset` of an array behind a reference.
#[inline(never)] pub fn zero(p: &mut [u64; 40]) -> u64 { *p = [0; 40]; p[3] }

/// `memcpy` of an array behind a reference.
#[inline(never)] pub fn copy_a(p: &mut [u64; 40], q: &[u64; 40]) -> u64 { *p = *q; p[3] }
