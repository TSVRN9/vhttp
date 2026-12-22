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
