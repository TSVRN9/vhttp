//! Exec mirrors of the abstract domain's value operations (`taint_ops`, `judge_mem`, the flag helpers of
//! `judge_post`), each equal to its spec: the value half of `post_x`'s shared layer (CT-ASM PX0).
//!
//! `vok` is what makes the mirrors exact: a spec range end out of i128 (or, for a number, out of `[0, 2^64)`) is an
//! `int as i128` cast Verus leaves unspecified, so no exec value can equal it. A range whose ends are ordered, and a
//! number's inside `[0, 2^64)`, never reaches one (`post_x::ranges_ok`).
use crate::isa::*;
use crate::taint::*;
use crate::taint_ops::gi;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::*;
#[cfg(verus_keep_ghost)]
use crate::judge_post::{cond_t, fl6, ft};
#[cfg(verus_keep_ghost)]
use crate::sem_core::wmod;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
use vstd::prelude::*;

verus! {

/// A value whose range ends are ordered, a number's window inside `(-2^64, 2^64)` (§15.2 N2).
pub open spec fn vok(v: AbsVal) -> bool {
    v.range.lo <= v.range.hi && (v.kind is Num ==> -two64() < v.range.lo && v.range.hi < two64())
}

// ---- widths and lane masks ----

pub fn wb_x(w: Width) -> (r: u64)
    ensures r == width_bytes(w),
{
    match w { Width::W1 => 1, Width::W2 => 2, Width::W4 => 4, Width::W8 => 8, Width::W16 => 16 }
}

pub fn wmod_x(w: Width) -> (r: i128)
    requires w != Width::W16,
    ensures r == wmod(w), 0x100 <= r <= two64(),
{
    match w { Width::W1 => 0x100, Width::W2 => 0x1_0000, Width::W4 => 0x1_0000_0000, _ => 0x1_0000_0000_0000_0000 }
}

pub fn half_x(w: Width) -> (r: i128)
    requires w != Width::W16,
    ensures r == wmod(w) / 2,
{
    match w { Width::W1 => 0x80, Width::W2 => 0x8000, Width::W4 => 0x8000_0000, _ => 0x8000_0000_0000_0000 }
}

pub fn wmask_x(w: Width) -> (r: u8)
    ensures r == wmask(w),
{
    match w { Width::W1 => 0x01, Width::W2 => 0x03, Width::W4 => 0x0f, _ => 0xff }
}

pub fn is_w8(w: Width) -> (r: bool)
    ensures r == (w == Width::W8),
{
    matches!(w, Width::W8)
}

pub fn bit8_x(m: u8, k: u8) -> (r: bool)
    requires k < 8,
    ensures r == bit8(m, k as int),
{
    (m >> k) & 1u8 == 1u8
}

pub fn bit16_x(m: u16, k: u16) -> (r: bool)
    requires k < 16,
    ensures r == bit16(m, k as int),
{
    (m >> k) & 1u16 == 1u16
}

pub fn pfx8_x(m: u8) -> (r: u8)
    ensures r == pfx8(m),
{
    m | (m << 1u8) | (m << 2u8) | (m << 3u8) | (m << 4u8) | (m << 5u8) | (m << 6u8) | (m << 7u8)
}

pub fn sfx8_x(m: u8) -> (r: u8)
    ensures r == sfx8(m),
{
    m | (m >> 1u8) | (m >> 2u8) | (m >> 3u8) | (m >> 4u8) | (m >> 5u8) | (m >> 6u8) | (m >> 7u8)
}

pub fn on8_x(b: bool, k: u8) -> (r: u8)
    requires k < 8,
    ensures r == on8(b, k),
{
    if b { 1u8 << k } else { 0u8 }
}

pub fn on16_x(b: bool, k: u16) -> (r: u16)
    requires k < 16,
    ensures r == on16(b, k),
{
    if b { 1u16 << k } else { 0u16 }
}

/// `mk8(f)` from its eight lanes: the caller shows `f(j) == bj`.
pub fn mk8_x(b0: bool, b1: bool, b2: bool, b3: bool, b4: bool, b5: bool, b6: bool, b7: bool) -> (r: u8)
    ensures r == on8(b0, 0) | on8(b1, 1) | on8(b2, 2) | on8(b3, 3) | on8(b4, 4) | on8(b5, 5) | on8(b6, 6) | on8(b7, 7),
{
    on8_x(b0, 0) | on8_x(b1, 1) | on8_x(b2, 2) | on8_x(b3, 3) | on8_x(b4, 4) | on8_x(b5, 5) | on8_x(b6, 6) | on8_x(b7, 7)
}

/// `mk16(f)` from its sixteen lanes: the caller shows `f(j) == bj`.
pub fn mk16_x(b0: bool, b1: bool, b2: bool, b3: bool, b4: bool, b5: bool, b6: bool, b7: bool, b8: bool, b9: bool, b10: bool,
    b11: bool, b12: bool, b13: bool, b14: bool, b15: bool) -> (r: u16)
    ensures r == on16(b0, 0) | on16(b1, 1) | on16(b2, 2) | on16(b3, 3) | on16(b4, 4) | on16(b5, 5) | on16(b6, 6) | on16(b7, 7)
        | on16(b8, 8) | on16(b9, 9) | on16(b10, 10) | on16(b11, 11) | on16(b12, 12) | on16(b13, 13) | on16(b14, 14)
        | on16(b15, 15),
{
    on16_x(b0, 0) | on16_x(b1, 1) | on16_x(b2, 2) | on16_x(b3, 3) | on16_x(b4, 4) | on16_x(b5, 5) | on16_x(b6, 6)
        | on16_x(b7, 7) | on16_x(b8, 8) | on16_x(b9, 9) | on16_x(b10, 10) | on16_x(b11, 11) | on16_x(b12, 12)
        | on16_x(b13, 13) | on16_x(b14, 14) | on16_x(b15, 15)
}

// ---- ranges ----

pub fn full_w_x(w: Width) -> (r: Range)
    requires w != Width::W16,
    ensures r == full_w(w),
{
    Range { lo: 0, hi: wmod_x(w) - 1, lt: None }
}

/// `rng`'s fallback: the whole i128 span.
pub fn whole_x() -> (r: Range)
    ensures r == (Range { lo: i128_min() as i128, hi: i128_max() as i128, lt: None }),
{
    Range { lo: i128::MIN, hi: i128::MAX, lt: None }
}

pub fn num_w_x(w: Width, lo: i128, hi: i128, lt: Option<(Sym, i64)>) -> (r: Range)
    requires w != Width::W16,
    ensures r == num_w(w, lo as int, hi as int, lt), lo <= hi ==> r.lo <= r.hi, 0 <= r.lo, r.hi < two64(),
{
    if 0 <= lo && hi < wmod_x(w) { Range { lo, hi, lt } } else { full_w_x(w) }
}

pub fn lt_add_x(lt: Option<(Sym, i64)>, d: i128) -> (r: Option<(Sym, i64)>)
    ensures r == lt_add(lt, d as int),
{
    match lt {
        Some((s, c)) => match (c as i128).checked_add(d) {
            Some(x) => if i64::MIN as i128 <= x && x <= i64::MAX as i128 { Some((s, x as i64)) } else { None },
            None => None,
        },
        None => None,
    }
}

/// `lt_add(lt, -d)`.
pub fn lt_sub_x(lt: Option<(Sym, i64)>, d: i128) -> (r: Option<(Sym, i64)>)
    ensures r == lt_add(lt, -(d as int)),
{
    match lt {
        Some((s, c)) => match (c as i128).checked_sub(d) {
            Some(x) => if i64::MIN as i128 <= x && x <= i64::MAX as i128 { Some((s, x as i64)) } else { None },
            None => None,
        },
        None => None,
    }
}

pub fn sdelta_x(w: Width, r: Range) -> (d: (i128, i128))
    requires w != Width::W16, -two64() < r.lo <= r.hi < two64(),
    ensures (d.0 as int, d.1 as int) == sdelta(w, r), d.0 <= d.1, -two64() < d.0, d.1 < two64(),
{
    let m = wmod_x(w);
    if r.lo >= half_x(w) && r.hi < m { (r.lo - m, r.hi - m) } else { (r.lo, r.hi) }
}

/// A number range `y`'s delta (`add_range`, `sub_range`).
pub fn delta_x(w: Width, y: Range) -> (d: (i128, i128))
    requires w != Width::W16, -two64() < y.lo <= y.hi < two64(),
    ensures (d.0 as int, d.1 as int) == (if y.lt is None { sdelta(w, y) } else { (y.lo as int, y.hi as int) }), d.0 <= d.1,
        -two64() < d.0, d.1 < two64(),
{
    if y.lt.is_none() { sdelta_x(w, y) } else { (y.lo, y.hi) }
}

/// `win8(lo, hi, lt)` for `lo <= hi` inside `(-2^65, 2^65)`.
pub fn win8_x(lo: i128, hi: i128, lt: Option<(Sym, i64)>) -> (r: Range)
    requires lo <= hi, -2 * two64() < lo, hi < 2 * two64(),
    ensures r == win8(lo as int, hi as int, lt), r.lo <= r.hi, -two64() < r.lo, r.hi < two64(),
{
    proof { reveal(win8); }
    let m: i128 = 0x1_0000_0000_0000_0000;
    let (l, h, t) = if hi >= m { (lo - m, hi - m, None) } else if lo <= -m { (lo + m, hi + m, None) } else { (lo, hi, lt) };
    if -m < l && h < m && h - l < m { Range { lo: l, hi: h, lt: t } } else { full_w_x(Width::W8) }
}

/// `win8u`.
pub fn win8u_x(u: bool, lo: i128, hi: i128, lt: Option<(Sym, i64)>) -> (r: Range)
    requires lo <= hi, -2 * two64() < lo, hi < 2 * two64(),
    ensures r == win8u(u, lo as int, hi as int, lt), r.lo <= r.hi, -two64() < r.lo, r.hi < two64(),
{
    let r = win8_x(lo, hi, lt);
    if u && r.lo < 0 && 0 <= r.hi { full_w_x(Width::W8) } else { r }
}

/// `rng(lo, hi, lt)` for `lo <= hi` given as checked sums: a missing end left i128.
pub fn rng_x(lo: Option<i128>, hi: Option<i128>, lt: Option<(Sym, i64)>, Ghost(l): Ghost<int>, Ghost(h): Ghost<int>) -> (r: Range)
    requires l <= h, lo matches Some(x) ==> x == l, lo is None ==> (l < i128_min() || l > i128_max()),
        hi matches Some(x) ==> x == h, hi is None ==> (h < i128_min() || h > i128_max()),
    ensures r == rng(l, h, lt), r.lo <= r.hi,
{
    match (lo, hi) { (Some(a), Some(b)) => Range { lo: a, hi: b, lt }, _ => whole_x() }
}

/// `add_range` (a pointer `x` or a number, plus a number `y`).
pub fn add_range_x(w: Width, x: Range, y: Range, ptr: bool) -> (r: Range)
    requires w != Width::W16, x.lo <= x.hi, -two64() < y.lo <= y.hi < two64(), !ptr ==> -two64() < x.lo && x.hi < two64(),
    ensures r == add_range(w, x, y, ptr), r.lo <= r.hi, !ptr ==> -two64() < r.lo && r.hi < two64(),
{
    proof { reveal(add_range); }
    let (dl, dh) = delta_x(w, y);
    let lt = if dl == dh && (x.lt.is_some() || !(x.lo == x.hi && y.lt.is_some())) { lt_add_x(x.lt, dl) } else if x.lo == x.hi && y.lt.is_some() { lt_add_x(y.lt, x.lo) } else { None };
    if ptr {
        rng_x(x.lo.checked_add(dl), x.hi.checked_add(dh), lt, Ghost(x.lo + dl), Ghost(x.hi + dh))
    } else if is_w8(w) {
        win8u_x(y.lo == y.hi && 0 <= x.lo, x.lo + dl, x.hi + dh, lt)
    } else if 0 <= x.lo && 0 <= y.lo {
        num_w_x(w, x.lo + dl, x.hi + dh, lt)
    } else {
        full_w_x(w)
    }
}

/// `sub_range` (a pointer `x` or a number, minus a number `y`).
pub fn sub_range_x(w: Width, x: Range, y: Range, ptr: bool) -> (r: Range)
    requires w != Width::W16, x.lo <= x.hi, -two64() < y.lo <= y.hi < two64(), !ptr ==> -two64() < x.lo && x.hi < two64(),
    ensures r == sub_range(w, x, y, ptr), r.lo <= r.hi, !ptr ==> -two64() < r.lo && r.hi < two64(),
{
    proof { reveal(sub_range); }
    let (dl, dh) = delta_x(w, y);
    let lt = lt_sub_x(x.lt, dl);
    if ptr {
        rng_x(x.lo.checked_sub(dh), x.hi.checked_sub(dl), lt, Ghost(x.lo - dh), Ghost(x.hi - dl))
    } else if is_w8(w) {
        win8u_x(y.lo == y.hi && 0 <= x.lo, x.lo - dh, x.hi - dl, lt)
    } else if 0 <= x.lo && 0 <= y.lo {
        num_w_x(w, x.lo - dh, x.hi - dl, lt)
    } else {
        full_w_x(w)
    }
}

// ---- values ----

pub fn cst_x(w: Width, v: i128) -> (r: AbsVal)
    requires w != Width::W16,
    ensures r == cst(w, v as int), vok(r),
{
    AbsVal { sec: 0, kind: Kind::Num, range: num_w_x(w, v, v, None) }
}

pub fn ptr_at_x(r: Region, o: i128) -> (v: AbsVal)
    ensures v == ptr_at(r, o as int), vok(v),
{
    AbsVal { sec: 0, kind: Kind::Ptr(r), range: Range { lo: o, hi: o, lt: None } }
}

pub fn top8_x() -> (v: AbsVal)
    ensures v == top8(), vok(v),
{
    AbsVal { sec: 0xff, kind: Kind::Num, range: full_w_x(Width::W8) }
}

pub fn add_val_x(w: Width, p: AbsVal, q: AbsVal) -> (r: AbsVal)
    requires w != Width::W16, vok(p), vok(q),
    ensures r == add_val(w, p, q), vok(r),
{
    let sec = pfx8_x(p.sec | q.sec) & wmask_x(w);
    match (p.kind, q.kind) {
        (Kind::Ptr(rg), Kind::Num) => if is_w8(w) {
            AbsVal { sec, kind: Kind::Ptr(rg), range: add_range_x(Width::W8, p.range, q.range, true) }
        } else {
            AbsVal { sec, kind: Kind::Num, range: full_w_x(w) }
        },
        (Kind::Num, Kind::Ptr(rg)) => if is_w8(w) {
            AbsVal { sec, kind: Kind::Ptr(rg), range: add_range_x(Width::W8, q.range, p.range, true) }
        } else {
            AbsVal { sec, kind: Kind::Num, range: full_w_x(w) }
        },
        (Kind::Num, Kind::Num) => AbsVal { sec, kind: Kind::Num, range: add_range_x(w, p.range, q.range, false) },
        _ => AbsVal { sec, kind: Kind::Num, range: full_w_x(w) },
    }
}

/// Two pointers into one region: their offset difference, a number.
fn ptr_diff_x(p: AbsVal, q: AbsVal, sec: u8) -> (r: AbsVal)
    requires p.range.lo <= p.range.hi, q.range.lo <= q.range.hi,
    ensures r == num(sec, win8(p.range.lo - q.range.hi, p.range.hi - q.range.lo,
            if exact(q.range) { lt_add(p.range.lt, -q.range.lo) } else { None })), vok(r),
{
    proof { reveal(win8); }
    let lt = if q.range.lo == q.range.hi { lt_sub_x(p.range.lt, q.range.lo) } else { None };
    let range = match (p.range.lo.checked_sub(q.range.hi), p.range.hi.checked_sub(q.range.lo)) {
        (Some(l), Some(h)) => if -2 * 0x1_0000_0000_0000_0000 < l && h < 2 * 0x1_0000_0000_0000_0000 { win8_x(l, h, lt) } else { full_w_x(Width::W8) },
        _ => full_w_x(Width::W8),
    };
    AbsVal { sec, kind: Kind::Num, range }
}

pub fn sub_val_x(w: Width, p: AbsVal, q: AbsVal) -> (r: AbsVal)
    requires w != Width::W16, vok(p), vok(q),
    ensures r == sub_val(w, p, q), vok(r),
{
    let sec = pfx8_x(p.sec | q.sec) & wmask_x(w);
    match (p.kind, q.kind) {
        (Kind::Ptr(rg), Kind::Num) => if is_w8(w) {
            AbsVal { sec, kind: Kind::Ptr(rg), range: sub_range_x(Width::W8, p.range, q.range, true) }
        } else {
            AbsVal { sec, kind: Kind::Num, range: full_w_x(w) }
        },
        (Kind::Ptr(r1), Kind::Ptr(r2)) => if is_w8(w) && crate::taint_ops::eq_region(r1, r2) {
            ptr_diff_x(p, q, sec)
        } else {
            AbsVal { sec, kind: Kind::Num, range: full_w_x(w) }
        },
        (Kind::Num, Kind::Num) => AbsVal { sec, kind: Kind::Num, range: sub_range_x(w, p.range, q.range, false) },
        _ => AbsVal { sec, kind: Kind::Num, range: full_w_x(w) },
    }
}

pub fn scale_val_x(v: AbsVal, s: u8) -> (r: AbsVal)
    requires vok(v),
    ensures r == scale_val(v, s), vok(r),
{
    if s == 1 {
        v
    } else {
        let range = if matches!(v.kind, Kind::Num) {
            proof {
                assert(v.range.hi * (s as int) < two64() * 256) by (nonlinear_arith) requires v.range.hi < two64(), s < 256, 0 <= s;
                assert(v.range.lo * (s as int) > -two64() * 256) by (nonlinear_arith) requires v.range.lo > -two64(), s < 256, 0 <= s;
                assert(v.range.lo * (s as int) <= v.range.hi * (s as int)) by (nonlinear_arith) requires v.range.lo <= v.range.hi, 0 <= s;
            }
            let (l, h) = (v.range.lo * (s as i128), v.range.hi * (s as i128));
            if -2 * 0x1_0000_0000_0000_0000 < l && h < 2 * 0x1_0000_0000_0000_0000 {
                win8_x(l, h, None)
            } else {
                proof { reveal(win8); assert(win8(v.range.lo * s, v.range.hi * s, None) == full_w(Width::W8)); }
                full_w_x(Width::W8)
            }
        } else {
            full_w_x(Width::W8)
        };
        AbsVal { sec: pfx8_x(v.sec), kind: Kind::Num, range }
    }
}

pub fn trunc_x(w: Width, v: AbsVal) -> (r: AbsVal)
    requires w != Width::W16,
    ensures r == trunc(w, v), vok(v) ==> vok(r),
{
    if is_w8(w) {
        v
    } else {
        let range = if matches!(v.kind, Kind::Num) && 0 <= v.range.lo && v.range.hi < wmod_x(w) { v.range } else { full_w_x(w) };
        AbsVal { sec: v.sec & wmask_x(w), kind: Kind::Num, range }
    }
}

pub fn merge_x(w: Width, old: AbsVal, v: AbsVal) -> (r: AbsVal)
    requires w != Width::W16, vok(v),
    ensures r == merge(w, old, v), vok(r),
{
    match w {
        Width::W8 => v,
        Width::W4 => trunc_x(Width::W4, v),
        _ => {
            let m = wmask_x(w);
            let range = if matches!(old.kind, Kind::Num) && 0 <= old.range.lo && old.range.hi < wmod_x(w) {
                trunc_x(w, v).range
            } else {
                full_w_x(Width::W8)
            };
            AbsVal { sec: (old.sec & !m) | (v.sec & m), kind: Kind::Num, range }
        },
    }
}

/// `i mod wmod(w)` (an immediate's `w`-wide reading, `rd`).
pub fn imm_mod_x(i: i64, w: Width) -> (r: i128)
    requires w != Width::W16,
    ensures r == i as int % wmod(w) as int, 0 <= r < wmod(w),
{
    let m = wmod_x(w);
    let x: i128 = if i < 0 { i as i128 + 0x1_0000_0000_0000_0000 } else { i as i128 };
    proof {
        let k: int = match w { Width::W1 => 0x100_0000_0000_0000int, Width::W2 => 0x1_0000_0000_0000int, Width::W4 => 0x1_0000_0000int, _ => 1int };
        assert(k * (m as int) == 0x1_0000_0000_0000_0000int);
        if i < 0 {
            vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(k, i as int, m as int);
        }
    }
    ((x as u128) % (m as u128)) as i128
}

// ---- flags ----

pub fn ft_x(sec: bool) -> (r: FlagT)
    ensures r == ft(sec),
{
    if sec { FlagT::Sec } else { FlagT::Pub }
}

pub fn fl6_x(cf: FlagT, pf: FlagT, af: FlagT, zf: FlagT, sf: FlagT, of: FlagT) -> (r: Vec<FlagT>)
    ensures r@ == fl6(cf, pf, af, zf, sf, of),
{
    let mut r = Vec::new();
    r.push(cf);
    r.push(pf);
    r.push(af);
    r.push(zf);
    r.push(sf);
    r.push(of);
    proof { assert(r@ =~= fl6(cf, pf, af, zf, sf, of)); }
    r
}

pub fn cond_t_x(f: &Vec<FlagT>, c: Cond) -> (r: FlagT)
    requires f@.len() == 6,
    ensures r == cond_t(f@, c),
{
    match c {
        Cond::O | Cond::No => f[5],
        Cond::B | Cond::Ae => f[0],
        Cond::E | Cond::Ne => f[3],
        Cond::Be | Cond::A => crate::taint_ops::join_flag_x(f[0], f[3]),
        Cond::S | Cond::Ns => f[4],
        Cond::P | Cond::Np => f[1],
        Cond::L | Cond::Ge => crate::taint_ops::join_flag_x(f[4], f[5]),
        Cond::Le | Cond::G => crate::taint_ops::join_flag_x(f[3], crate::taint_ops::join_flag_x(f[4], f[5])),
    }
}

/// The `gpr` index of `r` as a `usize`.
pub fn gpr_ix(r: Gpr) -> (k: usize)
    ensures k == gpr_index(r), k < 16,
{
    gi(r) as usize
}

} // verus!
