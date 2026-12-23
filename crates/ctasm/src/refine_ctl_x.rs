//! Exec mirror of `judge_ctl::refine` (a `jcc` edge refined by the flags' recorded comparison), exact (CT-ASM
//! PX-ctl). Refined registers are numbers that `fits` (`vok` under `ranges_ok`), so every end stays in
//! `[-1, 2^64]` and `rng_or`'s bound check always passes.
use crate::isa::*;
use crate::judge_ctl::Rel;
use crate::post_xm::{gpr_x, nvw_x, set_gpr_x};
use crate::post_xv::{imm_mod_x, lt_add_x, wmod_x};
use crate::taint::*;
use crate::taint_ops::{clone_state, eq_gpr, slot_at_x};
#[cfg(verus_keep_ghost)]
use crate::post_xm::lemma_slot_vok;
#[cfg(verus_keep_ghost)]
use crate::judge_ctl::*;
#[cfg(verus_keep_ghost)]
use crate::post_xm::ranges_ok;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
use vstd::prelude::*;

verus! {

/// Both ends of `r` read as 64-bit numbers.
pub open spec fn n64(r: Range) -> bool { 0 <= r.lo < two64() && 0 <= r.hi < two64() }

pub fn rel_of_x(c: Cond, taken: bool) -> (r: Rel)
    ensures r == rel_of(c, taken),
{
    match (c, taken) {
        (Cond::B, true) | (Cond::Ae, false) => Rel::Lt,
        (Cond::Ae, true) | (Cond::B, false) => Rel::Ge,
        (Cond::E, true) | (Cond::Ne, false) => Rel::Eq,
        (Cond::Ne, true) | (Cond::E, false) => Rel::Ne,
        (Cond::Be, true) | (Cond::A, false) => Rel::Le,
        (Cond::A, true) | (Cond::Be, false) => Rel::Gt,
        _ => Rel::No,
    }
}

pub fn fits_x(w: Width, v: AbsVal) -> (r: bool)
    ensures r == fits(w, v),
{
    matches!(v.kind, Kind::Num) && 0 <= v.range.lo && !matches!(w, Width::W16) && (matches!(w, Width::W8) || v.range.hi < wmod_x(w))
}

fn imin_x(x: i128, y: i128) -> (r: i128)
    ensures r == imin(x as int, y as int),
{
    if x < y { x } else { y }
}

fn imax_x(x: i128, y: i128) -> (r: i128)
    ensures r == imax(x as int, y as int),
{
    if x > y { x } else { y }
}

pub fn cut_imm_x(r: Range, rel: Rel, k: i128) -> (res: Range)
    requires n64(r), 0 <= k < two64(),
    ensures res == cut_imm(r, rel, k as int), -1 <= res.lo <= two64() && -1 <= res.hi <= two64(),
{
    match rel {
        Rel::Lt => Range { lo: r.lo, hi: imin_x(r.hi, k - 1), lt: r.lt },
        Rel::Le => Range { lo: r.lo, hi: imin_x(r.hi, k), lt: r.lt },
        Rel::Gt => Range { lo: imax_x(r.lo, k + 1), hi: r.hi, lt: r.lt },
        Rel::Ge => Range { lo: imax_x(r.lo, k), hi: r.hi, lt: r.lt },
        Rel::Eq => Range { lo: imax_x(r.lo, k), hi: imin_x(r.hi, k), lt: r.lt },
        Rel::Ne => if r.lo == k {
            Range { lo: k + 1, hi: r.hi, lt: r.lt }
        } else if r.hi == k {
            Range { lo: r.lo, hi: k - 1, lt: r.lt }
        } else {
            r
        },
        Rel::No => r,
    }
}

pub fn below_x(x: Range, y: Range, strict: bool) -> (r: Range)
    requires n64(x), n64(y),
    ensures r == below(x, y, strict),
{
    let d: i128 = if strict { 1 } else { 0 };
    let lt = if y.lt.is_some() { lt_add_x(y.lt, -d) } else { x.lt };
    Range { lo: x.lo, hi: imin_x(x.hi, y.hi - d), lt }
}

pub fn above_x(y: Range, x: Range, strict: bool) -> (r: Range)
    requires n64(x), n64(y),
    ensures r == above(y, x, strict), !strict ==> n64(r),
{
    Range { lo: imax_x(y.lo, x.lo + if strict { 1 } else { 0 }), hi: y.hi, lt: y.lt }
}

fn ne_pt_x(x: Range, y: Range) -> (r: Range)
    requires n64(x), n64(y),
    ensures r == ne_pt(x, y), -1 <= r.lo <= two64() && -1 <= r.hi <= two64(),
{
    if y.lo == y.hi { cut_imm_x(x, Rel::Ne, y.lo) } else { x }
}

pub fn cut2_x(x: Range, y: Range, rel: Rel) -> (r: (Range, Range))
    requires n64(x), n64(y),
    ensures r == cut2(x, y, rel),
        -1 <= r.0.lo <= two64() && -1 <= r.0.hi <= two64() && -1 <= r.1.lo <= two64() && -1 <= r.1.hi <= two64(),
{
    match rel {
        Rel::Lt => (below_x(x, y, true), above_x(y, x, true)),
        Rel::Le => (below_x(x, y, false), above_x(y, x, false)),
        Rel::Gt => (above_x(x, y, true), below_x(y, x, true)),
        Rel::Ge => (above_x(x, y, false), below_x(y, x, false)),
        Rel::Eq => (below_x(above_x(x, y, false), y, false), below_x(above_x(y, x, false), x, false)),
        Rel::Ne => (ne_pt_x(x, y), ne_pt_x(y, x)),
        Rel::No => (x, y),
    }
}

/// `len_iv`.
fn len_iv_x(l: (i128, i128), o: Range, x: Range, q: i128) -> (r: (i128, i128))
    requires -0x1_0000_0000_0000_0000 < o.lo, o.lo <= o.hi, o.hi < 0x1_0000_0000_0000_0000, -1 <= q <= 1,
        -0x1_0000_0000_0000_0000 <= x.lo <= 0x1_0000_0000_0000_0000, -0x1_0000_0000_0000_0000 <= x.hi <= 0x1_0000_0000_0000_0000,
    ensures r.0 as int == len_iv(l, o, x, q as int).0, r.1 as int == len_iv(l, o, x, q as int).1,
{
    let qm: i128 = if q == -1 { -0x1_0000_0000_0000_0000 } else if q == 0 { 0 } else { 0x1_0000_0000_0000_0000 };
    assert(qm as int == q as int * two64());
    let a = x.lo - o.hi + qm;
    let b = x.hi - o.lo + qm;
    (imax_x(l.0, a), imin_x(l.1, b))
}

/// `len_cut`.
fn len_cut_x(l: (i128, i128), o: Range, x: Range) -> (r: (i128, i128))
    requires -0x1_0000_0000_0000_0000 <= x.lo <= 0x1_0000_0000_0000_0000, -0x1_0000_0000_0000_0000 <= x.hi <= 0x1_0000_0000_0000_0000,
    ensures r == len_cut(l, o, x),
{
    if !(-0x1_0000_0000_0000_0000 < o.lo && o.lo <= o.hi && o.hi < 0x1_0000_0000_0000_0000) {
        return l;
    }
    let (a0, b0) = len_iv_x(l, o, x, -1);
    let (a1, b1) = len_iv_x(l, o, x, 0);
    let (a2, b2) = len_iv_x(l, o, x, 1);
    if a0 > b0 && a1 > b1 && a2 > b2 {
        return l;
    }
    (if a0 <= b0 { a0 } else if a1 <= b1 { a1 } else { a2 }, if a2 <= b2 { b2 } else if a1 <= b1 { b1 } else { b0 })
}

/// `put`.
fn put_x(b: &mut AbsState, r: Gpr, rg: Range)
    requires wf(old(b)@), -0x1_0000_0000_0000_0000 <= rg.lo <= 0x1_0000_0000_0000_0000,
        -0x1_0000_0000_0000_0000 <= rg.hi <= 0x1_0000_0000_0000_0000,
    ensures final(b)@ == put(old(b)@, r, rg), wf(final(b)@),
{
    let v = gpr_x(b, r);
    match v.kind {
        Kind::Ptr(Region::Len(k)) => {
            set_gpr_x(b, r, AbsVal { sec: v.sec, kind: Kind::Num, range: rg });
            if k < b.lens.len() as u64 {
                let c = len_cut_x(b.lens[k as usize], v.range, rg);
                b.lens.set(k as usize, c);
            }
            proof { assert(b@ =~= put(old(b)@, r, rg)); }
        },
        _ => set_gpr_x(b, r, AbsVal { range: rg, ..v }),
    }
}

/// `putk`.
fn putk_x(b: &mut AbsState, x: Gpr, u: Range, c: Range)
    requires wf(old(b)@), -0x1_0000_0000_0000_0000 <= c.lo <= 0x1_0000_0000_0000_0000,
        -0x1_0000_0000_0000_0000 <= c.hi <= 0x1_0000_0000_0000_0000,
    ensures final(b)@ == putk(old(b)@, x, u, c), wf(final(b)@),
{
    let v = gpr_x(b, x);
    if matches!(v.kind, Kind::Num) && v.range.lo < 0 && c.lo == u.lo && c.hi == u.hi { return; }
    put_x(b, x, c);
}

/// `refine_imm`.
fn refine_imm_x(a: &AbsState, w: Width, x: Gpr, k: i64, rel: Rel) -> (r: AbsState)
    requires wf(a@), ranges_ok(a@),
    ensures r@ == refine_imm(a@, w, x, k, rel), wf(r@),
{
    proof { reveal(refine_imm); }
    let mut b = clone_state(a);
    let vx = nvw_x(&a.lens, gpr_x(a, x), w);
    if fits_x(w, vx) {
        let c = cut_imm_x(vx.range, rel, imm_mod_x(k, w));
        putk_x(&mut b, x, vx.range, c);
    }
    b
}

/// `refine_reg`.
fn refine_reg_x(a: &AbsState, w: Width, x: Gpr, y: Gpr, rel: Rel) -> (r: AbsState)
    requires wf(a@), ranges_ok(a@),
    ensures r@ == refine_reg(a@, w, x, y, rel), wf(r@),
{
    proof { reveal(refine_reg); }
    let mut b = clone_state(a);
    let vx = nvw_x(&a.lens, gpr_x(a, x), w);
    let vy = nvw_x(&a.lens, gpr_x(a, y), w);
    if fits_x(w, vx) && fits_x(w, vy) && !eq_gpr(x, y) {
        let (rx, ry) = cut2_x(vx.range, vy.range, rel);
        putk_x(&mut b, x, vx.range, rx);
        putk_x(&mut b, y, vy.range, ry);
    }
    b
}

/// `refine_test`.
fn refine_test_x(a: &AbsState, w: Width, x: Gpr, rel: Rel) -> (r: AbsState)
    requires wf(a@), ranges_ok(a@),
    ensures r@ == refine_test(a@, w, x, rel), wf(r@),
{
    proof { reveal(refine_test); }
    let mut b = clone_state(a);
    let vx = nvw_x(&a.lens, gpr_x(a, x), w);
    if fits_x(w, vx) {
        match rel {
            Rel::Eq => put_x(&mut b, x, cut_imm_x(vx.range, Rel::Eq, 0)),
            Rel::Ne => put_x(&mut b, x, cut_imm_x(vx.range, Rel::Ge, 1)),
            _ => {},
        }
    }
    b
}

/// `refine_slot`.
fn refine_slot_x(a: &AbsState, x: Gpr, o: i128, swap: bool, rel: Rel) -> (r: AbsState)
    requires wf(a@), ranges_ok(a@),
    ensures r@ == refine_slot(a@, x, o, swap, rel), wf(r@),
{
    proof { reveal(refine_slot); }
    let mut b = clone_state(a);
    if let Some(v) = slot_at_x(&a.stk, o) {
        proof { lemma_slot_vok(a@.stk, o as int); }
        let vx = nvw_x(&a.lens, gpr_x(a, x), Width::W8);
        let vy = nvw_x(&a.lens, v, Width::W8);
        if fits_x(Width::W8, vx) && fits_x(Width::W8, vy) {
            let rg = if swap { cut2_x(vy.range, vx.range, rel).1 } else { cut2_x(vx.range, vy.range, rel).0 };
            putk_x(&mut b, x, vx.range, rg);
        }
    }
    b
}

/// `refine_simm`.
fn refine_simm_x(a: &AbsState, o: i128, k: i64, rel: Rel) -> (r: AbsState)
    requires wf(a@), ranges_ok(a@),
    ensures r@ == refine_simm(a@, o, k, rel), wf(r@),
{
    proof { reveal(refine_simm); }
    let mut b = clone_state(a);
    if let Some(v) = slot_at_x(&a.stk, o) {
        proof { lemma_slot_vok(a@.stk, o as int); }
        if let Kind::Ptr(Region::Len(j)) = v.kind {
            let vy = nvw_x(&a.lens, v, Width::W8);
            if j < a.lens.len() as u64 && fits_x(Width::W8, vy) {
                let rg = cut_imm_x(vy.range, rel, imm_mod_x(k, Width::W8));
                let c = len_cut_x(b.lens[j as usize], v.range, rg);
                b.lens.set(j as usize, c);
                proof { assert(b@ =~= refine_simm(a@, o, k, rel)); }
            }
        }
    }
    b
}

/// `refine`, exactly.
pub fn refine_x(a: &AbsState, c: Cond, taken: bool) -> (r: AbsState)
    requires wf(a@), ranges_ok(a@),
    ensures r@ == refine(a@, c, taken), wf(r@),
{
    let rel = rel_of_x(c, taken);
    match a.cmp {
        Some(CmpFact::Cmp { w, a: x, b: Opnd::Imm(k) }) => refine_imm_x(a, w, x, k, rel),
        Some(CmpFact::Cmp { w, a: x, b: Opnd::Reg(y) }) => refine_reg_x(a, w, x, y, rel),
        Some(CmpFact::Test { w, a: x }) | Some(CmpFact::Res { w, a: x }) => refine_test_x(a, w, x, rel),
        Some(CmpFact::Slot { a: x, o, swap }) => refine_slot_x(a, x, o, swap, rel),
        Some(CmpFact::Car { a: x, .. }) => refine_test_x(a, Width::W8, x, rel),
        Some(CmpFact::SlotImm { o, k }) => refine_simm_x(a, o, k, rel),
        _ => clone_state(a),
    }
}

} // verus!
