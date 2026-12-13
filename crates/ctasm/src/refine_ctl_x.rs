//! Exec mirror of `judge_ctl::refine` (a `jcc` edge refined by the flags' recorded comparison), exact (CT-ASM
//! PX-ctl). Refined registers are numbers that `fits` (`vok` under `ranges_ok`), so every end stays in
//! `[-1, 2^64]` and `rng_or`'s bound check always passes.
use crate::isa::*;
use crate::judge_ctl::Rel;
use crate::post_xm::{gpr_x, set_gpr_x};
use crate::post_xv::{imm_mod_x, lt_add_x, wmod_x};
use crate::taint::*;
use crate::taint_ops::{clone_state, eq_gpr};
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
    matches!(v.kind, Kind::Num) && !matches!(w, Width::W16) && (matches!(w, Width::W8) || v.range.hi < wmod_x(w))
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
    ensures res == cut_imm(r, rel, k as int),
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

pub fn cut2_x(x: Range, y: Range, rel: Rel) -> (r: (Range, Range))
    requires n64(x), n64(y),
    ensures r == cut2(x, y, rel),
{
    match rel {
        Rel::Lt => (below_x(x, y, true), above_x(y, x, true)),
        Rel::Le => (below_x(x, y, false), above_x(y, x, false)),
        Rel::Gt => (above_x(x, y, true), below_x(y, x, true)),
        Rel::Ge => (above_x(x, y, false), below_x(y, x, false)),
        Rel::Eq => (below_x(above_x(x, y, false), y, false), below_x(above_x(y, x, false), x, false)),
        _ => (x, y),
    }
}

/// `refine`, exactly.
pub fn refine_x(a: &AbsState, c: Cond, taken: bool) -> (r: AbsState)
    requires wf(a@), ranges_ok(a@),
    ensures r@ == refine(a@, c, taken),
{
    let rel = rel_of_x(c, taken);
    let mut b = clone_state(a);
    match a.cmp {
        Some(CmpFact::Cmp { w, a: x, b: Opnd::Imm(k) }) => {
            let vx = gpr_x(a, x);
            if fits_x(w, vx) {
                let rx = cut_imm_x(vx.range, rel, imm_mod_x(k, w));
                set_gpr_x(&mut b, x, AbsVal { range: rx, ..vx });
            }
        },
        Some(CmpFact::Cmp { w, a: x, b: Opnd::Reg(y) }) => {
            let vx = gpr_x(a, x);
            let vy = gpr_x(a, y);
            if fits_x(w, vx) && fits_x(w, vy) && !eq_gpr(x, y) {
                let (rx, ry) = cut2_x(vx.range, vy.range, rel);
                set_gpr_x(&mut b, x, AbsVal { range: rx, ..vx });
                set_gpr_x(&mut b, y, AbsVal { range: ry, ..vy });
            }
        },
        Some(CmpFact::Test { w, a: x }) => {
            let vx = gpr_x(a, x);
            if fits_x(w, vx) {
                match rel {
                    Rel::Eq => set_gpr_x(&mut b, x, AbsVal { range: cut_imm_x(vx.range, Rel::Eq, 0), ..vx }),
                    Rel::Ne => set_gpr_x(&mut b, x, AbsVal { range: cut_imm_x(vx.range, Rel::Ge, 1), ..vx }),
                    _ => {},
                }
            }
        },
        _ => {},
    }
    b
}

} // verus!
