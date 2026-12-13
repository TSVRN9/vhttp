//! B3c: a branch's refinement is sound (`judge_ctl::refine`): the flags of the recorded comparison and the edge taken
//! give the compared registers' order, and each cut range still holds the register's value.
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_ctl::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::*;
#[cfg(verus_keep_ghost)]
use crate::seed_wit::lemma_gpr_of;
#[cfg(verus_keep_ghost)]
use crate::sem::{Flags, MState};
#[cfg(verus_keep_ghost)]
use crate::sem_core::{cond, wmod};
#[cfg(verus_keep_ghost)]
use crate::sound::{agree, cmp_ok, desc, lanes_eq, lt_ok, val_ok, Frame};
#[cfg(verus_keep_ghost)]
use crate::sound_ctl::{but_gpr_ctl, lemma_agree_gpr_ctl, lemma_desc_gpr_ctl};
#[cfg(verus_keep_ghost)]
use crate::sound_val::lemma_lt_add;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
use vstd::prelude::*;

verus! {

/// `x rel y` holds.
pub open spec fn holds_ctl(r: Rel, x: int, y: int) -> bool {
    match r {
        Rel::Lt => x < y,
        Rel::Le => x <= y,
        Rel::Gt => x > y,
        Rel::Ge => x >= y,
        Rel::Eq => x == y,
        Rel::Ne => x != y,
        Rel::No => true,
    }
}

/// `x` lies in `r`, its bound included.
pub open spec fn in_rng_ctl(f: Frame, r: Range, x: int) -> bool { r.lo <= x <= r.hi && lt_ok(f, r.lt, x) }

/// `cmp x, y`'s flags and the edge taken give `x rel_of(c, taken) y`.
pub proof fn lemma_rel_cmp_ctl(fl: Flags, c: Cond, taken: bool, x: int, y: int)
    requires fl.cf == Some(x < y), fl.zf == Some(x == y), cond(c, fl) == Some(taken),
    ensures holds_ctl(rel_of(c, taken), x, y),
{
}

/// `test x, x`'s ZF and the edge taken: `E` says `x == 0`, `Ne` says `x != 0`.
pub proof fn lemma_rel_test_ctl(fl: Flags, c: Cond, taken: bool, x: int)
    requires fl.zf == Some(x == 0), cond(c, fl) == Some(taken),
    ensures rel_of(c, taken) is Eq ==> x == 0, rel_of(c, taken) is Ne ==> x != 0,
{
}

pub proof fn lemma_cut_imm_ctl(f: Frame, r: Range, rel: Rel, k: int, x: int)
    requires in_rng_ctl(f, r, x), holds_ctl(rel, x, k),
    ensures in_rng_ctl(f, cut_imm(r, rel, k), x),
{
}

/// A bound `lt` holds below a value it holds of.
pub proof fn lemma_lt_mono_ctl(f: Frame, lt: Option<(Sym, i64)>, x: int, y: int)
    requires lt_ok(f, lt, y), x <= y,
    ensures lt_ok(f, lt, x),
{
}

pub proof fn lemma_below_ctl(f: Frame, rx: Range, ry: Range, strict: bool, x: int, y: int)
    requires in_rng_ctl(f, rx, x), in_rng_ctl(f, ry, y), if strict { x < y } else { x <= y },
    ensures in_rng_ctl(f, below(rx, ry, strict), x),
{
    let d: int = if strict { 1 } else { 0 };
    if ry.lt is Some {
        lemma_lt_add(f, ry.lt, y, -d);
        lemma_lt_mono_ctl(f, lt_add(ry.lt, -d), x, y - d);
    }
}

pub proof fn lemma_above_ctl(f: Frame, ry: Range, rx: Range, strict: bool, y: int, x: int)
    requires in_rng_ctl(f, ry, y), in_rng_ctl(f, rx, x), if strict { x < y } else { x <= y },
    ensures in_rng_ctl(f, above(ry, rx, strict), y),
{
}

pub proof fn lemma_cut2_ctl(f: Frame, rx: Range, ry: Range, rel: Rel, x: int, y: int)
    requires in_rng_ctl(f, rx, x), in_rng_ctl(f, ry, y), holds_ctl(rel, x, y),
    ensures in_rng_ctl(f, cut2(rx, ry, rel).0, x), in_rng_ctl(f, cut2(rx, ry, rel).1, y),
{
    match rel {
        Rel::Lt => { lemma_below_ctl(f, rx, ry, true, x, y); lemma_above_ctl(f, ry, rx, true, y, x); },
        Rel::Le => { lemma_below_ctl(f, rx, ry, false, x, y); lemma_above_ctl(f, ry, rx, false, y, x); },
        Rel::Gt => { lemma_above_ctl(f, rx, ry, true, x, y); lemma_below_ctl(f, ry, rx, true, y, x); },
        Rel::Ge => { lemma_above_ctl(f, rx, ry, false, x, y); lemma_below_ctl(f, ry, rx, false, y, x); },
        Rel::Eq => {
            lemma_above_ctl(f, rx, ry, false, x, y);
            lemma_below_ctl(f, above(rx, ry, false), ry, false, x, y);
            lemma_above_ctl(f, ry, rx, false, y, x);
            lemma_below_ctl(f, above(ry, rx, false), rx, false, y, x);
        },
        _ => {},
    }
}

/// A number register `fits` a width: its `w`-wide reading is its value.
pub proof fn lemma_fits_ctl(f: Frame, w: Width, v: AbsVal, x: u64)
    requires fits(w, v), val_ok(f, v, x),
    ensures x as int % wmod(w) as int == x, in_rng_ctl(f, v.range, x as int),
{
    vstd::arithmetic::div_mod::lemma_small_mod(x as nat, wmod(w));
}

/// The refined register claims describe the same registers.
#[verifier::spinoff_prover]
pub proof fn lemma_refine_vals_ctl(f: Frame, a: AbsSt, s: MState, c: Cond, taken: bool)
    requires wf(a), s.gpr.len() == 16, forall|k: int| 0 <= k < 16 ==> val_ok(f, #[trigger] a.gpr[k], s.gpr[k]),
        cmp_ok(a.cmp, s), cond(c, s.flags) == Some(taken),
    ensures
        refine(a, c, taken) == (AbsSt { gpr: refine(a, c, taken).gpr, ..a }), refine(a, c, taken).gpr.len() == 16,
        forall|k: int| 0 <= k < 16 ==> val_ok(f, #[trigger] refine(a, c, taken).gpr[k], s.gpr[k])
            && refine(a, c, taken).gpr[k].sec == a.gpr[k].sec,
{
    let rel = rel_of(c, taken);
    match a.cmp {
        Some(CmpFact::Cmp { w, a: x, b: Opnd::Imm(k) }) => if fits(w, gpr(a, x)) {
            lemma_gpr_of(x);
            let ix = gpr_index(x) as int;
            lemma_fits_ctl(f, w, a.gpr[ix], s.gpr[ix]);
            let kk = k as int % wmod(w) as int;
            lemma_rel_cmp_ctl(s.flags, c, taken, s.gpr[ix] as int, kk);
            lemma_cut_imm_ctl(f, a.gpr[ix].range, rel, kk, s.gpr[ix] as int);
        },
        Some(CmpFact::Cmp { w, a: x, b: Opnd::Reg(y) }) => if fits(w, gpr(a, x)) && fits(w, gpr(a, y)) && x != y {
            lemma_gpr_of(x);
            lemma_gpr_of(y);
            let ix = gpr_index(x) as int;
            let iy = gpr_index(y) as int;
            lemma_fits_ctl(f, w, a.gpr[ix], s.gpr[ix]);
            lemma_fits_ctl(f, w, a.gpr[iy], s.gpr[iy]);
            lemma_rel_cmp_ctl(s.flags, c, taken, s.gpr[ix] as int, s.gpr[iy] as int);
            lemma_cut2_ctl(f, a.gpr[ix].range, a.gpr[iy].range, rel, s.gpr[ix] as int, s.gpr[iy] as int);
        },
        Some(CmpFact::Test { w, a: x }) => if fits(w, gpr(a, x)) {
            lemma_gpr_of(x);
            let ix = gpr_index(x) as int;
            lemma_fits_ctl(f, w, a.gpr[ix], s.gpr[ix]);
            lemma_rel_test_ctl(s.flags, c, taken, s.gpr[ix] as int);
            if rel is Eq {
                lemma_cut_imm_ctl(f, a.gpr[ix].range, Rel::Eq, 0, s.gpr[ix] as int);
            } else if rel is Ne {
                lemma_cut_imm_ctl(f, a.gpr[ix].range, Rel::Ge, 1, s.gpr[ix] as int);
            }
        },
        _ => {},
    }
}

/// A branch's refinement describes the state on the edge taken.
pub proof fn lemma_refine_desc_ctl(e: Env, f: Frame, a: AbsSt, s: MState, c: Cond, taken: bool)
    requires desc(e, f, a, s), cond(c, s.flags) == Some(taken),
    ensures desc(e, f, refine(a, c, taken), s),
{
    lemma_refine_vals_ctl(f, a, s, c, taken);
    let r = refine(a, c, taken);
    lemma_desc_gpr_ctl(e, f, a, r.gpr, s, s);
}

/// It keeps every claim's public lanes, so two runs stay related.
pub proof fn lemma_refine_agree_ctl(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, c: Cond, taken: bool)
    requires desc(e, f, a, s1), agree(e, f, a, s1, s2), but_gpr_ctl(s2, s2), cond(c, s1.flags) == Some(taken),
    ensures agree(e, f, refine(a, c, taken), s1, s2),
{
    lemma_refine_vals_ctl(f, a, s1, c, taken);
    let r = refine(a, c, taken);
    assert forall|k: int| 0 <= k < 16 implies lanes_eq((#[trigger] r.gpr[k]).sec, s1.gpr[k], s2.gpr[k]) by {
        assert(lanes_eq(a.gpr[k].sec, s1.gpr[k], s2.gpr[k]));
    }
    lemma_agree_gpr_ctl(e, f, a, r.gpr, s1, s2, s1, s2);
}

} // verus!
