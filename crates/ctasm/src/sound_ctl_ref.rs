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
use crate::sound::{addr, agree, cmp_ok, desc, lanes_eq, lemma_agree_lens, lemma_desc_lens, lens_ok, lemma_mem_st, lt_ok, ptr_off, slot_cmp, slot_ok, val_ok, Frame};
#[cfg(verus_keep_ghost)]
use crate::seed::read64;
#[cfg(verus_keep_ghost)]
use crate::sound_rd::lemma_slot_at;
#[cfg(verus_keep_ghost)]
use crate::sound_ctl::{but_gpr_ctl, lemma_agree_gpr_ctl, lemma_desc_gpr_ctl};
#[cfg(verus_keep_ghost)]
use crate::sound_val::{lemma_lt_add, lemma_nvw};
#[cfg(verus_keep_ghost)]
use crate::sem_core::wrap;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::two64;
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
        Rel::Ne => {
            if ry.lo == ry.hi { lemma_cut_imm_ctl(f, rx, Rel::Ne, ry.lo as int, x); }
            if rx.lo == rx.hi { lemma_cut_imm_ctl(f, ry, Rel::Ne, rx.lo as int, y); }
        },
        Rel::No => {},
    }
}

/// A number register `fits` a width: its `w`-wide reading is its value.
pub proof fn lemma_fits_ctl(f: Frame, w: Width, v: AbsVal, x: u64)
    requires fits(w, v), val_ok(f, v, x),
    ensures x as int % wmod(w) as int == x, in_rng_ctl(f, v.range, x as int),
{
    vstd::arithmetic::div_mod::lemma_small_mod(x as nat, wmod(w));
}

/// What a refinement keeps: every claim but the registers' and the length ranges, each register's lanes, and the
/// truth in `s` of the registers' claims and the length ranges.
pub open spec fn ref_ok_ctl(f: Frame, a: AbsSt, b: AbsSt, s: MState) -> bool {
    &&& b == (AbsSt { gpr: b.gpr, lens: b.lens, ..a }) && b.gpr.len() == 16 && lens_ok(f, b.lens)
    &&& forall|k: int| 0 <= k < 16 ==> val_ok(f, #[trigger] b.gpr[k], s.gpr[k]) && b.gpr[k].sec == a.gpr[k].sec
}

/// A length cut keeps the length: `len` lies in `l`, and `x = len + d (mod 2^64)` for a `d` in `o` and an `x` in `x`.
/// `len + d - x` is `q 2^64` for one `q` in `-1..=1`, so `len` is in window `q`, inside the hull of those that meet `l`.
#[verifier::spinoff_prover]
pub proof fn lemma_len_cut(l: (i128, i128), o: Range, x: Range, len: int, d: int, xv: int)
    requires l.0 <= len <= l.1, 0 <= len < two64(), o.lo <= d <= o.hi, x.lo <= xv <= x.hi, xv == wrap(len + d) as int,
    ensures len_cut(l, o, x).0 <= len <= len_cut(l, o, x).1,
{
    if -two64() < o.lo && o.hi < two64() {
        let m = 0x1_0000_0000_0000_0000int;
        let z = len + d;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(z, m);
        let q = z / m;
        assert(z == m * q + xv);
        assert(-1 <= q <= 1) by (nonlinear_arith)
            requires z == m * q + xv, 0 <= xv < m, -m < z < 2 * m, m == 0x1_0000_0000_0000_0000int;
        let (a, b) = len_iv(l, o, x, q);
        assert(a <= len <= b);
    }
}

/// `put` keeps the truth: the register's value lies in `rg`, so the number claim holds; a length-relative value
/// also cuts its view's length range around the length (`lemma_len_cut`).
#[verifier::spinoff_prover]
pub proof fn lemma_put_ok(f: Frame, a0: AbsSt, a: AbsSt, s: MState, r: Gpr, rg: Range)
    requires
        ref_ok_ctl(f, a0, a, s), wf(a), s.gpr.len() == 16, gpr(a, r).kind is Num || is_len(gpr(a, r)),
        in_rng_ctl(f, rg, s.gpr[gpr_index(r) as int] as int),
    ensures ref_ok_ctl(f, a0, put(a, r, rg), s),
{
    lemma_gpr_of(r);
    let i = gpr_index(r) as int;
    let v = a.gpr[i];
    let b = put(a, r, rg);
    let xv = s.gpr[i];
    if let Kind::Ptr(Region::Len(k)) = v.kind {
        if k < a.lens.len() {
            reveal(lens_ok);
            assert(val_ok(f, v, xv));
            let d = choose|o: int| #[trigger] ptr_off(f, Region::Len(k), o, xv) && v.range.lo <= o <= v.range.hi
                && lt_ok(f, v.range.lt, o);
            let len = f.views[k as int].1 as int;
            lemma_len_cut(a.lens[k as int], v.range, rg, len, d, xv as int);
            assert(lens_ok(f, b.lens));
        }
    }
    assert(b.gpr[i].kind is Num && b.gpr[i].range == rg && b.gpr[i].sec == v.sec);
    crate::sound_lane::lemma_wrap_id(xv as int);
    crate::sound_val::lemma_win_in(f, b.gpr[i], xv, xv as int);
    assert forall|j: int| 0 <= j < 16 implies val_ok(f, #[trigger] b.gpr[j], s.gpr[j]) && b.gpr[j].sec == a0.gpr[j].sec by {
        if j != i {
            assert(b.gpr[j] == a.gpr[j]);
        }
    }
}

/// `putk` keeps the truth: it is `put`, or leaves the state.
pub proof fn lemma_putk_ok(f: Frame, a0: AbsSt, a: AbsSt, s: MState, r: Gpr, u: Range, rg: Range)
    requires
        ref_ok_ctl(f, a0, a, s), wf(a), s.gpr.len() == 16, gpr(a, r).kind is Num || is_len(gpr(a, r)),
        in_rng_ctl(f, rg, s.gpr[gpr_index(r) as int] as int),
    ensures ref_ok_ctl(f, a0, putk(a, r, u, rg), s), wf(putk(a, r, u, rg)),
        forall|y: Gpr| y != r ==> gpr(putk(a, r, u, rg), y) == gpr(a, y),
{
    lemma_put_ok(f, a0, a, s, r, rg);
    lemma_gpr_of(r);
    assert forall|y: Gpr| y != r implies gpr(putk(a, r, u, rg), y) == gpr(a, y) by { lemma_gpr_of(y); }
}

/// `refine` after `cmp x, k`.
pub proof fn lemma_refine_imm_ctl(e: Env, f: Frame, a: AbsSt, s: MState, c: Cond, taken: bool, w: Width, x: Gpr, k: i64)
    requires
        wf(a), s.gpr.len() == 16, ref_ok_ctl(f, a, a, s), a.cmp == Some(CmpFact::Cmp { w, a: x, b: Opnd::Imm(k) }),
        cmp_ok(e, f, a.cmp, s), cond(c, s.flags) == Some(taken),
    ensures ref_ok_ctl(f, a, refine_imm(a, w, x, k, rel_of(c, taken)), s),
{
    reveal(refine_imm);
    let rel = rel_of(c, taken);
    lemma_gpr_of(x);
    let ix = gpr_index(x) as int;
    let vx = nvw(a.lens, gpr(a, x), w);
    if fits(w, vx) {
        lemma_nvw(f, a.lens, a.gpr[ix], s.gpr[ix], w);
        lemma_fits_ctl(f, w, vx, s.gpr[ix]);
        let kk = k as int % wmod(w) as int;
        lemma_rel_cmp_ctl(s.flags, c, taken, s.gpr[ix] as int, kk);
        lemma_cut_imm_ctl(f, vx.range, rel, kk, s.gpr[ix] as int);
        lemma_putk_ok(f, a, a, s, x, vx.range, cut_imm(vx.range, rel, kk));
    }
}

/// `refine` after `cmp x, y`.
pub proof fn lemma_refine_reg_ctl(e: Env, f: Frame, a: AbsSt, s: MState, c: Cond, taken: bool, w: Width, x: Gpr, y: Gpr)
    requires
        wf(a), s.gpr.len() == 16, ref_ok_ctl(f, a, a, s), a.cmp == Some(CmpFact::Cmp { w, a: x, b: Opnd::Reg(y) }),
        cmp_ok(e, f, a.cmp, s), cond(c, s.flags) == Some(taken),
    ensures ref_ok_ctl(f, a, refine_reg(a, w, x, y, rel_of(c, taken)), s),
{
    reveal(refine_reg);
    let rel = rel_of(c, taken);
    lemma_gpr_of(x);
    lemma_gpr_of(y);
    let ix = gpr_index(x) as int;
    let iy = gpr_index(y) as int;
    let (vx, vy) = (nvw(a.lens, gpr(a, x), w), nvw(a.lens, gpr(a, y), w));
    if fits(w, vx) && fits(w, vy) && x != y {
        lemma_nvw(f, a.lens, a.gpr[ix], s.gpr[ix], w);
        lemma_nvw(f, a.lens, a.gpr[iy], s.gpr[iy], w);
        lemma_fits_ctl(f, w, vx, s.gpr[ix]);
        lemma_fits_ctl(f, w, vy, s.gpr[iy]);
        lemma_rel_cmp_ctl(s.flags, c, taken, s.gpr[ix] as int, s.gpr[iy] as int);
        lemma_cut2_ctl(f, vx.range, vy.range, rel, s.gpr[ix] as int, s.gpr[iy] as int);
        let (rx, ry) = cut2(vx.range, vy.range, rel);
        lemma_putk_ok(f, a, a, s, x, vx.range, rx);
        let a1 = putk(a, x, vx.range, rx);
        assert(gpr(a1, y) == gpr(a, y));
        lemma_putk_ok(f, a, a1, s, y, vy.range, ry);
    }
}

/// `refine` after `test x, x`.
pub proof fn lemma_refine_test_ctl(e: Env, f: Frame, a: AbsSt, s: MState, c: Cond, taken: bool, w: Width, x: Gpr)
    requires
        wf(a), s.gpr.len() == 16, ref_ok_ctl(f, a, a, s), a.cmp == Some(CmpFact::Test { w, a: x }) || a.cmp == Some(CmpFact::Res { w, a: x })
            || (w == Width::W8 && a.cmp is Some && a.cmp->Some_0 is Car && a.cmp->Some_0->Car_a == x),
        cmp_ok(e, f, a.cmp, s), cond(c, s.flags) == Some(taken),
    ensures ref_ok_ctl(f, a, refine_test(a, w, x, rel_of(c, taken)), s),
{
    lemma_gpr_of(x);
    assert(s.flags.zf == Some(s.gpr[gpr_index(x) as int] as int % wmod(w) as int == 0)) by { reveal(crate::sound::car_ok); }
    reveal(refine_test);
    let rel = rel_of(c, taken);
    lemma_gpr_of(x);
    let ix = gpr_index(x) as int;
    let vx = nvw(a.lens, gpr(a, x), w);
    if fits(w, vx) {
        lemma_nvw(f, a.lens, a.gpr[ix], s.gpr[ix], w);
        lemma_fits_ctl(f, w, vx, s.gpr[ix]);
        lemma_rel_test_ctl(s.flags, c, taken, s.gpr[ix] as int);
        if rel is Eq {
            lemma_cut_imm_ctl(f, vx.range, Rel::Eq, 0, s.gpr[ix] as int);
            lemma_put_ok(f, a, a, s, x, cut_imm(vx.range, Rel::Eq, 0));
        } else if rel is Ne {
            lemma_cut_imm_ctl(f, vx.range, Rel::Ge, 1, s.gpr[ix] as int);
            lemma_put_ok(f, a, a, s, x, cut_imm(vx.range, Rel::Ge, 1));
        }
    }
}

/// `refine` after `cmp x, [o]` (`swap`: `cmp [o], x`): the slot inside the stack holds a value its claim
/// describes, so the cut of `x` against it holds.
pub proof fn lemma_refine_slot_ctl(e: Env, f: Frame, a: AbsSt, s: MState, c: Cond, taken: bool, x: Gpr, o: i128, swap: bool)
    requires
        wf(a), s.gpr.len() == 16, ref_ok_ctl(f, a, a, s), a.cmp == Some(CmpFact::Slot { a: x, o, swap }),
        forall|j: int| 0 <= j < a.stk.len() ==> slot_ok(e, f, #[trigger] a.stk[j], s),
        cmp_ok(e, f, a.cmp, s), cond(c, s.flags) == Some(taken),
    ensures ref_ok_ctl(f, a, refine_slot(a, x, o, swap, rel_of(c, taken)), s),
{
    reveal(refine_slot);
    reveal(slot_cmp);
    lemma_mem_st(s, addr(f, Region::Stack, o as int));
    let rel = rel_of(c, taken);
    lemma_gpr_of(x);
    let ix = gpr_index(x) as int;
    if let Some(v) = slot_at(a.stk, o as int) {
        let (vx, vy) = (nvw(a.lens, gpr(a, x), Width::W8), nvw(a.lens, v, Width::W8));
        if fits(Width::W8, vx) && fits(Width::W8, vy) {
            let k = lemma_slot_at(a.stk, o as int);
            assert(slot_ok(e, f, a.stk[k], s));
            let y = read64(s, addr(f, Region::Stack, o as int))->Some_0;
            lemma_nvw(f, a.lens, a.gpr[ix], s.gpr[ix], Width::W8);
            lemma_nvw(f, a.lens, v, y, Width::W8);
            lemma_fits_ctl(f, Width::W8, vx, s.gpr[ix]);
            lemma_fits_ctl(f, Width::W8, vy, y);
            if swap {
                lemma_rel_cmp_ctl(s.flags, c, taken, y as int, s.gpr[ix] as int);
                lemma_cut2_ctl(f, vy.range, vx.range, rel, y as int, s.gpr[ix] as int);
                lemma_putk_ok(f, a, a, s, x, vx.range, cut2(vy.range, vx.range, rel).1);
            } else {
                lemma_rel_cmp_ctl(s.flags, c, taken, s.gpr[ix] as int, y as int);
                lemma_cut2_ctl(f, vx.range, vy.range, rel, s.gpr[ix] as int, y as int);
                lemma_putk_ok(f, a, a, s, x, vx.range, cut2(vx.range, vy.range, rel).0);
            }
        }
    }
}

/// `refine` after `cmp [o], k`: the slot inside the stack holds the length-relative value its claim describes, so the
/// cut of its reading holds of it and the length range cut from that holds of the length.
pub proof fn lemma_refine_simm_ctl(e: Env, f: Frame, a: AbsSt, s: MState, c: Cond, taken: bool, o: i128, k: i64)
    requires
        wf(a), s.gpr.len() == 16, ref_ok_ctl(f, a, a, s), a.cmp == Some(CmpFact::SlotImm { o, k }),
        forall|j: int| 0 <= j < a.stk.len() ==> slot_ok(e, f, #[trigger] a.stk[j], s),
        cmp_ok(e, f, a.cmp, s), cond(c, s.flags) == Some(taken),
    ensures ref_ok_ctl(f, a, refine_simm(a, o, k, rel_of(c, taken)), s),
{
    reveal(refine_simm);
    reveal(slot_cmp);
    lemma_mem_st(s, addr(f, Region::Stack, o as int));
    let rel = rel_of(c, taken);
    if let Some(v) = slot_at(a.stk, o as int) {
        if let Kind::Ptr(Region::Len(vk)) = v.kind {
            let vy = nvw(a.lens, v, Width::W8);
            if vk < a.lens.len() && fits(Width::W8, vy) {
                let j = lemma_slot_at(a.stk, o as int);
                assert(slot_ok(e, f, a.stk[j], s));
                let y = read64(s, addr(f, Region::Stack, o as int))->Some_0;
                let kk = k as int % wmod(Width::W8) as int;
                lemma_nvw(f, a.lens, v, y, Width::W8);
                lemma_fits_ctl(f, Width::W8, vy, y);
                lemma_rel_cmp_ctl(s.flags, c, taken, y as int, kk);
                lemma_cut_imm_ctl(f, vy.range, rel, kk, y as int);
                let rg = cut_imm(vy.range, rel, kk);
                reveal(lens_ok);
                let d = choose|z: int| #[trigger] ptr_off(f, Region::Len(vk), z, y) && v.range.lo <= z <= v.range.hi
                    && lt_ok(f, v.range.lt, z);
                lemma_len_cut(a.lens[vk as int], v.range, rg, f.views[vk as int].1 as int, d, y as int);
                assert(lens_ok(f, refine_simm(a, o, k, rel).lens));
            }
        }
    }
}

/// The refined register claims and length ranges describe the same registers and lengths.
pub proof fn lemma_refine_vals_ctl(e: Env, f: Frame, a: AbsSt, s: MState, c: Cond, taken: bool)
    requires wf(a), s.gpr.len() == 16, lens_ok(f, a.lens), forall|k: int| 0 <= k < 16 ==> val_ok(f, #[trigger] a.gpr[k], s.gpr[k]),
        forall|j: int| 0 <= j < a.stk.len() ==> slot_ok(e, f, #[trigger] a.stk[j], s), cmp_ok(e, f, a.cmp, s),
        cond(c, s.flags) == Some(taken),
    ensures ref_ok_ctl(f, a, refine(a, c, taken), s),
{
    assert(ref_ok_ctl(f, a, a, s));
    match a.cmp {
        Some(CmpFact::Cmp { w, a: x, b: Opnd::Imm(k) }) => lemma_refine_imm_ctl(e, f, a, s, c, taken, w, x, k),
        Some(CmpFact::Cmp { w, a: x, b: Opnd::Reg(y) }) => lemma_refine_reg_ctl(e, f, a, s, c, taken, w, x, y),
        Some(CmpFact::Test { w, a: x }) | Some(CmpFact::Res { w, a: x }) => lemma_refine_test_ctl(e, f, a, s, c, taken, w, x),
        Some(CmpFact::Slot { a: x, o, swap }) => lemma_refine_slot_ctl(e, f, a, s, c, taken, x, o, swap),
        Some(CmpFact::Car { a: x, .. }) => lemma_refine_test_ctl(e, f, a, s, c, taken, Width::W8, x),
        Some(CmpFact::SlotImm { o, k }) => lemma_refine_simm_ctl(e, f, a, s, c, taken, o, k),
        _ => {},
    }
}

/// A branch's refinement describes the state on the edge taken.
pub proof fn lemma_refine_desc_ctl(e: Env, f: Frame, a: AbsSt, s: MState, c: Cond, taken: bool)
    requires desc(e, f, a, s), cond(c, s.flags) == Some(taken),
    ensures desc(e, f, refine(a, c, taken), s),
{
    lemma_refine_vals_ctl(e, f, a, s, c, taken);
    let r = refine(a, c, taken);
    lemma_desc_gpr_ctl(e, f, a, r.gpr, s, s);
    lemma_desc_lens(e, f, AbsSt { gpr: r.gpr, ..a }, r.lens, s);
}

/// It keeps every claim's public lanes, so two runs stay related.
pub proof fn lemma_refine_agree_ctl(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, c: Cond, taken: bool)
    requires desc(e, f, a, s1), agree(e, f, a, s1, s2), but_gpr_ctl(s2, s2), cond(c, s1.flags) == Some(taken),
    ensures agree(e, f, refine(a, c, taken), s1, s2),
{
    lemma_refine_vals_ctl(e, f, a, s1, c, taken);
    let r = refine(a, c, taken);
    assert forall|k: int| 0 <= k < 16 implies lanes_eq((#[trigger] r.gpr[k]).sec, s1.gpr[k], s2.gpr[k]) by {
        assert(lanes_eq(a.gpr[k].sec, s1.gpr[k], s2.gpr[k]));
    }
    lemma_agree_gpr_ctl(e, f, a, r.gpr, s1, s2, s1, s2);
    lemma_agree_lens(e, f, AbsSt { gpr: r.gpr, ..a }, r.lens, s1, s2);
}

} // verus!
