//! Exec mirror of `judge_sse::post_rep` (`rep movs` / `rep stos`; CT-ASM PX-sse_str).
use crate::elf::Image;
use crate::isa::*;
use crate::post_xm::*;
use crate::post_xv::*;
use crate::rel::Var;
use crate::seed::Seed;
use crate::taint::*;
use crate::taint_ops::clone_state;
#[cfg(verus_keep_ghost)]
use crate::judge::env;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::*;
#[cfg(verus_keep_ghost)]
use crate::judge_sse::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
use vstd::prelude::*;

verus! {

proof fn lemma_mul8(a: int, b: int, eb: int)
    requires 0 <= a <= b, 1 <= eb <= 8, b < 0x1_0000_0000_0000_0000,
    ensures 0 <= a * eb <= b * eb, b * eb < 0x8_0000_0000_0000_0000,
{
    assert(a * eb <= b * eb) by (nonlinear_arith) requires 0 <= a <= b, 1 <= eb <= 8;
    assert(b * eb <= b * 8) by (nonlinear_arith) requires 0 <= b, 1 <= eb <= 8;
}

/// `rep_elt`.
fn rep_elt_x(p: AbsVal, c: AbsVal, eb: i128) -> (r: Option<(Sym, i64)>)
    requires vok(c), c.kind is Num, 0 <= c.range.hi, 1 <= eb <= 8,
    ensures r == rep_elt(p, c, eb as int),
{
    proof { lemma_mul8(c.range.hi as int, c.range.hi as int, eb as int); }
    if p.range.lt.is_some() {
        lt_add_x(p.range.lt, c.range.hi * eb)
    } else if eb == 1 && c.range.lt.is_some() {
        lt_add_x(c.range.lt, p.range.hi)
    } else {
        None
    }
}

/// `rep_span`.
fn rep_span_x(img: &Image, seed: &Seed, depth: u64, p: AbsVal, c: AbsVal, eb: i128, wr: bool) -> (r: Option<Region>)
    requires vok(c), c.kind is Num, 0 <= c.range.hi, 1 <= eb <= 8,
    ensures
        r == rep_span(env(*img, *seed, depth as nat), p, c, eb as int, wr),
        r matches Some(k) ==> p.kind == Kind::Ptr(k) && p.range.hi + c.range.hi * eb <= i128_max(),
{
    proof { lemma_mul8(c.range.hi as int, c.range.hi as int, eb as int); }
    match p.kind {
        Kind::Ptr(r) => if p.sec == 0 && span_ok_x(img, seed, depth, r, p.range.lo, p.range.hi, c.range.hi * eb, rep_elt_x(p, c, eb), wr) {
            Some(r)
        } else {
            None
        },
        _ => None,
    }
}

/// `rep_end` over the first `n` facts, `h` the end the windows give.
fn rep_end_x(a: &AbsState, pr: Gpr, eb: i128, h: i128) -> (r: i128)
    requires 1 <= eb <= 8,
    ensures r == rep_end(a@.rel.facts, pr, eb as int, h as int), r <= h,
{
    let ghost fs = a@.rel.facts;
    let mut r = h;
    let mut j = 0;
    proof { assert(fs.take(0).len() == 0); }
    while j < a.rel.facts.len()
        invariant j <= a.rel.facts@.len(), fs == a@.rel.facts, fs == a.rel.facts@, r <= h, 1 <= eb <= 8,
            r == rep_end(fs.take(j as int), pr, eb as int, h as int),
        decreases a.rel.facts.len() - j,
    {
        let g = a.rel.facts[j];
        proof {
            assert(fs.take(j + 1).drop_last() =~= fs.take(j as int));
            assert(fs.take(j + 1).last() == g);
        }
        if crate::rel_x::eq_var(g.t0.v, Var::G(pr)) && g.t0.a == 1 && crate::rel_x::eq_var(g.t1.v, Var::G(Gpr::Rcx)) && g.t1.a as i128 == eb
            && g.t2.a == 0 && g.c > i128::MIN && -g.c < r {
            r = -g.c;
        }
        j += 1;
    }
    proof { assert(fs.take(fs.len() as int) =~= fs); }
    r
}

/// `rep_wok`.
fn rep_wok_x(a: &AbsState, pr: Gpr) -> (r: bool)
    requires wf(a@),
    ensures r == rep_wok(a@, pr),
{
    let p = gpr_x(a, pr);
    let c = gpr_x(a, Gpr::Rcx);
    let k = match p.kind { Kind::Ptr(Region::Len(_)) => false, Kind::Ptr(_) => true, _ => false };
    let pw = match p.range.hi.checked_sub(p.range.lo) { Some(d) => d < 0x1_0000_0000_0000_0000, None => p.range.hi < p.range.lo };
    let cw = match c.range.hi.checked_sub(c.range.lo) { Some(d) => d < 0x1_0000_0000_0000_0000, None => c.range.hi < c.range.lo };
    k && pw && cw
}

/// `rep_reg`: the region and the span's end.
pub fn rep_reg_x(img: &Image, seed: &Seed, depth: u64, a: &AbsState, pr: Gpr, c: AbsVal, eb: i128, wr: bool) -> (r: Option<(Region, i128)>)
    requires wf(a@), ranges_ok(a@), c == gpr(a@, Gpr::Rcx), vok(c), c.kind is Num, 0 <= c.range.hi, 1 <= eb <= 8,
    ensures
        r matches Some((k, h)) ==> rep_reg(env(*img, *seed, depth as nat), a@, pr, eb as int, wr) == Some((k, h as int))
            && gpr(a@, pr).kind == Kind::Ptr(k) && gpr(a@, pr).range.hi + c.range.hi * eb <= i128_max(),
        r is None ==> rep_reg(env(*img, *seed, depth as nat), a@, pr, eb as int, wr) is None,
{
    match rep_reg0_x(img, seed, depth, a, pr, c, eb, wr) {
        Some((k, h)) => Some((k, if rep_wok_x(a, pr) { rep_end_x(a, pr, eb, h) } else { h })),
        None => None,
    }
}

/// `rep_reg0`: the region and the span's end.
fn rep_reg0_x(img: &Image, seed: &Seed, depth: u64, a: &AbsState, pr: Gpr, c: AbsVal, eb: i128, wr: bool) -> (r: Option<(Region, i128)>)
    requires wf(a@), ranges_ok(a@), c == gpr(a@, Gpr::Rcx), vok(c), c.kind is Num, 0 <= c.range.hi, 1 <= eb <= 8,
    ensures
        r matches Some((k, h)) ==> rep_reg0(env(*img, *seed, depth as nat), a@, pr, eb as int, wr) == Some((k, h as int))
            && gpr(a@, pr).kind == Kind::Ptr(k) && gpr(a@, pr).range.hi + c.range.hi * eb <= i128_max(),
        r is None ==> rep_reg0(env(*img, *seed, depth as nat), a@, pr, eb as int, wr) is None,
{
    let p = gpr_x(a, pr);
    match rep_span_x(img, seed, depth, p, c, eb, wr) {
        Some(k) => Some((k, p.range.hi + c.range.hi * eb)),
        None => crate::span_rel_x::rep_rel_x(img, seed, depth, a, pr, eb, wr),
    }
}

/// `rep_adv`.
fn rep_adv_x(p: AbsVal, c: AbsVal, eb: i128) -> (r: AbsVal)
    requires vok(p), vok(c), p.kind is Ptr, c.kind is Num, 0 <= c.range.hi, 1 <= eb <= 8,
    ensures r == rep_adv(p, c, eb as int), vok(r), r.kind == p.kind,
{
    let cl = if c.range.lo > 0 { c.range.lo } else { 0 };
    proof { lemma_mul8(cl as int, c.range.hi as int, eb as int); }
    let l = p.range.lo.checked_add(cl * eb);
    let h = p.range.hi.checked_add(c.range.hi * eb);
    proof { assert(imax0(c.range.lo as int) == cl as int); }
    let rg = rng_x(l, h, None, Ghost(p.range.lo + imax0(c.range.lo as int) * eb), Ghost(p.range.hi + c.range.hi * eb));
    AbsVal { sec: p.sec, kind: p.kind, range: rg }
}

pub fn post_rep_x(img: &Image, seed: &Seed, depth: u64, a: &AbsState, w: Width, movs: bool) -> (r: Option<AbsState>)
    requires wf(a@), ranges_ok(a@),
    ensures opt_st(r) == post_rep(env(*img, *seed, depth as nat), a@, w, movs), r matches Some(b) ==> wf(b@) && ranges_ok(b@),
{
    proof { reveal(post_rep); }
    if matches!(w, Width::W16) {
        return None;
    }
    let c = gpr_x(a, Gpr::Rcx);
    if c.sec != 0 || !matches!(c.kind, Kind::Num) || c.range.lo < 0 || c.range.hi < 0 {
        return None;
    }
    let eb = wb_x(w) as i128;
    let di = gpr_x(a, Gpr::Rdi);
    let si = gpr_x(a, Gpr::Rsi);
    let ssp = if movs { rep_reg_x(img, seed, depth, a, Gpr::Rsi, c, eb, false) } else { None };
    let sp: Option<bool> = if movs {
        match ssp {
            Some((r, hs)) => Some(all_pub_x(a, r, si.range.lo, hs)),
            None => None,
        }
    } else {
        Some(gpr_x(a, Gpr::Rax).sec & wmask_x(w) == 0)
    };
    let dsp = rep_reg_x(img, seed, depth, a, Gpr::Rdi, c, eb, true);
    match (sp, dsp) {
        (Some(p), Some((r, h))) => {
            let mut x = clone_state(a);
            if !p {
                x.mem = cut_region_x(&a.mem, r, di.range.lo, h);
            }
            if matches!(r, Region::Stack) {
                x.stk = drop_slots_x(&a.stk, di.range.lo, h);
            }
            proof {
                assert forall|k: int| 0 <= k < a@.stk.len() implies vok(#[trigger] a.stk@[k].1) by { assert(a@.stk[k] == a.stk@[k]); }
                assert(x@.gpr == a@.gpr);
                assert(x@.mem =~= mv(x.mem@));
            }
            let nd = rep_adv_x(di, c, eb);
            set_gpr_x(&mut x, Gpr::Rdi, nd);
            set_gpr_x(&mut x, Gpr::Rcx, cst_x(Width::W8, 0));
            if movs {
                let ns = rep_adv_x(si, c, eb);
                set_gpr_x(&mut x, Gpr::Rsi, ns);
            }
            proof {
                let a1 = AbsSt {
                    mem: if p { a@.mem } else { cut_region(a@.mem, r, di.range.lo, h as i128) },
                    stk: if r is Stack { a@.stk.filter(|s: (i128, AbsVal)| !(s.0 < h && di.range.lo < s.0 + 8)) } else { a@.stk },
                    ..a@
                };
                let a2 = set_gpr(set_gpr(a1, Gpr::Rdi, rep_adv(di, c, eb as int)), Gpr::Rcx, cst(Width::W8, 0));
                let fin = if movs { set_gpr(a2, Gpr::Rsi, rep_adv(si, c, eb as int)) } else { a2 };
                assert(x@ =~= fin);
            }
            Some(x)
        },
        _ => None,
    }
}

} // verus!
