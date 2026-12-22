//! CT-ASM NUM-R4 (docs/design/ct-asm.md §15.3): the exec side of `judge_mem::span_rel` and `judge_sse::rep_rel`.
//! `unit_got_x` decides `unit_got` exactly (a fact of the state, or the sum of two, against the target's terms), so
//! `acc_x` and `post_rep_x` stay exact mirrors of `acc` and `post_rep`.
use crate::elf::Image;
use crate::isa::*;
use crate::post_xm::{gpr_x, rel_reg_x};
use crate::post_xv::cst_x;
use crate::rel::*;
use crate::rel_x::eq_var;
use crate::seed::Seed;
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::judge::env;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::*;
#[cfg(verus_keep_ghost)]
use crate::judge_sse::rep_rel;
#[cfg(verus_keep_ghost)]
use crate::post_xv::vok;
#[cfg(verus_keep_ghost)]
use crate::post_xm::ranges_ok;
#[cfg(verus_keep_ghost)]
use crate::rel_ops::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
use vstd::prelude::*;

verus! {

// ---- one fact, or the sum of two, decided exactly ----

/// The coefficient of `v` in `g` scaled by `l`.
pub open spec fn c3(g: Fact, l: int, v: Var) -> int {
    (if g.t0.v == v { l * g.t0.a } else { 0 }) + (if g.t1.v == v { l * g.t1.a } else { 0 })
        + (if g.t2.v == v { l * g.t2.a } else { 0 })
}

proof fn lemma_csum_scale(ts: Seq<(Var, int)>, g: Fact, l: int, v: Var)
    ensures csum(ts + scale(g, l), v) == csum(ts, v) + c3(g, l, v),
{
    let x = ts + scale(g, l);
    assert(x.drop_last() =~= ts.push((g.t0.v, l * g.t0.a)).push((g.t1.v, l * g.t1.a)));
    assert(x.drop_last().drop_last() =~= ts.push((g.t0.v, l * g.t0.a)));
    assert(x.drop_last().drop_last().drop_last() =~= ts);
    reveal_with_fuel(csum, 4);
}

/// The coefficient of `v` in `f1 + l2*f2 - g`.
pub open spec fn c9(f1: Fact, f2: Fact, g: Fact, l2: int, v: Var) -> int { c3(f1, 1, v) + c3(f2, l2, v) + c3(g, -1, v) }

proof fn lemma_csum9(f1: Fact, f2: Fact, g: Fact, l2: int, v: Var)
    ensures csum(comb_terms(f1, f2, g, 1, l2), v) == c9(f1, f2, g, l2, v),
{
    let s0: Seq<(Var, int)> = seq![];
    assert(s0 + scale(f1, 1) =~= scale(f1, 1));
    lemma_csum_scale(s0, f1, 1, v);
    lemma_csum_scale(scale(f1, 1), f2, l2, v);
    lemma_csum_scale(scale(f1, 1) + scale(f2, l2), g, -1, v);
}

/// A fact gives itself (`l2 = 0`).
pub proof fn lemma_comb_self(g: Fact)
    ensures comb_ok(g, g, g, 1, 0),
{
    let ts = comb_terms(g, g, g, 1, 0);
    assert forall|i: int| 0 <= i < ts.len() implies csum(ts, #[trigger] ts[i].0) == 0 by {
        lemma_csum9(g, g, g, 0, ts[i].0);
    }
}

/// `l * a` for `l` in `[-1, 1]`.
fn mul1_x(l: i128, a: i64) -> (r: i128)
    requires -1 <= l <= 1,
    ensures r == l * a, -0x8000_0000_0000_0000 <= r <= 0x8000_0000_0000_0000,
{
    if l == 0 {
        proof { assert(l * a == 0) by (nonlinear_arith) requires l == 0; }
        0
    } else if l == 1 {
        proof { assert(l * a == a) by (nonlinear_arith) requires l == 1; }
        a as i128
    } else {
        proof { assert(l * a == -a) by (nonlinear_arith) requires l == -1; }
        -(a as i128)
    }
}

/// `c3`, exactly.
fn c3_x(g: Fact, l: i128, v: Var) -> (r: i128)
    requires -1 <= l <= 1,
    ensures r == c3(g, l as int, v), -0x1_8000_0000_0000_0000 <= r <= 0x1_8000_0000_0000_0000,
{
    let a0 = if eq_var(g.t0.v, v) { mul1_x(l, g.t0.a) } else { 0 };
    let a1 = if eq_var(g.t1.v, v) { mul1_x(l, g.t1.a) } else { 0 };
    let a2 = if eq_var(g.t2.v, v) { mul1_x(l, g.t2.a) } else { 0 };
    a0 + a1 + a2
}

/// `c9(..) == 0`, exactly.
fn z9_x(f1: Fact, f2: Fact, g: Fact, l2: i128, v: Var) -> (r: bool)
    requires 0 <= l2 <= 1,
    ensures r == (c9(f1, f2, g, l2 as int, v) == 0),
{
    let x = c3_x(f1, 1, v);
    let y = c3_x(f2, l2, v);
    let z = c3_x(g, -1, v);
    x + y + z == 0
}

/// `comb_ok(f1, f2, g, 1, l2)`, exactly.
fn comb1_x(f1: Fact, f2: Fact, g: Fact, l2: i128) -> (r: bool)
    requires 0 <= l2 <= 1,
    ensures r == comb_ok(f1, f2, g, 1, l2 as int),
{
    let ts = Ghost(comb_terms(f1, f2, g, 1, l2 as int));
    let vs = [f1.t0.v, f1.t1.v, f1.t2.v, f2.t0.v, f2.t1.v, f2.t2.v, g.t0.v, g.t1.v, g.t2.v];
    proof {
        assert(ts@.len() == 9);
        assert forall|i: int| 0 <= i < 9 implies #[trigger] ts@[i].0 == vs@[i] by {}
    }
    let mut i = 0;
    while i < 9
        invariant i <= 9, 0 <= l2 <= 1, ts@ == comb_terms(f1, f2, g, 1, l2 as int), ts@.len() == 9,
            forall|j: int| 0 <= j < 9 ==> #[trigger] ts@[j].0 == vs@[j],
            forall|j: int| 0 <= j < i ==> csum(ts@, #[trigger] ts@[j].0) == 0,
        decreases 9 - i,
    {
        proof { lemma_csum9(f1, f2, g, l2 as int, vs@[i as int]); }
        if !z9_x(f1, f2, g, l2, vs[i]) {
            proof { assert(csum(ts@, ts@[i as int].0) != 0); }
            return false;
        }
        i += 1;
    }
    proof { assert(zsum(ts@)); }
    let cok = if l2 == 0 {
        g.c <= f1.c
    } else {
        match f1.c.checked_add(f2.c) { Some(s) => g.c <= s, None => f1.c > 0 }
    };
    cok
}

/// `unit_got(r, g)`, exactly: every pair of facts, both multipliers of the second.
pub fn unit_got_x(r: &NumRel, g: Fact) -> (res: bool)
    ensures res == unit_got(r@, g),
{
    let n = r.facts.len();
    let mut i1 = 0;
    while i1 < n
        invariant i1 <= n, n == r@.facts.len(),
            forall|j1: int, j2: int, l2: int| 0 <= j1 < i1 && 0 <= j2 < n && (l2 == 0 || l2 == 1)
                ==> !#[trigger] comb_ok(r@.facts[j1], r@.facts[j2], g, 1, l2),
        decreases n - i1,
    {
        let mut i2 = 0;
        while i2 < n
            invariant i2 <= n, i1 < n, n == r@.facts.len(),
                forall|j1: int, j2: int, l2: int| 0 <= j1 < i1 && 0 <= j2 < n && (l2 == 0 || l2 == 1)
                    ==> !#[trigger] comb_ok(r@.facts[j1], r@.facts[j2], g, 1, l2),
                forall|j2: int, l2: int| 0 <= j2 < i2 && (l2 == 0 || l2 == 1) ==> !#[trigger] comb_ok(r@.facts[i1 as int], r@.facts[j2], g, 1, l2),
            decreases n - i2,
        {
            let (f1, f2) = (r.facts[i1], r.facts[i2]);
            if comb1_x(f1, f2, g, 0) || comb1_x(f1, f2, g, 1) {
                proof {
                    let l2: int = if comb_ok(f1, f2, g, 1, 0) { 0 } else { 1 };
                    assert(comb_ok(r@.facts[i1 as int], r@.facts[i2 as int], g, 1, l2));
                }
                return true;
            }
            i2 += 1;
        }
        i1 += 1;
    }
    false
}

// ---- the rules ----

/// `span_fact`.
pub fn span_fact_x(seed: &Seed, r: Region, b: Gpr, x: Option<Gpr>, s: u8, c: i128) -> (g: Fact)
    requires -0x1_0000_0000_0000_0000 <= c <= 0x1_0000_0000_0000_0000,
    ensures forall|img: Image, d: nat| g == span_fact(#[trigger] env(img, *seed, d), r, b, x, s as int, c as int),
{
    let t0 = Term { v: Var::G(b), a: 1 };
    let t1 = match x { Some(g) => Term { v: Var::G(g), a: s as i64 }, None => Term { v: Var::G(b), a: 0 } };
    match r {
        Region::View(k) => Fact { t0, t1, t2: Term { v: Var::L(k), a: -1 }, c },
        _ => Fact { t0, t1, t2: Term { v: Var::G(b), a: 0 }, c: c - (8 + 8 * seed.stack_args as i128) },
    }
}

/// `span_lo_fact`.
pub fn span_lo_fact_x(depth: u64, r: Region, b: Gpr, x: Option<Gpr>, s: u8, d: i128) -> (g: Fact)
    requires -0x1_0000_0000_0000_0000 <= d <= 0x1_0000_0000_0000_0000,
    ensures forall|img: Image, seed: Seed| g == span_lo_fact(#[trigger] env(img, seed, depth as nat), r, b, x, s as int, d as int),
{
    let t1 = match x { Some(g) => Term { v: Var::G(g), a: -(s as i64) }, None => Term { v: Var::G(b), a: 0 } };
    let rlo: i128 = match r { Region::Stack => -(depth as i128), _ => 0 };
    Fact { t0: Term { v: Var::G(b), a: -1 }, t1, t2: Term { v: Var::G(b), a: 0 }, c: rlo - d }
}

/// `small80`.
fn small80_x(x: i128) -> (r: bool)
    ensures r == small80(x as int),
{
    -0x1_0000_0000_0000_0000_0000 < x && x < 0x1_0000_0000_0000_0000_0000
}

/// `span_rel`.
pub fn span_rel_x(img: &Image, seed: &Seed, depth: u64, a: &AbsState, m: Mem, n: u64, wr: bool) -> (res: Option<(Region, Range)>)
    requires wf(a@), n <= 16,
    ensures
        res == span_rel(env(*img, *seed, depth as nat), a@, m, n as nat, wr),
        res matches Some((_, rg)) ==> rg.lo <= rg.hi && rg.hi + n <= i128_max(),
{
    proof { reveal(span_rel); }
    if m.rip || n == 0 {
        return None;
    }
    let b = match m.base { Some(b) => b, None => return None };
    let p = gpr_x(a, b);
    let q = match m.index { Some(x) => gpr_x(a, x), None => cst_x(Width::W8, 0) };
    let r = match p.kind { Kind::Ptr(r) => r, _ => return None };
    if !matches!(q.kind, Kind::Num | Kind::Ptr(Region::Len(_))) || !rel_reg_x(seed, r, wr) || !small80_x(p.range.lo) || !small80_x(q.range.lo) {
        return None;
    }
    proof {
        assert(-0x100_0000_0000_0000_0000_0000 < m.scale as int * q.range.lo < 0x100_0000_0000_0000_0000_0000) by (nonlinear_arith)
            requires 0 <= m.scale <= 255, small80(q.range.lo as int);
    }
    let lw = p.range.lo + m.scale as i128 * q.range.lo + m.disp as i128;
    let (rlo, top): (i128, i128) = match r { Region::Stack => (-(depth as i128), 8 + 8 * seed.stack_args as i128), _ => (0, 0x1_0000_0000_0000_0000) };
    let lo = if rlo <= lw { lw } else { rlo };
    let hi = top - n as i128;
    if !(lo <= hi) {
        return None;
    }
    if !(rlo <= lw) && !(small80_x(rlo) && unit_got_x(&a.rel, span_lo_fact_x(depth, r, b, m.index, m.scale, m.disp as i128))) {
        return None;
    }
    let g = span_fact_x(seed, r, b, m.index, m.scale, m.disp as i128 + n as i128);
    if !unit_got_x(&a.rel, g) {
        return None;
    }
    Some((r, Range { lo, hi, lt: None }))
}

/// `rep_rel`: the region and the span's end.
pub fn rep_rel_x(img: &Image, seed: &Seed, depth: u64, a: &AbsState, pr: Gpr, eb: i128, wr: bool) -> (res: Option<(Region, i128)>)
    requires wf(a@), ranges_ok(a@), 1 <= eb <= 8, gpr(a@, Gpr::Rcx).kind is Num,
    ensures
        res matches Some((r, h)) ==> rep_rel(env(*img, *seed, depth as nat), a@, pr, eb as int, wr) == Some((r, h as int)),
        res is None ==> rep_rel(env(*img, *seed, depth as nat), a@, pr, eb as int, wr) is None,
{
    let p = gpr_x(a, pr);
    let c = gpr_x(a, Gpr::Rcx);
    let r = match p.kind { Kind::Ptr(r) => r, _ => return None };
    let (rlo, top): (i128, i128) = match r { Region::Stack => (-(depth as i128), 8 + 8 * seed.stack_args as i128), _ => (0, 0x1_0000_0000_0000_0000) };
    if p.sec != 0 || !rel_reg_x(seed, r, wr) || p.range.lo < rlo {
        return None;
    }
    let pw = match p.range.hi.checked_sub(p.range.lo) { Some(d) => d < 0x1_0000_0000_0000_0000, None => false };
    let cw = match c.range.hi.checked_sub(c.range.lo) { Some(d) => d < 0x1_0000_0000_0000_0000, None => false };
    if !pw || !cw {
        return None;
    }
    // `rcx` a number (`vok`): its end times `eb` is under 2^67; `p`'s end is above `-d`, so only an overflow past i128 fails.
    proof { assert(-0x8_0000_0000_0000_0000 < c.range.hi * eb < 0x8_0000_0000_0000_0000) by (nonlinear_arith) requires -two64() < c.range.hi < two64(), 1 <= eb <= 8; }
    if p.range.hi.checked_add(c.range.hi * eb).is_none() {
        return None;
    }
    let g = span_fact_x(seed, r, pr, Some(Gpr::Rcx), eb as u8, 0);
    if !unit_got_x(&a.rel, g) {
        return None;
    }
    Some((r, top))
}

} // verus!
