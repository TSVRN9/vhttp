//! CT-ASM NUM-A (ruling COORD-CT34 (d)): the facts `rep movs` / `rep stos` (forward) generate. With `k = rcx` (a
//! number in `[clo, chi]` inside `[0, 2^64)`) and `w` the element width, the step sets `rdi' = rdi + w*k`,
//! `rsi' = rsi + w*k` (`movs`) and `rcx' = 0`. When the pointers' successor windows hold the moved representatives
//! (`mv_ok`: `rep_adv`'s windows, under 2^64 wide), that is an integer equation, and a fact of the state before on
//! `rcx`, `rdi` and `rsi` (`mvd`; every other variable kept, `rel_mem::keep_v` under `rel_keep::kill_keep`) is
//! (or a window fact of the state before, `rel_win::facts_w`) rewritten over the moved pointers with one old value left over, bounded by its window (`bnd`):
//! - `v1`: `rcx` left over: `cd*rdi' + cs*rsi' + rest + c + bnd(cc - w*(cd + cs), rcx) <= 0` (`cs` is 0 for `stos`,
//!   whose `rsi` is kept);
//! - `vp(rdi)` / `vp(rsi)` (`movs`): the pointer `p` left over, `rcx` replaced by `(p' - p)/w` (each `rcx` term a
//!   multiple of `w`, no term on the other pointer): `(cc/w)*p' + rest + c + bnd(cp - cc/w, p) <= 0`.
//! A variant is generated only when it is exact: its left-over coefficient is 0 or the left-over window one point
//! (`ex0`; memset's `rdi + rcx + 8*r9 + 48 <= 0` gives
//! `rdi' + 8*r9 + 48 <= 0`). Each well-formed result with a used term is a fact (`rep_gen`). Soundness:
//! `sound_rel_rep`.
use crate::infer_call::gx;
use crate::isa::*;
use crate::rel::*;
use crate::rel_alu::{narrow_x, plain_x};
#[cfg(verus_keep_ghost)]
use crate::rel_alu::{gi, narrow, plain};
#[cfg(verus_keep_ghost)]
use crate::rel_keep::kill_keep;
#[cfg(verus_keep_ghost)]
use crate::rel_mem::keep_v;
use crate::rel_x::{compat_x, eq_var, fact_wf_x};
#[cfg(verus_keep_ghost)]
use crate::rel_x::fact_wf;
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::two64;
use crate::judge_mem::Env;
use vstd::prelude::*;

verus! {

/// The element width and whether `i` is `movs`.
pub open spec fn rep_eb(i: Instr) -> Option<(int, bool)> {
    match i {
        Instr::RepMovs { w } => if w == Width::W16 { None } else { Some((width_bytes(w) as int, true)) },
        Instr::RepStos { w } => if w == Width::W16 { None } else { Some((width_bytes(w) as int, false)) },
        _ => None,
    }
}

/// The count is a number in `[0, 2^64)`: its representative is the count.
pub open spec fn cnt_ok(c: AbsVal) -> bool { c.kind is Num && 0 <= c.range.lo <= c.range.hi < two64() }

/// Pointer `p`'s successor window holds its representative moved by `w*k` for every count `k` in `rcx`'s window.
pub open spec fn mv_ok(a: AbsSt, b: AbsSt, p: Gpr, w: int) -> bool {
    let (va, vb, c) = (a.gpr[gi(p)], b.gpr[gi(p)], a.gpr[1]);
    &&& plain(va) && narrow(va) && vb.kind == va.kind && narrow(vb)
    &&& vb.range.lo <= va.range.lo + w * c.range.lo && va.range.hi + w * c.range.hi <= vb.range.hi
}

/// The step is an integer move: `(w, movs)`.
pub open spec fn rep_ok(a: AbsSt, b: AbsSt, i: Instr) -> Option<(int, bool)> {
    match rep_eb(i) {
        Some((w, mv)) => if a.gpr.len() == 16 && b.gpr.len() == 16 && cnt_ok(a.gpr[1]) && mv_ok(a, b, Gpr::Rdi, w)
            && (mv ==> mv_ok(a, b, Gpr::Rsi, w)) { Some((w, mv)) } else { None },
        None => None,
    }
}

/// The variables the step moves.
pub open spec fn mvd(mv: bool, v: Var) -> bool { v == Var::G(Gpr::Rcx) || v == Var::G(Gpr::Rdi) || (mv && v == Var::G(Gpr::Rsi)) }

/// The sum of `g`'s coefficients on `v`.
pub open spec fn co(g: Fact, v: Var) -> int {
    (if g.t0.v == v { g.t0.a as int } else { 0 }) + (if g.t1.v == v { g.t1.a as int } else { 0 })
        + (if g.t2.v == v { g.t2.a as int } else { 0 })
}

/// `g` uses a moved variable, and every other variable it uses is kept.
pub open spec fn rk(mv: bool, kp: spec_fn(Var) -> bool, g: Fact) -> bool {
    &&& (g.t0.a != 0 && mvd(mv, g.t0.v)) || (g.t1.a != 0 && mvd(mv, g.t1.v)) || (g.t2.a != 0 && mvd(mv, g.t2.v))
    &&& g.t0.a == 0 || mvd(mv, g.t0.v) || kp(g.t0.v)
    &&& g.t1.a == 0 || mvd(mv, g.t1.v) || kp(g.t1.v)
    &&& g.t2.a == 0 || mvd(mv, g.t2.v) || kp(g.t2.v)
}

/// The least of `m*x` over `x` in `[lo, hi]`.
pub open spec fn bnd(m: int, lo: int, hi: int) -> int { if m >= 0 { m * lo } else { m * hi } }

pub open spec fn tz() -> Term { Term { v: Var::L(0), a: 0 } }

/// `v1`'s term: `rcx`'s dropped.
pub open spec fn m1(t: Term) -> Term { if t.v == Var::G(Gpr::Rcx) { tz() } else { t } }

/// `vp(p)`'s term: `p`'s dropped, `rcx`'s moved to `p` divided by `w`.
pub open spec fn mp(t: Term, p: Gpr, w: int) -> Term {
    if t.v == Var::G(p) { tz() } else if t.v == Var::G(Gpr::Rcx) { Term { v: Var::G(p), a: (t.a as int / w) as i64 } } else { t }
}

pub open spec fn used(g: Fact) -> bool { g.t0.a != 0 || g.t1.a != 0 || g.t2.a != 0 }

/// The sum of `g`'s coefficients on the moved pointers.
pub open spec fn cpt(g: Fact, mv: bool) -> int {
    co(g, Var::G(Gpr::Rdi)) + if mv { co(g, Var::G(Gpr::Rsi)) } else { 0 }
}

/// `v1(g)`'s coefficient on the count left over.
pub open spec fn m1c(g: Fact, w: int, mv: bool) -> int { co(g, Var::G(Gpr::Rcx)) - w * cpt(g, mv) }

/// `v1(g)`'s constant.
pub open spec fn c1(a: AbsSt, g: Fact, w: int, mv: bool) -> int {
    let c = a.gpr[1];
    g.c + bnd(m1c(g, w, mv), c.range.lo as int, c.range.hi as int)
}

/// `v1(g)`.
pub open spec fn v1(a: AbsSt, g: Fact, w: int, mv: bool) -> Fact {
    Fact { t0: m1(g.t0), t1: m1(g.t1), t2: m1(g.t2), c: c1(a, g, w, mv) as i128 }
}

/// Within `fact_wf`'s bound on a constant.
pub open spec fn in70(x: int) -> bool { -0x40_0000_0000_0000_0000 < x < 0x40_0000_0000_0000_0000 }

/// The other pointer of `p`.
pub open spec fn oth(p: Gpr) -> Gpr { if p == Gpr::Rdi { Gpr::Rsi } else { Gpr::Rdi } }

pub open spec fn dv(t: Term, w: int) -> bool { t.v == Var::G(Gpr::Rcx) ==> t.a as int % w == 0 }

pub open spec fn off(t: Term, q: Gpr) -> bool { t.a == 0 || t.v != Var::G(q) }

/// `vp(p)` applies: each `rcx` term a multiple of `w`, no term on the other pointer.
pub open spec fn vp_ok(g: Fact, p: Gpr, w: int) -> bool {
    dv(g.t0, w) && dv(g.t1, w) && dv(g.t2, w) && off(g.t0, oth(p)) && off(g.t1, oth(p)) && off(g.t2, oth(p))
}

/// `vp(p)(g)`'s constant.
pub open spec fn cp(a: AbsSt, g: Fact, p: Gpr, w: int) -> int {
    let v = a.gpr[gi(p)];
    let m = co(g, Var::G(p)) - co(g, Var::G(Gpr::Rcx)) / w;
    g.c + bnd(m, v.range.lo as int, v.range.hi as int)
}

/// `vp(p)(g)`.
pub open spec fn vp(a: AbsSt, g: Fact, p: Gpr, w: int) -> Fact {
    Fact { t0: mp(g.t0, p, w), t1: mp(g.t1, p, w), t2: mp(g.t2, p, w), c: cp(a, g, p, w) as i128 }
}

pub open spec fn ok_f(g: Fact) -> bool { fact_wf(g) && used(g) }

/// The left-over value is exact: its coefficient is 0 or its window one point (so few, exact facts are generated).
pub open spec fn ex0(m: int, v: AbsVal) -> bool { m == 0 || v.range.lo == v.range.hi }

pub open spec fn ex1(a: AbsSt, g: Fact, w: int, mv: bool) -> bool { ex0(m1c(g, w, mv), a.gpr[1]) }

pub open spec fn exp(a: AbsSt, g: Fact, p: Gpr, w: int) -> bool {
    ex0(co(g, Var::G(p)) - co(g, Var::G(Gpr::Rcx)) / w, a.gpr[gi(p)])
}

/// The facts one fact `g` of `a` gives (`g` already `rk`).
pub open spec fn gen1(a: AbsSt, g: Fact, w: int, mv: bool) -> Seq<Fact> {
    let x1 = v1(a, g, w, mv);
    let x2 = vp(a, g, Gpr::Rdi, w);
    let x3 = vp(a, g, Gpr::Rsi, w);
    (if ex1(a, g, w, mv) && in70(c1(a, g, w, mv)) && ok_f(x1) { seq![x1] } else { seq![] })
        + (if vp_ok(g, Gpr::Rdi, w) && exp(a, g, Gpr::Rdi, w) && in70(cp(a, g, Gpr::Rdi, w)) && ok_f(x2) { seq![x2] } else { seq![] })
        + (if mv && vp_ok(g, Gpr::Rsi, w) && exp(a, g, Gpr::Rsi, w) && in70(cp(a, g, Gpr::Rsi, w)) && ok_f(x3) { seq![x3] } else { seq![] })
}

/// The facts of `a.rel.facts[..k]` `rk` keeps, each through `gen1`.
pub open spec fn gen_n(a: AbsSt, kp: spec_fn(Var) -> bool, w: int, mv: bool, k: nat) -> Seq<Fact>
    decreases k,
{
    if k == 0 || k > crate::rel_win::facts_w(a).len() { seq![] } else {
        let g = crate::rel_win::facts_w(a)[k - 1];
        gen_n(a, kp, w, mv, (k - 1) as nat) + if fact_wf(g) && rk(mv, kp, g) { gen1(a, g, w, mv) } else { seq![] }
    }
}

/// The facts `rep` generates into successor `b` (none for another instruction).
pub open spec fn rep_gen(e: Env, i: Instr, pc: u64, n: nat, a: AbsSt, b: AbsSt) -> Seq<Fact> {
    match rep_ok(a, b, i) {
        Some((w, mv)) => gen_n(a, |v: Var| keep_v(a, b, kill_keep(e, i, (pc + n) as u64, a), v), w, mv, crate::rel_win::facts_w(a).len()),
        None => seq![],
    }
}

// ---- exec ----

fn rep_eb_x(i: Instr) -> (r: Option<(i128, bool)>)
    ensures r matches Some((w, mv)) ==> rep_eb(i) == Some((w as int, mv)) && 1 <= w <= 8, r is None ==> rep_eb(i) is None,
{
    match i {
        Instr::RepMovs { w } => if matches!(w, Width::W16) { None } else { Some((crate::post_xv::wb_x(w) as i128, true)) },
        Instr::RepStos { w } => if matches!(w, Width::W16) { None } else { Some((crate::post_xv::wb_x(w) as i128, false)) },
        _ => None,
    }
}

fn mv_ok_x(a: &AbsState, b: &AbsState, p: Gpr, w: i128) -> (r: bool)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16, 1 <= w <= 8, cnt_ok(a.gpr@[1]),
    ensures r == mv_ok(a@, b@, p, w as int),
{
    let (va, vb, c) = (a.gpr[gx(p)], b.gpr[gx(p)], a.gpr[1]);
    if !(plain_x(va) && narrow_x(va) && crate::taint_ops::eq_kind(vb.kind, va.kind) && narrow_x(vb)) { return false; }
    // narrow: |lo|, |hi| < 2^66; the count's window is in [0, 2^64), w <= 8: every sum is under 2^68
    proof {
        assert(w * c.range.lo <= 8 * c.range.lo) by (nonlinear_arith) requires 1 <= w <= 8, 0 <= c.range.lo;
        assert(w * c.range.hi <= 8 * c.range.hi) by (nonlinear_arith) requires 1 <= w <= 8, 0 <= c.range.hi;
        assert(0 <= w * c.range.lo) by (nonlinear_arith) requires 1 <= w, 0 <= c.range.lo;
    }
    vb.range.lo <= va.range.lo + w * c.range.lo && va.range.hi + w * c.range.hi <= vb.range.hi
}

fn rep_ok_x(a: &AbsState, b: &AbsState, i: Instr) -> (r: Option<(i128, bool)>)
    ensures r matches Some((w, mv)) ==> rep_ok(a@, b@, i) == Some((w as int, mv)) && 1 <= w <= 8, r is None ==> rep_ok(a@, b@, i) is None,
{
    match rep_eb_x(i) {
        Some((w, mv)) => {
            if a.gpr.len() != 16 || b.gpr.len() != 16 { return None; }
            let c = a.gpr[1];
            if !(matches!(c.kind, Kind::Num) && 0 <= c.range.lo && c.range.lo <= c.range.hi && c.range.hi < 0x1_0000_0000_0000_0000i128) {
                return None;
            }
            if mv_ok_x(a, b, Gpr::Rdi, w) && (!mv || mv_ok_x(a, b, Gpr::Rsi, w)) { Some((w, mv)) } else { None }
        },
        None => None,
    }
}

fn mvd_x(mv: bool, v: Var) -> (r: bool)
    ensures r == mvd(mv, v),
{
    eq_var(v, Var::G(Gpr::Rcx)) || eq_var(v, Var::G(Gpr::Rdi)) || (mv && eq_var(v, Var::G(Gpr::Rsi)))
}

/// `keep_v` under `kill_keep` for a `rep`: a register but `rcx`, `rsi`, `rdi`, or a length, that is `compat`.
fn keep_r_x(a: &AbsState, b: &AbsState, v: Var, Ghost(e): Ghost<Env>, Ghost(i): Ghost<Instr>, Ghost(next): Ghost<u64>) -> (r: bool)
    requires i is RepMovs || i is RepStos, a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures r == keep_v(a@, b@, kill_keep(e, i, next, a@), v),
{
    let k = match v {
        Var::G(r) => { let x = gx(r); x == 1 || x == 6 || x == 7 },
        Var::S(_) => true,
        Var::L(_) => false,
    };
    !k && compat_x(&a.gpr, &a.stk, &b.gpr, &b.stk, v)
}

fn rk_x(a: &AbsState, b: &AbsState, mv: bool, g: Fact, Ghost(e): Ghost<Env>, Ghost(i): Ghost<Instr>, Ghost(next): Ghost<u64>) -> (r: bool)
    requires i is RepMovs || i is RepStos, a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures r == rk(mv, |v: Var| keep_v(a@, b@, kill_keep(e, i, next, a@), v), g),
{
    ((g.t0.a != 0 && mvd_x(mv, g.t0.v)) || (g.t1.a != 0 && mvd_x(mv, g.t1.v)) || (g.t2.a != 0 && mvd_x(mv, g.t2.v)))
        && (g.t0.a == 0 || mvd_x(mv, g.t0.v) || keep_r_x(a, b, g.t0.v, Ghost(e), Ghost(i), Ghost(next)))
        && (g.t1.a == 0 || mvd_x(mv, g.t1.v) || keep_r_x(a, b, g.t1.v, Ghost(e), Ghost(i), Ghost(next)))
        && (g.t2.a == 0 || mvd_x(mv, g.t2.v) || keep_r_x(a, b, g.t2.v, Ghost(e), Ghost(i), Ghost(next)))
}

fn co_x(g: Fact, v: Var) -> (r: i128)
    requires fact_wf(g),
    ensures r == co(g, v), -0x3_0000 <= r <= 0x3_0000,
{
    (if eq_var(g.t0.v, v) { g.t0.a as i128 } else { 0 }) + (if eq_var(g.t1.v, v) { g.t1.a as i128 } else { 0 })
        + (if eq_var(g.t2.v, v) { g.t2.a as i128 } else { 0 })
}

/// `g.c + bnd(m, lo, hi)` when it is within `fact_wf`'s bound.
fn cb_x(c: i128, m: i128, lo: i128, hi: i128) -> (r: Option<i128>)
    requires -0x40_0000_0000_0000_0000 < c < 0x40_0000_0000_0000_0000, -0x1_0000_0000 <= m <= 0x1_0000_0000,
        -0x4_0000_0000_0000_0000 <= lo <= 0x4_0000_0000_0000_0000, -0x4_0000_0000_0000_0000 <= hi <= 0x4_0000_0000_0000_0000,
    ensures r matches Some(x) ==> x == c + bnd(m as int, lo as int, hi as int), r is Some <==> in70(c + bnd(m as int, lo as int, hi as int)),
{
    let x = if m >= 0 { lo } else { hi };
    proof {
        assert(-0x4_0000_0000_0000_0000_0000_0000 <= m * x <= 0x4_0000_0000_0000_0000_0000_0000) by (nonlinear_arith)
            requires -0x1_0000_0000 <= m <= 0x1_0000_0000, -0x4_0000_0000_0000_0000 <= x <= 0x4_0000_0000_0000_0000;
    }
    let s = c + m * x;
    if -0x40_0000_0000_0000_0000 < s && s < 0x40_0000_0000_0000_0000 { Some(s) } else { None }
}

fn m1_x(t: Term) -> (r: Term)
    ensures r == m1(t),
{
    if eq_var(t.v, Var::G(Gpr::Rcx)) { Term { v: Var::L(0), a: 0 } } else { t }
}

/// `a / w` for a multiple `a` of `w`.
fn divw_x(a: i128, w: i128) -> (q: i128)
    requires 1 <= w <= 8, (a as int) % (w as int) == 0, -0x3_0000 <= a <= 0x3_0000,
    ensures q == (a as int) / (w as int), -0x3_0000 <= q <= 0x3_0000,
{
    let wu = w as u64;
    let q: i128 = if a >= 0 { ((a as u64) / wu) as i128 } else { -(((-a) as u64 / wu) as i128) };
    proof {
        let (ai, wi) = (a as int, w as int);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(ai, wi);
        if a >= 0 {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(ai, wi);
        } else {
            let p = (-ai) / wi;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(-ai, wi);
            assert((-ai) % wi == 0) by {
                vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(-(ai / wi), 0, wi);
                assert(-ai == wi * (-(ai / wi)) + 0) by (nonlinear_arith) requires ai == wi * (ai / wi) + 0;
                vstd::arithmetic::div_mod::lemma_small_mod(0, wi as nat);
            }
            assert(q as int == -p);
            assert(wi * q == ai) by (nonlinear_arith) requires -ai == wi * p + 0, q as int == -p;
            assert(ai / wi == q) by (nonlinear_arith) requires ai == wi * (ai / wi) + 0, wi * q == ai, wi > 0;
        }
        assert(-0x3_0000 <= q <= 0x3_0000) by (nonlinear_arith) requires ai == wi * (ai / wi), q == ai / wi, wi >= 1, -0x3_0000 <= ai <= 0x3_0000;
    }
    q
}

fn mp_x(t: Term, p: Gpr, w: i128) -> (r: Term)
    requires 1 <= w <= 8, -0x1_0000 <= t.a <= 0x1_0000, dv(t, w as int),
    ensures r == mp(t, p, w as int), -0x1_0000 <= r.a <= 0x1_0000,
{
    if eq_var(t.v, Var::G(p)) { Term { v: Var::L(0), a: 0 } }
    else if eq_var(t.v, Var::G(Gpr::Rcx)) { Term { v: Var::G(p), a: divw_x(t.a as i128, w) as i64 } }
    else { t }
}

fn dv_x(t: Term, w: i128) -> (r: bool)
    requires 1 <= w <= 8,
    ensures r == dv(t, w as int),
{
    !eq_var(t.v, Var::G(Gpr::Rcx)) || (t.a as i128) % w == 0
}

fn off_x(t: Term, q: Gpr) -> (r: bool)
    ensures r == off(t, q),
{
    t.a == 0 || !eq_var(t.v, Var::G(q))
}

fn used_x(g: Fact) -> (r: bool)
    ensures r == used(g),
{
    g.t0.a != 0 || g.t1.a != 0 || g.t2.a != 0
}

/// The `rcx` terms all multiples of `w`: so is their sum.
proof fn lemma_co_dv(g: Fact, w: int)
    requires 1 <= w, dv(g.t0, w), dv(g.t1, w), dv(g.t2, w),
    ensures co(g, Var::G(Gpr::Rcx)) % w == 0,
{
    let r = Var::G(Gpr::Rcx);
    let x0 = if g.t0.v == r { g.t0.a as int } else { 0 };
    let x1 = if g.t1.v == r { g.t1.a as int } else { 0 };
    let x2 = if g.t2.v == r { g.t2.a as int } else { 0 };
    assert(x0 % w == 0 && x1 % w == 0 && x2 % w == 0) by {
        vstd::arithmetic::div_mod::lemma_small_mod(0, w as nat);
    }
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x0, w);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x1, w);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x2, w);
    let q = x0 / w + x1 / w + x2 / w;
    assert(x0 + x1 + x2 == w * q) by (nonlinear_arith)
        requires x0 == w * (x0 / w) + 0, x1 == w * (x1 / w) + 0, x2 == w * (x2 / w) + 0, q == x0 / w + x1 / w + x2 / w;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(q, w);
    assert((w * q) % w == 0) by { vstd::arithmetic::mul::lemma_mul_is_commutative(w, q); }
}

/// `vp(p)(g)` when it applies and is well-formed.
fn vp_x(a: &AbsState, g: Fact, p: Gpr, w: i128) -> (r: Option<Fact>)
    requires a.gpr@.len() == 16, fact_wf(g), 1 <= w <= 8, narrow(a.gpr@[gi(p)]),
    ensures r matches Some(x) ==> x == vp(a@, g, p, w as int),
        r is Some <==> (vp_ok(g, p, w as int) && exp(a@, g, p, w as int) && in70(cp(a@, g, p, w as int)) && ok_f(vp(a@, g, p, w as int))),
{
    let q = if crate::taint_ops::eq_gpr(p, Gpr::Rdi) { Gpr::Rsi } else { Gpr::Rdi };
    if !(dv_x(g.t0, w) && dv_x(g.t1, w) && dv_x(g.t2, w) && off_x(g.t0, q) && off_x(g.t1, q) && off_x(g.t2, q)) { return None; }
    let (t0, t1, t2) = (mp_x(g.t0, p, w), mp_x(g.t1, p, w), mp_x(g.t2, p, w));
    let cp = co_x(g, Var::G(p));
    let cc = co_x(g, Var::G(Gpr::Rcx));
    // each rcx term is a multiple of w, so their sum is
    proof { lemma_co_dv(g, w as int); }
    let qq = divw_x(cc, w);
    let v = a.gpr[gx(p)];
    if !(cp - qq == 0 || v.range.lo == v.range.hi) { return None; }
    let r = match cb_x(g.c, cp - qq, v.range.lo, v.range.hi) {
        Some(k) => Fact { t0, t1, t2, c: k },
        None => { return None; },
    };
    proof { assert(r == vp(a@, g, p, w as int)); }
    if fact_wf_x(r) && used_x(r) { Some(r) } else { None }
}

/// Appends `gen1(a, g, w, mv)`.
fn gen1_x(a: &AbsState, g: Fact, w: i128, mv: bool, out: &mut Vec<Fact>)
    requires a.gpr@.len() == 16, fact_wf(g), 1 <= w <= 8, cnt_ok(a.gpr@[1]), narrow(a.gpr@[7]), mv ==> narrow(a.gpr@[6]),
    ensures final(out)@ == old(out)@ + gen1(a@, g, w as int, mv),
{
    let ghost o = old(out)@;
    let x1 = v1_x(a, g, w, mv);
    let x2 = vp_x(a, g, Gpr::Rdi, w);
    let x3 = if mv { vp_x(a, g, Gpr::Rsi, w) } else { None };
    if let Some(x) = x1 { out.push(x); }
    if let Some(x) = x2 { out.push(x); }
    if let Some(x) = x3 { out.push(x); }
    proof {
        let x1s = v1(a@, g, w as int, mv);
        let x2s = vp(a@, g, Gpr::Rdi, w as int);
        let x3s = vp(a@, g, Gpr::Rsi, w as int);
        let s1 = if ex1(a@, g, w as int, mv) && in70(c1(a@, g, w as int, mv)) && ok_f(x1s) { seq![x1s] } else { seq![] };
        let s2 = if vp_ok(g, Gpr::Rdi, w as int) && exp(a@, g, Gpr::Rdi, w as int) && in70(cp(a@, g, Gpr::Rdi, w as int)) && ok_f(x2s) { seq![x2s] } else { seq![] };
        let s3 = if mv && vp_ok(g, Gpr::Rsi, w as int) && exp(a@, g, Gpr::Rsi, w as int) && in70(cp(a@, g, Gpr::Rsi, w as int)) && ok_f(x3s) { seq![x3s] } else { seq![] };
        assert(out@ =~= o + (s1 + s2 + s3));
    }
}

/// `v1(g)` when it is well-formed with a used term.
fn v1_x(a: &AbsState, g: Fact, w: i128, mv: bool) -> (r: Option<Fact>)
    requires a.gpr@.len() == 16, fact_wf(g), 1 <= w <= 8, cnt_ok(a.gpr@[1]),
    ensures r matches Some(x) ==> x == v1(a@, g, w as int, mv),
        r is Some <==> (ex1(a@, g, w as int, mv) && in70(c1(a@, g, w as int, mv)) && ok_f(v1(a@, g, w as int, mv))),
{
    let (cc, cd) = (co_x(g, Var::G(Gpr::Rcx)), co_x(g, Var::G(Gpr::Rdi)));
    let cs = if mv { co_x(g, Var::G(Gpr::Rsi)) } else { 0 };
    let c = a.gpr[1];
    if !(cc - w * (cd + cs) == 0 || c.range.lo == c.range.hi) { return None; }
    let r = match cb_x(g.c, cc - w * (cd + cs), c.range.lo, c.range.hi) {
        Some(k) => Fact { t0: m1_x(g.t0), t1: m1_x(g.t1), t2: m1_x(g.t2), c: k },
        None => { return None; },
    };
    proof { assert(r == v1(a@, g, w as int, mv)); }
    if fact_wf_x(r) && used_x(r) { Some(r) } else { None }
}

/// `rep_gen` over `a.rel.facts[..k]`.
pub fn rep_gen_x(img: &crate::elf::Image, seed: &crate::seed::Seed, depth: u64, i: Instr, pc: u64, n: u64, a: &AbsState,
    b: &AbsState, out: &mut Vec<Fact>)
    requires pc + n <= u64::MAX,
    ensures final(out)@ == old(out)@ + rep_gen(crate::judge::env(*img, *seed, depth as nat), i, pc, n as nat, a@, b@),
{
    let ghost e = crate::judge::env(*img, *seed, depth as nat);
    let ghost next = (pc + n) as u64;
    let ghost o = old(out)@;
    let (w, mv) = match rep_ok_x(a, b, i) {
        Some(p) => p,
        None => { proof { assert(out@ =~= o + rep_gen(e, i, pc, n as nat, a@, b@)); } return; },
    };
    let ghost kp = |v: Var| keep_v(a@, b@, kill_keep(e, i, next, a@), v);
    let fs = crate::rel_win::facts_w_x(a);
    let mut k: usize = 0;
    while k < fs.len()
        invariant
            k <= fs@.len(), fs@ == crate::rel_win::facts_w(a@), rep_ok(a@, b@, i) == Some((w as int, mv)), 1 <= w <= 8, i is RepMovs || i is RepStos,
            kp == (|v: Var| keep_v(a@, b@, kill_keep(e, i, next, a@), v)), a.gpr@.len() == 16, b.gpr@.len() == 16,
            out@ == o + gen_n(a@, kp, w as int, mv, k as nat),
        decreases fs.len() - k,
    {
        let g = fs[k];
        let ghost before = out@;
        if fact_wf_x(g) && rk_x(a, b, mv, g, Ghost(e), Ghost(i), Ghost(next)) {
            gen1_x(a, g, w, mv, out);
        }
        proof {
            assert(gen_n(a@, kp, w as int, mv, (k + 1) as nat) == gen_n(a@, kp, w as int, mv, k as nat)
                + if fact_wf(g) && rk(mv, kp, g) { gen1(a@, g, w as int, mv) } else { seq![] });
            assert(out@ =~= o + gen_n(a@, kp, w as int, mv, (k + 1) as nat));
        }
        k += 1;
    }
}

} // verus!
