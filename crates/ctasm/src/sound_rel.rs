//! CT-ASM NUM (docs/design/ct-asm.md §15.4): the soundness of `rel`'s order and join, and of the facts' foundation.
//! The only place `rel::rel_ok` is revealed (R-A3), with the `sound_rel_*` files R1-R4 add.
//! - `lemma_fm_comb`: `l1*f1 + l2*f2` of two true facts gives a fact whose coefficients cancel against it (`zsum`).
//! - `lemma_rel_le`: the certificate's order keeps `rel_ok` (a variable `compat` in both states has one value,
//!   `lemma_rep_eq`, R-A1).
//! - `lemma_rel_join`, `lemma_cong_join_le`: the join's `rel` is below both sides.
//! - `lemma_seed_rel`: no facts hold of every state (the seed's).
//! - `lemma_rel_steps`: `rel_post`'s arms (`sound_rel_ref` for `jcc` and `cmovcc`, `sound_rel_mem` for loads, stores and
//!   control, `sound_rel_alu` for ALU, `lea`, shifts, unary and `imul`, `sound_rel_keep` for SSE, `setcc`, `bt`, `shd`, `mul`, `xchg`, `rep`).
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge::{insn_at, succ_at};
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::judge_post::post;
#[cfg(verus_keep_ghost)]
use crate::rel::*;
#[cfg(verus_keep_ghost)]
use crate::rel_ops::*;
#[cfg(verus_keep_ghost)]
use crate::seed::{read64, user_top};
#[cfg(verus_keep_ghost)]
use crate::sem::{step, MState, StepOut};
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_rd::lemma_slot_at;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{slot_at, two64};
#[cfg(verus_keep_ghost)]
use crate::theorem::ctx_of;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_mod, lemma_mod_multiples_vanish, lemma_mod_pos_bound, lemma_small_mod};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::mul::{lemma_mul_is_associative, lemma_mul_is_distributive_add};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_adds, lemma_pow2_pos, pow2};
use vstd::prelude::*;

verus! {

// ---- sums of terms ----

/// `sum of a * n(v)` over `ts`.
pub open spec fn tsum(n: spec_fn(Var) -> int, ts: Seq<(Var, int)>) -> int
    decreases ts.len(),
{
    if ts.len() == 0 { 0 } else { tsum(n, ts.drop_last()) + ts.last().1 * n(ts.last().0) }
}

/// `ts` without its terms on `v`.
pub open spec fn rm(ts: Seq<(Var, int)>, v: Var) -> Seq<(Var, int)>
    decreases ts.len(),
{
    if ts.len() == 0 { ts } else if ts.last().0 == v { rm(ts.drop_last(), v) } else { rm(ts.drop_last(), v).push(ts.last()) }
}

proof fn lemma_tsum_app(n: spec_fn(Var) -> int, x: Seq<(Var, int)>, y: Seq<(Var, int)>)
    ensures tsum(n, x + y) == tsum(n, x) + tsum(n, y),
    decreases y.len(),
{
    if y.len() == 0 {
        assert(x + y =~= x);
    } else {
        lemma_tsum_app(n, x, y.drop_last());
        assert((x + y).drop_last() =~= x + y.drop_last());
        assert((x + y).last() == y.last());
    }
}

proof fn lemma_tsum3(n: spec_fn(Var) -> int, g: Fact, l: int)
    ensures tsum(n, scale(g, l)) == l * lin(n, g),
{
    let t = scale(g, l);
    assert(t.drop_last().drop_last().drop_last().len() == 0);
    reveal_with_fuel(tsum, 4);
    let (a0, a1, a2) = (g.t0.a as int, g.t1.a as int, g.t2.a as int);
    let (x0, x1, x2) = (n(g.t0.v), n(g.t1.v), n(g.t2.v));
    lemma_mul_is_associative(l, a0, x0);
    lemma_mul_is_associative(l, a1, x1);
    lemma_mul_is_associative(l, a2, x2);
    lemma_mul_is_distributive_add(l, a0 * x0, a1 * x1);
    lemma_mul_is_distributive_add(l, a0 * x0 + a1 * x1, a2 * x2);
}

proof fn lemma_rm_sum(n: spec_fn(Var) -> int, ts: Seq<(Var, int)>, v: Var)
    ensures tsum(n, ts) == tsum(n, rm(ts, v)) + csum(ts, v) * n(v), rm(ts, v).len() <= ts.len(),
    decreases ts.len(),
{
    if ts.len() > 0 {
        let p = ts.drop_last();
        let t = ts.last();
        lemma_rm_sum(n, p, v);
        if t.0 == v {
            assert((csum(p, v) + t.1) * n(v) == csum(p, v) * n(v) + t.1 * n(v)) by (nonlinear_arith);
        } else {
            assert(rm(p, v).push(t).drop_last() =~= rm(p, v));
        }
    }
}

proof fn lemma_rm_csum(ts: Seq<(Var, int)>, v: Var, w: Var)
    requires w != v,
    ensures csum(rm(ts, v), w) == csum(ts, w),
    decreases ts.len(),
{
    if ts.len() > 0 {
        lemma_rm_csum(ts.drop_last(), v, w);
        if ts.last().0 != v {
            assert(rm(ts.drop_last(), v).push(ts.last()).drop_last() =~= rm(ts.drop_last(), v));
        }
    }
}

proof fn lemma_rm_at(ts: Seq<(Var, int)>, v: Var, i: int) -> (j: int)
    requires 0 <= i < rm(ts, v).len(),
    ensures 0 <= j < ts.len(), ts[j] == rm(ts, v)[i], rm(ts, v)[i].0 != v,
    decreases ts.len(),
{
    let p = ts.drop_last();
    if ts.last().0 == v {
        lemma_rm_at(p, v, i)
    } else if i == rm(p, v).len() {
        ts.len() - 1
    } else {
        lemma_rm_at(p, v, i)
    }
}

/// Terms whose coefficients cancel variable by variable sum to 0.
proof fn lemma_zsum(n: spec_fn(Var) -> int, ts: Seq<(Var, int)>)
    requires zsum(ts),
    ensures tsum(n, ts) == 0,
    decreases ts.len(),
{
    if ts.len() > 0 {
        let v = ts.last().0;
        assert(csum(ts, ts[ts.len() - 1].0) == 0);
        lemma_rm_sum(n, ts, v);
        lemma_rm_sum(n, ts.drop_last(), v);
        let r = rm(ts, v);
        assert forall|i: int| 0 <= i < r.len() implies csum(r, #[trigger] r[i].0) == 0 by {
            let j = lemma_rm_at(ts, v, i);
            lemma_rm_csum(ts, v, r[i].0);
            assert(csum(ts, ts[j].0) == 0);
        }
        lemma_zsum(n, r);
    }
}

/// §15.4 `lemma_fm_comb`: `l1*f1 + l2*f2` of two true facts is true.
pub proof fn lemma_fm_comb(n: spec_fn(Var) -> int, f1: Fact, f2: Fact, g: Fact, l1: int, l2: int)
    requires comb_ok(f1, f2, g, l1, l2), holds(n, f1), holds(n, f2),
    ensures holds(n, g),
{
    lemma_zsum(n, comb_terms(f1, f2, g, l1, l2));
    lemma_tsum_app(n, scale(f1, l1) + scale(f2, l2), scale(g, -1));
    lemma_tsum_app(n, scale(f1, l1), scale(f2, l2));
    lemma_tsum3(n, f1, l1);
    lemma_tsum3(n, f2, l2);
    lemma_tsum3(n, g, -1);
    let (x1, x2) = (lin(n, f1), lin(n, f2));
    assert(l1 * x1 + l1 * f1.c <= 0) by (nonlinear_arith) requires l1 >= 0, x1 + f1.c <= 0;
    assert(l2 * x2 + l2 * f2.c <= 0) by (nonlinear_arith) requires l2 >= 0, x2 + f2.c <= 0;
}

// ---- one value per variable (R-A1) ----

/// R0's representative (`rel::rep`, anchored at a window's `lo`) is NUM-W's (`sound::num_rep`): a number `x`
/// describes has `num_rep` as its representative under any window `y` from at or below `x`'s `lo` past `x`'s top
/// (`x`'s own included).
pub proof fn lemma_rep_num(f: Frame, x: AbsVal, y: AbsVal, v: u64)
    requires x.kind is Num, y.kind is Num, val_ok(f, x, v), y.range.lo <= x.range.lo, x.range.hi < y.range.lo + two64(),
    ensures rep(f, y, v) == num_rep(x.range, v),
{
    let m = two64();
    let r = num_rep(x.range, v);
    crate::sound_val::lemma_win_val(f, x, v);
    assert(0 <= r - y.range.lo < m);
    if r == v as int {
        lemma_small_mod((v as int - y.range.lo) as nat, m as nat);
    } else {
        assert(v as int - y.range.lo == m * 1 + (r - y.range.lo));
        lemma_mod_multiples_vanish(1, r - y.range.lo, m);
        lemma_small_mod((r - y.range.lo) as nat, m as nat);
    }
}

/// LEN-NUM: both representatives are the unsigned value.
proof fn lemma_len_num(f: Frame, x: AbsVal, y: AbsVal, v: u64)
    requires len_num(x, y), val_ok(f, x, v), forall|r: Region| r is Len ==> 0 <= #[trigger] base(f, r) <= user_top(),
    ensures rep(f, x, v) == rep(f, y, v),
{
    let m = two64();
    let r = x.kind->Ptr_0;
    let o = choose|o: int| #[trigger] ptr_off(f, r, o, v) && x.range.lo <= o <= x.range.hi && lt_ok(f, x.range.lt, o);
    let p = base(f, r) + o;
    lemma_small_mod(p as nat, m as nat);
    assert(v as int == p);
    assert(v as int - base(f, r) - x.range.lo == o - x.range.lo);
    lemma_small_mod((o - x.range.lo) as nat, m as nat);
    lemma_small_mod(v as nat, m as nat);
}

/// A view's length is at most `user_top`.
proof fn lemma_len_base(e: Env, f: Frame, a: AbsSt, s: MState)
    requires desc(e, f, a, s),
    ensures forall|r: Region| r is Len ==> 0 <= #[trigger] base(f, r) <= user_top(),
{
    assert(frame_ok(e, f, s));
    assert forall|r: Region| r is Len implies 0 <= #[trigger] base(f, r) <= user_top() by {
        let k = r->Len_0;
        if k < f.views.len() { assert(f.views[k as int].0 + f.views[k as int].1 <= 0x1_0000_0000_0000_0000int); }
    }
}

/// A value `x` describes has the same representative under any `y` it is `win_le` to.
pub proof fn lemma_rep_eq(f: Frame, x: AbsVal, y: AbsVal, v: u64)
    requires win_le(x, y), val_ok(f, x, v), forall|r: Region| r is Len ==> 0 <= #[trigger] base(f, r) <= user_top(),
    ensures rep(f, x, v) == rep(f, y, v),
{
    let m = two64();
    if len_num(x, y) {
        lemma_len_num(f, x, y, v);
        return;
    }
    match x.kind {
        Kind::Num => {
            lemma_rep_num(f, x, x, v);
            lemma_rep_num(f, x, y, v);
        },
        Kind::Ptr(r) => {
            let o = choose|o: int| #[trigger] ptr_off(f, r, o, v) && x.range.lo <= o <= x.range.hi && lt_ok(f, x.range.lt, o);
            let p = base(f, r) + o;
            lemma_fundamental_div_mod(p, m);
            let q = p / m;
            assert(v as int == p % m);
            assert(v as int - base(f, r) - x.range.lo == m * (-q) + (o - x.range.lo));
            assert(v as int - base(f, r) - y.range.lo == m * (-q) + (o - y.range.lo));
            lemma_mod_multiples_vanish(-q, o - x.range.lo, m);
            lemma_mod_multiples_vanish(-q, o - y.range.lo, m);
            lemma_small_mod((o - x.range.lo) as nat, m as nat);
            lemma_small_mod((o - y.range.lo) as nat, m as nat);
        },
        _ => {},
    }
}

/// A variable `compat` from `a` to `b` has one value in a state `a` describes (and in `a1`, with `a`'s registers and
/// slots).
pub proof fn lemma_val_eq(e: Env, f: Frame, a: AbsSt, a1: AbsSt, b: AbsSt, s: MState, v: Var)
    requires desc(e, f, a, s), compat(a.gpr, a.stk, b.gpr, b.stk, v), a1.gpr == a.gpr, a1.stk == a.stk,
    ensures val(e, f, a1, s, v) == val(e, f, b, s, v),
{
    lemma_len_base(e, f, a, s);
    match v {
        Var::G(r) => {
            let k = gpr_index(r) as int;
            assert(0 <= k < 16);
            assert(val_ok(f, a.gpr[k], s.gpr[k]));
            lemma_rep_eq(f, a.gpr[k], b.gpr[k], s.gpr[k]);
        },
        Var::S(o) => {
            if in_slot(e, f, o as int) {
                let x = read64(s, addr(f, Region::Stack, o as int))->Some_0;
                if slot_at(a.stk, o as int) is Some {
                    let k = lemma_slot_at(a.stk, o as int);
                    assert(slot_ok(e, f, a.stk[k], s));
                    assert(val_ok(f, slot_av(a.stk, o as int), x));
                } else {
                    assert(val_ok(f, rep_top(), x));
                }
                lemma_rep_eq(f, slot_av(a.stk, o as int), slot_av(b.stk, o as int), x);
            }
        },
        Var::L(_) => {},
    }
}

proof fn lemma_cong_le_holds(z: int, x: Cong, y: Cong)
    requires cong_le(x, y), z % (pow2(x.t as nat) as int) == x.r as int,
    ensures z % (pow2(y.t as nat) as int) == y.r as int,
{
    let (ty, d) = (y.t as nat, (x.t - y.t) as nat);
    lemma_pow2_adds(ty, d);
    lemma_pow2_pos(ty);
    lemma_pow2_pos(d);
    assert(ty + d == x.t as nat);
    assert(pow2(ty) * pow2(d) == pow2(x.t as nat));
    lemma_mod_mod(z, pow2(ty) as int, pow2(d) as int);
}

/// The variables a fact uses have one value.
proof fn lemma_fact_vals(e: Env, f: Frame, a: AbsSt, a1: AbsSt, b: AbsSt, s: MState, g: Fact)
    requires desc(e, f, a, s), fact_compat(a.gpr, a.stk, b.gpr, b.stk, g), a1.gpr == a.gpr, a1.stk == a.stk,
    ensures
        g.t0.a == 0 || val(e, f, a1, s, g.t0.v) == val(e, f, b, s, g.t0.v),
        g.t1.a == 0 || val(e, f, a1, s, g.t1.v) == val(e, f, b, s, g.t1.v),
        g.t2.a == 0 || val(e, f, a1, s, g.t2.v) == val(e, f, b, s, g.t2.v),
{
    if g.t0.a != 0 { lemma_val_eq(e, f, a, a1, b, s, g.t0.v); }
    if g.t1.a != 0 { lemma_val_eq(e, f, a, a1, b, s, g.t1.v); }
    if g.t2.a != 0 { lemma_val_eq(e, f, a, a1, b, s, g.t2.v); }
}

proof fn lemma_term_eq(na: spec_fn(Var) -> int, nb: spec_fn(Var) -> int, t: Term)
    requires t.a == 0 || na(t.v) == nb(t.v),
    ensures t.a as int * na(t.v) == t.a as int * nb(t.v),
{
    if t.a == 0 {
        assert(0 * na(t.v) == 0 && 0 * nb(t.v) == 0);
    }
}

/// A fact `got` from facts that hold under `na` holds under `nb`, which agrees with `na` on its variables.
proof fn lemma_rel_le_fact(na: spec_fn(Var) -> int, nb: spec_fn(Var) -> int, a: AbsSt, r: NumRelS, b: AbsSt, g: Fact)
    requires got(a, r, b, g), forall|i: int| 0 <= i < r.facts.len() ==> holds(na, #[trigger] r.facts[i]),
        g.t0.a == 0 || na(g.t0.v) == nb(g.t0.v), g.t1.a == 0 || na(g.t1.v) == nb(g.t1.v), g.t2.a == 0 || na(g.t2.v) == nb(g.t2.v),
    ensures holds(nb, g),
{
    let (i1, i2, l1, l2) = choose|i1: int, i2: int, l1: int, l2: int| 0 <= i1 < r.facts.len() && 0 <= i2 < r.facts.len()
        && #[trigger] comb_ok(r.facts[i1], r.facts[i2], g, l1, l2);
    lemma_fm_comb(na, r.facts[i1], r.facts[i2], g, l1, l2);
    lemma_term_eq(na, nb, g.t0);
    lemma_term_eq(na, nb, g.t1);
    lemma_term_eq(na, nb, g.t2);
    assert(lin(na, g) == lin(nb, g));
}

/// A congruence `cong_got` from congruences that hold holds.
#[verifier::spinoff_prover]
proof fn lemma_rel_le_cong(e: Env, f: Frame, a: AbsSt, r: NumRelS, b: AbsSt, s: MState, c: Cong)
    requires cong_got(a, r, b, c), desc(e, f, a, s),
        forall|i: int| 0 <= i < r.cong.len() ==> cong_holds(nu(e, f, with_rel(a, r), s), #[trigger] r.cong[i]),
    ensures cong_holds(nu(e, f, b, s), c),
{
    let na = nu(e, f, with_rel(a, r), s);
    let i = choose|i: int| 0 <= i < r.cong.len() && #[trigger] cong_le(r.cong[i], c);
    lemma_val_eq(e, f, a, with_rel(a, r), b, s, c.v);
    lemma_cong_le_holds(na(c.v), r.cong[i], c);
}

/// §15.4 `lemma_rel_le`: the certificate's order keeps the facts holding.
#[verifier::spinoff_prover]
pub proof fn lemma_rel_le(e: Env, f: Frame, a: AbsSt, r: NumRelS, b: AbsSt, s: MState)
    requires rel_le_cert(a, r, b), desc(e, f, a, s), rel_ok(e, f, with_rel(a, r), s),
    ensures rel_ok(e, f, b, s),
{
    reveal(rel_ok);
    assert(with_rel(a, r).rel == r);
    assert forall|j: int| 0 <= j < b.rel.facts.len() implies holds(nu(e, f, b, s), #[trigger] b.rel.facts[j]) by {
        assert(got(a, r, b, b.rel.facts[j]));
        lemma_fact_vals(e, f, a, with_rel(a, r), b, s, b.rel.facts[j]);
        lemma_rel_le_fact(nu(e, f, with_rel(a, r), s), nu(e, f, b, s), a, r, b, b.rel.facts[j]);
    }
    assert forall|j: int| 0 <= j < b.rel.cong.len() implies cong_holds(nu(e, f, b, s), #[trigger] b.rel.cong[j]) by {
        lemma_rel_le_cong(e, f, a, r, b, s, b.rel.cong[j]);
    }
}

/// §15.4 `lemma_seed_rel`: no facts hold.
pub proof fn lemma_seed_rel(e: Env, f: Frame, a: AbsSt, s: MState)
    requires a.rel == rel_none(),
    ensures rel_ok(e, f, a, s),
{
    reveal(rel_ok);
}

/// The facts' obligation: `rel_post`'s arms (`jcc`, `cmovcc`: `sound_rel_ref::lemma_rel_refine`; `rel_mem::mem_cls`:
/// `sound_rel_mem::lemma_rel_mem`; `rel_alu::alu_cls`: `sound_rel_alu::lemma_rel_alu`; `rel_keep::kcls`: `sound_rel_keep::lemma_rel_keep`), and no facts for every other
/// instruction.
pub proof fn lemma_rel_steps(e: Env)
    ensures rel_steps(e),
{
    assert forall|f: Frame, pc: u64, a: AbsSt, s: MState| #[trigger] rel_one(e, f, pc, a, s) by {
        if let Some((i, n)) = insn_at(e.img, pc) {
            if let Some(succ) = post(e, i, pc, n, a) {
                if let StepOut::Next(t, ev) = step(ctx_of(e.img, e.seed, f.b), s) {
                    if at_pc(e, f, pc, s) && desc(e, f, a, s) && rel_ok(e, f, a, s) {
                        assert forall|j: int| #[trigger] at_succ(e, f, succ, j, t) implies rel_ok(e, f, succ_at(e, i, pc, n, a, succ, j), t) by {
                            if i is Jcc || i is Cmov {
                                crate::sound_rel_ref::lemma_rel_refine(e, f, pc, a, s, i, n, succ, t, j);
                            } else if crate::rel_mem::mem_cls(i) {
                                crate::sound_rel_mem::lemma_rel_mem(e, f, pc, a, s, i, n, succ, t, ev, j);
                            } else if crate::rel_alu::alu_cls(i) {
                                crate::sound_rel_alu::lemma_rel_alu(e, f, pc, a, s, i, n, succ, t, j);
                            } else if crate::rel_keep::kcls(i) {
                                crate::sound_rel_keep::lemma_rel_keep(e, f, pc, a, s, i, n, succ, t, j);
                            } else {
                                lemma_seed_rel(e, f, succ_at(e, i, pc, n, a, succ, j), t);
                            }
                        }
                    }
                }
            }
        }
    }
}

// ---- the join ----

pub proof fn lemma_cong_at(cs: Seq<Cong>, v: Var) -> (k: int)
    requires cong_at(cs, v) is Some,
    ensures 0 <= k < cs.len(), cs[k] == cong_at(cs, v)->Some_0, cs[k].v == v,
    decreases cs.len(),
{
    if cs.last().v == v {
        cs.len() - 1
    } else {
        lemma_cong_at(cs.drop_last(), v)
    }
}

proof fn lemma_cj(r1: int, r2: int, t: nat)
    ensures cj(r1, r2, t) <= t, cj(r1, r2, t) == 0 || r1 % (pow2(cj(r1, r2, t)) as int) == r2 % (pow2(cj(r1, r2, t)) as int),
    decreases t,
{
    if t > 0 && r1 % (pow2(t) as int) != r2 % (pow2(t) as int) {
        lemma_cj(r1, r2, (t - 1) as nat);
    }
}

/// §15.4 `lemma_cong_join_le`: the joined congruence follows from both sides'.
pub proof fn lemma_cong_join_le(x: Cong, y: Cong)
    requires x.v == y.v, x.t <= 6, y.t <= 6,
    ensures cong_le(x, cong_join(x, y)), cong_le(y, cong_join(x, y)),
{
    let t = cj(x.r as int, y.r as int, if x.t <= y.t { x.t as nat } else { y.t as nat });
    lemma_cj(x.r as int, y.r as int, if x.t <= y.t { x.t as nat } else { y.t as nat });
    lemma2_to64();
    lemma_pow2_pos(t);
    lemma_mod_pos_bound(x.r as int, pow2(t) as int);
    assert(pow2(t) <= 64);
    if t == 0 {
        assert(x.r as int % 1 == 0 && y.r as int % 1 == 0);
    }
}

/// §15.4 `lemma_rel_join`: the join's `rel` (`rel_meet`) is below both sides in infer's order.
pub proof fn lemma_rel_join(a: AbsSt, b: AbsSt, j: AbsSt)
    requires j.rel == rel_meet(a, b, j.gpr, j.stk),
    ensures rel_le(a, j), rel_le(b, j),
{
    let pf = |x: Fact| keep_fact(a, b, j.gpr, j.stk, x);
    let pc = |x: Cong| keep_cong(a, b, j.gpr, j.stk, x);
    let mc = |x: Cong| cong_join(x, cong_at(b.rel.cong, x.v)->Some_0);
    assert(j.rel.facts == a.rel.facts.filter(pf));
    assert(j.rel.cong == a.rel.cong.filter(pc).map_values(mc));
    assert forall|i: int| 0 <= i < j.rel.facts.len() implies #[trigger] fact_in(a, j, j.rel.facts[i]) by {
        a.rel.facts.lemma_filter_pred(pf, i);
    }
    assert forall|i: int| 0 <= i < j.rel.facts.len() implies #[trigger] fact_in(b, j, j.rel.facts[i]) by {
        a.rel.facts.lemma_filter_pred(pf, i);
    }
    let fc = a.rel.cong.filter(pc);
    assert forall|i: int| 0 <= i < j.rel.cong.len() implies cong_got(a, a.rel, j, #[trigger] j.rel.cong[i]) && cong_got(b, b.rel, j, j.rel.cong[i]) by {
        a.rel.cong.lemma_filter_len(pc);
        a.rel.cong.lemma_filter_pred(pc, i);
        let x = fc[i];
        let y = cong_at(b.rel.cong, x.v)->Some_0;
        assert(j.rel.cong[i] == cong_join(x, y));
        let kb = lemma_cong_at(b.rel.cong, x.v);
        let ka = choose|k: int| 0 <= k < a.rel.cong.len() && a.rel.cong[k] == x;
        lemma_cong_join_le(x, y);
        assert(cong_le(a.rel.cong[ka], j.rel.cong[i]));
        assert(cong_le(b.rel.cong[kb], j.rel.cong[i]));
    }
}

} // verus!
