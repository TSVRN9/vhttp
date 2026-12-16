//! CT-ASM NUM-A (ruling COORD-CT34 (d)): `rel_rep::rep_gen`'s facts hold after the `rep` step. With `sound_rel` and its
//! siblings, a place `rel::rel_ok` is revealed (R-A3).
//! - `lemma_moved`: `rep_ok`'s windows make the pointer move an integer equation, `p' = p + w*k` with `k` the count
//!   (`sound_rel_alu::lemma_exact` at `Aff { y: p, sy: 1, z: rcx, sz: w, c: 0 }`).
//! - `lemma_t1` / `lemma_tp`: one term of `v1` / `vp(p)` over the values before (`na`) and after (`nb`).
//! - `lemma_v1` / `lemma_vp`: the rewritten fact holds, the left-over value bounded by its window (`lemma_bnd`).
//! - `lemma_rep_gen`: every generated fact holds (called from `sound_rel_keep::lemma_keep_kept`).
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::rel::*;
#[cfg(verus_keep_ghost)]
use crate::rel_alu::{gi, Aff};
#[cfg(verus_keep_ghost)]
use crate::rel_keep::kill_keep;
#[cfg(verus_keep_ghost)]
use crate::rel_mem::keep_v;
#[cfg(verus_keep_ghost)]
use crate::rel_rep::*;
#[cfg(verus_keep_ghost)]
use crate::rel_x::fact_wf;
#[cfg(verus_keep_ghost)]
use crate::seed_wit::lemma_gpr_of;
#[cfg(verus_keep_ghost)]
use crate::sem::MState;
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_rel_mem::same_at;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
use vstd::prelude::*;

verus! {

/// The step over the values: the count is `k`, the moved pointers advance by `w*k`.
pub open spec fn moved(na: spec_fn(Var) -> int, nb: spec_fn(Var) -> int, w: int, mv: bool, k: int) -> bool {
    &&& na(Var::G(Gpr::Rcx)) == k
    &&& nb(Var::G(Gpr::Rdi)) == na(Var::G(Gpr::Rdi)) + w * k
    &&& mv ==> nb(Var::G(Gpr::Rsi)) == na(Var::G(Gpr::Rsi)) + w * k
}

/// A term on a variable the step does not move means the same after it.
pub open spec fn tk(na: spec_fn(Var) -> int, nb: spec_fn(Var) -> int, mv: bool, t: Term) -> bool {
    t.a == 0 || mvd(mv, t.v) || nb(t.v) == na(t.v)
}

/// `m*x` is at least `bnd(m, lo, hi)` for `x` in `[lo, hi]`.
proof fn lemma_bnd(m: int, lo: int, hi: int, x: int)
    requires lo <= x <= hi,
    ensures bnd(m, lo, hi) <= m * x,
{
    if m >= 0 {
        assert(m * lo <= m * x) by (nonlinear_arith) requires m >= 0, lo <= x;
    } else {
        assert(m * hi <= m * x) by (nonlinear_arith) requires m < 0, x <= hi;
    }
}

/// One term of `v1`.
proof fn lemma_t1(na: spec_fn(Var) -> int, nb: spec_fn(Var) -> int, w: int, mv: bool, k: int, t: Term)
    requires moved(na, nb, w, mv, k), tk(na, nb, mv, t),
    ensures
        m1(t).a * nb(m1(t).v) == t.a * na(t.v) - (if t.v == Var::G(Gpr::Rcx) { t.a as int } else { 0 }) * k
            + w * k * (if t.v == Var::G(Gpr::Rdi) || (mv && t.v == Var::G(Gpr::Rsi)) { t.a as int } else { 0 }),
{
    let a = t.a as int;
    if t.v == Var::G(Gpr::Rcx) {
        assert(a * na(t.v) - a * k == 0);
    } else if t.v == Var::G(Gpr::Rdi) || (mv && t.v == Var::G(Gpr::Rsi)) {
        let x = na(t.v);
        assert(a * (x + w * k) == a * x + w * k * a) by (nonlinear_arith);
    } else if a == 0 {
        assert(0 * nb(t.v) == 0 * na(t.v));
    }
}

/// `v1(g)` holds after the step.
#[verifier::spinoff_prover]
proof fn lemma_v1(na: spec_fn(Var) -> int, nb: spec_fn(Var) -> int, a: AbsSt, g: Fact, w: int, mv: bool, k: int)
    requires moved(na, nb, w, mv, k), tk(na, nb, mv, g.t0), tk(na, nb, mv, g.t1), tk(na, nb, mv, g.t2), holds(na, g),
        a.gpr[1].range.lo <= k <= a.gpr[1].range.hi, in70(c1(a, g, w, mv)),
    ensures holds(nb, v1(a, g, w, mv)),
{
    lemma_t1(na, nb, w, mv, k, g.t0);
    lemma_t1(na, nb, w, mv, k, g.t1);
    lemma_t1(na, nb, w, mv, k, g.t2);
    let x = v1(a, g, w, mv);
    let (cc, cp) = (co(g, Var::G(Gpr::Rcx)), cpt(g, mv));
    let p0 = if g.t0.v == Var::G(Gpr::Rdi) || (mv && g.t0.v == Var::G(Gpr::Rsi)) { g.t0.a as int } else { 0 };
    let p1 = if g.t1.v == Var::G(Gpr::Rdi) || (mv && g.t1.v == Var::G(Gpr::Rsi)) { g.t1.a as int } else { 0 };
    let p2 = if g.t2.v == Var::G(Gpr::Rdi) || (mv && g.t2.v == Var::G(Gpr::Rsi)) { g.t2.a as int } else { 0 };
    let r0 = if g.t0.v == Var::G(Gpr::Rcx) { g.t0.a as int } else { 0 };
    let r1 = if g.t1.v == Var::G(Gpr::Rcx) { g.t1.a as int } else { 0 };
    let r2 = if g.t2.v == Var::G(Gpr::Rcx) { g.t2.a as int } else { 0 };
    assert(p0 + p1 + p2 == cp);
    assert(r0 + r1 + r2 == cc);
    assert(r0 * k + r1 * k + r2 * k == cc * k && w * k * p0 + w * k * p1 + w * k * p2 == w * k * cp) by (nonlinear_arith)
        requires p0 + p1 + p2 == cp, r0 + r1 + r2 == cc;
    let m = m1c(g, w, mv);
    assert(w * k * cp - cc * k == 0 - m * k) by (nonlinear_arith) requires m == cc - w * cp;
    lemma_bnd(m, a.gpr[1].range.lo as int, a.gpr[1].range.hi as int, k);
    assert(lin(nb, x) == lin(na, g) - cc * k + w * k * cp);
    assert(x.c as int == g.c + bnd(m, a.gpr[1].range.lo as int, a.gpr[1].range.hi as int));
}

/// One term of `vp(p)`.
proof fn lemma_tp(na: spec_fn(Var) -> int, nb: spec_fn(Var) -> int, w: int, mv: bool, k: int, p: Gpr, t: Term)
    requires moved(na, nb, w, mv, k), tk(na, nb, mv, t), 1 <= w <= 8, p == Gpr::Rdi || (mv && p == Gpr::Rsi), dv(t, w),
        off(t, oth(p)),
    ensures
        mp(t, p, w).a * nb(mp(t, p, w).v) == t.a * na(t.v) - (if t.v == Var::G(p) { t.a as int } else { 0 }) * na(Var::G(p))
            + (if t.v == Var::G(Gpr::Rcx) { t.a as int / w } else { 0 }) * na(Var::G(p)),
{
    let a = t.a as int;
    let x = na(Var::G(p));
    if t.v == Var::G(p) {
    } else if t.v == Var::G(Gpr::Rcx) {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a, w);
        let q = a / w;
        assert(-0x8000_0000_0000_0000 <= q <= 0x7fff_ffff_ffff_ffff) by (nonlinear_arith)
            requires a == w * q, 1 <= w, -0x8000_0000_0000_0000 <= a <= 0x7fff_ffff_ffff_ffff;
        assert(mp(t, p, w).a as int == q);
        assert(q * (x + w * k) == a * k + q * x) by (nonlinear_arith) requires a == w * q;
    } else if a == 0 {
        assert(0 * nb(t.v) == 0 * na(t.v));
    } else {
        assert(!mvd(mv, t.v));
    }
}

/// `vp(p)(g)` holds after the step.
#[verifier::spinoff_prover]
proof fn lemma_vp(na: spec_fn(Var) -> int, nb: spec_fn(Var) -> int, a: AbsSt, g: Fact, p: Gpr, w: int, mv: bool, k: int)
    requires moved(na, nb, w, mv, k), tk(na, nb, mv, g.t0), tk(na, nb, mv, g.t1), tk(na, nb, mv, g.t2), holds(na, g),
        1 <= w <= 8, p == Gpr::Rdi || (mv && p == Gpr::Rsi), vp_ok(g, p, w),
        a.gpr[gi(p)].range.lo <= na(Var::G(p)) <= a.gpr[gi(p)].range.hi, in70(cp(a, g, p, w)),
    ensures holds(nb, vp(a, g, p, w)),
{
    lemma_tp(na, nb, w, mv, k, p, g.t0);
    lemma_tp(na, nb, w, mv, k, p, g.t1);
    lemma_tp(na, nb, w, mv, k, p, g.t2);
    let x = vp(a, g, p, w);
    let y = na(Var::G(p));
    let r = Var::G(Gpr::Rcx);
    let cc = co(g, r);
    let r0 = if g.t0.v == r { g.t0.a as int } else { 0 };
    let r1 = if g.t1.v == r { g.t1.a as int } else { 0 };
    let r2 = if g.t2.v == r { g.t2.a as int } else { 0 };
    let q0 = if g.t0.v == r { g.t0.a as int / w } else { 0 };
    let q1 = if g.t1.v == r { g.t1.a as int / w } else { 0 };
    let q2 = if g.t2.v == r { g.t2.a as int / w } else { 0 };
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(g.t0.a as int, w);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(g.t1.a as int, w);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(g.t2.a as int, w);
    assert(r0 == w * q0 && r1 == w * q1 && r2 == w * q2);
    assert(cc == w * (q0 + q1 + q2)) by (nonlinear_arith) requires cc == r0 + r1 + r2, r0 == w * q0, r1 == w * q1, r2 == w * q2;
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish(q0 + q1 + q2, w);
    assert(cc / w == q0 + q1 + q2);
    let cq = co(g, Var::G(p));
    let s0 = if g.t0.v == Var::G(p) { g.t0.a as int } else { 0 };
    let s1 = if g.t1.v == Var::G(p) { g.t1.a as int } else { 0 };
    let s2 = if g.t2.v == Var::G(p) { g.t2.a as int } else { 0 };
    let m = cq - cc / w;
    assert(s0 * y + s1 * y + s2 * y - (q0 * y + q1 * y + q2 * y) == m * y) by (nonlinear_arith)
        requires s0 + s1 + s2 == cq, q0 + q1 + q2 == cc / w, m == cq - cc / w;
    lemma_bnd(m, a.gpr[gi(p)].range.lo as int, a.gpr[gi(p)].range.hi as int, y);
    assert(lin(nb, x) == lin(na, g) - m * y);
    assert(x.c as int == g.c + bnd(m, a.gpr[gi(p)].range.lo as int, a.gpr[gi(p)].range.hi as int));
}

/// Every fact `gen1` gives holds after the step.
proof fn lemma_gen1(na: spec_fn(Var) -> int, nb: spec_fn(Var) -> int, a: AbsSt, g: Fact, w: int, mv: bool, k: int)
    requires moved(na, nb, w, mv, k), tk(na, nb, mv, g.t0), tk(na, nb, mv, g.t1), tk(na, nb, mv, g.t2), holds(na, g),
        1 <= w <= 8, a.gpr[1].range.lo <= k <= a.gpr[1].range.hi,
        a.gpr[gi(Gpr::Rdi)].range.lo <= na(Var::G(Gpr::Rdi)) <= a.gpr[gi(Gpr::Rdi)].range.hi,
        mv ==> a.gpr[gi(Gpr::Rsi)].range.lo <= na(Var::G(Gpr::Rsi)) <= a.gpr[gi(Gpr::Rsi)].range.hi,
    ensures forall|j: int| 0 <= j < gen1(a, g, w, mv).len() ==> holds(nb, #[trigger] gen1(a, g, w, mv)[j]),
{
    let x1 = v1(a, g, w, mv);
    let x2 = vp(a, g, Gpr::Rdi, w);
    let x3 = vp(a, g, Gpr::Rsi, w);
    let s1 = if ex1(a, g, w, mv) && in70(c1(a, g, w, mv)) && ok_f(x1) { seq![x1] } else { seq![] };
    let s2 = if vp_ok(g, Gpr::Rdi, w) && exp(a, g, Gpr::Rdi, w) && in70(cp(a, g, Gpr::Rdi, w)) && ok_f(x2) { seq![x2] } else { seq![] };
    let s3 = if mv && vp_ok(g, Gpr::Rsi, w) && exp(a, g, Gpr::Rsi, w) && in70(cp(a, g, Gpr::Rsi, w)) && ok_f(x3) { seq![x3] } else { seq![] };
    if s1.len() > 0 { lemma_v1(na, nb, a, g, w, mv, k); }
    if s2.len() > 0 { lemma_vp(na, nb, a, g, Gpr::Rdi, w, mv, k); }
    if s3.len() > 0 { lemma_vp(na, nb, a, g, Gpr::Rsi, w, mv, k); }
    let all = s1 + s2 + s3;
    assert(gen1(a, g, w, mv) == all);
    assert forall|j: int| 0 <= j < all.len() implies holds(nb, #[trigger] all[j]) by {
        if j < s1.len() { assert(all[j] == s1[j]); } else if j < s1.len() + s2.len() { assert(all[j] == s2[j - s1.len()]); }
        else { assert(all[j] == s3[j - s1.len() - s2.len()]); }
    }
}

/// Every fact `gen_n` gives holds after the step.
proof fn lemma_gen_n(na: spec_fn(Var) -> int, nb: spec_fn(Var) -> int, a: AbsSt, kp: spec_fn(Var) -> bool, w: int, mv: bool,
    k: int, m: nat)
    requires moved(na, nb, w, mv, k), 1 <= w <= 8, a.gpr[1].range.lo <= k <= a.gpr[1].range.hi,
        a.gpr[gi(Gpr::Rdi)].range.lo <= na(Var::G(Gpr::Rdi)) <= a.gpr[gi(Gpr::Rdi)].range.hi,
        mv ==> a.gpr[gi(Gpr::Rsi)].range.lo <= na(Var::G(Gpr::Rsi)) <= a.gpr[gi(Gpr::Rsi)].range.hi,
        forall|j: int| 0 <= j < crate::rel_win::facts_w(a).len() ==> holds(na, #[trigger] crate::rel_win::facts_w(a)[j]),
        forall|v: Var| #[trigger] kp(v) ==> nb(v) == na(v),
    ensures forall|j: int| 0 <= j < gen_n(a, kp, w, mv, m).len() ==> holds(nb, #[trigger] gen_n(a, kp, w, mv, m)[j]),
    decreases m,
{
    let fs = crate::rel_win::facts_w(a);
    if m > 0 && m <= fs.len() {
        let m1 = (m - 1) as nat;
        lemma_gen_n(na, nb, a, kp, w, mv, k, m1);
        let g = fs[m1 as int];
        let p = gen_n(a, kp, w, mv, m1);
        let q = if fact_wf(g) && rk(mv, kp, g) { gen1(a, g, w, mv) } else { seq![] };
        if fact_wf(g) && rk(mv, kp, g) {
            assert(holds(na, g));
            lemma_gen1(na, nb, a, g, w, mv, k);
        }
        assert(gen_n(a, kp, w, mv, m) == p + q);
        assert forall|j: int| 0 <= j < (p + q).len() implies holds(nb, #[trigger] (p + q)[j]) by {
            if j < p.len() { assert((p + q)[j] == p[j]); } else { assert((p + q)[j] == q[j - p.len()]); }
        }
    }
}

/// `rep_ok`'s windows make each moved pointer's representative move by `w*k`, `k` the count's.
proof fn lemma_moved(f: Frame, a: AbsSt, b: AbsSt, s: MState, t: MState, p: Gpr, w: int)
    requires a.gpr.len() == 16, b.gpr.len() == 16, cnt_ok(a.gpr[1]), mv_ok(a, b, p, w), 1 <= w <= 8,
        val_ok(f, a.gpr[gi(p)], s.gpr[gi(p)]), val_ok(f, a.gpr[1], s.gpr[1]),
        t.gpr[gi(p)] == crate::sem_core::wrap(s.gpr[gi(p)] + w * s.gpr[1]),
    ensures rep(f, b.gpr[gi(p)], t.gpr[gi(p)]) == rep(f, a.gpr[gi(p)], s.gpr[gi(p)]) + w * rep(f, a.gpr[1], s.gpr[1]),
{
    let x = Aff { y: p, sy: 1, z: Gpr::Rcx, sz: w as i64, c: 0 };
    let (vd, vy, vz) = (b.gpr[gi(p)], a.gpr[gi(p)], a.gpr[1]);
    assert(crate::rel_alu::lin_lo(1, vy) == vy.range.lo && crate::rel_alu::lin_hi(1, vy) == vy.range.hi);
    assert(crate::rel_alu::lin_lo(w as i64, vz) == w * vz.range.lo && crate::rel_alu::lin_hi(w as i64, vz) == w * vz.range.hi);
    assert(crate::rel_alu::ex2(vd, x, vy, vz));
    crate::sound_rel_alu::lemma_exact(f, vd, x, vy, vz, t.gpr[gi(p)], s.gpr[gi(p)], s.gpr[1]);
}

/// Every fact `rep_gen` gives holds after the step.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_gen(e: Env, f: Frame, pc: u64, n: nat, i: Instr, a: AbsSt, b: AbsSt, b2: AbsSt, s: MState, t: MState)
    requires desc(e, f, a, s), rel_ok(e, f, a, s), desc(e, f, b, t), b2.gpr == b.gpr, b2.stk == b.stk,
        forall|v: Var| !kill_keep(e, i, (pc + n) as u64, a)(v) ==> #[trigger] same_at(e, f, s, t, v),
        rep_eb(i) matches Some((w, mv)) ==> t.gpr[7] == crate::sem_core::wrap(s.gpr[7] + w * s.gpr[1])
            && (mv ==> t.gpr[6] == crate::sem_core::wrap(s.gpr[6] + w * s.gpr[1])),
    ensures
        forall|j: int| 0 <= j < rep_gen(e, i, pc, n, a, b).len() ==> holds(nu(e, f, b2, t), #[trigger] rep_gen(e, i, pc, n, a, b)[j]),
{
    if let Some((w, mv)) = rep_ok(a, b, i) {
        let (na, nb) = (nu(e, f, a, s), nu(e, f, b2, t));
        let kl = kill_keep(e, i, (pc + n) as u64, a);
        let kp = |v: Var| keep_v(a, b, kl, v);
        lemma_gpr_of(Gpr::Rcx);
        lemma_gpr_of(Gpr::Rdi);
        lemma_gpr_of(Gpr::Rsi);
        assert(w == 1 || w == 2 || w == 4 || w == 8);
        assert(val_ok(f, a.gpr[1], s.gpr[1]) && val_ok(f, a.gpr[7], s.gpr[7]) && val_ok(f, a.gpr[6], s.gpr[6]));
        let k = na(Var::G(Gpr::Rcx));
        crate::sound_rel_alu::lemma_rep_in(f, a.gpr[1], s.gpr[1]);
        crate::sound_rel_alu::lemma_rep_in(f, a.gpr[7], s.gpr[7]);
        lemma_moved(f, a, b, s, t, Gpr::Rdi, w);
        if mv {
            crate::sound_rel_alu::lemma_rep_in(f, a.gpr[6], s.gpr[6]);
            lemma_moved(f, a, b, s, t, Gpr::Rsi, w);
        }
        assert(moved(na, nb, w, mv, k));
        assert forall|v: Var| #[trigger] kp(v) implies nb(v) == na(v) by {
            crate::sound_rel_mem::lemma_var_kept(e, f, a, b, b2, s, t, v);
        }
        crate::sound_rel_win::lemma_facts_w(e, f, a, s);
        lemma_gen_n(na, nb, a, kp, w, mv, k, crate::rel_win::facts_w(a).len());
    }
}

} // verus!
