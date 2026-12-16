//! CT-ASM NUM-A: `rel_upd`'s rewritten facts hold (`lemma_rws_r`, called from `sound_rel_alu::lemma_rel_alu_d`). With
//! `sound_rel` and its siblings, a place `rel::rel_ok`'s facts are proved (R-A3).
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::rel::*;
#[cfg(verus_keep_ghost)]
use crate::rel_alu::*;
#[cfg(verus_keep_ghost)]
use crate::rel_mem::keep_v;
#[cfg(verus_keep_ghost)]
use crate::rel_upd::*;
#[cfg(verus_keep_ghost)]
use crate::sound_rel_mem::lemma_filter_src;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
use vstd::prelude::*;

verus! {

/// One term's value: `t.a * n(t.v)`.
pub open spec fn tv(n: spec_fn(Var) -> int, t: Term) -> int { t.a as int * n(t.v) }

proof fn lemma_mul3(a: int, s: int, zv: int, dv: int, k: int, ta: int)
    requires k == -a * s,
    ensures a * (dv + s * zv) + (ta + k) * zv == a * dv + ta * zv,
{
    assert(a * (dv + s * zv) == a * dv + a * s * zv) by (nonlinear_arith);
    assert((ta + k) * zv == ta * zv + k * zv) by (nonlinear_arith);
    assert(k * zv == -(a * s * zv)) by (nonlinear_arith) requires k == -a * s;
}

/// The term at `s` of `rr`'s fact against `g`'s, and the others.
proof fn lemma_rr_terms(na: spec_fn(Var) -> int, nb: spec_fn(Var) -> int, g: Fact, d: Gpr, x: Aff)
    requires
        rr(g, d, x) is Some, x.z != d,
        nb(Var::G(x.z)) == na(Var::G(x.z)),
        g.t0.a == 0 || on(g.t0, d) || nb(g.t0.v) == na(g.t0.v),
        g.t1.a == 0 || on(g.t1, d) || nb(g.t1.v) == na(g.t1.v),
        g.t2.a == 0 || on(g.t2, d) || nb(g.t2.v) == na(g.t2.v),
    ensures ({
        let h = rr(g, d, x)->Some_0;
        let s = zslot(g, x.z)->Some_0;
        let k = -ad(g, d) * x.sz;
        &&& tv(nb, tslot(h, s)) == (tslot(g, s).a + k) * na(Var::G(x.z))
        &&& tv(na, tslot(g, s)) == tslot(g, s).a * na(Var::G(x.z))
        &&& !on(tslot(g, s), d)
        &&& forall|q: nat| q <= 2 && q != s ==> #[trigger] tslot(h, q) == tslot(g, q)
        &&& forall|q: nat| q <= 2 && q != s && !on(tslot(g, q), d) ==> tv(nb, #[trigger] tslot(h, q)) == tv(na, tslot(g, q))
    }),
{
    let h = rr(g, d, x)->Some_0;
    let s = zslot(g, x.z)->Some_0;
    assert forall|q: nat| q <= 2 && q != s && !on(tslot(g, q), d) implies tv(nb, #[trigger] tslot(h, q)) == tv(na, tslot(g, q)) by {
        let t = tslot(g, q);
        if t.a == 0 { assert(tv(nb, t) == 0 && tv(na, t) == 0); }
    }
    let t = tslot(g, s);
    if t.a == 0 { assert(tv(na, t) == 0); assert(t.a * na(Var::G(x.z)) == 0); }
}

/// `rr`'s fact holds after the update `d = d_old + sz*z`.
pub proof fn lemma_rr(na: spec_fn(Var) -> int, nb: spec_fn(Var) -> int, g: Fact, d: Gpr, x: Aff)
    requires
        holds(na, g), rr(g, d, x) is Some, x.z != d,
        nb(Var::G(d)) == na(Var::G(d)) + x.sz * na(Var::G(x.z)),
        nb(Var::G(x.z)) == na(Var::G(x.z)),
        g.t0.a == 0 || on(g.t0, d) || nb(g.t0.v) == na(g.t0.v),
        g.t1.a == 0 || on(g.t1, d) || nb(g.t1.v) == na(g.t1.v),
        g.t2.a == 0 || on(g.t2, d) || nb(g.t2.v) == na(g.t2.v),
    ensures holds(nb, rr(g, d, x)->Some_0),
{
    let h = rr(g, d, x)->Some_0;
    let s = zslot(g, x.z)->Some_0;
    let a = ad(g, d);
    let k = -a * x.sz;
    let (dv, zv) = (na(Var::G(d)), na(Var::G(x.z)));
    lemma_rr_terms(na, nb, g, d, x);
    // the term on `d`: its coefficient `a`, the variable `d`
    let qd: nat = if on(g.t0, d) { 0 } else if on(g.t1, d) { 1 } else { 2 };
    assert(on(tslot(g, qd), d) && tslot(g, qd).a == a && qd != s);
    assert(tslot(h, qd) == tslot(g, qd));
    assert(tv(nb, tslot(h, qd)) == a * (dv + x.sz * zv));
    assert(tv(na, tslot(g, qd)) == a * dv);
    lemma_mul3(a, x.sz as int, zv, dv, k, tslot(g, s).a as int);
    assert(lin(nb, h) == tv(nb, tslot(h, 0)) + tv(nb, tslot(h, 1)) + tv(nb, tslot(h, 2)));
    assert(lin(na, g) == tv(na, tslot(g, 0)) + tv(na, tslot(g, 1)) + tv(na, tslot(g, 2)));
    assert(h.c == g.c);
    let q3: nat = (3 - s - qd) as nat;
    assert(q3 <= 2 && q3 != s && q3 != qd);
    assert(!on(tslot(g, q3), d));
    assert(tv(nb, tslot(h, q3)) == tv(na, tslot(g, q3)));
}

/// `rws_rx`'s facts hold.
pub proof fn lemma_rws_rx(na: spec_fn(Var) -> int, nb: spec_fn(Var) -> int, a: AbsSt, b: AbsSt, i: Instr, d: Gpr, x: Aff)
    requires
        forall|k: int| 0 <= k < a.rel.facts.len() ==> holds(na, #[trigger] a.rel.facts[k]),
        forall|v: Var| keep_v(a, b, kill_alu(i), v) ==> #[trigger] nb(v) == na(v),
        x.z != d, keep_v(a, b, kill_alu(i), Var::G(x.z)),
        nb(Var::G(d)) == na(Var::G(d)) + x.sz * na(Var::G(x.z)),
    ensures forall|j: int| 0 <= j < rws_rx(a, b, i, d, x).len() ==> holds(nb, #[trigger] rws_rx(a, b, i, d, x)[j]),
{
    let p = |g: Fact| rr_ok(a, b, i, d, x, g);
    let m = |g: Fact| rr(g, d, x)->Some_0;
    let fl = a.rel.facts.filter(p);
    assert(nb(Var::G(x.z)) == na(Var::G(x.z)));
    assert forall|j: int| 0 <= j < rws_rx(a, b, i, d, x).len() implies holds(nb, #[trigger] rws_rx(a, b, i, d, x)[j]) by {
        a.rel.facts.lemma_filter_pred(p, j);
        let k = lemma_filter_src(a.rel.facts, p, j);
        let g = a.rel.facts[k];
        assert(holds(na, g));
        if g.t0.a != 0 && !on(g.t0, d) { assert(keep_v(a, b, kill_alu(i), g.t0.v)); }
        if g.t1.a != 0 && !on(g.t1, d) { assert(keep_v(a, b, kill_alu(i), g.t1.v)); }
        if g.t2.a != 0 && !on(g.t2, d) { assert(keep_v(a, b, kill_alu(i), g.t2.v)); }
        lemma_rr(na, nb, g, d, x);
        assert(rws_rx(a, b, i, d, x)[j] == m(fl[j]));
    }
}

} // verus!
