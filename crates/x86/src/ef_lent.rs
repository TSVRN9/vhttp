//! **What MIR has alive is off the area lent for the result** (docs/x86/calls.md §2.4). LLVM stores a result where the caller wants it as soon as it has it, and goes on to read what a pointer found in memory
//! points at. A function that does not see its area (`Fun::sees`) has no object there, and the caller's are kept off it (`ef_seg::reach`), so what is alive (`Node::Live`) and the area share no byte.
use crate::ef_act::{Fun, Rd, Tab};
use crate::ef_apart::apart_facts;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::{begun, footing, lv_in, stands, We};
#[cfg(verus_keep_ghost)]
use crate::ef_seg::{hid, pinned, Bk};
#[cfg(verus_keep_ghost)]
use crate::ef_wide::wider;
use crate::tv_mem::Wr;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::log_in;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_ret::x_off;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// The area lies above the stack pointer.
proof fn lemma_up(t: Tab, we: We, f: nat, b: Bk, z: u64)
    requires begun(t, we, f, b), t.funs[f as int].area == Some(z), z > 0,
    ensures b.q.vars[V_GPR + 7] > 0, b.q.vars[V_GPR + 7] + z <= u64::MAX,
{
    reveal(begun);
    reveal(stands);
    assert(b.lent.contains(b.q.vars[V_GPR + 7]));
}

/// What is alive when a piece begins is off the area.
proof fn lemma_off(t: Tab, we: We, f: nat, b: Bk, p: u64, n: u64, z: u64)
    requires begun(t, we, f, b), !t.funs[f as int].sees, t.funs[f as int].area == Some(z), z > 0, lv_at(b.q.lv, p, n), n > 0,
    ensures p + n <= b.q.vars[V_GPR + 7] || b.q.vars[V_GPR + 7] + z <= p,
{
    let r = b.q.vars[V_GPR + 7];
    lemma_up(t, we, f, b, z);
    if p + n > r && r + z > p {
        let x = if p >= r { p } else { r };
        assert(b.q.lv.contains(x));
        assert(footing(t, we, f, b)) by { reveal(begun); }
        assert(lv_in(b, t.funs[f as int].hs@));
        assert(b.lent.contains(x)) by { reveal(stands); }
        assert(hid(b, x));
    }
}

/// More facts, each of which holds at every beginning where the others do.
proof fn lemma_with(t: Tab, f: nat, a: Arena, a1: Arena, f0: Seq<Fact>, r: Seq<Fact>, o: Seq<Fact>)
    requires
        ext(a, a1), facts_in(a.ns@, f0), facts_in(a.ns@, r), wider(t, f, a.ns@, f0, r),
        forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.q.vars.len() >= V_CUT && facts_ok(a1.ns@, b.q, r) ==> facts_ok(a1.ns@, b.q, o),
    ensures wider(t, f, a1.ns@, f0, o),
{
    reveal(wider);
    crate::tv_cut::lemma_facts_ext(a, a1, f0);
    crate::tv_cut::lemma_facts_ext(a, a1, r);
    assert forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.lay.rsp % 16 == 8 && b.q.vars.len() >= V_CUT && facts_ok(a1.ns@, b.q, f0) implies facts_ok(a1.ns@, b.q, o) by {
        assert(facts_ok(a.ns@, b.q, f0));
        assert(facts_ok(a.ns@, b.q, r));
        assert(facts_ok(a1.ns@, b.q, r));
    }
}

/// Fact `x`: the `n` bytes at `p` are alive.
pub fn alive_at(a: &Arena, x: &Fact) -> (r: Option<(usize, u64)>)
    requires a.wf(), a.has(x.t),
    ensures r matches Some((p, n)) ==> a.has(p) && n > 0 && forall|q: Rho| #[trigger] val(a.ns@, q, x.t) == x.v ==> lv_at(q.lv, val(a.ns@, q, p), n),
{
    if x.v != 1 { return None; }
    if let Node::Live(p, k) = a.ns[x.t] {
        proof { assert(node_ok(a.ns@[x.t as int], x.t as int)); }
        let n = match as_const(a, k) { Some(n) => n, None => return None };
        if n == 0 { return None; }
        proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, x.t) == x.v implies lv_at(q.lv, val(a.ns@, q, p), n) by { assert(val(a.ns@, q, k) == n); } }
        return Some((p, n));
    }
    None
}

/// Another fact speaks of those bytes and of more.
fn in_other(a: &Arena, fs: &Vec<Fact>, p: usize, n: u64) -> (r: bool)
    requires a.wf(), a.has(p), facts_in(a.ns@, fs@),
{
    let mut i: usize = 0;
    while i < fs.len()
        invariant a.wf(), a.has(p), facts_in(a.ns@, fs@),
        decreases fs.len() - i,
    {
        proof { assert(a.has(fs@[i as int].t)); }
        if let Some((y, k)) = alive_at(a, &fs[i]) {
            if k > n { if let Some(c) = x_off(a, p, y) { if c <= k - n { return true; } } }
        }
        i += 1;
    }
    false
}

/// The machine has written to what `d` points at.
fn wrote_at(a: &Arena, log: &Vec<Wr>, d: usize) -> (r: bool)
    requires a.wf(), a.has(d), log_in(a.ns@, log@),
{
    let mut i: usize = 0;
    while i < log.len()
        invariant a.wf(), a.has(d), log_in(a.ns@, log@),
        decreases log.len() - i,
    {
        proof { assert(crate::tv_mem::wr_in(a.ns@, log@[i as int])); }
        if x_off(a, log[i].at, d).is_some() { return true; }
        i += 1;
    }
    false
}

/// The facts `g` begin with those of `r`: what is new in them goes to `r`.
pub fn told(Ghost(ns): Ghost<Seq<Node>>, r: Vec<Fact>, g: Vec<Fact>) -> (o: Vec<Fact>)
    requires facts_in(ns, r@), facts_in(ns, g@),
    ensures
        facts_in(ns, o@), o@.len() >= r@.len(), forall|k: int| 0 <= k < r@.len() ==> #[trigger] o@[k] == r@[k],
        forall|q: Rho| #[trigger] facts_ok(ns, q, r@) && facts_ok(ns, q, g@) ==> facts_ok(ns, q, o@),
{
    let ghost r0 = r@;
    let mut r = r;
    let mut j = r.len();
    while j < g.len()
        invariant
            facts_in(ns, r@), facts_in(ns, g@), r@.len() >= r0.len(), forall|k: int| 0 <= k < r0.len() ==> #[trigger] r@[k] == r0[k],
            forall|q: Rho| #[trigger] facts_ok(ns, q, r0) && facts_ok(ns, q, g@) ==> facts_ok(ns, q, r@),
        decreases g.len() - j,
    {
        if !crate::ef_wide::there_x(&r, g[j].t) {
            let ghost r1 = r@;
            r.push(Fact { t: g[j].t, v: g[j].v });
            proof {
                assert forall|q: Rho| #[trigger] facts_ok(ns, q, r0) && facts_ok(ns, q, g@) implies facts_ok(ns, q, r@) by {
                    assert(facts_ok(ns, q, r1));
                    assert(val(ns, q, g@[j as int].t) == g@[j as int].v);
                    assert forall|k: int| 0 <= k < r@.len() implies val(ns, q, (#[trigger] r@[k]).t) == r@[k].v by { if k < r1.len() { assert(r@[k] == r1[k]); } }
                }
            }
        }
        j += 1;
    }
    r
}

/// The facts, with those that keep the area off the `n` bytes at `p`, which are alive by fact `i`.
fn off_one(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, a: &mut Arena, Ghost(f0): Ghost<Seq<Fact>>, r: Vec<Fact>, Ghost(i): Ghost<int>, p: usize, n: u64, d: usize, k: usize, Ghost(z): Ghost<u64>) -> (o: Vec<Fact>)
    requires
        old(a).wf(), f < t.funs.len(), !t.funs[f as int].sees, t.funs[f as int].area == Some(z), z > 0, facts_in(old(a).ns@, f0), facts_in(old(a).ns@, r@), wider(t, f, old(a).ns@, f0, r@),
        0 <= i < r@.len(), old(a).has(p), n > 0, old(a).has(d), old(a).ns@[d as int] == Node::Var((V_GPR + 7) as usize), old(a).has(k), forall|q: Rho| #[trigger] val(old(a).ns@, q, k) == z,
        forall|q: Rho| #[trigger] val(old(a).ns@, q, r@[i].t) == r@[i].v ==> lv_at(q.lv, val(old(a).ns@, q, p), n),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, f0), facts_in(final(a).ns@, o@), wider(t, f, final(a).ns@, f0, o@), o@.len() >= r@.len(), forall|k: int| 0 <= k < r@.len() ==> #[trigger] o@[k] == r@[k],
{
    let ghost a0 = *a;
    let ghost r0 = r@;
    let mut es: Vec<Rd> = Vec::new();
    es.push(Rd { t: p, n: 0, w: None, h: n });
    let g = apart_facts(a, &r, &es, d, k);
    proof { crate::tv_cut::lemma_facts_ext(a0, *a, r0); crate::tv_cut::lemma_facts_ext(a0, *a, f0); }
    let o = told(Ghost(a.ns@), r, g);
    proof {
        let ns = a.ns@;
        assert forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.q.vars.len() >= V_CUT && facts_ok(ns, b.q, r0) implies facts_ok(ns, b.q, o@) by {
            assert(facts_ok(a0.ns@, b.q, r0));
            assert(val(a0.ns@, b.q, r0[i].t) == r0[i].v);
            lemma_ext_val(a0, *a, b.q, p);
            lemma_ext_val(a0, *a, b.q, d);
            lemma_ext_val(a0, *a, b.q, k);
            lemma_off(t, we, f, b, val(a0.ns@, b.q, p), n, z);
            assert(val(a0.ns@, b.q, d) == b.q.vars[V_GPR + 7]);
            lemma_up(t, we, f, b, z);
            assert(val(a0.ns@, b.q, k) == z);
            assert(es@.len() == 1 && es@[0].t == p && es@[0].h == n);
            assert(crate::ef_left::clear_of(val(ns, b.q, p), n, val(ns, b.q, d), val(ns, b.q, k)));
            assert(crate::ef_apart::off_all(ns, b.q, es@, d, k));
            assert(facts_ok(ns, b.q, g@));
        }
        lemma_with(t, f, a0, *a, f0, r0, o@);
    }
    o
}

/// **The facts, with those that keep the area off what is alive**, if something is in it that one could mistake for what lies there.
pub fn off_lent(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, u: &Fun, a: &mut Arena, facts: Vec<Fact>, log: &Vec<Wr>) -> (r: Vec<Fact>)
    requires old(a).wf(), f < t.funs.len(), t.funs[f as int] == *u, facts_in(old(a).ns@, facts@), log_in(old(a).ns@, log@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), wider(t, f, final(a).ns@, facts@, r@),
{
    let ghost (a0, f0) = (*a, facts@);
    proof { lemma_ext_refl(a0); reveal(wider); }
    let z = match (u.sees, u.area) { (false, Some(z)) => z, _ => return facts };
    if z == 0 { return facts; }
    let d = intern(a, Node::Var(V_GPR + 7));
    let ghost a1 = *a;
    proof { crate::tv_cut::lemma_facts_ext(a0, a1, f0); crate::tv_mem::lemma_lmem_ext(a0, a1, rho0(), log@); }
    if !wrote_at(a, log, d) { return facts; }
    let k = konst(a, z);
    let ghost a2 = *a;
    let zero = konst(a, 0);
    let ghost a3 = *a;
    let e = intern(a, Node::Bin(Op::Eq, d, zero));
    let ghost a4 = *a;
    proof {
        lemma_ext_trans(a1, a2, a3);
        lemma_ext_trans(a1, a3, a4);
        lemma_ext_trans(a0, a1, a4);
        lemma_ext_trans(a2, a3, a4);
        crate::tv_cut::lemma_facts_ext(a0, a4, f0);
        assert forall|q: Rho| #[trigger] val(a4.ns@, q, k) == z by { lemma_ext_val(a2, a4, q, k); }
        assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a4.ns@, q, e) == b2u(q.vars[V_GPR + 7] == 0) by { lemma_ext_val(a3, a4, q, zero); lemma_ext_val(a1, a4, q, d); lemma_ext_val(a1, a3, q, d); }
    }
    let n0 = facts.len();
    let mut r = facts;
    if !crate::ef_wide::there_x(&r, e) {
        r.push(Fact { t: e, v: 0 });
        proof {
            assert forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.q.vars.len() >= V_CUT && facts_ok(a4.ns@, b.q, f0) implies facts_ok(a4.ns@, b.q, r@) by {
                lemma_up(t, we, f, b, z);
                assert(val(a4.ns@, b.q, e) == 0);
                assert forall|j: int| 0 <= j < r@.len() implies val(a4.ns@, b.q, (#[trigger] r@[j]).t) == r@[j].v by { if j < f0.len() { assert(r@[j] == f0[j]); } }
            }
            assert(wider(t, f, a4.ns@, f0, f0));
            lemma_with(t, f, a4, a4, f0, f0, r@);
        }
    }
    proof { lemma_ext_refl(a4); }
    let mut i: usize = 0;
    while i < n0
        invariant
            n0 <= r@.len(), a.wf(), ext(a0, a4), ext(a4, *a), f < t.funs.len(), !t.funs[f as int].sees, t.funs[f as int].area == Some(z), z > 0, facts_in(a.ns@, f0), facts_in(a.ns@, r@), wider(t, f, a.ns@, f0, r@),
            a4.has(d), a4.ns@[d as int] == Node::Var((V_GPR + 7) as usize), a4.has(k), forall|q: Rho| #[trigger] val(a4.ns@, q, k) == z,
        decreases n0 - i,
    {
        let x = Fact { t: r[i].t, v: r[i].v };
        proof {
            assert(a.has(r@[i as int].t));
            assert(a.has(d) && a.has(k) && a.ns@[d as int] == a4.ns@[d as int]);
            assert forall|q: Rho| #[trigger] val(a.ns@, q, k) == z by { lemma_ext_val(a4, *a, q, k); }
        }
        if let Some((p, n)) = alive_at(a, &x) {
            if !in_other(a, &r, p, n) && x_off(a, p, d).is_none() && crate::ef_see::down_x(a, p).is_none() {
                let ghost b0 = *a;
                r = off_one(Ghost(t), Ghost(f), a, Ghost(f0), r, Ghost(i as int), p, n, d, k, Ghost(z));
                proof { lemma_ext_trans(a4, b0, *a); }
            }
        }
        i += 1;
    }
    proof { lemma_ext_trans(a0, a4, *a); }
    r
}

} // verus!
