//! **The places that a cut says may be read** (docs/x86/calls.md §2.4): LLVM loads through a reference before MIR does, or more at once, because the referent is there whether it is read or
//! not. A cut and a site list such places. What may be read is the same at every cut of an activation (`ef_cut::may_has`), so that a place on the list of one may go on the list of the next.
#[cfg(verus_keep_ghost)]
use crate::ef_act::{Act, Tab};
use crate::ef_act::Rd;
use crate::ef_join::*;
#[cfg(verus_keep_ghost)]
use crate::ef_logs::lit;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::{free, Bk};
#[cfg(verus_keep_ghost)]
use crate::ef_cut::{footing, lemma_plain, plain, We};
#[cfg(verus_keep_ghost)]
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// The place may be read.
pub open spec fn rd_ok(cs: Seq<Node>, r: Rho, e: Rd, may: ISet<(u64, bool)>) -> bool { may_at(may, val(cs, r, e.t), e.n, false) }

/// All of the list may be.
pub open spec fn rds_ok(cs: Seq<Node>, r: Rho, es: Seq<Rd>, may: ISet<(u64, bool)>) -> bool { forall|i: int| 0 <= i < es.len() ==> rd_ok(cs, r, #[trigger] es[i], may) }

/// The list is of terms of the arena.
pub open spec fn rds_in(cs: Seq<Node>, es: Seq<Rd>) -> bool { forall|i: int| 0 <= i < es.len() ==> (#[trigger] es[i]).t < cs.len() }

pub fn rds_x(n: usize, es: &Vec<Rd>, Ghost(cs): Ghost<Seq<Node>>) -> (r: bool)
    requires n == cs.len(),
    ensures r ==> rds_in(cs, es@),
{
    let mut k: usize = 0;
    while k < es.len()
        invariant k <= es@.len(), n == cs.len(), forall|i: int| 0 <= i < k ==> (#[trigger] es@[i]).t < cs.len(),
        decreases es.len() - k,
    {
        if es[k].t >= n { return false; }
        k += 1;
    }
    true
}

pub fn rds_clone(es: &Vec<Rd>) -> (r: Vec<Rd>)
    ensures r@ == es@,
{
    let mut r: Vec<Rd> = Vec::new();
    let mut k: usize = 0;
    while k < es.len()
        invariant k <= es@.len(), r@ == es@.take(k as int),
        decreases es.len() - k,
    {
        r.push(Rd { t: es[k].t, n: es[k].n });
        proof { assert(es@.take(k + 1) =~= es@.take(k as int).push(es@[k as int])); }
        k += 1;
    }
    proof { assert(es@.take(k as int) =~= es@); }
    r
}

// ---- the check of an arrival ----

/// Some fact lets the run read `n` bytes at the term `y` or more.
pub fn has_can(a: &Arena, fs: &Vec<Fact>, y: usize, n: u64) -> (r: bool)
    requires a.wf(), a.has(y), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| lit(q, None) && #[trigger] facts_ok(a.ns@, q, fs@) ==> may_at(q.may, val(a.ns@, q, y), n, false),
{
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(y), facts_in(a.ns@, fs@), k <= fs@.len(),
        decreases fs.len() - k,
    {
        let (t, v) = (fs[k].t, fs[k].v);
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        if v == 1 {
            if let Node::Can(w, p, l) = a.ns[t] {
                proof { assert(node_ok(a.ns@[t as int], t as int)); }
                if let Some(z) = as_const(a, l) {
                    if n <= z && one_val(a, fs, y, p) {
                        proof {
                            assert forall|q: Rho| lit(q, None) && #[trigger] facts_ok(a.ns@, q, fs@) implies may_at(q.may, val(a.ns@, q, y), n, false) by {
                                assert(val(a.ns@, q, fs@[k as int].t) == 1);
                                assert(val(a.ns@, q, l) == z);
                                assert(may_at(q.may, val(a.ns@, q, p), z, w));
                                let (lay, s0) = choose|lay: crate::abi::Layout, s0: MState| #[trigger] pin(q, lay, s0);
                                assert(may_ok(q.may, lay, s0));
                                let x = val(a.ns@, q, y);
                                assert forall|b: u64| x <= b < x + n implies #[trigger] q.may.contains((b, false)) by { assert(q.may.contains((b, w))); }
                            }
                        }
                        return true;
                    }
                }
            }
        }
        k += 1;
    }
    false
}

/// **The places of a list may be read at the node.** `ids`: the cut's variables.
pub fn rds_join(cs: &Arena, es: &Vec<Rd>, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> forall|q: Rho| lit(q, None) && #[trigger] facts_ok(a0.ns@, q, fs@) ==> rds_ok(cs.ns@, sq(a0.ns@, q, ids@), es@, q.may),
{
    let mut k: usize = 0;
    while k < es.len()
        invariant
            k <= es@.len(), jn_ok(*cs, ids@, a0, *a, fs@),
            forall|q: Rho, i: int| lit(q, None) && #[trigger] facts_ok(a0.ns@, q, fs@) && 0 <= i < k ==> rd_ok(cs.ns@, sq(a0.ns@, q, ids@), #[trigger] es@[i], q.may),
        decreases es@.len() - k,
    {
        let ghost a1 = *a;
        proof { lemma_ids_ext(a0, a1, ids@); }
        let y = match build(cs, es[k].t, ids, a, crate::tv_cut::IDEPTH) { Some(y) => y, None => { proof { lemma_ext_trans(a0, a1, *a); } return false; } };
        proof { lemma_ext_trans(a0, a1, *a); crate::tv_cut::lemma_facts_ext(a0, *a, fs@); }
        if !has_can(a, fs, y, es[k].n) { return false; }
        proof {
            assert forall|q: Rho| lit(q, None) && #[trigger] facts_ok(a0.ns@, q, fs@) implies rd_ok(cs.ns@, sq(a0.ns@, q, ids@), es@[k as int], q.may) by {
                assert(facts_ok(a.ns@, q, fs@));
                assert(crate::tv_leak::valn(a1.ns@, q, ids@) == crate::tv_leak::valn(a0.ns@, q, ids@));
                assert(val(a.ns@, q, y) == val(cs.ns@, sq(a1.ns@, q, ids@), es@[k as int].t));
            }
        }
        k += 1;
    }
    true
}

// ---- the list again as facts ----

/// `f1` holds where `f0` does and the places may be read.
pub open spec fn rds_told(cs: Seq<Node>, es: Seq<Rd>, ns: Seq<Node>, f0: Seq<Fact>, f1: Seq<Fact>) -> bool {
    forall|q: Rho| #[trigger] facts_ok(ns, q, f0) && rds_ok(cs, q, es, q.may) ==> facts_ok(ns, q, f1)
}

/// The facts of a cut whose terms are in `a`, and that its places may be read.
pub fn rds_open(Ghost(c): Ghost<Arena>, es: &Vec<Rd>, a: &mut Arena, facts: &Vec<Fact>) -> (r: Vec<Fact>)
    requires old(a).wf(), ext(c, *old(a)), rds_in(c.ns@, es@), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), rds_told(c.ns@, es@, final(a).ns@, facts@, r@),
{
    let ghost a0 = *a;
    let mut r = crate::tv_seg::facts_clone(facts);
    let mut k: usize = 0;
    proof { lemma_ext_refl(*a); }
    while k < es.len()
        invariant
            k <= es@.len(), a.wf(), ext(a0, *a), ext(c, a0), rds_in(c.ns@, es@), facts_in(a0.ns@, facts@), facts_in(a.ns@, r@),
            forall|q: Rho| #[trigger] facts_ok(a.ns@, q, facts@) && rds_ok(c.ns@, q, es@, q.may) ==> facts_ok(a.ns@, q, r@),
        decreases es@.len() - k,
    {
        let ghost (a1, r1) = (*a, r@);
        let (x, n) = (es[k].t, es[k].n);
        proof { assert(es@[k as int].t < c.ns@.len()); lemma_ext_trans(c, a0, a1); }
        let l = konst(a, n);
        let ghost a2 = *a;
        let t = intern(a, Node::Can(false, x, l));
        proof {
            lemma_ext_trans(a1, a2, *a);
            lemma_ext_trans(a0, a1, *a);
            crate::tv_cut::lemma_facts_ext(a1, *a, r1);
            crate::tv_cut::lemma_facts_ext(a0, a1, facts@);
            crate::tv_cut::lemma_facts_ext(a0, *a, facts@);
        }
        r.push(Fact { t, v: 1 });
        proof {
            assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, facts@) && rds_ok(c.ns@, q, es@, q.may) implies facts_ok(a.ns@, q, r@) by {
                assert(facts_ok(a1.ns@, q, facts@));
                assert(facts_ok(a1.ns@, q, r1));
                assert(facts_ok(a.ns@, q, r1));
                assert(rd_ok(c.ns@, q, es@[k as int], q.may));
                lemma_ext_val(c, a1, q, x);
                lemma_ext_val(a1, a2, q, x);
                lemma_ext_val(a2, *a, q, x);
                lemma_ext_val(a2, *a, q, l);
                assert(val(a.ns@, q, t) == 1);
                assert forall|j: int| 0 <= j < r@.len() implies val(a.ns@, q, (#[trigger] r@[j]).t) == r@[j].v by { if j < r1.len() { assert(r@[j] == r1[j]); } }
            }
        }
        k += 1;
    }
    r
}

// ---- after a leaf ----

/// The place `e` of the second cut is `es[j]` of the first.
pub open spec fn rd_at(cs: Seq<Node>, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, e: Rd, es: Seq<Rd>, j: int) -> bool { 0 <= j < es.len() && e.n <= es[j].n && term_is(cs, e.t, ids, ns, fs, es[j].t) }

pub open spec fn rd_back(cs: Seq<Node>, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, e: Rd, es: Seq<Rd>) -> bool { exists|j: int| #[trigger] rd_at(cs, ids, ns, fs, e, es, j) }

pub fn rds_back(cs: &Arena, e1: &Vec<Rd>, e0: &Vec<Rd>, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>) -> (r: bool)
    requires jn_ok(*cs, ids@, a0, *old(a), fs@), rds_in(a0.ns@, e0@),
    ensures jn_ok(*cs, ids@, a0, *final(a), fs@), r ==> forall|i: int| 0 <= i < e1@.len() ==> rd_back(cs.ns@, ids@, a0.ns@, fs@, #[trigger] e1@[i], e0@),
{
    let mut i: usize = 0;
    while i < e1.len()
        invariant i <= e1@.len(), jn_ok(*cs, ids@, a0, *a, fs@), rds_in(a0.ns@, e0@), forall|l: int| 0 <= l < i ==> rd_back(cs.ns@, ids@, a0.ns@, fs@, #[trigger] e1@[l], e0@),
        decreases e1@.len() - i,
    {
        let mut j: usize = 0;
        let mut ok = false;
        while j < e0.len() && !ok
            invariant i < e1@.len(), j <= e0@.len(), jn_ok(*cs, ids@, a0, *a, fs@), rds_in(a0.ns@, e0@), ok ==> rd_back(cs.ns@, ids@, a0.ns@, fs@, e1@[i as int], e0@),
            decreases e0@.len() - j + (if ok { 0int } else { 1int }),
        {
            if e1[i].n <= e0[j].n && term_same(cs, e1[i].t, ids, Ghost(a0), a, fs, e0[j].t) {
                proof { assert(rd_at(cs.ns@, ids@, a0.ns@, fs@, e1@[i as int], e0@, j as int)); }
                ok = true;
            } else { j += 1; }
        }
        if !ok { return false; }
        i += 1;
    }
    true
}

/// Its value, and that it is no longer.
pub open spec fn rd_as(n1: Seq<Node>, q1: Rho, e: Rd, n0: Seq<Node>, q: Rho, es: Seq<Rd>, j: int) -> bool { 0 <= j < es.len() && e.n <= es[j].n && val(n1, q1, e.t) == val(n0, q, es[j].t) }

pub open spec fn rd_from(n1: Seq<Node>, q1: Rho, e: Rd, n0: Seq<Node>, q: Rho, es: Seq<Rd>) -> bool { exists|j: int| #[trigger] rd_as(n1, q1, e, n0, q, es, j) }

// ---- the sites ----

/// The byte `x` is off the private stack, or in a hole of the frame.
pub open spec fn off_at(we: We, hs: Seq<Hole>, lay: crate::abi::Layout, x: u64) -> bool { !(we.floor <= x < lay.rsp) || in_hole(hs, lay, x) }

/// The places of the site of `a` are off the private stack.
#[verifier::opaque]
pub open spec fn rds_off(t: Tab, we: We, a: Act) -> bool {
    forall|i: int, x: u64| 0 <= i < crate::ef_act::site(t, a).cans@.len() && rd_has(t, a, i, x) ==> #[trigger] rd_off(t, we, a, i, x)
}

pub open spec fn rd_off(t: Tab, we: We, a: Act, i: int, x: u64) -> bool { off_at(we, crate::ef_act::fun(t, a).hs@, a.lay, x) }

/// `x` is a byte of the site's place `i`.
pub open spec fn rd_has(t: Tab, a: Act, i: int, x: u64) -> bool {
    let e = crate::ef_act::site(t, a).cans@[i];
    crate::ef_act::tv(t, a, e.t) <= x < crate::ef_act::tv(t, a, e.t) + e.n
}

/// What two pieces of one activation have in common.
pub open spec fn one_act(b: Bk, b2: Bk) -> bool { b2.floor == b.floor && b2.lay == b.lay && b.s0.mem.dom().subset_of(b2.s0.mem.dom()) }

/// What might be read before may be read next.
pub proof fn lemma_rd_next(t: Tab, we: We, f: nat, b: Bk, b2: Bk, x: u64, n: u64)
    requires footing(t, we, f, b), footing(t, we, f, b2), one_act(b, b2), may_at(b.q.may, x, n, false),
    ensures may_at(b2.q.may, x, n, false),
{
    let hs = t.funs[f as int].hs@;
    assert forall|y: u64| x <= y < x + n implies #[trigger] b2.q.may.contains((y, false)) by { assert(b.q.may.contains((y, false))); assert(free(b, y) || in_hole(hs, b.lay, y)); if free(b, y) { crate::eff_abi::lemma_full_sub(b.s0.mem.dom(), b2.s0.mem.dom(), y); } assert(free(b2, y) || in_hole(hs, b2.lay, y)); }
}

/// The places of a cut, at the piece that begins there. `q2`: the cut's variables, as the check of the arrival had them.
pub proof fn lemma_rds_next(t: Tab, we: We, f: nat, b: Bk, b2: Bk, cs: Seq<Node>, q2: Rho, es: Seq<Rd>)
    requires footing(t, we, f, b), footing(t, we, f, b2), one_act(b, b2), plain(cs), q2.vars == b2.q.vars, rds_ok(cs, q2, es, b.q.may),
    ensures rds_ok(cs, b2.q, es, b2.q.may),
{
    assert forall|i: int| 0 <= i < es.len() implies rd_ok(cs, b2.q, #[trigger] es[i], b2.q.may) by {
        assert(rd_ok(cs, q2, es[i], b.q.may));
        lemma_plain(cs, q2, b2.q, es[i].t);
        lemma_rd_next(t, we, f, b, b2, val(cs, q2, es[i].t), es[i].n);
    }
}

} // verus!
