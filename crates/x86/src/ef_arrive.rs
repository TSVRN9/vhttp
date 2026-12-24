//! **The check of an arrival at a cut** (docs/x86/calls.md §2.4): `ef_cut::joins` decided for a node of a piece. It may refuse a node that is at the cut.
#[cfg(verus_keep_ghost)]
use crate::abi::Layout;
use crate::ef_act::{Fun, Tab};
use crate::ef_cut::*;
use crate::ef_join::*;
use crate::ef_logs::logs_same;
#[cfg(verus_keep_ghost)]
use crate::ef_logs::lit;
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::ids_in;
#[cfg(verus_keep_ghost)]
use crate::tv_leak::{next_vars, valn};
#[cfg(verus_keep_ghost)]
use crate::tv_mem::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// `bs` are the variables of a function's entry.
pub open spec fn entry_ids(ns: Seq<Node>, bs: Seq<usize>) -> bool { bs.len() == V_CUT && forall|k: int| 0 <= k < V_CUT ==> (#[trigger] bs[k]) < ns.len() && ns[bs[k] as int] == Node::Var(k as usize) }

/// No term of the arena reads memory.
pub fn plain_x(a: &Arena) -> (r: bool)
    ensures r ==> plain(a.ns@),
{
    let mut k: usize = 0;
    while k < a.ns.len()
        invariant k <= a.ns@.len(), forall|i: int| 0 <= i < k ==> !((#[trigger] a.ns@[i]) is Load) && !(a.ns@[i] is Can) && !(a.ns@[i] is Live),
        decreases a.ns@.len() - k,
    {
        match a.ns[k] { Node::Load(_, _) | Node::Can(_, _, _) | Node::Live(_, _) => return false, _ => {} }
        k += 1;
    }
    true
}

/// `bs` and then `ids`.
pub fn both(bs: &Vec<usize>, ids: &Vec<usize>, Ghost(ns): Ghost<Seq<Node>>) -> (r: Vec<usize>)
    requires ids_in(ns, bs@), ids_in(ns, ids@),
    ensures r@ == bs@ + ids@, ids_in(ns, r@),
{
    let mut r = bs.clone();
    proof { assert(r@ =~= bs@); }
    let mut k: usize = 0;
    while k < ids.len()
        invariant k <= ids@.len(), r@ == bs@ + ids@.take(k as int), ids_in(ns, ids@), ids_in(ns, bs@),
        decreases ids@.len() - k,
    {
        r.push(ids[k]);
        proof { assert(ids@.take(k + 1) =~= ids@.take(k as int).push(ids@[k as int])); assert(r@ =~= bs@ + ids@.take(k + 1)); }
        k += 1;
    }
    proof {
        assert(ids@.take(k as int) =~= ids@);
        assert forall|i: int| 0 <= i < r@.len() implies (#[trigger] r@[i]) < ns.len() by { if i < bs@.len() { assert(r@[i] == bs@[i]); } else { assert(r@[i] == ids@[i - bs@.len()]); } }
    }
    r
}

pub proof fn lemma_vars_at(ns: Seq<Node>, q: Rho, bs: Seq<usize>, ids: Seq<usize>)
    requires entry_ids(ns, bs), q.vars.len() >= V_CUT,
    ensures sq(ns, q, bs + ids) == vars_at(ns, q, ids),
{
    assert(valn(ns, q, bs + ids) =~= next_vars(ns, q, ids)) by {
        assert forall|i: int| 0 <= i < V_CUT implies valn(ns, q, bs + ids)[i] == q.vars[i] by { assert((bs + ids)[i] == bs[i]); assert(val(ns, q, bs[i]) == q.vars[i]); }
        assert forall|i: int| V_CUT <= i < V_CUT + ids.len() implies valn(ns, q, bs + ids)[i] == next_vars(ns, q, ids)[i] by { assert((bs + ids)[i] == ids[i - V_CUT]); }
    }
}

pub proof fn lemma_lit(u: Fun, q: Rho)
    requires sane(u, q),
    ensures lit(q, but(u)),
{
    let (lay, s0) = choose|lay: Layout, s0: MState| #[trigger] pin(q, lay, s0);
    assert(pin(q, lay, s0));
}

pub fn but_x(u: &Fun) -> (r: Option<u64>)
    ensures r == but(*u),
{
    if u.sees { None } else { u.area }
}

/// **The node is the cut `c`** in the code of `u`; `ids`, `ps`: its variables and private objects there; `bs`: the entry's variables in the node's arena.
pub fn joins_x(Ghost(t): Ghost<Tab>, u: &Fun, c: &Stop, bs: &Vec<usize>, a: &mut Arena, fs: &Vec<Fact>, Ghost(stk): Ghost<u64>, m: &MS, st: &SSt, ids: &Vec<usize>, ps: &Vec<usize>) -> (r: bool)
    requires
        c.f < t.funs.len(), t.funs[c.f as int] == *u, old(a).wf(), plain(c.a.ns@), entry_ids(old(a).ns@, bs@), ids_in(old(a).ns@, ids@), facts_in(old(a).ns@, fs@), ms_in(old(a).ns@, stk, *m), st_in(old(a).ns@, *st), log_in(old(a).ns@, m.log@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> joins(t, *c, old(a).ns@, fs@, *m, *st, ids@, ps@),
{
    let ghost a0 = *a;
    if ids.len() != c.nv || !holes_same_x(&c.m.hs, &u.hs) { return false; }
    proof { assert(ids_in(a0.ns@, bs@)); }
    let sb = both(bs, ids, Ghost(a0.ns@));
    if !mach_same(&c.a, &c.m, &sb, Ghost(a0), a, fs, Ghost(stk), m) { return false; }
    if !mir_same(&c.a, &c.st, &sb, Ghost(a0), a, fs, st, ps) { return false; }
    if !facts_join(&c.a, &c.facts, &sb, Ghost(a0), a, fs) { return false; }
    proof { assert(bs@[V_GPR + 7] < a0.ns@.len()); }
    if !crate::ef_area::log_same(u, &c.a, &c.m.log, &sb, bs[V_GPR + 7], Ghost(a0), a, fs, m) { return false; }
    if u.still && m.log.len() > 0 { return false; }
    if !crate::ef_cans::rds_join(&c.a, &c.cans, &sb, Ghost(a0), a, fs, &m.log) { return false; }
    let ghost a1 = *a;
    proof { crate::tv_cut::lemma_facts_ext(a0, a1, fs@); lemma_lmem_ext(a0, a1, rho0(), m.log@); lemma_lmem_ext(a0, a1, rho0(), st.log@); }
    let r = logs_same(a, fs, &m.log, &st.log, but_x(u));
    proof {
        lemma_ext_trans(a0, a1, *a);
        if r { lemma_joins(t, *c, a0, a1, bs@, fs@, *m, *st, ids@, ps@); }
    }
    r
}

proof fn lemma_joins(t: Tab, c: Stop, a0: Arena, a1: Arena, bs: Seq<usize>, fs: Seq<Fact>, m: MS, st: SSt, ids: Seq<usize>, ps: Seq<usize>)
    requires
        ext(a0, a1), plain(c.a.ns@), c.f < t.funs.len(), ids.len() == c.nv, c.m.hs@ == t.funs[c.f as int].hs@, entry_ids(a0.ns@, bs), facts_in(a0.ns@, fs), log_in(a0.ns@, m.log@), log_in(a0.ns@, st.log@),
        forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs) ==> m_same(c.a.ns@, sq(a0.ns@, q, bs + ids), c.m, a0.ns@, q, m),
        forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs) ==> st_same(c.a.ns@, sq(a0.ns@, q, bs + ids), c.st, a0.ns@, q, st, ps),
        forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs) ==> facts_ok(c.a.ns@, sq(a0.ns@, q, bs + ids), c.facts@),
        crate::ef_cans::rds_are(c.a.ns@, c.cans@, bs + ids, a0.ns@, fs, m.log@), t.funs[c.f as int].still ==> m.log@.len() == 0,
        crate::ef_area::log_is(t.funs[c.f as int], c.a.ns@, c.m.log@, bs + ids, a0.ns@, fs, bs[V_GPR + 7], m),
        forall|q: Rho| lit(q, but(t.funs[c.f as int])) && #[trigger] facts_ok(a1.ns@, q, fs) ==> logs(a1.ns@, q, m.log@, st.log@, but(t.funs[c.f as int])),
    ensures joins(t, c, a0.ns@, fs, m, st, ids, ps),
{
    let u = t.funs[c.f as int];
    crate::tv_cut::lemma_facts_ext(a0, a1, fs);
    assert forall|q: Rho| sane(u, q) && #[trigger] facts_ok(a0.ns@, q, fs) implies ({
        let q2 = vars_at(a0.ns@, q, ids);
        &&& m_same(c.a.ns@, q2, c.m, a0.ns@, q, m) && st_same(c.a.ns@, q2, c.st, a0.ns@, q, st, ps) && facts_ok(c.a.ns@, q2, c.facts@)
        &&& logs(a0.ns@, q, m.log@, st.log@, but(u)) && crate::ef_area::log_there(u, c.a.ns@, q2, c.m.log@, q.vars[V_GPR + 7], lmem(a0.ns@, q, m.log@)) && crate::ef_cans::rds_ok(c.a.ns@, q2, c.cans@, crate::ef_cans::now(a0.ns@, q, m.log@))
    }) by {
        lemma_vars_at(a0.ns@, q, bs, ids);
        lemma_lit(u, q);
        assert(crate::ef_logs::lit(q, None));
        crate::ef_area::lemma_log_is(u, c.a.ns@, c.m.log@, bs + ids, a0.ns@, fs, bs[V_GPR + 7], m, q);
        assert(facts_ok(a1.ns@, q, fs));
        lemma_lmem_ext(a0, a1, q, m.log@);
        lemma_lmem_ext(a0, a1, q, st.log@);
    }
    reveal(joins);
}

} // verus!
