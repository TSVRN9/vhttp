//! A valuation that grew (docs/x86/design.md §8): a call to another row gives values that no term of the arena names, so the run goes on
//! under a valuation with more variables, and all that was said before stays true under it.
#[cfg(verus_keep_ghost)]
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::state::MState;
use crate::tv_cut::*;
#[cfg(verus_keep_ghost)]
use crate::tv_kont::*;
#[cfg(verus_keep_ghost)]
use crate::tv_leak::*;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::*;
use crate::tv_mt::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{Event, Frame};
#[cfg(verus_keep_ghost)]
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem::CallPolicy;
use vstd::prelude::*;

verus! {

pub open spec fn rv(q: Rho, k: usize) -> u64 { if k < q.vars.len() { q.vars[k as int] } else { 0 } }

/// `q2` is `q` for every variable that `ns` names, and for the entry's.
pub open spec fn same(ns: Seq<Node>, q: Rho, q2: Rho) -> bool {
    &&& q2.mem == q.mem && q2.vals == q.vals && q2.may == q.may && q2.lv == q.lv
    &&& q2.vars.len() >= q.vars.len() && forall|k: int| 0 <= k < V_CUT && k < q.vars.len() ==> #[trigger] q2.vars[k] == q.vars[k]
    &&& forall|i: int| #![trigger ns[i]] 0 <= i < ns.len() ==> (ns[i] matches Node::Var(k) ==> rv(q2, k) == rv(q, k) && q2.cs[k] == q.cs[k])
}

pub proof fn lemma_same_refl(ns: Seq<Node>, q: Rho)
    ensures same(ns, q, q),
{
}

pub proof fn lemma_same_trans(a: Arena, b: Arena, q: Rho, q1: Rho, q2: Rho)
    requires ext(a, b), same(a.ns@, q, q1), same(b.ns@, q1, q2),
    ensures same(a.ns@, q, q2),
{
    assert forall|i: int| #![trigger a.ns@[i]] 0 <= i < a.ns@.len() implies (a.ns@[i] matches Node::Var(k) ==> rv(q2, k) == rv(q, k) && q2.cs[k] == q.cs[k]) by {
        assert(a.ns@[i] == b.ns@[i]);
    }
    assert forall|k: int| 0 <= k < V_CUT && k < q.vars.len() implies #[trigger] q2.vars[k] == q.vars[k] by { assert(q1.vars[k] == q.vars[k]); }
}

pub proof fn lemma_same_val(ns: Seq<Node>, q: Rho, q2: Rho, i: usize)
    requires same(ns, q, q2),
    ensures val(ns, q2, i) == val(ns, q, i),
    decreases i,
{
    if i < ns.len() {
        match ns[i as int] {
            Node::Var(k) => { assert(rv(q2, k) == rv(q, k)); },
            Node::Const(_) => {},
            Node::Bin(_, x, y) | Node::Can(_, x, y) | Node::Live(x, y) => if x < i && y < i { lemma_same_val(ns, q, q2, x); lemma_same_val(ns, q, q2, y); },
            Node::Low(_, x) | Node::Load(_, x) => if x < i { lemma_same_val(ns, q, q2, x); },
        }
    }
}

pub proof fn lemma_same_vals(ns: Seq<Node>, q: Rho, q2: Rho)
    requires same(ns, q, q2),
    ensures forall|i: usize| #[trigger] val(ns, q2, i) == val(ns, q, i),
{
    assert forall|i: usize| #[trigger] val(ns, q2, i) == val(ns, q, i) by { lemma_same_val(ns, q, q2, i); }
}

/// `sval` of a term whose parts are terms: the parts' values decide.
#[verifier::spinoff_prover]
proof fn lemma_same_sval(ns: Seq<Node>, q: Rho, q2: Rho, v: SV)
    requires same(ns, q, q2),
    ensures sval(ns, q2, v) == sval(ns, q, v),
    decreases v, 1int,
{
    if v is Tup || v is Adt { lemma_same_agg(ns, q, q2, v); } else {
        match v {
            SV::Int(i) => lemma_same_val(ns, q, q2, i),
            SV::Shr(x) => lemma_same_sval(ns, q, q2, *x),
            SV::Wide(l, h) => { lemma_same_val(ns, q, q2, l); lemma_same_val(ns, q, q2, h); },
            SV::Arr { p, n, w } => {
                lemma_same_val(ns, q, q2, p);
                lemma_same_val(ns, q, q2, n);
                assert(sval(ns, q2, v)->Arr_0 =~= sval(ns, q, v)->Arr_0);
            },
            SV::Upd(x, i, t) => { lemma_same_sval(ns, q, q2, *x); lemma_same_val(ns, q, q2, i); lemma_same_val(ns, q, q2, t); },
            SV::Sel(c, x, y) => { lemma_same_val(ns, q, q2, c); lemma_same_sval(ns, q, q2, *x); lemma_same_sval(ns, q, q2, *y); },
            _ => {},
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_same_agg(ns: Seq<Node>, q: Rho, q2: Rho, v: SV)
    requires same(ns, q, q2), v is Tup || v is Adt,
    ensures sval(ns, q2, v) == sval(ns, q, v),
    decreases v, 0int,
{
    lemma_sval_agg(ns, q, v);
    lemma_sval_agg(ns, q2, v);
    let vs = match v { SV::Tup(vs) => vs, SV::Adt(_, vs) => vs, _ => arbitrary() };
    assert forall|i: int| 0 <= i < vs@.len() implies sval(ns, q2, vs@[i]) == sval(ns, q, #[trigger] vs@[i]) by { lemma_same_sval(ns, q, q2, vs@[i]); }
    assert(svals(ns, q2, vs@) =~= svals(ns, q, vs@));
}

pub proof fn lemma_same_frame(ns: Seq<Node>, q: Rho, q2: Rho, f: SF)
    requires same(ns, q, q2),
    ensures sframe(ns, q2, f) == sframe(ns, q, f),
{
    assert forall|i: int| 0 <= i < f.locals@.len() implies sval(ns, q2, f.locals@[i]) == sval(ns, q, #[trigger] f.locals@[i]) by { lemma_same_sval(ns, q, q2, f.locals@[i]); }
    assert forall|i: int| 0 <= i < f.slots@.len() implies sval(ns, q2, f.slots@[i]) == sval(ns, q, #[trigger] f.slots@[i]) by { lemma_same_sval(ns, q, q2, f.slots@[i]); }
    assert(svals(ns, q2, f.locals@) =~= svals(ns, q, f.locals@));
    assert(svals(ns, q2, f.slots@) =~= svals(ns, q, f.slots@));
}

pub proof fn lemma_same_kvs(m: MirCrate, ns: Seq<Node>, q: Rho, q2: Rho, ks: Seq<KF>)
    requires same(ns, q, q2),
    ensures kvs(m, ns, q2, ks) == kvs(m, ns, q, ks),
{
    assert forall|i: int| 0 <= i < ks.len() implies kv(m, ns, q2, #[trigger] ks[i]) == kv(m, ns, q, ks[i]) by { lemma_same_frame(ns, q, q2, ks[i].f); }
    assert(kvs(m, ns, q2, ks) =~= kvs(m, ns, q, ks));
}

pub proof fn lemma_same_facts(ns: Seq<Node>, q: Rho, q2: Rho, fs: Seq<Fact>)
    requires same(ns, q, q2),
    ensures facts_ok(ns, q2, fs) == facts_ok(ns, q, fs),
{
    lemma_same_vals(ns, q, q2);
}

pub proof fn lemma_same_sls(ns: Seq<Node>, q: Rho, q2: Rho, ls: Seq<SL>)
    requires same(ns, q, q2), q.vars.len() > 0,
    ensures sl_vals(ns, q2, ls) == sl_vals(ns, q, ls),
{
    lemma_same_vals(ns, q, q2);
    assert forall|i: int| 0 <= i < ls.len() implies sl_val(ns, q2, #[trigger] ls[i]) == sl_val(ns, q, ls[i]) by {
        if let SL::Vt(xs) = ls[i] { assert(sl_val(ns, q2, ls[i])->Vt_0 =~= sl_val(ns, q, ls[i])->Vt_0); }
    }
    assert(sl_vals(ns, q2, ls) =~= sl_vals(ns, q, ls));
}

pub proof fn lemma_same_valn(ns: Seq<Node>, q: Rho, q2: Rho, ids: Seq<usize>)
    requires same(ns, q, q2),
    ensures valn(ns, q2, ids) == valn(ns, q, ids),
{
    lemma_same_vals(ns, q, q2);
    assert(valn(ns, q2, ids) =~= valn(ns, q, ids));
}

pub proof fn lemma_same_lmem(ns: Seq<Node>, q: Rho, q2: Rho, log: Seq<Wr>)
    requires same(ns, q, q2),
    ensures lmem(ns, q2, log) == lmem(ns, q, log),
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_same_lmem(ns, q, q2, log.drop_last());
        lemma_same_val(ns, q, q2, log.last().at);
        lemma_same_val(ns, q, q2, log.last().t);
    }
}

pub proof fn lemma_same_mrel(ns: Seq<Node>, q: Rho, q2: Rho, lay: Layout, s0: MState, m: MS, s: MState)
    requires same(ns, q, q2), mrel(ns, q, lay, s0, m, s), rgs_ok(q2.gs, lay, s0), forall|a: u64| #[trigger] xset(q2.gs, s0, a) == xset(q.gs, s0, a),
    ensures mrel(ns, q2, lay, s0, m, s),
{
    lemma_same_vals(ns, q, q2);
    lemma_same_lmem(ns, q, q2, m.log@);
    assert forall|i: int| 0 <= i < 16 implies #[trigger] q2.vars[V_GPR + i] == s0.gpr[i] by { assert(q.vars[V_GPR + i] == s0.gpr[i]); }
    assert forall|i: int| 0 <= i < 16 implies s.gpr[i] == val(ns, q2, #[trigger] m.g@[i]) by { assert(s.gpr[i] == val(ns, q, m.g@[i])); }
    assert forall|i: int| 0 <= i < m.stk@.len() implies crate::state::le_bytes(s.mem, (lay.rsp - (#[trigger] m.stk@[i]).off) as u64, m.stk@[i].n as nat)
        == val(ns, q2, m.stk@[i].t) by {}
    assert forall|i: int| 0 <= i < m.x@.len() implies xm_ok(ns, q2, #[trigger] m.x@[i], s.xmm[i]) by { assert(xm_ok(ns, q, m.x@[i], s.xmm[i])); }
}

} // verus!
