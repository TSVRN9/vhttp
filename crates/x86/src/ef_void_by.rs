//! **Facts that no valuation satisfies, by the ways of a `cmov`** (docs/x86/calls.md §2.4): the smaller of two is 0 and the one is not, so the other is, which MIR has by then compared with it. Neither
//! intervals nor one fact put to the others see it before it is said which of the two was taken.
use crate::ef_void::void_x;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// The conditions looked at, at most.
const PICKS: usize = 3;

/// The conditions of the selections in `t` that the facts do not decide, to the depth `d`.
fn picks(a: &Arena, facts: &Vec<Fact>, t: usize, d: u8, v: &mut Vec<usize>)
    requires a.wf(), a.has(t), facts_in(a.ns@, facts@), forall|i: int| 0 <= i < old(v)@.len() ==> a.has(#[trigger] old(v)@[i]),
    ensures forall|i: int| 0 <= i < final(v)@.len() ==> a.has(#[trigger] final(v)@[i]),
    decreases d,
{
    if d == 0 || v.len() >= PICKS { return; }
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Bin(op, x, y) => {
            if matches!(op, Op::Sub) && matches!(as_const(a, x), Some(0)) {
                if matches!(a.ns[y], Node::Bin(Op::Lt | Op::Slt | Op::Eq, _, _)) && known(a, facts, y).is_none() {
                    let mut i: usize = 0;
                    while i < v.len() && v[i] != y
                        decreases v.len() - i,
                    {
                        i += 1;
                    }
                    if i == v.len() { v.push(y); }
                }
                return;
            }
            picks(a, facts, x, d - 1, v);
            picks(a, facts, y, d - 1, v);
        },
        Node::Low(_, x) => { picks(a, facts, x, d - 1, v); },
        _ => {},
    }
}

/// One of the facts is that one of two holds, and the facts decide that neither does.
fn neither(a: &mut Arena, facts: &Vec<Fact>) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> forall|q: Rho| !#[trigger] facts_ok(old(a).ns@, q, facts@),
{
    let ghost ns = a.ns@;
    let mut i: usize = 0;
    while i < facts.len()
        invariant a.wf(), a.ns@ == ns, ns == old(a).ns@, facts_in(ns, facts@),
        decreases facts.len() - i,
    {
        let f = facts[i];
        proof { assert(a.has(facts@[i as int].t)); assert(node_ok(a.ns@[f.t as int], f.t as int)); }
        if let Node::Bin(Op::Or, x, y) = a.ns[f.t] {
            if f.v != 0 && matches!(crate::tv_case::decide(a, facts, x), Some(0)) && matches!(crate::tv_case::decide(a, facts, y), Some(0)) {
                proof {
                    lemma_node_bin(*old(a), f.t, Op::Or, x, y);
                    assert forall|q: Rho| !#[trigger] facts_ok(ns, q, facts@) by {
                        if facts_ok(ns, q, facts@) {
                            assert(val(ns, q, facts@[i as int].t) == f.v);
                            assert(val(ns, q, x) == 0 && val(ns, q, y) == 0);
                            assert(0u64 | 0u64 == 0) by (bit_vector);
                        }
                    }
                }
                return true;
            }
        }
        i += 1;
    }
    false
}

/// No valuation satisfies the facts where the comparison `c` has the value `v`.
fn not_as(a: &mut Arena, facts: &Vec<Fact>, c: usize, v: u64) -> (r: bool)
    requires old(a).wf(), old(a).has(c), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, facts@) ==> val(old(a).ns@, q, c) != v,
{
    let ghost ns = a.ns@;
    let mut g = crate::tv_seg::facts_clone(facts);
    let ghost g0 = g@;
    g.push(Fact { t: c, v });
    let r = crate::ef_iv::refute(a, &g, 40) || void_x(a, &g) || neither(a, &g);
    proof {
        if r {
            assert forall|q: Rho| #[trigger] facts_ok(ns, q, facts@) implies val(ns, q, c) != v by {
                if val(ns, q, c) == v {
                    assert(facts_ok(ns, q, g0));
                    assert forall|i: int| 0 <= i < g@.len() implies val(ns, q, (#[trigger] g@[i]).t) == g@[i].v by { if i < g0.len() { assert(g@[i] == g0[i]); } }
                    assert(facts_ok(ns, q, g@));
                }
            }
        }
    }
    r
}

/// No valuation satisfies the facts, whichever way one of their selections went.
pub fn void_by(a: &mut Arena, facts: &Vec<Fact>) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> forall|q: Rho| !#[trigger] facts_ok(old(a).ns@, q, facts@),
{
    let ghost ns = a.ns@;
    if neither(a, facts) { return true; }
    let mut v: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < facts.len()
        invariant a.wf(), a.ns@ == ns, ns == old(a).ns@, facts_in(ns, facts@), forall|j: int| 0 <= j < v@.len() ==> a.has(#[trigger] v@[j]),
        decreases facts.len() - i,
    {
        proof { assert(a.has(facts@[i as int].t)); }
        picks(a, facts, facts[i].t, 10, &mut v);
        i += 1;
    }
    let mut j: usize = 0;
    while j < v.len()
        invariant a.wf(), a.ns@ == ns, ns == old(a).ns@, facts_in(ns, facts@), forall|j: int| 0 <= j < v@.len() ==> a.has(#[trigger] v@[j]),
        decreases v.len() - j,
    {
        let c = v[j];
        proof { assert(a.has(v@[j as int])); }
        if let Node::Bin(op, x, y) = a.ns[c] {
            if matches!(op, Op::Lt | Op::Slt | Op::Eq) && not_as(a, facts, c, 0) && not_as(a, facts, c, 1) {
                proof {
                    lemma_node_bin(*old(a), c, op, x, y);
                    assert forall|q: Rho| !#[trigger] facts_ok(ns, q, facts@) by {
                        if facts_ok(ns, q, facts@) { assert(val(ns, q, c) == op_val(op, val(ns, q, x), val(ns, q, y))); assert(val(ns, q, c) != 0 && val(ns, q, c) != 1); }
                    }
                }
                return true;
            }
        }
        j += 1;
    }
    false
}

} // verus!
