//! **Facts that no valuation satisfies** (docs/x86/calls.md §2.4), found by putting each comparison to all the others. It costs a search per fact, so it is asked only where the walk would
//! be refused: a branch that the machine took before MIR told what decides it, or an assertion of MIR's that the machine does not check.
use crate::tv_case::decide;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// `x` is `y`, or a comparison of it: `y == 0`.
fn over(a: &Arena, x: usize, y: usize) -> bool
    requires a.has(x),
{
    x == y || match a.ns[x] { Node::Bin(_, u, _) => u == y, _ => false }
}

/// The facts but the `i`th and those that say the same of its term, or of a comparison of it.
fn others(a: &Arena, facts: &Vec<Fact>, i: usize) -> (r: Vec<Fact>)
    requires facts_in(a.ns@, facts@), i < facts@.len(),
    ensures facts_in(a.ns@, r@), forall|q: Rho| #[trigger] facts_ok(a.ns@, q, facts@) ==> facts_ok(a.ns@, q, r@),
{
    let mut v: Vec<Fact> = Vec::new();
    let mut j: usize = 0;
    while j < facts.len()
        invariant i < facts@.len(), facts_in(a.ns@, facts@), facts_in(a.ns@, v@), forall|q: Rho| #[trigger] facts_ok(a.ns@, q, facts@) ==> facts_ok(a.ns@, q, v@),
        decreases facts.len() - j,
    {
        proof { assert(a.has(facts@[i as int].t) && a.has(facts@[j as int].t)); }
        if !over(a, facts[j].t, facts[i].t) && !over(a, facts[i].t, facts[j].t) {
            let ghost v0 = v@;
            v.push(facts[j]);
            proof {
                assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, facts@) implies facts_ok(a.ns@, q, v@) by {
                    assert(facts_ok(a.ns@, q, v0));
                    assert(val(a.ns@, q, facts@[j as int].t) == facts@[j as int].v);
                    assert forall|l: int| 0 <= l < v@.len() implies val(a.ns@, q, (#[trigger] v@[l]).t) == v@[l].v by { if l < v0.len() { assert(v@[l] == v0[l]); } }
                }
            }
        }
        j += 1;
    }
    v
}

/// The fact `i` leaves a term a few values, and the others rule out each.
fn none_left(a: &mut Arena, facts: &Vec<Fact>, i: usize) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, facts@), i < facts@.len(),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> forall|q: Rho| !#[trigger] facts_ok(old(a).ns@, q, facts@),
{
    let ghost a0 = *a;
    let f = facts[i];
    proof { assert(a.has(facts@[i as int].t)); }
    if f.v != 1 { return false; }
    let (x, y) = match a.ns[f.t] { Node::Bin(Op::Lt, x, y) => (x, y), _ => return false };
    proof { lemma_node_bin(*a, f.t, Op::Lt, x, y); }
    let c = match crate::tv_term::as_const(a, y) { Some(c) => c, None => return false };
    let r = crate::tv_few::no_less(a, facts, x, c);
    proof {
        assert forall|q: Rho| r implies !#[trigger] facts_ok(a0.ns@, q, facts@) by {
            if facts_ok(a0.ns@, q, facts@) {
                assert(val(a0.ns@, q, facts@[i as int].t) == 1);
                crate::tv_term::lemma_node_const(a0, y, c);
                assert(val(a0.ns@, q, x) < c);
            }
        }
    }
    r
}

/// No valuation satisfies the facts: one of them is not what all the others decide. A branch that the machine took before MIR told what decides it. Asked only where the walk would be
/// refused.
pub fn void_x(a: &mut Arena, facts: &Vec<Fact>) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> forall|q: Rho| !#[trigger] facts_ok(old(a).ns@, q, facts@),
{
    let mut i: usize = 0;
    while i < facts.len()
        invariant a.wf(), a.ns@ == old(a).ns@, facts_in(old(a).ns@, facts@),
        decreases facts.len() - i,
    {
        let x = facts[i];
        proof { assert(a.has(facts@[i as int].t)); }
        if none_left(a, facts, i) { return true; }
        if let Node::Bin(Op::Lt | Op::Eq | Op::Slt, _, _) = a.ns[x.t] {
            let pre = others(a, facts, i);
            if let Some(v) = decide(a, &pre, x.t) {
                if v != x.v {
                    proof {
                        assert forall|q: Rho| !#[trigger] facts_ok(old(a).ns@, q, facts@) by {
                            if facts_ok(old(a).ns@, q, facts@) { assert(facts_ok(a.ns@, q, pre@)); assert(val(a.ns@, q, facts@[i as int].t) == facts@[i as int].v); }
                        }
                    }
                    return true;
                }
            }
        }
        i += 1;
    }
    false
}

} // verus!
