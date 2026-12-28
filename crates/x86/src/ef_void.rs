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

/// How many of the last facts count as late.
const LATE: usize = 64;

/// The two nodes below, or the one twice; itself if there is none.
fn below(a: &Arena, i: usize) -> (r: (usize, usize))
    requires a.wf(), a.has(i),
    ensures r.0 <= i, r.1 <= i,
{
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    match a.ns[i] { Node::Var(_) | Node::Const(_) => (i, i), Node::Bin(_, x, y) | Node::Can(_, x, y) | Node::Live(x, y) => (x, y), Node::Low(_, x) | Node::Load(_, x) => (x, x) }
}

/// The nodes made of a variable that a late fact is of, other than the stack pointer and the like, which most are. What the late facts are at odds with is among the facts on these: those of
/// a cut go together, and what the path has told since is late. Nothing is claimed: a fact left out is one not asked.
fn near(a: &Arena, facts: &Vec<Fact>) -> (up: Vec<bool>)
    requires a.wf(), facts_in(a.ns@, facts@),
    ensures up@.len() == a.ns@.len(),
{
    let n = a.ns.len();
    let mut on: Vec<bool> = Vec::new();
    let mut up: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant i <= n, on@.len() == i, up@.len() == i,
        decreases n - i,
    { on.push(false); up.push(false); i += 1; }
    let mut j = if facts.len() > LATE { facts.len() - LATE } else { 0 };
    while j < facts.len()
        invariant on@.len() == n == a.ns@.len(), facts_in(a.ns@, facts@),
        decreases facts.len() - j,
    { let t = facts[j].t; proof { assert(a.has(facts@[j as int].t)); } on.set(t, true); j += 1; }
    let mut i = n;
    while i > 0
        invariant i <= n, on@.len() == n == a.ns@.len(), a.wf(),
        decreases i,
    {
        i -= 1;
        if on[i] { let (x, y) = below(a, i); on.set(x, true); on.set(y, true); }
    }
    let mut i: usize = 0;
    while i < n
        invariant i <= n, on@.len() == n == a.ns@.len(), up@.len() == n, a.wf(),
        decreases n - i,
    {
        let v = match a.ns[i] { Node::Var(v) => on[i] && v >= crate::tv_sym::V_GPR, _ => { let (x, y) = below(a, i); up[x] || up[y] } };
        up.set(i, v);
        i += 1;
    }
    up
}

/// No valuation satisfies the facts: one of them is not what all the others decide. A branch that the machine took before MIR told what decides it. Asked only where the walk would be
/// refused.
pub fn void_x(a: &mut Arena, facts: &Vec<Fact>) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> forall|q: Rho| !#[trigger] facts_ok(old(a).ns@, q, facts@),
{
    let up = near(a, facts);
    let mut i: usize = 0;
    while i < facts.len()
        invariant a.wf(), a.ns@ == old(a).ns@, facts_in(old(a).ns@, facts@), up@.len() == a.ns@.len(),
        decreases facts.len() - i,
    {
        let x = facts[i];
        proof { assert(a.has(facts@[i as int].t)); }
        if !up[x.t] { i += 1; continue; }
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
