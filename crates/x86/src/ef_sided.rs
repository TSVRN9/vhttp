//! A comparison that the machine has just made of a selection, `x - (y ^ (y & -(z < y)))`, where an earlier fact tells the side: it is written without the selection too, which is how MIR,
//! that has gone one way, asks for it.
use crate::ef_same::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// The conditions that `t` selects on, as far as `depth` terms down.
fn asked(a: &Arena, t: usize, depth: u8, r: &mut Vec<usize>)
    requires a.wf(), a.has(t), forall|j: int| 0 <= j < old(r)@.len() ==> a.has(#[trigger] old(r)@[j]),
    ensures forall|j: int| 0 <= j < final(r)@.len() ==> a.has(#[trigger] final(r)@[j]),
    decreases depth,
{
    if depth == 0 { return; }
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Bin(Op::Sub, z, c) if cmp_node(a, c) && as_const(a, z).is_some() => r.push(c),
        Node::Bin(_, x, y) => { asked(a, x, depth - 1, r); asked(a, y, depth - 1, r); },
        Node::Low(_, x) => asked(a, x, depth - 1, r),
        _ => {},
    }
}

/// `facts`, and those from the `k`th on once more under what the ones before them tell of the conditions that they select on.
pub fn sided(a: &mut Arena, facts: Vec<Fact>, k: usize) -> (r: Vec<Fact>)
    requires old(a).wf(), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), forall|q: Rho| #[trigger] facts_ok(final(a).ns@, q, facts@) ==> facts_ok(final(a).ns@, q, r@),
{
    proof { lemma_ext(*a, *a); }
    let mut cs: Vec<usize> = Vec::new();
    let mut i = k;
    while i < facts.len()
        invariant a.wf(), facts_in(a.ns@, facts@), forall|j: int| 0 <= j < cs@.len() ==> a.has(#[trigger] cs@[j]),
        decreases facts.len() - i,
    {
        proof { assert(a.has(facts@[i as int].t)); }
        asked(a, facts[i].t, 10, &mut cs);
        i += 1;
    }
    if cs.len() == 0 { return facts; }
    let mut few: Vec<Fact> = Vec::new();
    i = 0;
    while i < facts.len() && i < k
        invariant a.wf(), facts_in(a.ns@, facts@), forall|j: int| 0 <= j < few@.len() ==> exists|l: int| 0 <= l < facts@.len() && facts@[l] == #[trigger] few@[j],
        decreases facts.len() - i,
    {
        let x = facts[i];
        proof { assert(a.has(facts@[i as int].t)); }
        let mut j = 0;
        while j < cs.len()
            invariant forall|j: int| 0 <= j < few@.len() ==> exists|l: int| 0 <= l < facts@.len() && facts@[l] == #[trigger] few@[j], i < facts@.len(), x == facts@[i as int],
            decreases cs.len() - j,
        {
            if cs[j] == x.t { few.push(x); break; }
            j += 1;
        }
        i += 1;
    }
    if few.len() == 0 { return facts; }
    let n = facts.len();
    restate(a, facts, k, n, 0, &few)
}

} // verus!
