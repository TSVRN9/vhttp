//! A comparison that the machine has just made of a selection, `x - (y ^ (y & -(z < y)))`, where an earlier fact tells the side: it is written without the selection too, which is how MIR,
//! that has gone one way, asks for it. The same of the low bytes of a difference, which is the difference itself where the facts have its sides in order: a countdown in a register of 4 bytes.
use crate::ef_same::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// The conditions that `t` selects on, as far as `depth` terms down, and the sides of the differences that it has the low bytes of.
fn asked(a: &Arena, t: usize, depth: u8, r: &mut Vec<usize>, d: &mut Vec<usize>)
    requires a.wf(), a.has(t),
    decreases depth,
{
    if depth == 0 { return; }
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Bin(Op::Sub, z, c) if cmp_node(a, c) && as_const(a, z).is_some() => r.push(c),
        Node::Bin(_, x, y) => { asked(a, x, depth - 1, r, d); asked(a, y, depth - 1, r, d); },
        Node::Low(_, x) => {
            proof { assert(node_ok(a.ns@[x as int], x as int)); }
            if let Node::Bin(Op::Sub, u, w) = a.ns[x] { d.push(u); d.push(w); }
            asked(a, x, depth - 1, r, d)
        },
        _ => {},
    }
}

fn has(v: &Vec<usize>, x: usize) -> (r: bool) {
    let mut j = 0;
    while j < v.len()
        decreases v.len() - j,
    {
        if v[j] == x { return true; }
        j += 1;
    }
    false
}

/// An order of two of `d`, or a bound of one.
fn orders(a: &Arena, t: usize, d: &Vec<usize>) -> (r: bool)
    requires a.wf(), a.has(t),
{
    if d.len() == 0 { return false; }
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Bin(Op::Lt, x, y) => has(d, x) && (has(d, y) || as_const(a, y).is_some()),
        _ => false,
    }
}

/// `facts`, and those from the `k`th on once more under what the ones before them tell of the conditions that they select on.
pub fn sided(a: &mut Arena, facts: Vec<Fact>, k: usize) -> (r: Vec<Fact>)
    requires old(a).wf(), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), forall|q: Rho| #[trigger] facts_ok(final(a).ns@, q, facts@) ==> facts_ok(final(a).ns@, q, r@),
{
    proof { lemma_ext(*a, *a); }
    let mut cs: Vec<usize> = Vec::new();
    let mut ds: Vec<usize> = Vec::new();
    let mut i = k;
    while i < facts.len()
        invariant a.wf(), facts_in(a.ns@, facts@),
        decreases facts.len() - i,
    {
        proof { assert(a.has(facts@[i as int].t)); }
        asked(a, facts[i].t, 10, &mut cs, &mut ds);
        i += 1;
    }
    if cs.len() == 0 && ds.len() == 0 { return facts; }
    let mut few: Vec<Fact> = Vec::new();
    i = 0;
    while i < facts.len() && i < k
        invariant a.wf(), facts_in(a.ns@, facts@), forall|j: int| 0 <= j < few@.len() ==> exists|l: int| 0 <= l < facts@.len() && facts@[l] == #[trigger] few@[j],
        decreases facts.len() - i,
    {
        let x = facts[i];
        proof { assert(a.has(facts@[i as int].t)); }
        if has(&cs, x.t) || orders(a, x.t, &ds) { few.push(x); }
        i += 1;
    }
    if few.len() == 0 { return facts; }
    let n = facts.len();
    restate(a, facts, k, n, 0, &few)
}

} // verus!
