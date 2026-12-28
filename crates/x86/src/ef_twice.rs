//! **One comparison asked twice** (docs/x86/calls.md §2.4): the machine has found the byte at `t + i * 0x18 + (i / 4) * 0x21` to be another than `b`, and MIR asks whether the one at `t + (i / 4) * 0x81 + (i % 4) * 0x18` is `b`.
//! They are one place, which the terms do not show. `twice` says of the old comparison what the new one says, so that a way on which the two differ ends (`ef_same::clash`).
use crate::ef_same::{also, same_val};
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// `x` and `y` are loads of one width whose places come to the same.
fn at_one(a: &mut Arena, fs: &Vec<Fact>, x: usize, y: usize) -> (r: bool)
    requires old(a).wf(), old(a).has(x), old(a).has(y), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(old(a).ns@, q, x) == val(old(a).ns@, q, y),
{
    let (Node::Load(n, p), Node::Load(m, t)) = (a.ns[x], a.ns[y]) else { return false; };
    proof { assert(node_ok(a.ns@[x as int], x as int)); assert(node_ok(a.ns@[y as int], y as int)); }
    if n != m || p == t || !matches!(a.ns[p], Node::Bin(Op::Add, ..)) || !matches!(a.ns[t], Node::Bin(Op::Add, ..)) { return false; }
    let ghost ns = a.ns@;
    if !same_val(a, fs, p, t, 1) { return false; }
    proof { assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs@) implies val(ns, q, x) == val(ns, q, y) by { assert(val(ns, q, p) == val(ns, q, t)); } }
    true
}

/// `s` and `t` are the same comparison for equality, one side of it read by two ways of writing its place.
fn one_question(a: &mut Arena, fs: &Vec<Fact>, s: usize, t: usize) -> (r: bool)
    requires old(a).wf(), old(a).has(s), old(a).has(t), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(old(a).ns@, q, s) == val(old(a).ns@, q, t),
{
    let (Node::Bin(Op::Eq, x, y), Node::Bin(Op::Eq, u, w)) = (a.ns[s], a.ns[t]) else { return false; };
    proof { lemma_node_bin(*a, s, Op::Eq, x, y); lemma_node_bin(*a, t, Op::Eq, u, w); }
    let (e, d) = if y == w { (x, u) } else if y == u { (x, w) } else if x == w { (y, u) } else if x == u { (y, w) } else { return false; };
    at_one(a, fs, e, d)
}

/// The facts, and of those before the `k`th that ask what one from there on asks and say otherwise, what that says.
pub fn twice(a: &mut Arena, facts: Vec<Fact>, k: usize) -> (r: Vec<Fact>)
    requires old(a).wf(), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, facts_in(final(a).ns@, r@), forall|q: Rho| #[trigger] facts_ok(final(a).ns@, q, facts@) ==> facts_ok(final(a).ns@, q, r@),
{
    let n = facts.len();
    let ghost f0 = facts@;
    let mut fs = facts;
    let mut left: u8 = 16;
    let mut i = k;
    while i < n
        invariant n == f0.len(), f0.len() <= fs@.len(), forall|j: int| 0 <= j < n ==> fs@[j] == f0[j], a.wf(), a.ns@ == old(a).ns@, facts_in(a.ns@, fs@), forall|q: Rho| #[trigger] facts_ok(a.ns@, q, f0) ==> facts_ok(a.ns@, q, fs@),
        decreases n - i,
    {
        let x = fs[i];
        i += 1;
        proof { assert(a.has(fs@[i - 1].t)); }
        if !matches!(a.ns[x.t], Node::Bin(Op::Eq, ..)) { continue; }
        let mut j: usize = 0;
        while j < n && left > 0
            invariant n == f0.len(), f0.len() <= fs@.len(), forall|j: int| 0 <= j < n ==> fs@[j] == f0[j], a.wf(), a.ns@ == old(a).ns@, facts_in(a.ns@, fs@), a.has(x.t), 0 < i <= n, x == f0[i - 1],
                forall|q: Rho| #[trigger] facts_ok(a.ns@, q, f0) ==> facts_ok(a.ns@, q, fs@),
            decreases n - j,
        {
            let y = fs[j];
            j += 1;
            proof { assert(a.has(fs@[j - 1].t)); }
            if y.v == x.v || y.t == x.t { continue; }
            if !one_question(a, &fs, y.t, x.t) { continue; }
            left -= 1;
            proof { assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, y.t) == x.v by { assert(val(a.ns@, q, fs@[i - 1].t) == x.v); } }
            fs = also(a, fs, Fact { t: y.t, v: x.v });
        }
    }
    fs
}

} // verus!
