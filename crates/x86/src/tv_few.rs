//! **A term is none of the few values below a constant** (docs/x86/calls.md §2.4). LLVM ends a loop where the count meets the length, `i + 1 == n`; MIR asks `i < n`. After a lap or two the count
//! is a number, and what is known of the length is which numbers it is not.
use crate::tv_case::back_to;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// The least value that a fact `!(x < c)` leaves `x`.
fn least(a: &Arena, facts: &Vec<Fact>, x: usize) -> (r: u64)
    requires a.wf(), a.has(x), facts_in(a.ns@, facts@),
    ensures forall|q: Rho| #[trigger] facts_ok(a.ns@, q, facts@) ==> val(a.ns@, q, x) >= r,
{
    let mut r: u64 = 0;
    let mut i: usize = 0;
    while i < facts.len()
        invariant a.wf(), a.has(x), facts_in(a.ns@, facts@), forall|q: Rho| #[trigger] facts_ok(a.ns@, q, facts@) ==> val(a.ns@, q, x) >= r,
        decreases facts.len() - i,
    {
        let f = facts[i];
        proof { assert(a.has(facts@[i as int].t)); }
        if f.v == 0 {
            if let Node::Bin(Op::Lt, u, w) = a.ns[f.t] {
                proof { lemma_node_bin(*a, f.t, Op::Lt, u, w); }
                if let (true, Some(c)) = (u == x, as_const(a, w)) {
                    if c > r {
                        proof {
                            lemma_node_const(*a, w, c);
                            assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, facts@) implies val(a.ns@, q, x) >= c by { assert(val(a.ns@, q, facts@[i as int].t) == 0); }
                        }
                        r = c;
                    }
                }
            }
        }
        i += 1;
    }
    r
}

/// `x >= c`: a fact says so of a number a little smaller, and the rest are ruled out one by one.
pub fn no_less(a: &mut Arena, facts: &Vec<Fact>, x: usize, c: u64) -> (r: bool)
    requires old(a).wf(), old(a).has(x), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, facts@) ==> val(old(a).ns@, q, x) >= c,
{
    let ghost a0 = *a;
    let mut k: u64 = least(a, facts, x);
    if k < c && c - k > 4 { return false; }
    while k < c
        invariant a0 == *old(a), a.wf(), a0.wf(), a.ns@ == a0.ns@, a0.has(x), facts_in(a0.ns@, facts@), forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, facts@) ==> val(a0.ns@, q, x) >= k,
        decreases c - k,
    {
        let n = a.ns.len();
        let z = konst(a, k);
        let ghost a1 = *a;
        proof { crate::tv_cut::lemma_facts_ext(a0, a1, facts@); }
        let r = crate::tv_lin::lin_eq(a, facts, x, z);
        proof {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, facts@) && r == Some(0u64) implies val(a0.ns@, q, x) != k by {
                assert(facts_ok(a1.ns@, q, facts@));
                lemma_ext_val(a0, a1, q, x);
                assert(op_val(Op::Eq, val(a1.ns@, q, x), val(a1.ns@, q, z)) == 0);
            }
        }
        back_to(a, n, Ghost(a0));
        match r { Some(0) => {}, _ => return false }
        k += 1;
    }
    true
}

} // verus!
