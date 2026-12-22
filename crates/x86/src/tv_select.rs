//! `if t { v } else { o }` as one term, whichever way round the test was made: LLVM picks CMOVE or CMOVNE by which register is free.
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// `t` is `z == 0` for a 0/1 term `z`.
fn negated(a: &Arena, t: usize) -> (r: Option<usize>)
    requires a.wf(), a.has(t),
    ensures r matches Some(z) ==> a.has(z) && forall|q: Rho| #[trigger] val(a.ns@, q, t) == 1 - val(a.ns@, q, z),
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    let (z, w) = match a.ns[t] { Node::Bin(Op::Eq, z, w) => (z, w), _ => return None };
    if !matches!(as_const(a, w), Some(0)) || !cmp_node(a, z) { return None; }
    proof {
        lemma_node_bin(*a, t, Op::Eq, z, w);
        lemma_node_const(*a, w, 0);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == 1 - val(a.ns@, q, z) by { assert(val(a.ns@, q, z) <= 1); }
    }
    Some(z)
}

/// The term of `if t { v } else { o }` for a 0/1 term `t`.
#[verifier::spinoff_prover]
pub fn select(a: &mut Arena, t: usize, v: usize, o: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(t), old(a).has(v), old(a).has(o),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho, b: bool| #![trigger val(final(a).ns@, q, r), b2u(b)]
            val(old(a).ns@, q, t) == b2u(b) ==> val(final(a).ns@, q, r) == (if b { val(old(a).ns@, q, v) } else { val(old(a).ns@, q, o) }),
{
    let ghost a0 = *a;
    if let Some(z) = negated(a, t) {
        let r = crate::tv_step_cc::sym_select(a, z, o, v);
        proof {
            assert forall|q: Rho, b: bool| #![trigger val(a.ns@, q, r), b2u(b)] val(a0.ns@, q, t) == b2u(b)
                implies val(a.ns@, q, r) == (if b { val(a0.ns@, q, v) } else { val(a0.ns@, q, o) }) by {
                assert(val(a0.ns@, q, z) == b2u(!b));
            }
        }
        return r;
    }
    crate::tv_step_cc::sym_select(a, t, v, o)
}

} // verus!
