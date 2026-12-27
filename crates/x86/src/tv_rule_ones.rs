//! A choice of all ones is an `|` with the mask: a sum that stays within a word, which compiled code selects as `s ^ ((s ^ !0) & m)` and MIR as `((s ^ !0) & !m) ^ !0`.
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

proof fn lemma_ones(s: u64, m: u64)
    ensures
        op_val(Op::Xor, s, op_val(Op::And, op_val(Op::Xor, s, u64::MAX), m)) == op_val(Op::Or, s, m),
        op_val(Op::Xor, op_val(Op::And, op_val(Op::Xor, s, u64::MAX), m), u64::MAX) == op_val(Op::Or, s, op_val(Op::Xor, m, u64::MAX)),
{
    assert(s ^ ((s ^ 0xffff_ffff_ffff_ffff) & m) == s | m) by (bit_vector);
    assert(((s ^ 0xffff_ffff_ffff_ffff) & m) ^ 0xffff_ffff_ffff_ffff == s | (m ^ 0xffff_ffff_ffff_ffff)) by (bit_vector);
}

proof fn lemma_comm(x: u64, y: u64)
    ensures op_val(Op::Xor, x, y) == op_val(Op::Xor, y, x), op_val(Op::And, x, y) == op_val(Op::And, y, x),
{
    assert(x ^ y == y ^ x) by (bit_vector);
    assert(x & y == y & x) by (bit_vector);
}

/// `x | !0` is `!0`.
pub fn r_full(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Or) { return None; }
    match as_const(a, y) { Some(u64::MAX) => {}, _ => return None }
    proof {
        lemma_node_const(*a, y, u64::MAX);
        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::C(u64::MAX)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
            let u = val(a.ns@, q, x);
            assert(u | 0xffff_ffff_ffff_ffff == 0xffff_ffff_ffff_ffff) by (bit_vector);
        }
    }
    Some(Rw::C(u64::MAX))
}

/// `u` where `t` is `u ^ !0`.
fn flipped(a: &Arena, t: usize) -> (r: Option<usize>)
    requires a.wf(), a.has(t),
    ensures r matches Some(u) ==> a.has(u) && forall|q: Rho| #[trigger] val(a.ns@, q, t) == op_val(Op::Xor, val(a.ns@, q, u), u64::MAX),
{
    let (x, y) = match a.ns[t] { Node::Bin(Op::Xor, x, y) => (x, y), _ => return None };
    proof { lemma_node_bin(*a, t, Op::Xor, x, y); }
    match as_const(a, y) { Some(u64::MAX) => {}, _ => return None }
    proof { lemma_node_const(*a, y, u64::MAX); }
    Some(x)
}

/// `s` and `m` where `t` is `(s ^ !0) & m`; `s` is `w`, if there is one.
pub fn masked(a: &Arena, t: usize, w: Option<usize>) -> (r: Option<(usize, usize)>)
    requires a.wf(), a.has(t),
    ensures
        r matches Some((s, m)) ==> a.has(s) && a.has(m) && (w matches Some(w) ==> s == w)
            && forall|q: Rho| #[trigger] val(a.ns@, q, t) == op_val(Op::And, op_val(Op::Xor, val(a.ns@, q, s), u64::MAX), val(a.ns@, q, m)),
{
    let (x, y) = match a.ns[t] { Node::Bin(Op::And, x, y) => (x, y), _ => return None };
    proof { lemma_node_bin(*a, t, Op::And, x, y); }
    if let Some(s) = flipped(a, x) { if match w { Some(w) => s == w, None => true } { return Some((s, y)); } }
    if let Some(s) = flipped(a, y) {
        if match w { Some(w) => s == w, None => true } {
            proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == op_val(Op::And, op_val(Op::Xor, val(a.ns@, q, s), u64::MAX), val(a.ns@, q, x)) by { lemma_comm(val(a.ns@, q, x), val(a.ns@, q, y)); } }
            return Some((s, x));
        }
    }
    None
}

/// `i`, or the `|` that it is.
pub fn ones(a: &mut Arena, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let (x, y) = match a.ns[i] { Node::Bin(Op::Xor, x, y) => (x, y), _ => return i };
    proof { lemma_node_bin(*a, i, Op::Xor, x, y); }
    if let Some(u64::MAX) = as_const(a, y) {
        proof { lemma_node_const(*a, y, u64::MAX); }
        let (s, m) = match masked(a, x, None) { Some(p) => p, None => return i };
        let n = bin_c(a, Op::Xor, m, u64::MAX, 8);
        let ghost a1 = *a;
        let r = bin(a, Op::Or, s, n, 8);
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
                lemma_ext_val(a0, a1, q, s);
                lemma_ones(val(a0.ns@, q, s), val(a0.ns@, q, m));
            }
        }
        return r;
    }
    let (s, m) = match masked(a, y, Some(x)) { Some(p) => p, None => match masked(a, x, Some(y)) { Some(p) => p, None => return i } };
    let r = bin(a, Op::Or, s, m, 8);
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
            lemma_ones(val(a0.ns@, q, s), val(a0.ns@, q, m));
            lemma_comm(val(a0.ns@, q, x), val(a0.ns@, q, y));
        }
    }
    r
}

} // verus!
