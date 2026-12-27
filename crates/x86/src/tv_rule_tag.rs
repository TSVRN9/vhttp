//! **The variant of an enum whose tag is a niche** (docs/x86/calls.md §2.4a): MIR computes `b * (x - v)` where `b` says that `x` is the number of a variant, and asks whether that is `k`; LLVM asks whether
//! `x` is `v + k`. For a `k` that is not 0 the two are one question.
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

pub proof fn lemma_plus(u: u64, k: u64)
    ensures op_val(Op::Add, u, k) == add(u, k),
{
    assert(add(u, k) == if u + k < 0x1_0000_0000_0000_0000 { (u + k) as u64 } else { (u + k - 0x1_0000_0000_0000_0000) as u64 }) by (bit_vector);
    if u + k >= 0x1_0000_0000_0000_0000 { vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(u + k, 0x1_0000_0000_0000_0000, 1, u + k - 0x1_0000_0000_0000_0000); }
}

/// `t` as a term and a constant added to it.
pub fn plus(a: &Arena, t: usize) -> (r: (usize, u64))
    requires a.wf(), a.has(t),
    ensures a.has(r.0), forall|q: Rho| #[trigger] val(a.ns@, q, t) == add(val(a.ns@, q, r.0), r.1),
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    if let Node::Bin(Op::Add, x, c) = a.ns[t] {
        proof { lemma_node_bin(*a, t, Op::Add, x, c); }
        if let Some(k) = as_const(a, c) {
            proof {
                lemma_node_const(*a, c, k);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == add(val(a.ns@, q, x), k) by { let u = val(a.ns@, q, x); lemma_plus(u, k); }
            }
            return (x, k);
        }
    }
    proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == add(val(a.ns@, q, t), 0) by { let u = val(a.ns@, q, t); assert(u == add(u, 0)) by (bit_vector); } }
    (t, 0)
}

proof fn lemma_tag(x: u64, c0: u64, n: u64, c1: u64, k: u64, b: u64)
    requires k != 0, b == b2u(add(x, c0) < n),
    ensures ({ let v = sub(k, c1); op_val(Op::Mul, b, add(x, c1)) == k <==> x == v && add(v, c0) < n }),
{
    let y = add(x, c1);
    let v = sub(k, c1);
    assert(y == k <==> x == v) by (bit_vector) requires y == add(x, c1), v == sub(k, c1);
    assert(op_val(Op::Mul, b, y) == if b == 1 { y } else { 0 }) by { assert(0 * y == 0 && 1 * y == y) by (nonlinear_arith); }
}

/// `(b * m == k)` for `m` of `x` and `b` of `x`.
fn asks(a: &mut Arena, i: usize, b: usize, m: usize, k: u64) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(i), old(a).has(b), old(a).has(m), k != 0, forall|q: Rho| #[trigger] val(old(a).ns@, q, i) == b2u(op_val(Op::Mul, val(old(a).ns@, q, b), val(old(a).ns@, q, m)) == k),
    ensures r is None ==> *final(a) == *old(a), r matches Some(r) ==> grew(*old(a), *final(a), r) && forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { assert(node_ok(a.ns@[b as int], b as int)); }
    let (s, n) = match a.ns[b] { Node::Bin(Op::Lt, s, n) => (s, n), _ => return None };
    let n1 = match as_const(a, n) { Some(n1) => n1, None => return None };
    let ((x, c0), (y, c1)) = (plus(a, s), plus(a, m));
    if x != y { return None; }
    let v = k.wrapping_sub(c1);
    proof {
        assert(v == sub(k, c1)) by { assert(sub(k, c1) == if k >= c1 { k - c1 } else { k - c1 + 0x1_0000_0000_0000_0000 }) by (bit_vector); }
        lemma_node_bin(*a, b, Op::Lt, s, n);
        lemma_node_const(*a, n, n1);
        assert forall|q: Rho| #[trigger] val(a0.ns@, q, i) == b2u(val(a0.ns@, q, x) == v && add(v, c0) < n1) by {
            let _ = (val(a0.ns@, q, b), val(a0.ns@, q, s), val(a0.ns@, q, m), val(a0.ns@, q, n));
            lemma_tag(val(a0.ns@, q, x), c0, n1, c1, k, val(a0.ns@, q, b));
        }
    }
    let w = v.wrapping_add(c0);
    proof { assert(w == add(v, c0)) by { assert(add(v, c0) == if v + c0 < 0x1_0000_0000_0000_0000 { v + c0 } else { v + c0 - 0x1_0000_0000_0000_0000 }) by (bit_vector); } }
    if w >= n1 {
        let z = konst(a, 0);
        return Some(z);
    }
    let c = konst(a, v);
    let ghost a1 = *a;
    let r = bin(a, Op::Eq, x, c, 8);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by { lemma_ext_val(a0, a1, q, x); let _ = val(a1.ns@, q, c); }
    }
    Some(r)
}

/// `i`, or what it asks of the word that has the tag.
pub fn tag(a: &mut Arena, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[i as int], i as int)); }
    let (t, c) = match a.ns[i] { Node::Bin(Op::Eq, t, c) => (t, c), _ => return i };
    let k = match as_const(a, c) { Some(k) => k, None => return i };
    if k == 0 { return i; }
    proof { lemma_node_bin(*a, i, Op::Eq, t, c); lemma_node_const(*a, c, k); assert(node_ok(a.ns@[t as int], t as int)); }
    let (u, w) = match a.ns[t] { Node::Bin(Op::Mul, u, w) => (u, w), _ => return i };
    proof {
        lemma_node_bin(*a, t, Op::Mul, u, w);
        assert forall|q: Rho| #[trigger] val(a0.ns@, q, i) == b2u(op_val(Op::Mul, val(a0.ns@, q, u), val(a0.ns@, q, w)) == k) && val(a0.ns@, q, i) == b2u(op_val(Op::Mul, val(a0.ns@, q, w), val(a0.ns@, q, u)) == k) by {
            let _ = (val(a0.ns@, q, t), val(a0.ns@, q, c));
            let (x, y) = (val(a0.ns@, q, u), val(a0.ns@, q, w));
            assert(x * y == y * x) by (nonlinear_arith);
        }
    }
    if let Some(r) = asks(a, i, u, w, k) { return r; }
    match asks(a, i, w, u, k) { Some(r) => r, None => i }
}

/// The rules of `tv_rule_gone`, of `tv_rule_shl`, of `tv_rule_brw`, of this file, of `tv_rule_swap` and of `tv_rule_pick`, one after the other.
pub fn more(a: &mut Arena, fs: &Vec<Fact>, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i), facts_in(old(a).ns@, fs@),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    let i1 = crate::tv_rule_gone::gone(a, i);
    let ghost c0 = *a;
    let i0 = crate::tv_rule_shl::shl(a, i1);
    let ghost b0 = *a;
    proof { lemma_ext_trans(a0, c0, b0); assert forall|q: Rho| #[trigger] val(b0.ns@, q, i0) == val(a0.ns@, q, i) by { let _ = val(c0.ns@, q, i1); } }
    let r = crate::tv_rule_brw::borrow(a, i0);
    let ghost a1 = *a;
    proof { lemma_ext_trans(a0, b0, a1); assert forall|q: Rho| #[trigger] val(a1.ns@, q, r) == val(a0.ns@, q, i) by { let _ = val(b0.ns@, q, i0); } }
    let s = tag(a, r);
    let ghost a2 = *a;
    let t = crate::tv_rule_swap::swap(a, s);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_ext_trans(a0, a2, a3); crate::tv_cut::lemma_facts_ext(a0, a3, fs@); }
    let u = crate::tv_rule_pick::pick(a, fs, t);
    let ghost a4 = *a;
    proof { lemma_ext_trans(a0, a3, a4); crate::tv_cut::lemma_facts_ext(a0, a4, fs@); }
    let w = crate::ef_halve::of_name(a, fs, u);
    proof { lemma_ext_trans(a0, a4, *a); assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies #[trigger] val(a.ns@, q, w) == val(a0.ns@, q, i) by { assert(facts_ok(a3.ns@, q, fs@) && facts_ok(a4.ns@, q, fs@)); let _ = (val(a4.ns@, q, u), val(a3.ns@, q, t)); } }
    w
}

} // verus!
