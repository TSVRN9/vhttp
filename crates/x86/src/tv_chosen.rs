//! The larger or the smaller of two that a CMOV takes, where the facts have the order of the two (docs/x86/calls.md §2.4): MIR has gone the way of the branch `if a < b` and has `a`, compiled code has no
//! branch and takes `if b < a { a } else { b }`. The facts say `b <= a`, which does not say that the test holds; but where it does not the two are the same.
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// The other operand, if `x` is one of the two.
fn other(p: usize, q: usize, x: usize) -> (r: Option<usize>)
    ensures r matches Some(y) ==> (p == x && q == y) || (p == y && q == x),
{
    if p == x { Some(q) } else if q == x { Some(p) } else { None }
}

/// The parts of `if t { v } else { o }` as `tv_step_cc::sym_select` writes it, given `o`: `o ^ ((o ^ v) & (0 - t))`.
fn parts(a: &Arena, b: usize, o: usize) -> (r: Option<(usize, usize)>)
    requires a.wf(), a.has(b), a.has(o),
    ensures r matches Some(s) ==> a.has(s.0) && a.has(s.1) && forall|q: Rho| #[trigger] val(a.ns@, q, b) == (val(a.ns@, q, o) ^ val(a.ns@, q, s.1)) & op_val(Op::Sub, 0, val(a.ns@, q, s.0)),
{
    proof { assert(node_ok(a.ns@[b as int], b as int)); }
    let (d0, m0) = match a.ns[b] { Node::Bin(Op::And, d, m) => (d, m), _ => return None };
    proof { lemma_node_bin(*a, b, Op::And, d0, m0); }
    let turned = matches!(a.ns[m0], Node::Bin(Op::Xor, _, _));
    let (d, m) = if turned { (m0, d0) } else { (d0, m0) };
    proof { assert(node_ok(a.ns@[d as int], d as int)); assert(node_ok(a.ns@[m as int], m as int)); }
    let (p, y) = match a.ns[d] { Node::Bin(Op::Xor, p, y) => (p, y), _ => return None };
    let v = match other(p, y, o) { Some(v) => v, None => return None };
    let (z, t) = match a.ns[m] { Node::Bin(Op::Sub, z, t) => (z, t), _ => return None };
    if !matches!(as_const(a, z), Some(0)) { return None; }
    proof {
        lemma_node_bin(*a, d, Op::Xor, p, y);
        lemma_node_bin(*a, m, Op::Sub, z, t);
        lemma_node_const(*a, z, 0);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, b) == (val(a.ns@, q, o) ^ val(a.ns@, q, v)) & op_val(Op::Sub, 0, val(a.ns@, q, t)) by {
            let (x, w, k) = (val(a.ns@, q, o), val(a.ns@, q, v), val(a.ns@, q, m));
            assert(val(a.ns@, q, z) == 0);
            assert(x ^ w == w ^ x) by (bit_vector);
            assert((x ^ w) & k == k & (x ^ w)) by (bit_vector);
        }
    }
    Some((t, v))
}

/// `i`, or the one of the two that it is.
pub fn chosen(a: &Arena, fs: &Vec<Fact>, i: usize) -> (r: usize)
    requires a.wf(), a.has(i), facts_in(a.ns@, fs@),
    ensures a.has(r), forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, i) == val(a.ns@, q, r),
{
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    let (x, y) = match a.ns[i] { Node::Bin(Op::Xor, x, y) => (x, y), _ => return i };
    let (o, b) = if matches!(a.ns[x], Node::Bin(Op::And, _, _)) { (y, x) } else { (x, y) };
    let (t, v) = match parts(a, b, o) { Some(s) => s, None => return i };
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    let (l, u) = match a.ns[t] { Node::Bin(Op::Lt, l, u) => (l, u), _ => return i };
    if !((l == o && u == v) || (l == v && u == o)) { return i; }
    if !crate::tv_ord::le(a, fs, l, u, 0, crate::tv_ord::ODEPTH) { return i; }
    proof {
        lemma_node_bin(*a, i, Op::Xor, x, y);
        lemma_node_bin(*a, t, Op::Lt, l, u);
        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, i) == val(a.ns@, q, v) by {
            let (p, w, c) = (val(a.ns@, q, o), val(a.ns@, q, v), val(a.ns@, q, t));
            assert(crate::tv_ord::le_at(a.ns@, q, l, u, 0));
            assert(val(a.ns@, q, l) <= val(a.ns@, q, u));
            let k = op_val(Op::Sub, 0, c);
            let e = val(a.ns@, q, b);
            assert(e == (p ^ w) & k);
            assert(p ^ e == e ^ p) by (bit_vector);
            assert(p ^ ((p ^ w) & 0xffff_ffff_ffff_ffffu64) == w) by (bit_vector);
            assert(p ^ ((p ^ w) & 0u64) == p) by (bit_vector);
            if c == 1 { assert(k == 0xffff_ffff_ffff_ffff); } else { assert(k == 0); assert(p == w); }
        }
    }
    v
}

} // verus!
