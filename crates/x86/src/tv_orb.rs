//! `x | c` where the facts say that `x` has none of the bits of `c`: that is `x + c`. LLVM counts so inside a block whose beginning is a multiple of its size; MIR has the sum.
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

proof fn lemma_or(x: u64, c: u64, m: u64)
    requires x & m == 0, c & !m == 0,
    ensures op_val(Op::Or, x, c) == op_val(Op::Add, x, c),
{
    assert(x & m == 0 && c & !m == 0 ==> x & c == 0) by (bit_vector);
    assert(x & c == 0 ==> x | c == add(x, c)) by (bit_vector);
    crate::ef_byte::lemma_plain(x, c);
}

/// `x + c` for an `i` that is `x | c`; else `i`.
pub fn beside(a: &mut Arena, fs: &Vec<Fact>, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i), facts_in(old(a).ns@, fs@),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let (x, w) = match a.ns[i] { Node::Bin(Op::Or, x, w) => (x, w), _ => return i };
    proof { lemma_node_bin(*a, i, Op::Or, x, w); }
    let c = match as_const(a, w) { Some(c) => c, None => return i };
    proof { lemma_node_const(*a, w, c); }
    proof { assert forall|q: Rho| #[trigger] val(a0.ns@, q, i) == op_val(Op::Or, val(a0.ns@, q, x), c) by { assert(val(a0.ns@, q, w) == c); } }
    let mut k: usize = 0;
    while k < fs.len()
        invariant
            a0 == *old(a), a.wf(), *a == a0, a0.wf(), a0.has(i), a0.has(x), facts_in(a0.ns@, fs@), ext(a0, a0),
            forall|q: Rho| #[trigger] val(a0.ns@, q, i) == op_val(Op::Or, val(a0.ns@, q, x), c),
        decreases fs.len() - k,
    {
        let t = fs[k].t;
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        if fs[k].v == 0 {
            if let Node::Bin(Op::And, y, n) = a.ns[t] {
                proof { lemma_node_bin(a0, t, Op::And, y, n); }
                if let Some(m) = as_const(a, n) {
                    if y == x && c & !m == 0 {
                        let r = bin_c(a, Op::Add, x, c, 8);
                        proof {
                            lemma_node_const(a0, n, m);
                            assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
                                assert(val(a0.ns@, q, fs@[k as int].t) == 0);
                                lemma_or(val(a0.ns@, q, x), c, m);
                            }
                        }
                        return r;
                    }
                }
            }
        }
        k += 1;
    }
    i
}

proof fn lemma_step(x: u64, c: u64, m: u64, n: u64)
    requires x & n == 0, m & !n == 0, m & add(m, 1) == 0,
    ensures op_val(Op::And, op_val(Op::Add, x, c), m) == c & m,
{
    crate::ef_byte::lemma_plain(x, c);
    assert(x & n == 0 && m & !n == 0 ==> x & m == 0) by (bit_vector);
    assert(m & add(m, 1) == 0 && x & m == 0 ==> add(x, c) & m == c & m) by (bit_vector);
}

/// The value of an `i` that is `(x + c) & m`, `m` the low bits, where the facts say that `x` has none of these: a place a step past a multiple.
pub fn stepped(a: &Arena, fs: &Vec<Fact>, i: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(i), facts_in(a.ns@, fs@),
    ensures r matches Some(v) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, i) == v,
{
    let (s, w) = match a.ns[i] { Node::Bin(Op::And, s, w) => (s, w), _ => return None };
    proof { lemma_node_bin(*a, i, Op::And, s, w); }
    let (x, d) = match a.ns[s] { Node::Bin(Op::Add, x, d) => (x, d), _ => return None };
    proof { lemma_node_bin(*a, s, Op::Add, x, d); }
    let (m, c) = match (as_const(a, w), as_const(a, d)) { (Some(m), Some(c)) => (m, c), _ => return None };
    proof { lemma_node_const(*a, w, m); lemma_node_const(*a, d, c); }
    if m == u64::MAX || m & (m + 1) != 0 { return None; }
    proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, i) == op_val(Op::And, op_val(Op::Add, val(a.ns@, q, x), c), m) by { assert(val(a.ns@, q, s) == op_val(Op::Add, val(a.ns@, q, x), val(a.ns@, q, d))); assert(val(a.ns@, q, w) == m && val(a.ns@, q, d) == c); } }
    let mut k: usize = 0;
    while k < fs.len()
        invariant
            a.wf(), a.has(i), facts_in(a.ns@, fs@), m < u64::MAX, m & add(m, 1) == 0,
            forall|q: Rho| #[trigger] val(a.ns@, q, i) == op_val(Op::And, op_val(Op::Add, val(a.ns@, q, x), c), m),
        decreases fs.len() - k,
    {
        let t = fs[k].t;
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        if fs[k].v == 0 {
            if let Node::Bin(Op::And, y, n) = a.ns[t] {
                proof { lemma_node_bin(*a, t, Op::And, y, n); }
                if let Some(n1) = as_const(a, n) {
                    if y == x && m & !n1 == 0 {
                        proof {
                            lemma_node_const(*a, n, n1);
                            assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, i) == c & m by {
                                assert(val(a.ns@, q, fs@[k as int].t) == 0);
                                lemma_step(val(a.ns@, q, x), c, m, n1);
                            }
                        }
                        return Some(c & m);
                    }
                }
            }
        }
        k += 1;
    }
    None
}

} // verus!
