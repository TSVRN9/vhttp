//! `x & 1` where a fact of the path is about the low byte of `x`, which the facts keep below 2: a `bool` argument, whose word is
//! known in its low 32 bits only (`abi_pass::extended`). The term is then the low byte itself, the one the machine's side reaches.
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// Another term for `i`: the low byte of `x` if `i` is `x & 1` and the facts bound that byte by 1; else `i`.
pub fn bit(a: &Arena, fs: &Vec<Fact>, i: usize) -> (r: usize)
    requires a.wf(), a.has(i), facts_in(a.ns@, fs@),
    ensures a.has(r), forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, r) == val(a.ns@, q, i),
        forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, i) == val(a.ns@, q, r),
{
    let (x, c) = match a.ns[i] { Node::Bin(Op::And, x, c) => (x, c), _ => return i };
    proof { lemma_node_bin(*a, i, Op::And, x, c); assert(node_ok(a.ns@[i as int], i as int)); }
    if !matches!(crate::tv_simp::cst(a, c), Some(1)) { return i; }
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(i), a.has(x), a.has(c), facts_in(a.ns@, fs@), forall|q: Rho| #[trigger] val(a.ns@, q, c) == 1,
            forall|q: Rho| #[trigger] val(a.ns@, q, i) == op_val(Op::And, val(a.ns@, q, x), val(a.ns@, q, c)),
        decreases fs.len() - k,
    {
        let t = fs[k].t;
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        if let Node::Bin(Op::Lt, u, _) = a.ns[t] {
            proof { assert(node_ok(a.ns@[t as int], t as int)); }
            if let Node::Low(1, y) = a.ns[u] {
                if y == x && range(a, fs, u).1 <= 1 {
                    proof {
                        assert(node_ok(a.ns@[u as int], u as int));
                        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, u) == val(a.ns@, q, i) by {
                            let v = val(a.ns@, q, x);
                            assert(val(a.ns@, q, u) <= 1 && val(a.ns@, q, u) == v as nat % bmod(1));
                            assert(v % 0x100 <= 1 ==> v % 0x100 == v & 1) by (bit_vector);
                            assert(val(a.ns@, q, c) == 1);
                        }
                    }
                    return u;
                }
            }
        }
        k += 1;
    }
    i
}

} // verus!
