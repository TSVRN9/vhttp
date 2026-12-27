//! **Two pairs are the same, as LLVM asks it**: `(x ^ y) | (z ^ w) == 0`. MIR has compared one pair and then the other, and the facts tell of each.
use crate::tv_lin::lin_eq;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// `x` is 0 wherever the facts hold: a value that is, two that are equal put together by `^` or `-`, or two such by `|`.
pub fn naught(a: &Arena, fs: &Vec<Fact>, x: usize, fuel: u8) -> (r: bool)
    requires a.wf(), a.has(x), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> val(a.ns@, q, x) == 0,
    decreases fuel,
{
    if let Some(v) = known(a, fs, x) { return v == 0; }
    if fuel == 0 { return false; }
    let (op, u, w) = match a.ns[x] { Node::Bin(op, u, w) => (op, u, w), _ => return false };
    proof { lemma_node_bin(*a, x, op, u, w); }
    match op {
        Op::Or => {
            let r = naught(a, fs, u, fuel - 1) && naught(a, fs, w, fuel - 1);
            proof { assert(0u64 | 0u64 == 0) by (bit_vector); }
            r
        },
        Op::Xor | Op::Sub => {
            let r = same(a, fs, u, w);
            proof {
                if r {
                    assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, x) == 0 by {
                        let v = val(a.ns@, q, u);
                        assert(v == val(a.ns@, q, w));
                        assert(v ^ v == 0) by (bit_vector);
                        assert(op_val(Op::Sub, v, v) == 0) by { vstd::arithmetic::div_mod::lemma_small_mod(0, 0x1_0000_0000_0000_0000); }
                    }
                }
            }
            r
        },
        _ => false,
    }
}

/// The two are equal, by a fact or as sums; or the one is a number that the facts give for a term that equals the other.
fn same(a: &Arena, fs: &Vec<Fact>, x: usize, y: usize) -> (r: bool)
    requires a.wf(), a.has(x), a.has(y), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> val(a.ns@, q, x) == val(a.ns@, q, y),
{
    if let Some(v) = lin_eq(a, fs, x, y) {
        proof { assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) && v == 1 implies val(a.ns@, q, x) == val(a.ns@, q, y) by { assert(op_val(Op::Eq, val(a.ns@, q, x), val(a.ns@, q, y)) == v); } }
        return v == 1;
    }
    let k = match as_const(a, y) { Some(k) => k, None => return false };
    proof { lemma_node_const(*a, y, k); }
    let mut i: usize = 0;
    while i < fs.len()
        invariant a.wf(), a.has(x), a.has(y), facts_in(a.ns@, fs@), forall|q: Rho| #[trigger] val(a.ns@, q, y) == k,
        decreases fs.len() - i,
    {
        let f = fs[i];
        proof { assert(fs@[i as int].t < a.ns@.len()); }
        if f.v == k && matches!(a.ns[f.t], Node::Bin(Op::Sub | Op::Add, _, _)) && matches!(lin_eq(a, fs, x, f.t), Some(1)) {
            proof { assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, x) == val(a.ns@, q, y) by {
                assert(val(a.ns@, q, fs@[i as int].t) == f.v);
                assert(op_val(Op::Eq, val(a.ns@, q, x), val(a.ns@, q, f.t)) == 1);
            } }
            return true;
        }
        i += 1;
    }
    false
}

} // verus!
