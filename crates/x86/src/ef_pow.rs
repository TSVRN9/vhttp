//! **A power of two, said and seen in terms** (docs/x86/calls.md §2.5). The allocator is asked for an alignment that is one. Where it is no constant, it is the value of `core::ptr::Alignment`, an enum
//! of the 64 powers: its read gives the facts `t & (t - 1) = 0` and `t != 0` (`ef_range`), and `pow_x` finds these where the allocator is called.
use crate::ef_join::one_val;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use heap::model::is_pow2;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// `x` is a power of two wherever the facts hold.
#[verifier::opaque]
pub open spec fn aligned(ns: Seq<Node>, fs: Seq<Fact>, x: usize) -> bool { forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> is_pow2(val(ns, q, x)) }

/// One bit alone is a power of two.
pub proof fn lemma_one_bit(x: u64)
    requires x != 0, x & sub(x, 1) == 0,
    ensures is_pow2(x),
    decreases x,
{
    if x % 2 == 1 {
        assert(x & sub(x, 1) == sub(x, 1)) by (bit_vector) requires x % 2 == 1;
        lemma2_to64();
        assert(pow2(0) == x);
    } else {
        let y = x / 2;
        assert(y != 0 && y & sub(y, 1) == 0) by (bit_vector) requires x != 0, x % 2 == 0, x & sub(x, 1) == 0, y == x / 2;
        lemma_one_bit(y);
        let k = choose|k: nat| #[trigger] pow2(k) == y;
        lemma_pow2_unfold(k + 1);
        assert(pow2(k + 1) == x);
    }
}

/// A power of two is one bit alone.
pub proof fn lemma_pow_bit(x: u64)
    requires is_pow2(x),
    ensures x != 0, x & sub(x, 1) == 0,
{
    let k = choose|k: nat| #[trigger] pow2(k) == x;
    lemma2_to64_rest();
    lemma_pow2_pos(k);
    if k >= 64 { if k > 64 { lemma_pow2_strictly_increases(64, k); } assert(false); }
    let j = k as u64;
    lemma_pow2_strictly_increases(k, 64);
    vstd::bits::lemma_u64_shl_is_mul(1, j);
    assert(x == 1u64 << j);
    assert(x & sub(x, 1) == 0) by (bit_vector) requires x == 1u64 << j, j < 64;
}

/// `x` is one bit.
pub fn one_bit(x: u64) -> (r: bool)
    ensures r ==> x != 0 && x & sub(x, 1) == 0,
{
    x != 0 && x & (x - 1) == 0
}

/// `t & (t - 1)`.
pub fn lone(a: &mut Arena, t: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(t),
    ensures final(a).wf(), ext(*old(a), *final(a)), final(a).has(r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, t) & sub(val(old(a).ns@, q, t), 1),
{
    let ghost a0 = *a;
    let y = bin_c(a, Op::Add, t, u64::MAX, 8);
    let ghost a1 = *a;
    let r = bin(a, Op::And, t, y, 8);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, t) & sub(val(a0.ns@, q, t), 1) by {
            lemma_ext_val(a0, a1, q, t);
            let u = val(a0.ns@, q, t);
            assert(val(a1.ns@, q, y) == op_val(Op::Add, u, u64::MAX));
            assert(op_val(Op::Add, u, u64::MAX) == sub(u, 1)) by { if u == 0 { assert(sub(0u64, 1u64) == u64::MAX) by (bit_vector); } else { assert(sub(u, 1) == u - 1); } }
        }
    }
    r
}

/// The fact at `k` says of `u`, which it gives, that `u & (u - 1) = 0`.
fn says_lone(a: &Arena, fs: &Vec<Fact>, k: usize) -> (r: Option<usize>)
    requires a.wf(), facts_in(a.ns@, fs@), k < fs@.len(),
    ensures r matches Some(u) ==> a.has(u) && forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> val(a.ns@, q, u) & sub(val(a.ns@, q, u), 1) == 0,
{
    let f = fs[k];
    proof { assert(a.has(fs@[k as int].t)); assert(node_ok(a.ns@[f.t as int], f.t as int)); }
    if f.v != 0 { return None; }
    let (x, y) = match a.ns[f.t] { Node::Bin(Op::And, x, y) => (x, y), _ => return None };
    let (u, s) = match (less_one(a, y), less_one(a, x)) { (Some(u), _) if u == x => (u, y), (_, Some(u)) if u == y => (u, x), _ => return None };
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, u) & sub(val(a.ns@, q, u), 1) == 0 by {
            assert(val(a.ns@, q, fs@[k as int].t) == 0);
            let (c, d) = (val(a.ns@, q, u), val(a.ns@, q, s));
            assert(d == sub(c, 1));
            assert(c & d == d & c) by (bit_vector);
        }
    }
    Some(u)
}

/// `x` is `u - 1`.
fn less_one(a: &Arena, x: usize) -> (r: Option<usize>)
    requires a.wf(), a.has(x),
    ensures r matches Some(u) ==> a.has(u) && u < x && forall|q: Rho| #[trigger] val(a.ns@, q, x) == sub(val(a.ns@, q, u), 1),
{
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    if let Node::Bin(Op::Add, u, c) = a.ns[x] {
        if let Node::Const(c1) = a.ns[c] {
            if c1 == u64::MAX {
                proof {
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, x) == sub(val(a.ns@, q, u), 1) by {
                        let z = val(a.ns@, q, u);
                        assert(val(a.ns@, q, c) == u64::MAX);
                        if z == 0 { assert(sub(0u64, 1u64) == u64::MAX) by (bit_vector); } else { assert(sub(z, 1) == z - 1); }
                    }
                }
                return Some(u);
            }
        }
    }
    None
}

/// The facts have it that `u` is not 0.
fn no_zero(a: &Arena, fs: &Vec<Fact>, u: usize) -> (r: bool)
    requires a.wf(), facts_in(a.ns@, fs@), a.has(u),
    ensures r ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> val(a.ns@, q, u) != 0,
{
    let mut k: usize = 0;
    while k < fs.len()
        invariant k <= fs@.len(), a.wf(), facts_in(a.ns@, fs@), a.has(u),
        decreases fs@.len() - k,
    {
        let f = fs[k];
        proof { assert(a.has(fs@[k as int].t)); assert(node_ok(a.ns@[f.t as int], f.t as int)); }
        if f.v == 0 {
            if let Node::Bin(Op::Eq, x, z) = a.ns[f.t] {
                if x == u && matches!(a.ns[z], Node::Const(0)) {
                    proof { assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, u) != 0 by { assert(val(a.ns@, q, fs@[k as int].t) == 0); assert(val(a.ns@, q, z) == 0); } }
                    return true;
                }
            }
        }
        k += 1;
    }
    false
}

/// **`aligned` decided**: a constant, or by the facts.
pub fn pow_x(a: &Arena, fs: &Vec<Fact>, x: usize) -> (r: bool)
    requires a.wf(), facts_in(a.ns@, fs@), a.has(x),
    ensures r ==> aligned(a.ns@, fs@, x),
{
    proof { reveal(aligned); }
    if let Some(v) = known(a, fs, x) {
        let r = one_bit(v);
        proof { if r { lemma_one_bit(v); } }
        return r;
    }
    let mut k: usize = 0;
    while k < fs.len()
        invariant k <= fs@.len(), a.wf(), facts_in(a.ns@, fs@), a.has(x),
        decreases fs@.len() - k,
    {
        if let Some(u) = says_lone(a, fs, k) {
            if one_val(a, fs, u, x) && no_zero(a, fs, u) {
                proof {
                    reveal(aligned);
                    assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies is_pow2(val(a.ns@, q, x)) by { assert(val(a.ns@, q, u) == val(a.ns@, q, x)); lemma_one_bit(val(a.ns@, q, u)); }
                }
                return true;
            }
        }
        k += 1;
    }
    false
}

} // verus!
