//! **A bit that is tested and one that is taken** (docs/x86/calls.md §2.4). LLVM asks `y & (1 << s) == 0` where MIR has `(y >> s) & 1`: when a case says what the one is, `taken` adds what the other is.
//! And `even`: a number whose lowest bit is 0 whatever else it is, so that the lowest bit of `p | n` is that of `p`.
use crate::tv_rule_msk::log2;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

proof fn lemma_shift(x: u64, s: u64) -> (h: u64)
    ensures h < 64, op_val(Op::Shl, x, s) == x << h, op_val(Op::Shr, x, s) == x >> h,
{
    let h = s % 64;
    crate::tv_dshv::lemma_shl_bits(x, h);
    assert(h % 64 == h);
    h
}

proof fn lemma_twice(x: u64, c: u64)
    requires c & 1 == 0,
    ensures op_val(Op::Mul, x, c) & 1 == 0,
{
    assert(c & 1 == 0 ==> c % 2 == 0) by (bit_vector);
    let (p, k) = (x * c, c / 2);
    assert(p == 2 * (x * k)) by (nonlinear_arith) requires p == x * c, c == 2 * k;
    let r = wrap(p);
    assert(r % 2 == 0);
    assert(r % 2 == 0 ==> r & 1 == 0) by (bit_vector);
}

proof fn lemma_plus(x: u64, y: u64)
    requires x & 1 == 0, y & 1 == 0,
    ensures op_val(Op::Add, x, y) & 1 == 0,
{
    assert(x & 1 == 0 ==> x % 2 == 0) by (bit_vector);
    assert(y & 1 == 0 ==> y % 2 == 0) by (bit_vector);
    let r = wrap(x + y);
    assert(r % 2 == 0);
    assert(r % 2 == 0 ==> r & 1 == 0) by (bit_vector);
}

proof fn lemma_logic(x: u64, y: u64)
    ensures
        x & 1 == 0 || y & 1 == 0 ==> (x & y) & 1 == 0,
        x & 1 == 0 && y & 1 == 0 ==> (x | y) & 1 == 0 && (x ^ y) & 1 == 0,
{
    assert(x & 1 == 0 || y & 1 == 0 ==> (x & y) & 1 == 0) by (bit_vector);
    assert(x & 1 == 0 && y & 1 == 0 ==> (x | y) & 1 == 0 && (x ^ y) & 1 == 0) by (bit_vector);
}

/// The lowest bit of `t` is 0.
pub fn even(a: &Arena, t: usize, fuel: u8) -> (r: bool)
    requires a.wf(), a.has(t),
    ensures r ==> forall|q: Rho| #[trigger] val(a.ns@, q, t) & 1 == 0,
    decreases fuel,
{
    if fuel == 0 { return false; }
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Const(c) => { proof { lemma_node_const(*a, t, c); } c & 1 == 0 },
        Node::Bin(op, u, w) => {
            proof { lemma_node_bin(*a, t, op, u, w); }
            let k = as_const(a, w);
            let r = match op {
                Op::Mul => match k { Some(c) => c & 1 == 0, None => false },
                Op::Shl => even(a, u, fuel - 1),
                Op::And => even(a, u, fuel - 1) || even(a, w, fuel - 1),
                Op::Or | Op::Xor | Op::Add => even(a, u, fuel - 1) && even(a, w, fuel - 1),
                _ => false,
            };
            proof {
                if r {
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, t) & 1 == 0 by {
                        let (x, y) = (val(a.ns@, q, u), val(a.ns@, q, w));
                        assert(val(a.ns@, q, t) == op_val(op, x, y));
                        match op {
                            Op::Mul => { let c = k->0; lemma_node_const(*a, w, c); lemma_twice(x, c); },
                            Op::Shl => { assert(x & 1 == 0); let h = lemma_shift(x, y); assert(x & 1 == 0 && h < 64 ==> (x << h) & 1 == 0) by (bit_vector); },
                            Op::Add => { assert(x & 1 == 0 && y & 1 == 0); lemma_plus(x, y); },
                            _ => { assert(x & 1 == 0 || y & 1 == 0); lemma_logic(x, y); },
                        }
                    }
                }
            }
            r
        },
        _ => false,
    }
}

/// `y & (1 << s)` for a term that is so, whatever way it says it.
fn tested(a: &Arena, t: usize) -> (r: Option<(usize, usize)>)
    requires a.wf(), a.has(t),
    ensures r matches Some((y, s)) ==> a.has(y) && a.has(s) && forall|q: Rho| #[trigger] val(a.ns@, q, t) == val(a.ns@, q, y) & op_val(Op::Shl, 1, val(a.ns@, q, s)),
{
    let (u, w) = match a.ns[t] { Node::Bin(Op::And, u, w) => (u, w), _ => return None };
    proof { lemma_node_bin(*a, t, Op::And, u, w); }
    let mut i = 0;
    while i < 2
        invariant a.wf(), a.has(u), a.has(w), i <= 2, forall|q: Rho| #[trigger] val(a.ns@, q, t) == val(a.ns@, q, u) & val(a.ns@, q, w),
        decreases 2 - i,
    {
        let (y, m) = if i == 0 { (u, w) } else { (w, u) };
        i += 1;
        if let Node::Bin(Op::Shl, one, s) = a.ns[m] {
            proof { lemma_node_bin(*a, m, Op::Shl, one, s); }
            if let Some(1) = as_const(a, one) {
                proof {
                    lemma_node_const(*a, one, 1);
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == val(a.ns@, q, y) & op_val(Op::Shl, 1, val(a.ns@, q, s)) by {
                        let (c, d) = (val(a.ns@, q, u), val(a.ns@, q, w));
                        assert(c & d == d & c) by (bit_vector);
                        assert(val(a.ns@, q, m) == op_val(Op::Shl, 1, val(a.ns@, q, s)));
                    }
                }
                return Some((y, s));
            }
        }
    }
    None
}

proof fn lemma_bit(y: u64, s: u64)
    ensures (y & op_val(Op::Shl, 1, s) == 0) == (op_val(Op::Shr, y, s) & 1 == 0), op_val(Op::Shr, y, s) & 1 <= 1,
{
    let h = lemma_shift(1, s);
    let g = lemma_shift(y, s);
    crate::tv_dshv::lemma_shl_bits(y, s % 64);
    crate::tv_dshv::lemma_shl_bits(1, s % 64);
    let k = s % 64;
    assert(op_val(Op::Shr, y, s) == y >> k && op_val(Op::Shl, 1, s) == 1u64 << k);
    assert(k < 64 ==> ((y & (1u64 << k)) == 0) == ((y >> k) & 1 == 0)) by (bit_vector);
    assert((y >> k) & 1 <= 1) by (bit_vector);
}

/// The term `(y >> s) & 1` for a `t` that is `y & (1 << s)`, or for one with a number for `1 << s`.
fn other(a: &mut Arena, t: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(t),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(b) ==> final(a).has(b) && forall|q: Rho| (#[trigger] val(final(a).ns@, q, b) == 0) == (val(old(a).ns@, q, t) == 0) && val(final(a).ns@, q, b) <= 1,
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    if let Some((y, s)) = tested(a, t) {
        let h = bin(a, Op::Shr, y, s, 8);
        let ghost a1 = *a;
        let b = bin_c(a, Op::And, h, 1, 8);
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|q: Rho| (#[trigger] val(a.ns@, q, b) == 0) == (val(a0.ns@, q, t) == 0) && val(a.ns@, q, b) <= 1 by {
                lemma_bit(val(a0.ns@, q, y), val(a0.ns@, q, s));
                assert(val(a1.ns@, q, h) == op_val(Op::Shr, val(a0.ns@, q, y), val(a0.ns@, q, s)));
            }
        }
        return Some(b);
    }
    let (y, m) = match a.ns[t] { Node::Bin(Op::And, y, m) => (y, m), _ => return None };
    proof { lemma_node_bin(*a, t, Op::And, y, m); }
    let c = match as_const(a, m) { Some(c) => c, None => return None };
    let k = match log2(c) { Some(k) => k, None => return None };
    let b = crate::tv_rule_msk::bit_of(a, y, k, 8);
    proof {
        lemma_node_const(a0, m, c);
        assert forall|q: Rho| (#[trigger] val(a.ns@, q, b) == 0) == (val(a0.ns@, q, t) == 0) && val(a.ns@, q, b) <= 1 by {
            let v = val(a0.ns@, q, y);
            assert(val(a.ns@, q, b) == crate::tv_rule_msk::bit(v, k));
            assert(k < 64 ==> ((v & (1u64 << k)) == 0) == ((v >> k) & 1 == 0)) by (bit_vector);
            assert((v >> k) & 1 <= 1) by (bit_vector);
        }
    }
    Some(b)
}

/// The facts, with what the bit is that `c` asks for in another way, if they know `c`.
pub fn taken(a: &mut Arena, facts: Vec<Fact>, c: usize) -> (r: Vec<Fact>)
    requires old(a).wf(), old(a).has(c), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), forall|q: Rho| #[trigger] facts_ok(final(a).ns@, q, facts@) ==> facts_ok(final(a).ns@, q, r@),
{
    let ghost (a0, g0) = (*a, facts@);
    proof { lemma_ext(a0, a0); }
    let (t, z) = match a.ns[c] { Node::Bin(Op::Eq, t, z) => (t, z), _ => return facts };
    proof { lemma_node_bin(*a, c, Op::Eq, t, z); }
    match as_const(a, z) { Some(0) => {}, _ => return facts }
    let v = match known(a, &facts, c) { Some(v) => v, None => return facts };
    let b = other(a, t);
    let ghost a1 = *a;
    proof { lemma_facts_ext(a0, a1, g0); }
    let b = match b { Some(b) => b, None => return facts };
    let f = Fact { t: b, v: if v == 0 { 1 } else { 0 } };
    proof {
        lemma_node_const(a0, z, 0);
        assert forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, g0) implies val(a1.ns@, q, b) == f.v by {
            assert(facts_ok(a0.ns@, q, g0));
            assert(val(a0.ns@, q, c) == b2u(val(a0.ns@, q, t) == 0));
            assert((val(a1.ns@, q, b) == 0) == (val(a0.ns@, q, t) == 0));
        }
    }
    crate::ef_same::also(a, facts, f)
}

} // verus!
