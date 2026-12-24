//! A truncation of an XOR, OR or AND is that operation of the truncations. A chain of byte XORs, each truncated on its own by the MIR, is then one
//! chain, which `tv_term::r_chain` sorts: LLVM is free to regroup it. Of a factor, too, only the low bytes count.
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

pub open spec fn bitwise(op: Op) -> bool { op is Xor || op is Or || op is And }

proof fn lemma_bit_low(op: Op, x: u64, y: u64, n: u8)
    requires n == 1 || n == 2 || n == 4, bitwise(op),
    ensures op_val(op, x, y) as nat % bmod(n) == op_val(op, (x as nat % bmod(n)) as u64, (y as nat % bmod(n)) as u64),
{
    assert((x ^ y) % 0x100 == (x % 0x100) ^ (y % 0x100) && (x | y) % 0x100 == (x % 0x100) | (y % 0x100) && (x & y) % 0x100 == (x % 0x100) & (y % 0x100)) by (bit_vector);
    assert((x ^ y) % 0x1_0000 == (x % 0x1_0000) ^ (y % 0x1_0000) && (x | y) % 0x1_0000 == (x % 0x1_0000) | (y % 0x1_0000)
        && (x & y) % 0x1_0000 == (x % 0x1_0000) & (y % 0x1_0000)) by (bit_vector);
    assert((x ^ y) % 0x1_0000_0000 == (x % 0x1_0000_0000) ^ (y % 0x1_0000_0000) && (x | y) % 0x1_0000_0000 == (x % 0x1_0000_0000) | (y % 0x1_0000_0000)
        && (x & y) % 0x1_0000_0000 == (x % 0x1_0000_0000) & (y % 0x1_0000_0000)) by (bit_vector);
}

proof fn lemma_mul_low(u: u64, w: u64, c: u64, n: u8)
    requires n == 1 || n == 2 || n == 4, u as nat % bmod(n) == w as nat % bmod(n),
    ensures op_val(Op::Mul, u, c) as nat % bmod(n) == op_val(Op::Mul, w, c) as nat % bmod(n),
{
    use vstd::arithmetic::div_mod::*;
    let m = bmod(n) as int;
    let k = if n == 1 { 0x100_0000_0000_0000int } else if n == 2 { 0x1_0000_0000_0000int } else { 0x1_0000_0000int };
    lemma_mod_mod(u * c, m, k);
    lemma_mod_mod(w * c, m, k);
    lemma_mul_mod_noop_left(u as int, c as int, m);
    lemma_mul_mod_noop_left(w as int, c as int, m);
}

/// `low(n, x)`: `x` itself also where only the deeper bound of `tv_rule_msk` shows that it fits.
fn fit(a: &mut Arena, n: u8, x: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), n == 1 || n == 2 || n == 4,
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, x) as nat % bmod(n),
{
    if crate::tv_rule_msk::bound(a, x, 16) <= mask_of(n) {
        proof {
            lemma_ext(*a, *a);
            assert forall|q: Rho| #[trigger] val(a.ns@, q, x) == val(a.ns@, q, x) as nat % bmod(n) by { vstd::arithmetic::div_mod::lemma_small_mod(val(a.ns@, q, x) as nat, bmod(n)); }
        }
        return x;
    }
    low(a, n, x)
}

/// A term with the low `n` bytes of `x`: `strip`'s, and of a wider load only the bytes that count.
fn cut(a: &mut Arena, n: u8, x: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), n == 1 || n == 2 || n == 4,
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) as nat % bmod(n) == val(old(a).ns@, q, x) as nat % bmod(n),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let s = crate::tv_simp::strip(a, n, x, 4);
    match a.ns[s] { Node::Load(k, _) => if k <= n { return s; }, _ => return s }
    let r = low(a, n, s);
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) as nat % bmod(n) == val(a0.ns@, q, x) as nat % bmod(n) by {
            let v = val(a0.ns@, q, s) as nat % bmod(n);
            assert(val(a.ns@, q, r) == v);
            vstd::arithmetic::div_mod::lemma_small_mod(v, bmod(n));
            assert(val(a0.ns@, q, s) as nat % bmod(n) == val(a0.ns@, q, x) as nat % bmod(n));
        }
    }
    r
}

/// Of the operands of a sum, a difference or a product only the low bytes count.
fn low_sum(a: &mut Arena, n: u8, x: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(x), n == 1 || n == 2 || n == 4,
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r is None ==> *final(a) == *old(a),
        r matches Some(y) ==> grew(*old(a), *final(a), y) && forall|q: Rho| #[trigger] val(final(a).ns@, q, y) == val(old(a).ns@, q, x) as nat % bmod(n),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[x as int], x as int)); }
    let (op, u, v) = match a.ns[x] { Node::Bin(op, u, v) => (op, u, v), _ => return None };
    if !matches!(op, Op::Add | Op::Sub | Op::Mul) { return None; }
    proof { lemma_node_bin(*a, x, op, u, v); }
    let s = cut(a, n, u);
    let ghost a2 = *a;
    let t = cut(a, n, v);
    let ghost a3 = *a;
    proof { lemma_ext(a0, a2); lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); }
    let y = bin(a, op, s, t, 8);
    let ghost a1 = *a;
    proof { lemma_ext_trans(a0, a3, a1); }
    let r = fit(a, n, y);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, x) as nat % bmod(n) by {
            assert(val(a3.ns@, q, s) == val(a2.ns@, q, s) && val(a2.ns@, q, v) == val(a0.ns@, q, v));
            crate::tv_lows::lemma_mod_arith(n, val(a0.ns@, q, u), val(a0.ns@, q, v), op);
            crate::tv_lows::lemma_mod_arith(n, val(a2.ns@, q, s), val(a3.ns@, q, t), op);
            assert(val(a2.ns@, q, s) as nat % bmod(n) == val(a0.ns@, q, u) as nat % bmod(n));
            assert(val(a3.ns@, q, t) as nat % bmod(n) == val(a0.ns@, q, v) as nat % bmod(n));
            assert(val(a1.ns@, q, y) == op_val(op, val(a2.ns@, q, s), val(a3.ns@, q, t)));
        }
    }
    Some(r)
}

/// `low(n, x)`, over the operands of the bitwise operations.
pub fn low_bits(a: &mut Arena, n: u8, x: usize, fuel: u8) -> (r: usize)
    requires old(a).wf(), old(a).has(x), n == 1 || n == 2 || n == 4,
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, x) as nat % bmod(n),
    decreases fuel,
{
    let ghost a0 = *a;
    let ghost x0 = x;
    let x = crate::tv_simp::strip(a, n, x, 4);
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    if fuel > 0 {
        if let Node::Bin(op, u, v) = a.ns[x] {
            if matches!(op, Op::Xor | Op::Or | Op::And) {
            proof { lemma_node_bin(*a, x, op, u, v); }
            let s = low_bits(a, n, u, fuel - 1);
            let ghost a1 = *a;
            proof { lemma_ext(a0, a1); }
            let t = low_bits(a, n, v, fuel - 1);
            let ghost a2 = *a;
            proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
            let r = bin(a, op, s, t, 32);
            proof {
                lemma_ext_trans(a0, a2, *a);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, x0) as nat % bmod(n) by {
                    lemma_bit_low(op, val(a0.ns@, q, u), val(a0.ns@, q, v), n);
                    assert(val(a0.ns@, q, x) as nat % bmod(n) == val(a0.ns@, q, x0) as nat % bmod(n));
                    assert(val(a2.ns@, q, s) == val(a1.ns@, q, s));
                    assert(val(a1.ns@, q, v) == val(a0.ns@, q, v));
                }
            }
            return r;
            }
            if matches!(op, Op::Mul) {
                let w = crate::tv_simp::strip(a, n, u, 4);
                if let Some(c) = as_const(a, v) {
                    proof { lemma_node_bin(*a, x, op, u, v); lemma_node_const(*a, v, c); }
                    let s = bin_c(a, Op::Mul, w, c, 8);
                    let ghost a1 = *a;
                    let r = fit(a, n, s);
                    proof {
                        lemma_ext_trans(a0, a1, *a);
                        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, x0) as nat % bmod(n) by {
                            lemma_mul_low(val(a0.ns@, q, u), val(a0.ns@, q, w), c, n);
                            assert(val(a0.ns@, q, w) as nat % bmod(n) == val(a0.ns@, q, u) as nat % bmod(n));
                            assert(val(a0.ns@, q, x) as nat % bmod(n) == val(a0.ns@, q, x0) as nat % bmod(n));
                            assert(val(a1.ns@, q, s) == op_val(Op::Mul, val(a0.ns@, q, w), c));
                        }
                    }
                    return r;
                }
            }
        }
    }
    if fuel > 0 {
        if let Some(r) = low_sum(a, n, x) { return r; }
    }
    if n == 1 {
        if let Some(r) = crate::tv_rule_msk::low_mask(a, x) { return r; }
    }
    fit(a, n, x)
}

} // verus!
