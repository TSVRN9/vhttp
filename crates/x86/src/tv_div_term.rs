//! The terms of a quotient and a remainder, the same for DIV and for MIR's `/` and `%`: `Div(x, y)`, and `x - x / y * y`, or a mask for a
//! constant power of two. And what the facts of a path say of the operands of a DIV: that the divisor is not 0, and that a truncation to 4
//! bytes cuts nothing off, so that the 32-bit DIV LLVM branches to when both operands are short gives the term of the 64-bit one.
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_rule_div::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

pub fn t_quot(a: &mut Arena, x: usize, y: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(y),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| val(old(a).ns@, q, y) != 0 ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, x) as int / val(old(a).ns@, q, y) as int,
        forall|q: Rho| val(old(a).ns@, q, y) == 0 ==> #[trigger] val(final(a).ns@, q, r) == 0,
{
    hide(op_val);
    let ghost a0 = *a;
    let r = bin(a, Op::Div, x, y, 8);
    proof {
        assert forall|q: Rho| val(a0.ns@, q, y) != 0 implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, x) as int / val(a0.ns@, q, y) as int by {
            lemma_div_val(val(a0.ns@, q, x), val(a0.ns@, q, y));
        }
        assert forall|q: Rho| val(a0.ns@, q, y) == 0 implies #[trigger] val(a.ns@, q, r) == 0 by { lemma_div_val(val(a0.ns@, q, x), val(a0.ns@, q, y)); }
    }
    r
}

/// `x % 2^k` as a mask.
pub proof fn lemma_low_mask(x: u64, k: u64, c: u64)
    requires k < 64, c == pow2(k as nat),
    ensures c > 0, op_val(Op::And, x, (c - 1) as u64) == x as int % c as int,
{
    vstd::bits::lemma_u64_low_bits_mask_is_mod(x, k as nat);
    vstd::arithmetic::power2::lemma_pow2_pos(k as nat);
    let m = vstd::bits::low_bits_mask(k as nat);
    assert(m == pow2(k as nat) - 1) by { reveal(vstd::bits::low_bits_mask); }
    assert(m as u64 == (c - 1) as u64);
    assert(x & (c - 1) as u64 == x % c);
}

#[verifier::spinoff_prover]
pub fn t_rem(a: &mut Arena, x: usize, y: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(y),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| val(old(a).ns@, q, y) != 0 ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, x) as int % val(old(a).ns@, q, y) as int,
{
    hide(op_val);
    let ghost a0 = *a;
    if let Some(c) = as_const(a, y) {
        if let Some(k) = is_pow2(c) {
            proof { lemma_low_mask(0, k, c); lemma_node_const(*a, y, c); }
            let r = bin_c(a, Op::And, x, c - 1, 8);
            proof {
                assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, x) as int % val(a0.ns@, q, y) as int by { lemma_low_mask(val(a0.ns@, q, x), k, c); }
            }
            return r;
        }
    }
    let d = bin(a, Op::Div, x, y, 8);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let p = bin(a, Op::Mul, d, y, 8);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
    let r = bin(a, Op::Sub, x, p, 8);
    proof {
        lemma_ext_trans(a0, a2, *a);
        assert forall|q: Rho| val(a0.ns@, q, y) != 0 implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, x) as int % val(a0.ns@, q, y) as int by {
            lemma_rem_val(val(a0.ns@, q, x), val(a0.ns@, q, y));
            assert(val(a2.ns@, q, x) == val(a0.ns@, q, x) && val(a1.ns@, q, y) == val(a0.ns@, q, y));
        }
    }
    r
}

// ---- what the facts say of the operands ----

proof fn lemma_par(t: int)
    ensures wrap(t) % 2 == t % 2,
{
    vstd::arithmetic::div_mod::lemma_mod_mod(t, 2, 0x8000_0000_0000_0000);
    assert(t % 0x1_0000_0000_0000_0000 % 2 == t % 2);
}

proof fn lemma_par_low(v: u64, n: u8)
    ensures (v as nat % bmod(n)) % 2 == v % 2,
{
    assert((v % 0x100) % 2 == v % 2 && (v % 0x1_0000) % 2 == v % 2 && (v % 0x1_0000_0000) % 2 == v % 2) by (bit_vector);
    if bmod(n) == 0x1_0000_0000_0000_0000 { vstd::arithmetic::div_mod::lemma_small_mod(v as nat, bmod(n)); }
}

proof fn lemma_par_ops(u: u64, v: u64)
    ensures op_val(Op::Add, u, v) % 2 == (u % 2 + v % 2) % 2, v % 2 == 0 ==> op_val(Op::Mul, u, v) % 2 == 0,
{
    lemma_par(u + v);
    if v % 2 == 0 {
        lemma_par(u * v);
        let h = v as int / 2;
        assert(u * v == 2 * (u * h)) by (nonlinear_arith) requires v == 2 * h;
    }
}

/// The lowest bit, when the shape fixes it.
#[verifier::spinoff_prover]
fn parity(a: &Arena, t: usize, fuel: u8) -> (r: Option<u64>)
    requires a.wf(), a.has(t),
    ensures r matches Some(b) ==> b < 2 && forall|q: Rho| #[trigger] val(a.ns@, q, t) % 2 == b,
    decreases fuel,
{
    hide(op_val);
    if fuel == 0 { return None; }
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Const(c) => Some(c % 2),
        Node::Low(n, x) => {
            let b = parity(a, x, fuel - 1)?;
            proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, t) % 2 == b by { lemma_par_low(val(a.ns@, q, x), n); } }
            Some(b)
        },
        Node::Bin(Op::Add, x, y) => {
            let (b, c) = (parity(a, x, fuel - 1)?, parity(a, y, fuel - 1)?);
            proof {
                lemma_node_bin(*a, t, Op::Add, x, y);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, t) % 2 == (b + c) % 2 by { lemma_par_ops(val(a.ns@, q, x), val(a.ns@, q, y)); }
            }
            Some((b + c) % 2)
        },
        Node::Bin(Op::Mul, x, y) => {
            if !matches!(parity(a, y, fuel - 1), Some(0)) { return None; }
            proof {
                lemma_node_bin(*a, t, Op::Mul, x, y);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, t) % 2 == 0 by { lemma_par_ops(val(a.ns@, q, x), val(a.ns@, q, y)); }
            }
            Some(0)
        },
        _ => None,
    }
}

/// `t` is not 0: by its range, by its lowest bit, or by a fact that the test of it, or the test of that, came out so.
#[verifier::spinoff_prover]
pub fn nonzero(a: &Arena, fs: &Vec<Fact>, t: usize) -> (r: bool)
    requires a.wf(), a.has(t), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, t) != 0,
{
    if crate::tv_lows::range_le(a, fs, t).0 > 0 { return true; }
    if matches!(parity(a, t, 6), Some(1)) { return true; }
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(t), facts_in(a.ns@, fs@),
        decreases fs@.len() - k,
    {
        let f = fs[k];
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        if let Some((x, z)) = is_zero(a, f) {
            if x == t && !z {
                proof {
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) != 0 by { assert(val(a.ns@, q, fs@[k as int].t) == f.v); }
                }
                return true;
            }
        }
        k += 1;
    }
    false
}

/// A fact about `x == 0` or `!(x == 0)`: `x`, and whether it is 0.
#[verifier::spinoff_prover]
fn is_zero(a: &Arena, f: Fact) -> (r: Option<(usize, bool)>)
    requires a.wf(), a.has(f.t),
    ensures r matches Some((x, z)) ==> a.has(x) && forall|q: Rho| #[trigger] val(a.ns@, q, f.t) == f.v ==> (val(a.ns@, q, x) == 0) == z,
{
    proof { assert(node_ok(a.ns@[f.t as int], f.t as int)); }
    let (x, w) = match a.ns[f.t] { Node::Bin(Op::Eq, x, w) => (x, w), _ => return if f.v == 0 { Some((f.t, true)) } else { Some((f.t, false)) } };
    if !matches!(as_const(a, w), Some(0)) { return None; }
    proof {
        lemma_node_bin(*a, f.t, Op::Eq, x, w);
        lemma_node_const(*a, w, 0);
        assert(node_ok(a.ns@[x as int], x as int));
    }
    if let Node::Bin(Op::Eq, y, u) = a.ns[x] {
        if matches!(as_const(a, u), Some(0)) {
            proof { lemma_node_bin(*a, x, Op::Eq, y, u); lemma_node_const(*a, u, 0); }
            return Some((y, f.v == 0));
        }
    }
    Some((x, f.v != 0))
}

proof fn lemma_or_ge(x: u64, y: u64)
    ensures x <= x | y, y <= x | y,
{
    assert(x <= x | y && y <= x | y) by (bit_vector);
}

/// `u` is below 2^32: by its range, by a fact that `u >> 32` or `(u | v) >> 32` is 0, or by one that it is not above such a value.
#[verifier::spinoff_prover]
pub fn short(a: &Arena, fs: &Vec<Fact>, u: usize, fuel: u8) -> (r: bool)
    requires a.wf(), a.has(u), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, u) < 0x1_0000_0000,
    decreases fuel,
{
    if crate::tv_lows::range_le(a, fs, u).1 < 0x1_0000_0000 { return true; }
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(u), facts_in(a.ns@, fs@),
        decreases fs@.len() - k,
    {
        let f = fs[k];
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        if let Some((x, true)) = is_zero(a, f) {
            proof {
                assert(node_ok(a.ns@[x as int], x as int));
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, x) == 0 by { assert(val(a.ns@, q, fs@[k as int].t) == f.v); }
            }
            match a.ns[x] {
                Node::Bin(Op::Shr, z, w) => if matches!(as_const(a, w), Some(32)) && under(a, z, u) {
                    proof {
                        lemma_node_bin(*a, x, Op::Shr, z, w);
                        lemma_node_const(*a, w, 32);
                        vstd::arithmetic::power2::lemma2_to64();
                        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, u) < 0x1_0000_0000 by {
                            assert(val(a.ns@, q, x) == 0);
                            crate::tv_step_rot::lemma_shr_val(val(a.ns@, q, z), 32);
                        }
                    }
                    return true;
                },
                // not `v < u`
                Node::Bin(Op::Lt, v, w) => if w == u && fuel > 0 && short(a, fs, v, fuel - 1) {
                    proof {
                        lemma_node_bin(*a, x, Op::Lt, v, w);
                        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, u) < 0x1_0000_0000 by {
                            assert(val(a.ns@, q, x) == 0);
                            assert(val(a.ns@, q, v) < 0x1_0000_0000);
                        }
                    }
                    return true;
                },
                _ => {},
            }
        }
        k += 1;
    }
    false
}

/// `u <= z`: they are one, or `z` is an OR with `u`.
fn under(a: &Arena, z: usize, u: usize) -> (r: bool)
    requires a.wf(), a.has(z), a.has(u),
    ensures r ==> forall|q: Rho| #![trigger val(a.ns@, q, u)] #![trigger val(a.ns@, q, z)] val(a.ns@, q, u) <= val(a.ns@, q, z),
{
    if z == u { return true; }
    match a.ns[z] {
        Node::Bin(Op::Or, x, y) => {
            proof {
                lemma_node_bin(*a, z, Op::Or, x, y);
                assert forall|q: Rho| val(a.ns@, q, x) <= #[trigger] val(a.ns@, q, z) && val(a.ns@, q, y) <= val(a.ns@, q, z) by { lemma_or_ge(val(a.ns@, q, x), val(a.ns@, q, y)); }
            }
            x == u || y == u
        },
        _ => false,
    }
}

/// The term under a truncation to 4 bytes that the facts make idle.
pub fn full(a: &Arena, fs: &Vec<Fact>, t: usize) -> (r: usize)
    requires a.wf(), a.has(t), facts_in(a.ns@, fs@),
    ensures a.has(r), forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, r) == val(a.ns@, q, t),
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Low(4, u) => if short(a, fs, u, 2) {
            proof {
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, u) == val(a.ns@, q, t) by {
                    vstd::arithmetic::div_mod::lemma_small_mod(val(a.ns@, q, u) as nat, 0x1_0000_0000);
                }
            }
            u
        } else { t },
        _ => t,
    }
}

} // verus!
