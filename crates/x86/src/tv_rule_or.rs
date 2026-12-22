//! `x | y` whose operands share no bit by their shape is `x + y`: one is below `2^k`, the other a sum of multiples of `2^k`. MIR adds the bytes
//! of a word where LLVM ORs them, and the sum is the form `r_chain` orders. A shifted sum of bytes is the sum of the shifted bytes. A register's merge `(y & k) | z` is none of these and stays.
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// `p` divides `2^64`, so a wrap does not change what it leaves.
proof fn lemma_wrap_mod(x: int, k: nat)
    requires k <= 63,
    ensures wrap(x) as int % (pow2(k) as int) == x % (pow2(k) as int),
{
    lemma_pow2_adds(k, (64 - k) as nat);
    lemma_pow2_pos(k);
    lemma_pow2_pos((64 - k) as nat);
    lemma2_to64();
    lemma_mod_mod(x, pow2(k) as int, pow2((64 - k) as nat) as int);
}

proof fn lemma_tz_mul(x: u64, c: u64, k: nat)
    requires k <= 63, c as nat % pow2(k) == 0,
    ensures op_val(Op::Mul, x, c) as nat % pow2(k) == 0,
{
    lemma_wrap_mod(x * c, k);
    lemma_pow2_pos(k);
    lemma_mul_mod_noop_right(x as int, c as int, pow2(k) as int);
    assert(x * 0 == 0);
}

proof fn lemma_tz_add(x: u64, y: u64, k: nat, l: nat, m: nat)
    requires k <= 63, l <= 63, m <= k, m <= l, x as nat % pow2(k) == 0, y as nat % pow2(l) == 0,
    ensures op_val(Op::Add, x, y) as nat % pow2(m) == 0,
{
    lemma_tz_less(x as nat, k, m);
    lemma_tz_less(y as nat, l, m);
    lemma_wrap_mod(x + y, m);
    lemma_pow2_pos(m);
    lemma_add_mod_noop(x as int, y as int, pow2(m) as int);
    lemma_small_mod(0, pow2(m));
}

proof fn lemma_tz_less(x: nat, k: nat, m: nat)
    requires m <= k, x % pow2(k) == 0,
    ensures x % pow2(m) == 0,
{
    lemma_pow2_adds(m, (k - m) as nat);
    lemma_pow2_pos(m);
    lemma_pow2_pos((k - m) as nat);
    lemma_mod_mod(x as int, pow2(m) as int, pow2((k - m) as nat) as int);
    lemma_small_mod(0, pow2(m));
}

/// A `k` such that `2^k` divides the constant.
fn tz_const(c: u64) -> (k: u32)
    ensures k <= 63, c as nat % pow2(k as nat) == 0,
{
    let mut k: u32 = 0;
    let mut p: u64 = 1;
    proof { lemma2_to64(); }
    while k < 62 && c % (2 * p) == 0
        invariant k <= 62, p >= 1, p == pow2(k as nat), p <= 0x4000_0000_0000_0000, c as nat % pow2(k as nat) == 0,
        decreases 63 - k,
    {
        k += 1;
        p = 2 * p;
        proof {
            lemma_pow2_unfold(k as nat);
            if k < 62 { lemma_pow2_strictly_increases(k as nat, 62); }
            lemma2_to64_rest();
        }
    }
    k
}

/// A `k` such that `2^k` divides the value.
fn tz(a: &Arena, i: usize, fuel: u8) -> (k: u32)
    requires a.wf(), a.has(i),
    ensures k <= 63, forall|q: Rho| #[trigger] val(a.ns@, q, i) as nat % pow2(k as nat) == 0,
    decreases fuel,
{
    proof { assert(node_ok(a.ns@[i as int], i as int)); lemma2_to64(); }
    if fuel == 0 { return 0; }
    match a.ns[i] {
        Node::Bin(Op::Mul, x, y) => {
            let c = match as_const(a, y) { Some(c) => c, None => return 0 };
            let k = tz_const(c);
            proof {
                lemma_node_bin(*a, i, Op::Mul, x, y);
                lemma_node_const(*a, y, c);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, i) as nat % pow2(k as nat) == 0 by { lemma_tz_mul(val(a.ns@, q, x), c, k as nat); }
            }
            k
        },
        Node::Bin(Op::Add, x, y) => {
            let k = tz(a, x, fuel - 1);
            if k == 0 { return 0; }
            let l = tz(a, y, fuel - 1);
            let m = if k < l { k } else { l };
            proof {
                lemma_node_bin(*a, i, Op::Add, x, y);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, i) as nat % pow2(m as nat) == 0 by { lemma_tz_add(val(a.ns@, q, x), val(a.ns@, q, y), k as nat, l as nat, m as nat); }
            }
            m
        },
        _ => 0,
    }
}

proof fn lemma_or_add(x: u64, y: u64, k: nat)
    requires k <= 63, x < pow2(k), y as nat % pow2(k) == 0,
    ensures x | y == wrap(x + y), y | x == wrap(x + y), y | x == wrap(y + x),
{
    let m = vstd::bits::low_bits_mask(k) as u64;
    lemma_pow2_strictly_increases(k, 64);
    lemma2_to64_rest();
    vstd::bits::lemma_u64_low_bits_mask_is_mod(x, k);
    vstd::bits::lemma_u64_low_bits_mask_is_mod(y, k);
    lemma_small_mod(x as nat, pow2(k));
    assert(x & m == x && y & m == 0);
    assert(x & m == x && y & m == 0 ==> x & y == 0) by (bit_vector);
    assert(x & y == 0 ==> x | y == add(x, y) && y | x == add(x, y) && x <= sub(0xffff_ffff_ffff_ffff, y)) by (bit_vector);
}

/// Whether the values of `x` stay below the power of two that divides those of `y`.
fn below(a: &Arena, x: usize, y: usize) -> (r: bool)
    requires a.wf(), a.has(x), a.has(y),
    ensures r ==> forall|q: Rho| #![trigger val(a.ns@, q, x)] #![trigger val(a.ns@, q, y)] ({
        let (u, v) = (val(a.ns@, q, x), val(a.ns@, q, y));
        u | v == wrap(u + v) && v | u == wrap(u + v)
    }),
{
    let k = tz(a, y, 9);
    if k == 0 { return false; }
    let u = ub(a, x, 9);
    if u >> k != 0 { return false; }
    proof {
        vstd::bits::lemma_u64_shr_is_div(u, k as u64);
        assert(u >> k == u >> (k as u64)) by (bit_vector) requires k < 64;
        lemma_pow2_pos(k as nat);
        assert(u < pow2(k as nat)) by { lemma_fundamental_div_mod(u as int, pow2(k as nat) as int); lemma_mod_bound(u as int, pow2(k as nat) as int); }
        assert forall|q: Rho| #![trigger val(a.ns@, q, x)] #![trigger val(a.ns@, q, y)] ({
            let (u, v) = (val(a.ns@, q, x), val(a.ns@, q, y));
            u | v == wrap(u + v) && v | u == wrap(u + v)
        }) by { lemma_or_add(val(a.ns@, q, x), val(a.ns@, q, y), k as nat); }
    }
    true
}

proof fn lemma_dist(x: u64, y: u64, c: u64)
    ensures op_val(Op::Mul, op_val(Op::Add, x, y), c) == op_val(Op::Add, op_val(Op::Mul, x, c), op_val(Op::Mul, y, c)),
{
    let m = 0x1_0000_0000_0000_0000int;
    lemma_mul_mod_noop_left(x + y, c as int, m);
    lemma_add_mod_noop(x * c, y * c, m);
    assert((x + y) * c == x * c + y * c) by (nonlinear_arith);
}

/// `(x + y) * c` for a power of two `c` from 256 on and no constant in the sum, how LLVM shifts bytes it has gathered: `x * c + y * c`, the form
/// of a word gathered at once.
pub fn r_dist(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    hide(op_val);
    if !op_eq(op, Op::Mul) { return None; }
    let c = match as_const(a, y) { Some(c) => c, None => return None };
    if c < 0x100 || c & (c - 1) != 0 { return None; }
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    if let Node::Bin(Op::Add, u, v) = a.ns[x] {
        if as_const(a, u).is_some() || as_const(a, v).is_some() { return None; }
        proof {
            lemma_node_const(*a, y, c);
            lemma_node_bin(*a, x, Op::Add, u, v);
            assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Di(u, v, c)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
                lemma_dist(val(a.ns@, q, u), val(a.ns@, q, v), c);
            }
        }
        return Some(Rw::Di(u, v, c));
    }
    None
}

pub fn r_or(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Or) || !(below(a, x, y) || below(a, y, x)) { return None; }
    proof {
        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::B(Op::Add, x, y)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
            assert(val(a.ns@, q, x) + val(a.ns@, q, y) == val(a.ns@, q, y) + val(a.ns@, q, x));
        }
    }
    Some(Rw::B(Op::Add, x, y))
}

} // verus!
