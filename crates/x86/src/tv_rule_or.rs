//! `x | y` whose operands share no bit by their shape is `x + y`: one is below `2^k`, the other a sum of multiples of `2^k`. MIR adds the bytes
//! of a word where LLVM ORs them, and the sum is the form `r_chain` orders. The halves of a rotation stay one, too. A shifted sum of bytes is the sum of the shifted bytes. A register's merge `(y & k) | z` is none of these and stays an OR.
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

pub proof fn lemma_or_add(x: u64, y: u64, k: nat)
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

pub proof fn lemma_dist(x: u64, y: u64, c: u64)
    ensures op_val(Op::Mul, op_val(Op::Add, x, y), c) == op_val(Op::Add, op_val(Op::Mul, x, c), op_val(Op::Mul, y, c)),
{
    let m = 0x1_0000_0000_0000_0000int;
    lemma_mul_mod_noop_left(x + y, c as int, m);
    lemma_add_mod_noop(x * c, y * c, m);
    assert((x + y) * c == x * c + y * c) by (nonlinear_arith);
}

/// A half of a rotation, which stays an OR.
fn is_shr(a: &Arena, x: usize) -> bool
    requires a.has(x),
{
    matches!(a.ns[x], Node::Bin(Op::Shr, _, _))
}

/// `x * c`, multiplied out over a sum of terms that share no bit, how LLVM shifts bytes it has gathered.
fn times(a: &mut Arena, x: usize, c: u64, fuel: u8) -> (r: usize)
    requires old(a).wf(), old(a).has(x),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == op_val(Op::Mul, val(old(a).ns@, q, x), c),
    decreases fuel,
{
    hide(op_val);
    let ghost a0 = *a;
    if fuel > 0 {
        proof { assert(node_ok(a.ns@[x as int], x as int)); }
        if let Node::Bin(Op::Add, u, v) = a.ns[x] {
            if as_const(a, v).is_none() && (below(a, u, v) || below(a, v, u)) {
                proof { lemma_node_bin(*a, x, Op::Add, u, v); }
                let s = times(a, u, c, fuel - 1);
                let ghost a1 = *a;
                proof { lemma_ext(a0, a1); }
                let t = times(a, v, c, fuel - 1);
                let ghost a2 = *a;
                proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
                let r = bin(a, Op::Add, s, t, 8);
                proof {
                    lemma_ext_trans(a0, a2, *a);
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == op_val(Op::Mul, val(a0.ns@, q, x), c) by {
                        lemma_dist(val(a0.ns@, q, u), val(a0.ns@, q, v), c);
                        assert(val(a2.ns@, q, s) == val(a1.ns@, q, s));
                        assert(val(a1.ns@, q, v) == val(a0.ns@, q, v));
                    }
                }
                return r;
            }
        }
    }
    bin_c(a, Op::Mul, x, c, 8)
}

/// `i` with its topmost operation as a sum, if it is an OR of terms that share no bit or a power of two, 256 or more, times such a sum. Only for
/// finished terms (`tv_mx::simp`): `tv_term`'s rule for a load byte by byte reads the ORs.
pub fn gather(a: &mut Arena, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    hide(op_val);
    let ghost a0 = *a;
    proof { assert(node_ok(a.ns@[i as int], i as int)); lemma_ext(a0, a0); }
    match a.ns[i] {
        Node::Bin(Op::Or, x, y) => {
            if is_shr(a, x) || is_shr(a, y) || !(below(a, x, y) || below(a, y, x)) { return i; }
            proof {
                lemma_node_bin(*a, i, Op::Or, x, y);
                assert forall|q: Rho| #[trigger] val(a0.ns@, q, i) == op_val(Op::Add, val(a0.ns@, q, x), val(a0.ns@, q, y)) by {
                    reveal(op_val);
                    assert(val(a0.ns@, q, x) + val(a0.ns@, q, y) == val(a0.ns@, q, y) + val(a0.ns@, q, x));
                }
            }
            bin(a, Op::Add, x, y, 8)
        },
        Node::Bin(Op::Mul, x, y) => {
            let c = match as_const(a, y) { Some(c) => c, None => return i };
            if c < 0x100 || c & (c - 1) != 0 || !matches!(a.ns[x], Node::Bin(Op::Add, _, _)) { return i; }
            proof { lemma_node_bin(*a, i, Op::Mul, x, y); lemma_node_const(*a, y, c); }
            times(a, x, c, 8)
        },
        _ => i,
    }
}

} // verus!
