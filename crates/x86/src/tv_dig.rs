//! **Bytes of a word that is made of others** (docs/x86/calls.md §2.4): `(x + y * 2^16) >> 16` has the bytes of `y`. LLVM puts a value together from bytes in registers and writes it at once; MIR
//! has the bytes apart, and what a function returns is compared byte by byte.
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_bits::pow2_x;
use crate::tv_term::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// The `b` bits of `v` from bit `s` on.
pub open spec fn win(v: int, s: nat, b: nat) -> int { (v / pow2(s) as int) % pow2(b) as int }

/// They are those of what is left of `v` below bit `m`.
proof fn lemma_win_low(v: int, m: nat, s: nat, b: nat)
    requires v >= 0, s + b <= m,
    ensures win(v, s, b) == win(v % pow2(m) as int, s, b),
{
    lemma_pow2_pos(m);
    lemma_pow2_pos(s);
    lemma_pow2_pos(b);
    let t = (m - s - b) as nat;
    lemma_pow2_adds(s, b);
    lemma_pow2_adds(s + b, t);
    let (p, l, h) = (pow2(s) as int, pow2(b) as int, pow2(t) as int);
    let (q, r) = (v / pow2(m) as int, v % pow2(m) as int);
    lemma_fundamental_div_mod(v, pow2(m) as int);
    assert(pow2(m) * q == (l * (h * q)) * p) by (nonlinear_arith) requires pow2(m) == p * l * h;
    lemma_hoist_over_denominator(r, l * (h * q), pow2(s));
    lemma_mod_multiples_vanish(h * q, r / p, l);
}

/// Two numbers with the same bits below `m`.
proof fn lemma_win_same(v: int, w: int, m: nat, s: nat, b: nat)
    requires v >= 0, w >= 0, s + b <= m, v % pow2(m) as int == w % pow2(m) as int,
    ensures win(v, s, b) == win(w, s, b),
{
    lemma_win_low(v, m, s, b);
    lemma_win_low(w, m, s, b);
}

/// `v / 2^c` from bit `s` on is `v` from bit `s + c` on.
proof fn lemma_win_shr(v: int, c: nat, s: nat, b: nat)
    requires v >= 0,
    ensures win(v / pow2(c) as int, s, b) == win(v, s + c, b),
{
    lemma_pow2_pos(c);
    lemma_pow2_pos(s);
    lemma_pow2_adds(c, s);
    lemma_div_denominator(v, pow2(c) as int, pow2(s) as int);
}

proof fn lemma_64()
    ensures pow2(64) == 0x1_0000_0000_0000_0000,
{
    lemma2_to64();
}

/// Below bit `m` a sum with a multiple of `2^m` is the other summand.
proof fn lemma_win_first(u: u64, y: u64, c: u64, m: nat, s: nat, b: nat)
    requires m <= 64, c == pow2(m), s + b <= m,
    ensures win(op_val(Op::Add, u, op_val(Op::Mul, y, c)) as int, s, b) == win(u as int, s, b),
{
    lemma_64();
    lemma_pow2_pos(m);
    let (p, h) = (pow2(m) as int, pow2((64 - m) as nat) as int);
    lemma_pow2_adds(m, (64 - m) as nat);
    let z = op_val(Op::Mul, y, c) as int;
    let v = op_val(Op::Add, u, op_val(Op::Mul, y, c)) as int;
    let (i, j) = ((y * c) / 0x1_0000_0000_0000_0000int, (u + z) / 0x1_0000_0000_0000_0000int);
    lemma_fundamental_div_mod(y * c, 0x1_0000_0000_0000_0000);
    lemma_fundamental_div_mod(u + z, 0x1_0000_0000_0000_0000);
    let k = y - h * i - h * j;
    assert(v == p * k + u) by (nonlinear_arith)
        requires v == u + z - 0x1_0000_0000_0000_0000int * j, z == y * c - 0x1_0000_0000_0000_0000int * i, c == p, p * h == 0x1_0000_0000_0000_0000int, k == y - h * i - h * j;
    lemma_mod_multiples_vanish(k, u as int, p);
    lemma_win_same(v, u as int, m, s, b);
}

/// From bit `m` on it is the multiple, where the other is below.
proof fn lemma_win_second(u: u64, y: u64, c: u64, m: nat, s: nat, b: nat)
    requires m <= s, s + b <= 64, c == pow2(m), u < c,
    ensures win(op_val(Op::Add, u, op_val(Op::Mul, y, c)) as int, s, b) == win(y as int, (s - m) as nat, b),
{
    lemma_64();
    lemma_pow2_pos(m);
    let e = (64 - m) as nat;
    lemma_pow2_pos(e);
    let (p, h) = (pow2(m) as int, pow2(e) as int);
    lemma_pow2_adds(m, e);
    let (q, r) = (y as int / h, y as int % h);
    lemma_fundamental_div_mod(y as int, h);
    let v = p * r + u;
    assert(y * c == 0x1_0000_0000_0000_0000int * q + r * p && 0 <= r * p && r * p + p <= 0x1_0000_0000_0000_0000int) by (nonlinear_arith)
        requires y == h * q + r, c == p, p * h == 0x1_0000_0000_0000_0000int, 0 <= r < h, p > 0;
    lemma_mod_multiples_vanish(q, r * p, 0x1_0000_0000_0000_0000);
    lemma_small_mod((r * p) as nat, 0x1_0000_0000_0000_0000);
    assert(op_val(Op::Mul, y, c) == r * p);
    assert(v == u + r * p) by (nonlinear_arith) requires v == p * r + u;
    lemma_small_mod(v as nat, 0x1_0000_0000_0000_0000);
    assert(op_val(Op::Add, u, op_val(Op::Mul, y, c)) == v);
    lemma_div_multiples_vanish_fancy(r, u as int, p);
    lemma_win_shr(v, m, (s - m) as nat, b);
    lemma_win_low(y as int, e, (s - m) as nat, b);
}

/// A multiple of `2^m` in 64 bits is one still.
proof fn lemma_whole(y: u64, c: u64, m: nat)
    requires m <= 64, c == pow2(m),
    ensures op_val(Op::Mul, y, c) as nat % pow2(m) == 0,
{
    lemma_64();
    lemma_pow2_pos(m);
    let (p, h) = (pow2(m) as int, pow2((64 - m) as nat) as int);
    lemma_pow2_adds(m, (64 - m) as nat);
    let i = (y * c) / 0x1_0000_0000_0000_0000int;
    lemma_fundamental_div_mod(y * c, 0x1_0000_0000_0000_0000);
    let z = op_val(Op::Mul, y, c) as int;
    assert(z == p * (y - h * i) + 0) by (nonlinear_arith) requires z == y * c - 0x1_0000_0000_0000_0000int * i, c == p, p * h == 0x1_0000_0000_0000_0000int;
    lemma_mod_multiples_vanish(y - h * i, 0, p);
}

/// `m` if `c` is `2^(8 m)` with `m` from 1 to 7.
fn bytes_of(c: u64) -> (r: Option<u8>)
    ensures r matches Some(m) ==> 1 <= m < 8 && c == pow2((8 * m) as nat),
{
    let mut m: u8 = 1;
    while m < 8
        invariant 1 <= m <= 8,
        decreases 8 - m,
    {
        if pow2_x(8 * m as u64) == c { return Some(m); }
        m += 1;
    }
    None
}

/// What `n` bytes from byte `k` on say of two terms.
pub open spec fn same_win(ns: Seq<Node>, x: usize, k: u8, y: usize, j: u8, n: u8) -> bool {
    forall|q: Rho| win(#[trigger] val(ns, q, x) as int, (8 * k) as nat, (8 * n) as nat) == win(val(ns, q, y) as int, (8 * j) as nat, (8 * n) as nat)
}

/// A smaller term, and from which byte on it has the `n` bytes that `x` has from byte `k` on.
fn dig(a: &Arena, n: u8, x: usize, k: u8, fuel: u8) -> (r: (usize, u8))
    requires a.wf(), a.has(x), n == 1 || n == 2 || n == 4, k + n <= 8,
    ensures a.has(r.0), r.1 + n <= 8, same_win(a.ns@, x, k, r.0, r.1, n),
    decreases fuel,
{
    if fuel == 0 { return (x, k); }
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    let ghost (s, b) = ((8 * k) as nat, (8 * n) as nat);
    match a.ns[x] {
        Node::Low(j, y) => {
            if !(j == 1 || j == 2 || j == 4) || k + n > j { return (x, k); }
            proof {
                lemma2_to64();
                assert(bmod(j) == pow2((8 * j) as nat));
                assert forall|q: Rho| win(#[trigger] val(a.ns@, q, x) as int, s, b) == win(val(a.ns@, q, y) as int, s, b) by { lemma_win_low(val(a.ns@, q, y) as int, (8 * j) as nat, s, b); }
            }
            dig(a, n, y, k, fuel - 1)
        },
        Node::Bin(Op::Shr, y, c) => {
            let c = match as_const(a, c) { Some(v) => { proof { lemma_node_const(*a, c, v); } v }, None => return (x, k) };
            if c >= 64 || c % 8 != 0 || (c / 8) as u8 + k + n > 8 { return (x, k); }
            let j = (c / 8) as u8 + k;
            proof {
                let z = match a.ns@[x as int] { Node::Bin(_, _, z) => z, _ => 0 };
                lemma_node_bin(*a, x, Op::Shr, y, z);
                assert forall|q: Rho| win(#[trigger] val(a.ns@, q, x) as int, s, b) == win(val(a.ns@, q, y) as int, (8 * j) as nat, b) by {
                    let v = val(a.ns@, q, y);
                    assert(val(a.ns@, q, z) == c);
                    lemma_pow2_pos(c as nat);
                    assert(v as nat / pow2(c as nat) <= v) by { lemma_div_is_ordered_by_denominator(v as int, 1, pow2(c as nat) as int); }
                    lemma_win_shr(v as int, c as nat, s, b);
                }
            }
            dig(a, n, y, j, fuel - 1)
        },
        Node::Bin(op, u, z) => {
            let or = match op { Op::Add => false, Op::Or => true, _ => return (x, k) };
            let (y, w) = match a.ns[z] { Node::Bin(Op::Mul, y, w) => (y, w), _ => return (x, k) };
            proof { lemma_node_bin(*a, x, op, u, z); lemma_node_bin(*a, z, Op::Mul, y, w); }
            let c = match as_const(a, w) { Some(v) => { proof { lemma_node_const(*a, w, v); } v }, None => return (x, k) };
            let m = match bytes_of(c) { Some(m) => m, None => return (x, k) };
            let below = ub(a, u, 8) < c;
            // two numbers that have no bit in common
            if or && !below { return (x, k); }
            proof {
                assert forall|q: Rho| #[trigger] val(a.ns@, q, x) == op_val(Op::Add, val(a.ns@, q, u), op_val(Op::Mul, val(a.ns@, q, y), c)) by {
                    let (v, w) = (val(a.ns@, q, u), val(a.ns@, q, y));
                    assert(val(a.ns@, q, z) == op_val(Op::Mul, w, c));
                    if or { lemma_whole(w, c, (8 * m) as nat); crate::tv_rule_or::lemma_or_add(v, op_val(Op::Mul, w, c), (8 * m) as nat); }
                }
            }
            if k + n <= m {
                proof {
                    assert forall|q: Rho| win(#[trigger] val(a.ns@, q, x) as int, s, b) == win(val(a.ns@, q, u) as int, s, b) by {
                        lemma_win_first(val(a.ns@, q, u), val(a.ns@, q, y), c, (8 * m) as nat, s, b);
                    }
                }
                return dig(a, n, u, k, fuel - 1);
            }
            if k < m || !below { return (x, k); }
            proof {
                assert forall|q: Rho| win(#[trigger] val(a.ns@, q, x) as int, s, b) == win(val(a.ns@, q, y) as int, (8 * (k - m)) as nat, b) by {
                    let _ = val(a.ns@, q, u);
                    lemma_win_second(val(a.ns@, q, u), val(a.ns@, q, y), c, (8 * m) as nat, s, b);
                }
            }
            dig(a, n, y, k - m, fuel - 1)
        },
        _ => (x, k),
    }
}

/// A term with the low `n` bytes of `x`: where `x` is a shift by bytes, of the summand that has them.
pub fn shifted(a: &mut Arena, n: u8, x: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), n == 1 || n == 2 || n == 4,
    ensures final(a).wf(), ext(*old(a), *final(a)), final(a).has(r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) as nat % bmod(n) == val(old(a).ns@, q, x) as nat % bmod(n),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    if !matches!(a.ns[x], Node::Bin(Op::Shr, _, _)) { return x; }
    let (y, k) = dig(a, n, x, 0, 16);
    proof {
        lemma2_to64();
        assert(bmod(n) == pow2((8 * n) as nat));
        assert forall|q: Rho| #[trigger] val(a0.ns@, q, x) as nat % bmod(n) == win(val(a0.ns@, q, y) as int, (8 * k) as nat, (8 * n) as nat) by {
            assert(win(val(a0.ns@, q, x) as int, 0, (8 * n) as nat) == val(a0.ns@, q, x) as int / 1 % bmod(n) as int);
        }
    }
    if k == 0 {
        proof {
            assert forall|q: Rho| #[trigger] val(a0.ns@, q, y) as nat % bmod(n) == val(a0.ns@, q, x) as nat % bmod(n) by {
                assert(win(val(a0.ns@, q, y) as int, 0, (8 * n) as nat) == val(a0.ns@, q, y) as int / 1 % bmod(n) as int);
                let _ = val(a0.ns@, q, x);
            }
        }
        return y;
    }
    let c = konst(a, 8 * k as u64);
    let ghost a1 = *a;
    let r = intern(a, Node::Bin(Op::Shr, y, c));
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_node_bin(*a, r, Op::Shr, y, c);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) as nat % bmod(n) == val(a0.ns@, q, x) as nat % bmod(n) by {
            lemma_ext_val(a0, *a, q, y);
            lemma_ext_val(a1, *a, q, c);
            let v = val(a0.ns@, q, y);
            assert(val(a1.ns@, q, c) == 8 * k);
            lemma_pow2_pos((8 * k) as nat);
            assert(v as nat / pow2((8 * k) as nat) <= v) by { lemma_div_is_ordered_by_denominator(v as int, 1, pow2((8 * k) as nat) as int); }
            let _ = val(a0.ns@, q, x);
        }
    }
    r
}

} // verus!
