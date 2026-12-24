//! Values under the facts of a path (docs/x86/design.md §8): the low bytes of a term from the low bytes of its parts, where the facts fix
//! those (`lows`), and the bound that an unsigned "above" not taken gives (`below`).
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

pub open spec fn small(n: u8) -> bool { n == 1 || n == 2 || n == 4 }

pub proof fn lemma_mod_bits(n: u8, x: u64, y: u64)
    requires n == 1 || n == 2 || n == 4,
    ensures
        ((x & y) as nat % bmod(n)) as u64 == ((x as nat % bmod(n)) as u64) & ((y as nat % bmod(n)) as u64),
        ((x | y) as nat % bmod(n)) as u64 == ((x as nat % bmod(n)) as u64) | ((y as nat % bmod(n)) as u64),
        ((x ^ y) as nat % bmod(n)) as u64 == ((x as nat % bmod(n)) as u64) ^ ((y as nat % bmod(n)) as u64),
{
    assert((x & y) % 0x100 == (x % 0x100) & (y % 0x100) && (x | y) % 0x100 == (x % 0x100) | (y % 0x100) && (x ^ y) % 0x100 == (x % 0x100) ^ (y % 0x100)) by (bit_vector);
    assert((x & y) % 0x1_0000 == (x % 0x1_0000) & (y % 0x1_0000) && (x | y) % 0x1_0000 == (x % 0x1_0000) | (y % 0x1_0000) && (x ^ y) % 0x1_0000 == (x % 0x1_0000) ^ (y % 0x1_0000)) by (bit_vector);
    assert((x & y) % 0x1_0000_0000 == (x % 0x1_0000_0000) & (y % 0x1_0000_0000) && (x | y) % 0x1_0000_0000 == (x % 0x1_0000_0000) | (y % 0x1_0000_0000)
        && (x ^ y) % 0x1_0000_0000 == (x % 0x1_0000_0000) ^ (y % 0x1_0000_0000)) by (bit_vector);
}

/// `wrap` keeps the low bytes.
proof fn lemma_wrap_low(n: u8, t: int)
    requires small(n),
    ensures wrap(t) as nat % bmod(n) == t % (bmod(n) as int),
{
    let (b, c) = (bmod(n) as int, 0x1_0000_0000_0000_0000int / (bmod(n) as int));
    assert(0x1_0000_0000_0000_0000int == b * c) by {
        if n == 1 { assert(b * c == 0x1_0000_0000_0000_0000) by (nonlinear_arith) requires b == 0x100, c == 0x100_0000_0000_0000; }
        else if n == 2 { assert(b * c == 0x1_0000_0000_0000_0000) by (nonlinear_arith) requires b == 0x1_0000, c == 0x1_0000_0000_0000; }
        else { assert(b * c == 0x1_0000_0000_0000_0000) by (nonlinear_arith) requires b == 0x1_0000_0000, c == 0x1_0000_0000; }
    }
    vstd::arithmetic::div_mod::lemma_mod_mod(t, b, c);
}

/// The low bytes of a sum, a difference and a product are those of the low bytes'.
pub proof fn lemma_mod_arith(n: u8, x: u64, y: u64, op: Op)
    requires small(n), op is Add || op is Sub || op is Mul,
    ensures op_val(op, x, y) as nat % bmod(n) == op_val(op, (x as nat % bmod(n)) as u64, (y as nat % bmod(n)) as u64) as nat % bmod(n),
{
    let b = bmod(n) as int;
    let (u, v) = (x as int % b, y as int % b);
    assert(0 <= u < b && 0 <= v < b && b <= u64::MAX);
    match op {
        Op::Add => { lemma_wrap_low(n, x + y); lemma_wrap_low(n, u + v); vstd::arithmetic::div_mod::lemma_add_mod_noop(x as int, y as int, b); },
        Op::Sub => { lemma_wrap_low(n, x - y); lemma_wrap_low(n, u - v); vstd::arithmetic::div_mod::lemma_sub_mod_noop(x as int, y as int, b); },
        _ => { lemma_wrap_low(n, x * y); lemma_wrap_low(n, u * v); vstd::arithmetic::div_mod::lemma_mul_mod_noop(x as int, y as int, b); },
    }
}

proof fn lemma_mod_mod(n: u8, k: u8, x: nat)
    requires small(n), small(k), n <= k,
    ensures (x % bmod(k)) % bmod(n) == x % bmod(n),
{
    let (b, c) = (bmod(n) as int, (bmod(k) / bmod(n)) as int);
    assert(bmod(k) == b * c) by { if n == 1 { if k == 1 { assert(b * c == 0x100) by (nonlinear_arith) requires b == 0x100, c == 1; } else if k == 2 { assert(b * c == 0x1_0000) by (nonlinear_arith) requires b == 0x100, c == 0x100; } else { assert(b * c == 0x1_0000_0000) by (nonlinear_arith) requires b == 0x100, c == 0x100_0000; } }
        else if n == 2 { if k == 2 { assert(b * c == 0x1_0000) by (nonlinear_arith) requires b == 0x1_0000, c == 1; } else { assert(b * c == 0x1_0000_0000) by (nonlinear_arith) requires b == 0x1_0000, c == 0x1_0000; } }
        else { assert(b * c == 0x1_0000_0000) by (nonlinear_arith) requires b == 0x1_0000_0000, c == 1; } }
    vstd::arithmetic::div_mod::lemma_mod_mod(x as int, b, c);
}

/// The low `n` bytes of `x`, if the facts fix them.
pub fn lows(a: &Arena, fs: &Vec<Fact>, n: u8, x: usize, fuel: u8) -> (r: Option<u64>)
    requires a.wf(), a.has(x), facts_in(a.ns@, fs@),
    ensures r matches Some(v) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, x) as nat % bmod(n) == v,
    decreases fuel,
{
    hide(op_val);
    if fuel == 0 || !(n == 1 || n == 2 || n == 4) { return None; }
    let md = mask_of(n) + 1;
    if let Some(c) = known(a, fs, x) { return Some(c % md); }
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(x), facts_in(a.ns@, fs@), small(n), md == bmod(n),
        decreases fs@.len() - k,
    {
        let f = fs[k];
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        if let Node::Low(w, y) = a.ns[f.t] {
            if y == x && (w == 1 || w == 2 || w == 4) && n <= w {
                proof {
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, x) as nat % bmod(n) == f.v % md by {
                        assert(val(a.ns@, q, fs@[k as int].t) == f.v);
                        lemma_mod_mod(n, w, val(a.ns@, q, x) as nat);
                    }
                }
                return Some(f.v % md);
            }
        }
        k += 1;
    }
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    match a.ns[x] {
        Node::Low(w, y) => {
            if !(w == 1 || w == 2 || w == 4) { return None; }
            let m = if w < n { w } else { n };
            let v = match lows(a, fs, m, y, fuel - 1) { Some(v) => v, None => return None };
            proof {
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, x) as nat % bmod(n) == v by {
                    let z = val(a.ns@, q, y) as nat;
                    assert(val(a.ns@, q, x) == z % bmod(w));
                    if w >= n { lemma_mod_mod(n, w, z); } else { vstd::arithmetic::div_mod::lemma_small_mod(z % bmod(w), bmod(n)); }
                }
            }
            Some(v)
        },
        Node::Bin(op, y, z) => {
            if !matches!(op, Op::Add | Op::Sub | Op::Mul | Op::And | Op::Or | Op::Xor) { return None; }
            let (p, r) = (lows(a, fs, n, y, fuel - 1), lows(a, fs, n, z, fuel - 1));
            if matches!(op, Op::And) && (matches!(p, Some(0)) || matches!(r, Some(0))) {
                proof {
                    lemma_node_bin(*a, x, op, y, z);
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, x) as nat % bmod(n) == 0 by {
                        let (s, t) = (val(a.ns@, q, y), val(a.ns@, q, z));
                        lemma_mod_bits(n, s, t);
                        let (s1, t1) = ((s as nat % bmod(n)) as u64, (t as nat % bmod(n)) as u64);
                        assert(s1 == 0 || t1 == 0);
                        assert(0u64 & t1 == 0 && s1 & 0u64 == 0) by (bit_vector);
                        assert(op_val(Op::And, s, t) == s & t) by { reveal(op_val); }
                    }
                }
                return Some(0);
            }
            let (u, v) = match (p, r) { (Some(u), Some(v)) => (u, v), _ => return None };
            let r = op_x(op, u, v) % md;
            proof {
                lemma_node_bin(*a, x, op, y, z);
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, x) as nat % bmod(n) == r by {
                    let (s, t) = (val(a.ns@, q, y), val(a.ns@, q, z));
                    assert(s as nat % bmod(n) == u && t as nat % bmod(n) == v);
                    if op is Add || op is Sub || op is Mul { lemma_mod_arith(n, s, t, op); } else { lemma_mod_bits(n, s, t); lemma_mod_bits(n, u, v); }
                    vstd::arithmetic::div_mod::lemma_small_mod(u as nat, bmod(n));
                    vstd::arithmetic::div_mod::lemma_small_mod(v as nat, bmod(n));
                    reveal(op_val);
                }
            }
            Some(r)
        },
        _ => None,
    }
}

/// `v + k` is 0 in `n` bytes, `k` is `-c`, and `v` and `c` have no more bytes: `v` is `c`.
proof fn lemma_back(n: u8, v: u64, k: u64, c: u64)
    requires n == 1 || n == 2 || n == 4 || n == 8, v < bmod(n), c < bmod(n), wrap(k + c) == 0,
    ensures wrap(v + k) as nat % bmod(n) == 0 ==> v == c,
{
    let b = bmod(n) as int;
    let two = 0x1_0000_0000_0000_0000int;
    if wrap(v + k) as nat % bmod(n) == 0 {
        assert(k + c == 0 || k + c == two);
        if n == 8 { assert(v + k == 0 || v + k == two); } else {
            lemma_wrap_low(n, v + k);
            lemma_wrap_low(n, k + c);
            assert((v + k) % b == 0 && (k + c) % b == 0);
            assert((v - c) % b == 0) by { vstd::arithmetic::div_mod::lemma_sub_mod_noop(v + k, k + c, b); }
            vstd::arithmetic::div_mod::lemma_small_mod(v as nat, b as nat);
            if v > c { vstd::arithmetic::div_mod::lemma_small_mod((v - c) as nat, b as nat); }
            if v < c { vstd::arithmetic::div_mod::lemma_add_mod_noop(v - c, b, b); vstd::arithmetic::div_mod::lemma_mod_self_0(b); vstd::arithmetic::div_mod::lemma_small_mod((v - c + b) as nat, b as nat); }
        }
    }
}

spec fn mask_of_spec(n: u8) -> nat { (bmod(n) - 1) as nat }

/// `z` is zero only where `x` is `c`: `x - c`, or its low bytes if `x` has no more.
fn zero_at(a: &Arena, z: usize, x: usize, c: u64) -> (r: bool)
    requires a.wf(), a.has(z), a.has(x),
    ensures r ==> forall|q: Rho| #[trigger] val(a.ns@, q, z) == 0 ==> val(a.ns@, q, x) == c,
{
    proof { assert(node_ok(a.ns@[z as int], z as int)); }
    let (n, y) = match a.ns[z] { Node::Low(n, y) => (n, y), _ => (8, z) };
    if !(n == 1 || n == 2 || n == 4 || n == 8) || c > mask_of(n) || ub(a, x, 8) > mask_of(n) { return false; }
    proof { assert(node_ok(a.ns@[y as int], y as int)); }
    match a.ns[y] {
        Node::Bin(Op::Add, u, k) => if u == x {
            match as_const(a, k) {
                Some(k0) => {
                    if k0.wrapping_add(c) != 0 { return false; }
                    proof {
                        lemma_node_bin(*a, y, Op::Add, u, k);
                        lemma_node_const(*a, k, k0);
                        assert forall|q: Rho| #[trigger] val(a.ns@, q, z) == 0 implies val(a.ns@, q, x) == c by {
                            let v = val(a.ns@, q, x);
                            assert(val(a.ns@, q, y) == wrap(v + k0));
                            assert(val(a.ns@, q, z) as nat == val(a.ns@, q, y) as nat % bmod(n)) by {
                                if n == 8 { vstd::arithmetic::div_mod::lemma_small_mod(val(a.ns@, q, y) as nat, bmod(8)); }
                            }
                            assert(v <= mask_of_spec(n) && c <= mask_of_spec(n));
                            lemma_back(n, v, k0, c);
                        }
                    }
                    true
                },
                None => false,
            }
        } else { false },
        _ => false,
    }
}

/// `x <= c` from a fact that `(x < c | x - c == 0) == 0` is 0, what a `ja` not taken leaves.
fn bound(a: &Arena, f: Fact, x: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(f.t), a.has(x),
    ensures r matches Some(c) ==> forall|q: Rho| #[trigger] val(a.ns@, q, f.t) == f.v ==> val(a.ns@, q, x) <= c,
{
    if f.v != 0 { return None; }
    let (o, z) = match a.ns[f.t] { Node::Bin(Op::Eq, o, z) => (o, z), _ => return None };
    proof { lemma_node_bin(*a, f.t, Op::Eq, o, z); }
    let (l, e) = match a.ns[o] { Node::Bin(Op::Or, l, e) => (l, e), _ => return None };
    proof { lemma_node_bin(*a, o, Op::Or, l, e); }
    let (u, c) = match a.ns[l] { Node::Bin(Op::Lt, u, c) => (u, c), _ => return None };
    proof { lemma_node_bin(*a, l, Op::Lt, u, c); }
    let (d, w) = match a.ns[e] { Node::Bin(Op::Eq, d, w) => (d, w), _ => return None };
    proof { lemma_node_bin(*a, e, Op::Eq, d, w); }
    let c0 = match as_const(a, c) { Some(c0) => c0, None => return None };
    match (as_const(a, z), as_const(a, w)) { (Some(0), Some(0)) => {}, _ => return None }
    if u != x || !zero_at(a, d, x, c0) { return None; }
    proof {
        lemma_node_const(*a, c, c0);
        lemma_node_const(*a, z, 0);
        lemma_node_const(*a, w, 0);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, f.t) == f.v implies val(a.ns@, q, x) <= c0 by {
            let (p, r) = (val(a.ns@, q, l), val(a.ns@, q, e));
            assert(val(a.ns@, q, o) == p | r);
            if p == 0 && r == 0 { assert(0u64 | 0u64 == 0) by (bit_vector); }
            if r != 0 { assert(val(a.ns@, q, d) == 0); }
        }
    }
    Some(c0)
}

/// The interval that `x + d < c` gives `x`.
fn behind(a: &Arena, f: Fact, x: usize) -> (r: Option<(u64, u64)>)
    requires a.wf(), a.has(x), a.has(f.t),
    ensures r matches Some((l, h)) ==> forall|q: Rho| val(a.ns@, q, f.t) == f.v ==> l <= #[trigger] val(a.ns@, q, x) <= h,
{
    if f.v != 1 { return None; }
    proof { assert(node_ok(a.ns@[f.t as int], f.t as int)); }
    let (y, z) = match a.ns[f.t] { Node::Bin(Op::Lt, y, z) => (y, z), _ => return None };
    let c = match as_const(a, z) { Some(c) => c, None => return None };
    proof { assert(node_ok(a.ns@[y as int], y as int)); }
    let (u, w) = match a.ns[y] { Node::Bin(Op::Add, u, w) => (u, w), _ => return None };
    let d = match as_const(a, w) { Some(d) => d, None => return None };
    if u != x || c == 0 || d == 0 { return None; }
    let l = 0u64.wrapping_sub(d);
    if c - 1 > u64::MAX - l { return None; }
    proof {
        lemma_node_bin(*a, f.t, Op::Lt, y, z);
        lemma_node_bin(*a, y, Op::Add, u, w);
        lemma_node_const(*a, z, c);
        lemma_node_const(*a, w, d);
        assert forall|q: Rho| val(a.ns@, q, f.t) == f.v implies l <= #[trigger] val(a.ns@, q, x) <= l + c - 1 by {
            let b = val(a.ns@, q, x);
            assert(val(a.ns@, q, y) == op_val(Op::Add, b, d) && val(a.ns@, q, y) < c);
        }
    }
    Some((l, l + (c - 1)))
}

/// `range`, and the bounds of `bound` and `behind`.
pub fn range_le(a: &Arena, fs: &Vec<Fact>, x: usize) -> (r: (u64, u64))
    requires a.wf(), a.has(x), facts_in(a.ns@, fs@),
    ensures forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> r.0 <= #[trigger] val(a.ns@, q, x) <= r.1,
{
    let (mut lo, mut hi) = range(a, fs, x);
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(x), facts_in(a.ns@, fs@), forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> lo <= #[trigger] val(a.ns@, q, x) <= hi,
        decreases fs@.len() - k,
    {
        let f = fs[k];
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        if let Some(c) = bound(a, f, x) {
            if c < hi {
                proof {
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies lo <= #[trigger] val(a.ns@, q, x) <= c by { assert(val(a.ns@, q, fs@[k as int].t) == f.v); }
                }
                hi = c;
            }
        }
        if let Some((l, h)) = behind(a, f, x) {
            proof {
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies l <= #[trigger] val(a.ns@, q, x) <= h by { assert(val(a.ns@, q, fs@[k as int].t) == f.v); }
            }
            if l > lo { lo = l; }
            if h < hi { hi = h; }
        }
        k += 1;
    }
    (lo, hi)
}

} // verus!
