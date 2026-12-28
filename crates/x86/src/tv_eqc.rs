//! A comparison with a constant after a constant is added, `(x + c) mod 2^(8n) == k`, as compiled code tests a byte, decided by a fact that says
//! whether `x` is the one value for which it holds; and `a <= b` as JBE has it, `a < b | a - b == 0`, decided by a fact on `b < a`.
use crate::tv_simp::cst;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

proof fn lemma_sums(u: u64, c: u64)
    ensures op_val(Op::Add, u, c) == add(u, c),
{
    let m = 0x1_0000_0000_0000_0000int;
    assert(add(u, c) == (if u + c < 0x1_0000_0000_0000_0000 { u + c } else { u + c - 0x1_0000_0000_0000_0000 })) by (bit_vector);
    if u + c < m { vstd::arithmetic::div_mod::lemma_small_mod((u + c) as nat, m as nat); } else {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(u + c, m, 1, u + c - m);
    }
}

/// `u64::wrapping_sub`, as the bit-vector solver has it.
proof fn lemma_subs(k: u64, d: u64)
    ensures sub(k, d) == (if k >= d { k - d } else { k - d + 0x1_0000_0000_0000_0000 }),
{
    assert(sub(k, d) == (if k >= d { k - d } else { k - d + 0x1_0000_0000_0000_0000 })) by (bit_vector);
}

proof fn lemma_shift(n: u8, u: u64, c: u64, k: u64)
    requires n_ok(n), u < bmod(n), k < bmod(n),
    ensures ({
        let k0: u64 = (if n == 1 { sub(k, c) % 0x100 } else if n == 2 { sub(k, c) % 0x1_0000 } else if n == 4 { sub(k, c) % 0x1_0000_0000 } else { sub(k, c) }) as u64;
        op_val(Op::Add, u, c) as nat % bmod(n) == k <==> u == k0
    }),
{
    let s = add(u, c);
    lemma_sums(u, c);
    if n == 1 {
        assert(s % 0x100 == k <==> u == sub(k, c) % 0x100) by (bit_vector) requires s == add(u, c), u < 0x100, k < 0x100;
    } else if n == 2 {
        assert(s % 0x1_0000 == k <==> u == sub(k, c) % 0x1_0000) by (bit_vector) requires s == add(u, c), u < 0x1_0000, k < 0x1_0000;
    } else if n == 4 {
        assert(s % 0x1_0000_0000 == k <==> u == sub(k, c) % 0x1_0000_0000) by (bit_vector) requires s == add(u, c), u < 0x1_0000_0000, k < 0x1_0000_0000;
    } else {
        assert(s == k <==> u == sub(k, c)) by (bit_vector) requires s == add(u, c);
        vstd::arithmetic::div_mod::lemma_small_mod(s as nat, bmod(8));
    }
}

/// The value the facts give `x == k`, if `k` is all they compare `x` with, or out of its range.
fn eq_fact(a: &Arena, fs: &Vec<Fact>, x: usize, k: u64) -> (r: Option<u64>)
    requires a.wf(), a.has(x), facts_in(a.ns@, fs@),
    ensures r matches Some(v) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> v == b2u(#[trigger] val(a.ns@, q, x) == k),
{
    let (lo, hi) = range(a, fs, x);
    if k < lo || k > hi { return Some(0); }
    let mut j: usize = 0;
    while j < fs.len()
        invariant a.wf(), a.has(x), facts_in(a.ns@, fs@),
        decreases fs@.len() - j,
    {
        let f = fs[j];
        proof { assert(a.has(fs@[j as int].t)); assert(node_ok(a.ns@[f.t as int], f.t as int)); }
        if let Node::Bin(Op::Eq, u, y) = a.ns[f.t] {
            proof { lemma_node_bin(*a, f.t, Op::Eq, u, y); }
            if u == x {
                if let Some(c) = cst(a, y) {
                    if c == k {
                        proof { assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies f.v == b2u(#[trigger] val(a.ns@, q, x) == k) by { assert(val(a.ns@, q, fs@[j as int].t) == f.v); } }
                        return Some(f.v);
                    }
                }
            }
        }
        j += 1;
    }
    None
}

/// The value the facts give `c`, the `a <= b` of a JBE.
fn le_or(a: &Arena, fs: &Vec<Fact>, c: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(c), facts_in(a.ns@, fs@),
    ensures r matches Some(v) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, c) == v,
{
    let (l, e) = match a.ns[c] { Node::Bin(Op::Or, l, e) => (l, e), _ => return None };
    proof { lemma_node_bin(*a, c, Op::Or, l, e); }
    let (x, y) = match a.ns[l] { Node::Bin(Op::Lt, x, y) => (x, y), _ => return None };
    proof { lemma_node_bin(*a, l, Op::Lt, x, y); }
    let (d, z) = match a.ns[e] { Node::Bin(Op::Eq, d, z) => (d, z), _ => return None };
    proof { lemma_node_bin(*a, e, Op::Eq, d, z); }
    // a comparison of `n < 8` bytes tests the low bytes of the difference
    proof { assert(node_ok(a.ns@[d as int], d as int)); }
    let (n, d8) = match a.ns[d] { Node::Low(n, d8) => (n, d8), _ => (8u8, d) };
    if !(n == 1 || n == 2 || n == 4 || n == 8) { return None; }
    proof { assert(node_ok(a.ns@[d8 as int], d8 as int)); }
    let (x2, y2) = match a.ns[d8] { Node::Bin(Op::Sub, x2, y2) => (x2, y2), _ => return None };
    proof { lemma_node_bin(*a, d8, Op::Sub, x2, y2); }
    match cst(a, z) { Some(0) => {}, _ => return None }
    if x2 != x || y2 != y { return None; }
    let top: u64 = if n == 1 { 0xff } else if n == 2 { 0xffff } else if n == 4 { 0xffff_ffff } else { u64::MAX };
    if range(a, fs, x).1 > top || range(a, fs, y).1 > top { return None; }
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, d) == op_val(Op::Sub, val(a.ns@, q, x), val(a.ns@, q, y)) as nat % bmod(n) by {
            let t = val(a.ns@, q, d8);
            assert(t == op_val(Op::Sub, val(a.ns@, q, x), val(a.ns@, q, y)));
            assert(val(a.ns@, q, d) == t as nat % bmod(n)) by { vstd::arithmetic::div_mod::lemma_small_mod(t as nat, bmod(8)); }
        }
    }
    let mut j: usize = 0;
    while j < fs.len()
        invariant
            a.wf(), a.has(c), a.has(x), a.has(y), facts_in(a.ns@, fs@), n_ok(n), top == bmod(n) - 1,
            forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, x) <= top && val(a.ns@, q, y) <= top,
            forall|q: Rho| #[trigger] val(a.ns@, q, c) == (b2u(val(a.ns@, q, x) < val(a.ns@, q, y)) | b2u(op_val(Op::Sub, val(a.ns@, q, x), val(a.ns@, q, y)) as nat % bmod(n) == 0)),
        decreases fs@.len() - j,
    {
        let f = fs[j];
        proof { assert(a.has(fs@[j as int].t)); }
        if let Node::Bin(Op::Lt, u, w) = a.ns[f.t] {
            if u == y && w == x && f.v < 2 {
                let v = 1 - f.v;
                proof {
                    lemma_node_bin(*a, f.t, Op::Lt, u, w);
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, c) == v by {
                        assert(val(a.ns@, q, fs@[j as int].t) == f.v);
                        assert(val(a.ns@, q, x) <= top);
                        lemma_le(n, val(a.ns@, q, x), val(a.ns@, q, y));
                    }
                }
                return Some(v);
            }
        }
        j += 1;
    }
    None
}

proof fn lemma_le(n: u8, x: u64, y: u64)
    requires n_ok(n), x < bmod(n), y < bmod(n),
    ensures b2u(x < y) | b2u(op_val(Op::Sub, x, y) as nat % bmod(n) == 0) == b2u(!(y < x)),
{
    if x >= y { vstd::arithmetic::div_mod::lemma_small_mod((x - y) as nat, bmod(n)); }
    let m = 0x1_0000_0000_0000_0000int;
    if x >= y { vstd::arithmetic::div_mod::lemma_small_mod((x - y) as nat, m as nat); }
    assert(0u64 | 0u64 == 0 && 0u64 | 1u64 == 1 && 1u64 | 0u64 == 1 && 1u64 | 1u64 == 1) by (bit_vector);
}

/// The value the facts give `c`, such a comparison or the negation of one.
pub fn eq_shift(a: &Arena, fs: &Vec<Fact>, c: usize, fuel: u8) -> (r: Option<u64>)
    requires a.wf(), a.has(c), facts_in(a.ns@, fs@),
    ensures r matches Some(v) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, c) == v,
    decreases fuel,
{
    if fuel == 0 { return None; }
    proof { assert(node_ok(a.ns@[c as int], c as int)); }
    let (x, y) = match a.ns[c] { Node::Bin(Op::Eq, x, y) => (x, y), _ => return le_or(a, fs, c) };
    proof { lemma_node_bin(*a, c, Op::Eq, x, y); assert(node_ok(a.ns@[x as int], x as int)); }
    let k = match cst(a, y) { Some(k) => k, None => return None };
    if let (Node::Bin(Op::Eq | Op::Or, _, _), 0) = (a.ns[x], k) {
        return match eq_shift(a, fs, x, fuel - 1) {
            Some(v) => {
                proof { assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, c) == (if v == 0 { 1u64 } else { 0 }) by { assert(val(a.ns@, q, x) == v); } }
                Some(if v == 0 { 1 } else { 0 })
            },
            None => None,
        };
    }
    let (n, z) = match a.ns[x] { Node::Low(n, z) => (n, z), _ => (8u8, x) };
    if !(n == 1 || n == 2 || n == 4 || n == 8) { return None; }
    proof { assert(node_ok(a.ns@[z as int], z as int)); }
    let (u, w) = match a.ns[z] { Node::Bin(Op::Add, u, w) => (u, w), _ => return None };
    proof { lemma_node_bin(*a, z, Op::Add, u, w); }
    let d = match cst(a, w) { Some(d) => d, None => return None };
    let top: u64 = if n == 1 { 0xff } else if n == 2 { 0xffff } else if n == 4 { 0xffff_ffff } else { u64::MAX };
    if k > top || range(a, fs, u).1 > top { return None; }
    let s = k.wrapping_sub(d);
    let k0 = if n == 1 { s % 0x100 } else if n == 2 { s % 0x1_0000 } else if n == 4 { s % 0x1_0000_0000 } else { s };
    let r = eq_fact(a, fs, u, k0);
    proof {
        if let Some(v) = r {
            lemma_subs(k, d);
            assert(s == sub(k, d));
            assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, c) == v by {
                let e = val(a.ns@, q, u);
                assert(e <= top && v == b2u(e == k0));
                lemma_shift(n, e, d, k);
                let t = val(a.ns@, q, z);
                assert(t == op_val(Op::Add, e, d));
                assert(val(a.ns@, q, x) == t as nat % bmod(n)) by { vstd::arithmetic::div_mod::lemma_small_mod(t as nat, bmod(8)); }
            }
        }
    }
    r
}

/// The one value the facts' bounds leave `x`, or `y` where `x` is `y >> k`: a sign, or a high bit moved down to be a tag.
pub fn fixed(a: &Arena, fs: &Vec<Fact>, x: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(x), facts_in(a.ns@, fs@),
    ensures r matches Some(v) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, x) == v,
{
    if let Node::Bin(Op::Shr, y, w) = a.ns[x] {
        proof { lemma_node_bin(*a, x, Op::Shr, y, w); }
        if let Some(k) = cst(a, w) {
            let (lo, hi) = range(a, fs, y);
            let (l, h) = (crate::tv_bits::shr_x(lo, k % 64), crate::tv_bits::shr_x(hi, k % 64));
            proof {
                let p = vstd::arithmetic::power2::pow2((k % 64) as nat);
                vstd::arithmetic::power2::lemma_pow2_pos((k % 64) as nat);
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) && l == h implies #[trigger] val(a.ns@, q, x) == l by {
                    let e = val(a.ns@, q, y);
                    assert(lo <= e <= hi);
                    vstd::arithmetic::div_mod::lemma_div_is_ordered(lo as int, e as int, p as int);
                    vstd::arithmetic::div_mod::lemma_div_is_ordered(e as int, hi as int, p as int);
                }
            }
            if l == h { return Some(l); }
        }
    }
    let (lo, hi) = range(a, fs, x);
    if lo == hi { Some(lo) } else { None }
}

/// The value the facts give the condition `c`, by one of the rules here.
pub fn cond(a: &Arena, fs: &Vec<Fact>, c: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(c), facts_in(a.ns@, fs@),
    ensures r matches Some(v) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, c) == v,
{
    if let Some(v) = crate::tv_signed::less(a, fs, c) { return Some(v); }
    match eq_shift(a, fs, c, 4) { Some(v) => Some(v), None => fixed(a, fs, c) }
}

} // verus!
