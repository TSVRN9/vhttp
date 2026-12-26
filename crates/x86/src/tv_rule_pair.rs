//! **A word gathered from its parts is the word**: LLVM reads a word in pieces, or cuts one up, and puts it together again where MIR has it whole. Two parts of one word, or two loads side by
//! side, of 1, 2 or 4 bytes each, one above the other in a sum, are one of twice the size. Only at a place in the sum that is a multiple of the new size, so that the parts meet in one order.
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, wrap};
use crate::tv_rule_msk::{bound, log2};
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

pub open spec fn n124(n: u8) -> bool { n == 1 || n == 2 || n == 4 }

/// `t` is a factor times a power of two.
fn times(a: &Arena, t: usize) -> (r: (usize, u64))
    requires a.wf(), a.has(t),
    ensures a.has(r.0), r.1 < 64, forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(val(a.ns@, q, r.0) * pow2(r.1 as nat)),
{
    proof {
        assert(node_ok(a.ns@[t as int], t as int));
        lemma2_to64();
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(val(a.ns@, q, t) * pow2(0)) by { lemma_small_mod(val(a.ns@, q, t) as nat, 0x1_0000_0000_0000_0000); }
    }
    if let Node::Bin(Op::Mul, z, k) = a.ns[t] {
        if let Some(c) = as_const(a, k) { if let Some(m) = log2(c) {
            proof {
                lemma_node_bin(*a, t, Op::Mul, z, k);
                lemma_node_const(*a, k, c);
                if m == 0 { assert(1u64 << 0 == 1) by (bit_vector); } else { crate::tv_step_rot::lemma_shl64(1, m); }
                lemma_pow2_strictly_increases(m as nat, 64);
                lemma_small_mod(pow2(m as nat), 0x1_0000_0000_0000_0000);
            }
            return (z, m);
        } }
    }
    (t, 0)
}

/// `t` is `n` bytes of `r.0`, from bit `r.1` on.
pub open spec fn cut_of(ns: Seq<Node>, t: usize, x: usize, s: u64, n: u8) -> bool {
    n124(n) && s < 64 && forall|q: Rho| #[trigger] val(ns, q, t) == val(ns, q, x) as nat / pow2(s as nat) % bmod(n)
}

fn shifted(a: &Arena, t: usize) -> (r: (usize, u64))
    requires a.wf(), a.has(t),
    ensures a.has(r.0), r.1 < 64, forall|q: Rho| #[trigger] val(a.ns@, q, t) == val(a.ns@, q, r.0) as nat / pow2(r.1 as nat),
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); lemma2_to64(); assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == val(a.ns@, q, t) as nat / pow2(0) by { let v = val(a.ns@, q, t); assert(v as nat / 1 == v); } }
    if let Node::Bin(Op::Shr, x, k) = a.ns[t] {
        if let Some(s) = as_const(a, k) { if s < 64 {
            proof {
                lemma_node_bin(*a, t, Op::Shr, x, k);
                lemma_node_const(*a, k, s);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == val(a.ns@, q, x) as nat / pow2(s as nat) by { crate::tv_step_rot::lemma_shr_val(val(a.ns@, q, x), s); }
            }
            return (x, s);
        } }
    }
    (t, 0)
}

fn cut(a: &Arena, t: usize) -> (r: Option<(usize, u64, u8)>)
    requires a.wf(), a.has(t),
    ensures r matches Some((x, s, n)) ==> a.has(x) && cut_of(a.ns@, t, x, s, n),
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    if let Node::Low(n, y) = a.ns[t] {
        if !(n == 1 || n == 2 || n == 4) { return None; }
        let (x, s) = shifted(a, y);
        proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == val(a.ns@, q, x) as nat / pow2(s as nat) % bmod(n) by { let v = val(a.ns@, q, y); } }
        return Some((x, s, n));
    }
    let (x, s) = shifted(a, t);
    if s == 0 { return None; }
    let b = bound(a, t, 8);
    let n = if b <= 0xff { 1u8 } else if b <= 0xffff { 2 } else if b <= 0xffff_ffff { 4 } else { return None };
    proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == val(a.ns@, q, x) as nat / pow2(s as nat) % bmod(n) by { lemma_small_mod(val(a.ns@, q, t) as nat, bmod(n)); } }
    Some((x, s, n))
}

/// Part `x` and the part above it, `y`.
pub open spec fn both(ns: Seq<Node>, x: usize, y: usize, n: u8, t: usize, n0: Seq<Node>) -> bool { n124(n) && forall|q: Rho| #[trigger] val(ns, q, t) == val(n0, q, x) + bmod(n) * val(n0, q, y) }

proof fn lemma_loads(m: Map<u64, u8>, p: u64, n: u8)
    requires n124(n),
    ensures le_bytes(m, p, 2 * n as nat) as u64 == (le_bytes(m, p, n as nat) as u64) + bmod(n) * (le_bytes(m, wrap(p + n), n as nat) as u64),
{
    crate::tv_xmm::lemma_le_split(m, p, n as nat, n as nat);
    lemma2_to64();
    lemma2_to64_rest();
    crate::tv_bits::lemma_le_bmod(m, p, n);
    crate::tv_bits::lemma_le_bmod(m, wrap(p + n), n);
    crate::tv_bits::lemma_le_bmod(m, p, (2 * n) as u8);
}

proof fn lemma_cuts(v: nat, s: nat, n: u8)
    requires n124(n), v < 0x1_0000_0000_0000_0000,
    ensures v / pow2(s) % (bmod(n) * bmod(n)) == v / pow2(s) % bmod(n) + bmod(n) * (v / pow2(s + 8 * n as nat) % bmod(n)), bmod((2 * n) as u8) == bmod(n) * bmod(n), v / pow2(s) < 0x1_0000_0000_0000_0000,
{
    let y = v / pow2(s);
    lemma2_to64();
    lemma2_to64_rest();
    lemma_pow2_pos(s);
    lemma_pow2_adds(s, 8 * n as nat);
    assert(pow2(8 * n as nat) == bmod(n));
    lemma_div_denominator(v as int, pow2(s) as int, bmod(n) as int);
    lemma_breakdown(y as int, bmod(n) as int, bmod(n) as int);
    lemma_div_is_ordered_by_denominator(v as int, 1, pow2(s) as int);
    assert(bmod((2 * n) as u8) == bmod(n) * bmod(n)) by (compute);
}

/// The two as one part.
fn twin(a: &mut Arena, x: usize, y: usize) -> (r: Option<(usize, u8)>)
    requires old(a).wf(), old(a).has(x), old(a).has(y),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some((t, n)) ==> final(a).has(t) && both(final(a).ns@, x, y, n, t, old(a).ns@),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[x as int], x as int)); assert(node_ok(a.ns@[y as int], y as int)); }
    if let (Node::Load(n, p), Node::Load(m, o)) = (a.ns[x], a.ns[y]) {
        if n != m || !(n == 1 || n == 2 || n == 4) { return None; }
        match crate::tv_ret::x_off(a, o, p) { Some(d) if d == n as u64 => {}, _ => return None }
        let t = intern(a, Node::Load(2 * n, p));
        proof {
            assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == val(a0.ns@, q, x) + bmod(n) * val(a0.ns@, q, y) by {
                lemma_loads(q.mem, val(a0.ns@, q, p), n);
                lemma_ext_val(a0, *a, q, p);
                assert(val(a0.ns@, q, o) == wrap(val(a0.ns@, q, p) + n));
            }
        }
        return Some((t, n));
    }
    let (z, s, n) = cut(a, x)?;
    let (w, d, m) = cut(a, y)?;
    if z != w || n != m || d != s + 8 * n as u64 { return None; }
    let h = bin_c(a, Op::Shr, z, s, 8);
    let ghost a1 = *a;
    let t = if n == 4 { h } else { low(a, 2 * n, h) };
    proof {
        lemma_ext(a0, a1);
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == val(a0.ns@, q, x) + bmod(n) * val(a0.ns@, q, y) by {
            let v = val(a0.ns@, q, z);
            assert(val(a1.ns@, q, h) == op_val(Op::Shr, v, s));
            crate::tv_step_rot::lemma_shr_val(v, s);
            lemma_cuts(v as nat, s as nat, n);
            if n == 4 { lemma_small_mod(v as nat / pow2(s as nat), bmod(8)); }
        }
    }
    Some((t, n))
}

proof fn lemma_sum(x: u64, y: u64, k: nat, n: u8, t: u64)
    requires n124(n), t == x + bmod(n) * y,
    ensures wrap(t * pow2(k)) == op_val(Op::Add, wrap(x * pow2(k)), wrap(y * pow2(k + 8 * n as nat))),
{
    let m = 0x1_0000_0000_0000_0000int;
    let (p, r) = (pow2(k) as int, pow2(k + 8 * n as nat) as int);
    lemma_pow2_adds(k, 8 * n as nat);
    lemma2_to64();
    lemma2_to64_rest();
    assert(pow2(8 * n as nat) == bmod(n));
    let b = bmod(n) as int;
    assert(t * p == x * p + y * r) by (nonlinear_arith) requires t == x + b * y, r == p * b;
    lemma_add_mod_noop(x * p, y * r, m);
}

/// `x + y`, where `x` is the part below: as one.
fn double(a: &mut Arena, x: usize, y: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(x), old(a).has(y),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(t) ==> final(a).has(t) && forall|q: Rho| #[trigger] val(final(a).ns@, q, t) == op_val(Op::Add, val(old(a).ns@, q, x), val(old(a).ns@, q, y)),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let ((u, k), (v, h)) = (times(a, x), times(a, y));
    let e = if h > k { h - k } else { return None };
    if !(e == 8 || e == 16 || e == 32) || k % (2 * e) != 0 { return None; }
    let (t, n) = twin(a, u, v)?;
    let ghost a1 = *a;
    if 8 * n as u64 != e { return None; }
    let r = if k == 0 { t } else { bin_c(a, Op::Mul, t, 1u64 << k, 8) };
    proof {
        lemma_ext(a1, a1);
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == op_val(Op::Add, val(a0.ns@, q, x), val(a0.ns@, q, y)) by {
            let (vu, vv, vt) = (val(a0.ns@, q, u), val(a0.ns@, q, v), val(a1.ns@, q, t));
            lemma_sum(vu, vv, k as nat, n, vt);
            if k == 0 { lemma2_to64(); lemma_small_mod(vt as nat, 0x1_0000_0000_0000_0000); }
            else {
                crate::tv_step_rot::lemma_shl64(1, k);
                lemma_pow2_strictly_increases(k as nat, 64);
                lemma2_to64();
                lemma_small_mod(pow2(k as nat), 0x1_0000_0000_0000_0000);
            }
        }
    }
    Some(r)
}

/// `t` is the sum of `x` and `y`.
pub open spec fn adds(ns: Seq<Node>, t: usize, n0: Seq<Node>, x: usize, y: usize) -> bool { t < ns.len() && forall|q: Rho| #[trigger] val(ns, q, t) == op_val(Op::Add, val(n0, q, x), val(n0, q, y)) }

proof fn lemma_assoc(u: u64, v: u64, y: u64)
    ensures op_val(Op::Add, op_val(Op::Add, u, v), y) == op_val(Op::Add, u, op_val(Op::Add, v, y)), op_val(Op::Add, op_val(Op::Add, u, v), y) == op_val(Op::Add, op_val(Op::Add, u, y), v), op_val(Op::Add, u, v) == op_val(Op::Add, v, u),
{
    let m = 0x1_0000_0000_0000_0000int;
    lemma_add_mod_noop(u + v, y as int, m);
    lemma_add_mod_noop(u as int, v + y, m);
    lemma_add_mod_noop(u + y, v as int, m);
    lemma_small_mod(u as nat, m as nat);
    lemma_small_mod(v as nat, m as nat);
    lemma_small_mod(y as nat, m as nat);
}

/// `x + y` with `y` put together with one of what `x` is the sum of.
fn into(a: &mut Arena, x: usize, y: usize, fuel: u8) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(x), old(a).has(y),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(t) ==> adds(final(a).ns@, t, old(a).ns@, x, y),
    decreases fuel,
{
    hide(op_val);
    let ghost a0 = *a;
    let r = double(a, x, y);
    if r.is_some() { return r; }
    let ghost a1 = *a;
    let r = double(a, y, x);
    let ghost a2 = *a;
    proof {
        lemma_ext(a0, a1);
        lemma_ext_trans(a0, a1, a2);
        lemma_ext(a0, a2);
        if let Some(t) = r { assert forall|q: Rho| #[trigger] val(a2.ns@, q, t) == op_val(Op::Add, val(a0.ns@, q, x), val(a0.ns@, q, y)) by { lemma_assoc(val(a0.ns@, q, y), val(a0.ns@, q, x), 0); assert(val(a1.ns@, q, x) == val(a0.ns@, q, x)); assert(val(a1.ns@, q, y) == val(a0.ns@, q, y)); } }
    }
    if r.is_some() || fuel == 0 { return r; }
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    let (u, v) = match a.ns[x] { Node::Bin(Op::Add, u, v) => (u, v), _ => return None };
    proof { lemma_node_bin(a2, x, Op::Add, u, v); }
    if let Some(w) = into(a, v, y, fuel - 1) {
        let ghost a3 = *a;
        proof { lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); }
        let t = bin(a, Op::Add, u, w, 8);
        proof {
            lemma_ext_trans(a0, a3, *a);
            assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == op_val(Op::Add, val(a0.ns@, q, x), val(a0.ns@, q, y)) by {
                assert(val(a3.ns@, q, u) == val(a2.ns@, q, u));
                assert(val(a3.ns@, q, w) == op_val(Op::Add, val(a2.ns@, q, v), val(a2.ns@, q, y)));
                assert(val(a2.ns@, q, x) == val(a0.ns@, q, x) && val(a2.ns@, q, y) == val(a0.ns@, q, y));
                lemma_assoc(val(a2.ns@, q, u), val(a2.ns@, q, v), val(a2.ns@, q, y));
            }
        }
        return Some(t);
    }
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); }
    let w = into(a, u, y, fuel - 1)?;
    let ghost a4 = *a;
    proof { lemma_ext(a3, a4); lemma_ext_trans(a0, a3, a4); }
    let t = bin(a, Op::Add, w, v, 8);
    proof {
        lemma_ext_trans(a0, a4, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == op_val(Op::Add, val(a0.ns@, q, x), val(a0.ns@, q, y)) by {
            assert(val(a4.ns@, q, v) == val(a3.ns@, q, v) && val(a3.ns@, q, v) == val(a2.ns@, q, v));
            assert(val(a4.ns@, q, w) == op_val(Op::Add, val(a3.ns@, q, u), val(a3.ns@, q, y)));
            assert(val(a3.ns@, q, u) == val(a2.ns@, q, u) && val(a3.ns@, q, y) == val(a2.ns@, q, y));
            assert(val(a2.ns@, q, x) == val(a0.ns@, q, x) && val(a2.ns@, q, y) == val(a0.ns@, q, y));
            lemma_assoc(val(a2.ns@, q, u), val(a2.ns@, q, v), val(a2.ns@, q, y));
        }
    }
    Some(t)
}

/// `t` is a part of a word, or such a one times a power of two: worth a look.
fn piece(a: &Arena, t: usize) -> (r: bool)
    requires a.wf(), a.has(t),
{
    match a.ns[times(a, t).0] { Node::Low(..) | Node::Load(1, _) | Node::Load(2, _) | Node::Load(4, _) | Node::Bin(Op::Shr, _, _) => true, _ => false }
}

/// **The sum `i` with its parts of words put together.**
pub fn pairs(a: &mut Arena, i: usize, fuel: u8) -> (r: usize)
    requires old(a).wf(), old(a).has(i),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
    decreases fuel,
{
    hide(op_val);
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[i as int], i as int)); }
    if fuel == 0 { return i; }
    let (u, v) = match a.ns[i] { Node::Bin(Op::Add, u, v) => (u, v), _ => return i };
    proof { lemma_node_bin(a0, i, Op::Add, u, v); }
    if piece(a, v) {
        if let Some(t) = into(a, u, v, 8) {
            let ghost a1 = *a;
            let r = pairs(a, t, fuel - 1);
            proof {
                lemma_ext_trans(a0, a1, *a);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by { assert(val(a1.ns@, q, t) == op_val(Op::Add, val(a0.ns@, q, u), val(a0.ns@, q, v))); }
            }
            return r;
        }
    }
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let w = pairs(a, u, fuel - 1);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); lemma_ext(a0, a2); }
    if w == u { return i; }
    let t = bin(a, Op::Add, w, v, 8);
    let ghost a3 = *a;
    let r = pairs(a, t, fuel - 1);
    proof {
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a0, a3, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
            assert(val(a3.ns@, q, t) == op_val(Op::Add, val(a2.ns@, q, w), val(a2.ns@, q, v)));
            assert(val(a2.ns@, q, w) == val(a1.ns@, q, u) && val(a1.ns@, q, u) == val(a0.ns@, q, u) && val(a2.ns@, q, v) == val(a0.ns@, q, v));
        }
    }
    r
}

} // verus!
