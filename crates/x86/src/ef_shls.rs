//! **Sums of powers of two that the facts make the same** (docs/x86/calls.md §2.4). The size of a block is `1 << (b + 1)` in MIR and `2 << b` in the machine, which counts a shift modulo 64 besides. `pows`
//! takes the difference of two terms as a sum of multiples of powers and matches those off that cancel.
use crate::ef_iv::refute;
#[cfg(verus_keep_ghost)]
use crate::ef_same::same;
use crate::tv_case::back_to;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_lin::*;
use crate::tv_mx::{add_fact, eq_under};
use crate::tv_seg::facts_clone;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// `k` and `e` where `t` is `k << e`, the count without its mask.
fn power(a: &Arena, t: usize) -> (r: Option<(u64, usize)>)
    requires a.wf(), a.has(t),
    ensures r matches Some((k, e)) ==> a.has(e) && forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(k * pow2((val(a.ns@, q, e) % 64) as nat)),
{
    let (x, e) = match a.ns[t] { Node::Bin(Op::Shl, x, e) => (x, e), _ => return None };
    proof { lemma_node_bin(*a, t, Op::Shl, x, e); }
    let k = as_const(a, x)?;
    proof { lemma_node_const(*a, x, k); }
    if let Node::Bin(Op::And, z, m) = a.ns[e] {
        proof { lemma_node_bin(*a, e, Op::And, z, m); }
        if let Some(63) = as_const(a, m) {
            proof {
                lemma_node_const(*a, m, 63);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(k * pow2((val(a.ns@, q, z) % 64) as nat)) by { let v = val(a.ns@, q, z); assert((v & 63) % 64 == v % 64) by (bit_vector); }
            }
            return Some((k, z));
        }
    }
    Some((k, e))
}

/// The count `x` is `d` more than `y`, both modulo 64, and that wraps nowhere.
pub open spec fn later(ns: Seq<Node>, fs: Seq<Fact>, x: usize, y: usize, d: u64) -> bool { forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> val(ns, q, x) % 64 == val(ns, q, y) % 64 + d }

proof fn lemma_to64(a: int, b: int)
    requires a % 0x100 == b % 0x100,
    ensures a % 64 == b % 64,
{
    vstd::arithmetic::div_mod::lemma_mod_mod(a, 64, 4);
    vstd::arithmetic::div_mod::lemma_mod_mod(b, 64, 4);
}

proof fn lemma_plus64(y: int, d: int)
    requires 0 <= d, y % 64 + d < 64,
    ensures (y + d) % 64 == y % 64 + d,
{
}

proof fn lemma_count(x: u64, y: u64, d: u64)
    requires x as nat % 0x100 == op_val(Op::Add, y, d) as nat % 0x100, d < 64, y & 63 < 64 - d,
    ensures x % 64 == y % 64 + d,
{
    hide(op_val);
    crate::tv_simp::lemma_mod64(y + d, 0x100);
    assert(y & 63 == y % 64) by (bit_vector);
    let z = op_val(Op::Add, y, d);
    assert(z == wrap(y + d)) by { reveal(op_val); }
    lemma_to64(x as int, y + d);
    lemma_plus64(y as int, d as int);
}

/// The low byte of `x` is that of `y + d`. The arena is left as it was.
fn lows_same(a: &mut Arena, fs: &Vec<Fact>, x: usize, y: usize, d: u64) -> (r: bool)
    requires old(a).wf(), old(a).has(x), old(a).has(y), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(old(a).ns@, q, x) as nat % 0x100 == op_val(Op::Add, val(old(a).ns@, q, y), d) as nat % 0x100,
{
    let ghost a0 = *a;
    let n = a.ns.len();
    let s = bin_c(a, Op::Add, y, d, 8);
    let ghost a1 = *a;
    let p = low(a, 1, x);
    let ghost a2 = *a;
    let w = low(a, 1, s);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_ext_trans(a0, a2, a3); lemma_facts_ext(a0, a3, fs@); }
    let r = eq_under(a, fs, p, w);
    proof {
        lemma_ext_trans(a0, a3, *a);
        if r {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a0.ns@, q, x) as nat % 0x100 == op_val(Op::Add, val(a0.ns@, q, y), d) as nat % 0x100 by {
                assert(facts_ok(a3.ns@, q, fs@));
                lemma_ext_val(a0, a1, q, x);
                lemma_ext_val(a1, a2, q, s);
                lemma_ext_val(a2, a3, q, p);
                assert(val(a3.ns@, q, p) == val(a3.ns@, q, w));
            }
        }
    }
    back_to(a, n, Ghost(a0));
    r
}

/// The count `y` is less than 64 with `d` more.
fn below(a: &mut Arena, fs: &Vec<Fact>, y: usize, d: u64) -> (r: bool)
    requires old(a).wf(), old(a).has(y), facts_in(old(a).ns@, fs@), d < 64,
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(old(a).ns@, q, y) & 63 < 64 - d,
{
    let ghost a0 = *a;
    let n = a.ns.len();
    if d == 0 { proof { assert(forall|z: u64| #[trigger] (z & 63) < 64) by (bit_vector); } return true; }
    let z = bin_c(a, Op::And, y, 63, 8);
    let ghost a4 = *a;
    let l = bin_c(a, Op::Lt, z, 64 - d, 8);
    let ghost a5 = *a;
    proof { lemma_ext_trans(a0, a4, a5); lemma_facts_ext(a0, a5, fs@); }
    let mut g = facts_clone(fs);
    add_fact(a, &mut g, l, 0);
    let r = refute(a, &g, 0);
    proof {
        if r {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a0.ns@, q, y) & 63 < 64 - d by {
                assert(facts_ok(a5.ns@, q, fs@));
                assert(!facts_ok(a.ns@, q, g@));
                assert(val(a4.ns@, q, z) == val(a0.ns@, q, y) & 63);
                assert(val(a5.ns@, q, l) == op_val(Op::Lt, val(a4.ns@, q, z), (64 - d) as u64));
            }
        }
        lemma_ext_trans(a0, a5, *a);
    }
    back_to(a, n, Ghost(a0));
    r
}

/// Whether the facts say `later`. The arena is left as it was.
fn later_x(a: &mut Arena, fs: &Vec<Fact>, x: usize, y: usize, d: u64) -> (r: bool)
    requires old(a).wf(), old(a).has(x), old(a).has(y), facts_in(old(a).ns@, fs@), d < 64,
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> later(old(a).ns@, fs@, x, y, d),
{
    if !lows_same(a, fs, x, y, d) || !below(a, fs, y, d) { return false; }
    proof { assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, x) % 64 == val(a.ns@, q, y) % 64 + d by { lemma_count(val(a.ns@, q, x), val(a.ns@, q, y), d); } }
    true
}

/// `c * t + k * u` is 0 modulo 2^64.
pub open spec fn cancel(ns: Seq<Node>, fs: Seq<Fact>, x: (usize, u64), y: (usize, u64)) -> bool { forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> cg(x.1 * val(ns, q, x.0) + y.1 * val(ns, q, y.0), 0) }

/// `c * (k * 2^(e + d)) + h * (j * 2^e)` where `c * k * 2^d + h * j` is 0.
proof fn lemma_cancel(c: u64, k: u64, h: u64, j: u64, e: nat, d: nat, vx: u64, vy: u64)
    requires
        vx == wrap(k * pow2(e + d)), vy == wrap(j * pow2(e)), d < 64, cg((c * k) * pow2(d) + h * j, 0),
    ensures cg(c * vx + h * vy, 0),
{
    let (p, s) = (pow2(e) as int, pow2(d) as int);
    vstd::arithmetic::power2::lemma_pow2_adds(e, d);
    assert(k * pow2(e + d) == k * (p * s)) by (nonlinear_arith) requires pow2(e + d) == p * s;
    lemma_cg_wrap(k * (p * s));
    lemma_cg_wrap(j * p);
    lemma_cg_mul(c as int, c as int, vx as int, k * (p * s));
    lemma_cg_mul(h as int, h as int, vy as int, j * p);
    lemma_cg_add(c * vx, c * (k * (p * s)), h * vy, h * (j * p));
    assert(c * (k * (p * s)) + h * (j * p) == ((c * k) * s + h * j) * p) by (nonlinear_arith);
    lemma_cg_mul((c * k) * s + h * j, 0, p, p);
}

/// The least `d` with `x * 2^d + y` 0 modulo 2^64.
fn shift_of(x: u64, y: u64) -> (r: Option<u64>)
    ensures r matches Some(d) ==> d < 64 && cg(x * pow2(d as nat) + y, 0),
{
    let mut d: u64 = 0;
    let mut v = x;
    proof { vstd::arithmetic::power2::lemma2_to64(); assert(x * pow2(0) == x); }
    while d < 64
        invariant d <= 64, cg(v as int, x * pow2(d as nat)),
        decreases 64 - d,
    {
        if v.wrapping_add(y) == 0 {
            proof { lemma_cg_add(v as int, x * pow2(d as nat), y as int, y as int); lemma_cg_wrap(v + y); }
            return Some(d);
        }
        let ghost v0 = v;
        v = v.wrapping_mul(2);
        proof {
            lemma_cg_wrap(v0 * 2);
            lemma_cg_mul(v0 as int, x * pow2(d as nat), 2, 2);
            vstd::arithmetic::power2::lemma_pow2_unfold((d + 1) as nat);
            assert((x * pow2(d as nat)) * 2 == x * (2 * pow2(d as nat))) by (nonlinear_arith);
        }
        d += 1;
    }
    None
}

/// `cancel`, with the power of `x` the later one.
fn off1(a: &mut Arena, fs: &Vec<Fact>, x: (usize, u64), y: (usize, u64)) -> (r: bool)
    requires old(a).wf(), old(a).has(x.0), old(a).has(y.0), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> cancel(old(a).ns@, fs@, x, y),
{
    let ((k, e), (j, f)) = match (power(a, x.0), power(a, y.0)) { (Some(p), Some(s)) => (p, s), _ => return false };
    let (u, v) = (x.1.wrapping_mul(k), y.1.wrapping_mul(j));
    if u == 0 || v == 0 { return false; }
    let d = match shift_of(u, v) { Some(d) => d, None => return false };
    let ghost ns = a.ns@;
    if !later_x(a, fs, e, f, d) { return false; }
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs@) implies cg(x.1 * val(ns, q, x.0) + y.1 * val(ns, q, y.0), 0) by {
            let p = pow2(d as nat) as int;
            lemma_cg_wrap(x.1 * k);
            lemma_cg_wrap(y.1 * j);
            lemma_cg_mul(u as int, x.1 * k, p, p);
            lemma_cg_add(u * p, (x.1 * k) * p, v as int, y.1 * j);
            lemma_cancel(x.1, k, y.1, j, (val(ns, q, f) % 64) as nat, d as nat, val(ns, q, x.0), val(ns, q, y.0));
        }
    }
    true
}

proof fn lemma_lsum_less(ns: Seq<Node>, q: Rho, s: Seq<(usize, u64)>, i: int)
    requires 0 <= i < s.len(),
    ensures lsum(ns, q, s) == lsum(ns, q, s.remove(i)) + s[i].1 * val(ns, q, s[i].0),
{
    assert(s.remove(i).insert(i, s[i]) =~= s);
    lemma_lsum_insert(ns, q, s.remove(i), i, s[i]);
}

/// The first of the sum is taken off together with another one.
fn less1(a: &mut Arena, fs: &Vec<Fact>, l: &mut Lin) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, fs@), lin_in(old(a).ns@, *old(l)), old(l).ts@.len() > 0,
    ensures
        final(a).wf(), final(a).ns@ == old(a).ns@,
        r ==> lin_in(old(a).ns@, *final(l)) && final(l).k == old(l).k && final(l).ts@.len() < old(l).ts@.len() && forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> cg(lval(old(a).ns@, q, *old(l)), lval(old(a).ns@, q, *final(l))),
{
    let ghost (ns, l0, s) = (a.ns@, *l, l.ts@);
    let x = l.ts[0];
    let mut i: usize = 1;
    while i < l.ts.len()
        invariant 1 <= i <= l.ts@.len(), a.wf(), a.ns@ == ns, ns == old(a).ns@, l0 == *old(l), facts_in(ns, fs@), lin_in(ns, *l), *l == l0, s == l.ts@, x == s[0],
        decreases l.ts@.len() - i,
    {
        let y = l.ts[i];
        proof { assert(l.ts@[0].0 < ns.len() && l.ts@[i as int].0 < ns.len()); }
        let one = off1(a, fs, x, y);
        let two = if one { false } else { off1(a, fs, y, x) };
        if one || two {
            l.ts.remove(i);
            l.ts.remove(0);
            proof {
                let s1 = s.remove(i as int);
                assert(l.ts@ == s1.remove(0) && s1[0] == x);
                assert forall|k: int| 0 <= k < l.ts@.len() implies (#[trigger] l.ts@[k]).0 < ns.len() by { assert(l.ts@[k] == s[if k + 1 < i { k + 1 } else { k + 2 }]); }
                assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs@) implies cg(lval(ns, q, l0), lval(ns, q, *l)) by {
                    lemma_lsum_less(ns, q, s, i as int);
                    lemma_lsum_less(ns, q, s1, 0);
                    lemma_cg_add(lval(ns, q, *l), lval(ns, q, *l), x.1 * val(ns, q, x.0) + y.1 * val(ns, q, y.0), 0);
                }
            }
            return true;
        }
        i += 1;
    }
    false
}

/// The facts make `x` and `y` the same as sums of multiples of powers of two. The arena is left as it was.
pub fn pows(a: &mut Arena, fs: &Vec<Fact>, x: usize, y: usize) -> (r: bool)
    requires old(a).wf(), old(a).has(x), old(a).has(y), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> same(old(a).ns@, fs@, x, y),
{
    let mut l = diff(a, x, y);
    if l.k != 0 || l.ts.len() > 8 || l.ts.len() % 2 != 0 { return false; }
    let ghost (ns, l0) = (a.ns@, l);
    while l.ts.len() > 0
        invariant a.wf(), a.ns@ == ns, ns == old(a).ns@, facts_in(ns, fs@), lin_in(ns, l), l.k == 0, forall|q: Rho| #[trigger] facts_ok(ns, q, fs@) ==> cg(lval(ns, q, l0), lval(ns, q, l)),
        decreases l.ts@.len(),
    {
        let ghost l1 = l;
        if !less1(a, fs, &mut l) { return false; }
        proof { assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs@) implies cg(lval(ns, q, l0), lval(ns, q, l)) by { assert(cg(lval(ns, q, l1), lval(ns, q, l))); } }
    }
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs@) implies val(ns, q, x) == val(ns, q, y) by {
            assert(lval(ns, q, l) == 0);
            assert(cg(lval(ns, q, l0), val(ns, q, x) - val(ns, q, y)));
            lemma_cg_wrap(val(ns, q, x) - val(ns, q, y));
            vstd::arithmetic::div_mod::lemma_small_mod(0, md() as nat);
            assert(wrap(val(ns, q, x) - val(ns, q, y)) == 0);
            lemma_zero(val(ns, q, x), val(ns, q, y));
        }
    }
    true
}

proof fn lemma_rem(x: u64, k: u64, j: nat)
    requires j < 64, k == pow2(j),
    ensures op_val(Op::Sub, x, op_val(Op::Mul, k, op_val(Op::Div, x, k))) == op_val(Op::And, x, op_val(Op::Add, k, u64::MAX)),
{
    vstd::arithmetic::power2::lemma_pow2_pos(j);
    vstd::bits::lemma_u64_low_bits_mask_is_mod(x, j);
    vstd::bits::lemma_low_bits_mask_values();
    assert(vstd::bits::low_bits_mask(j) == k - 1);
    assert(op_val(Op::Add, k, u64::MAX) == k - 1);
    let d = x as int / k as int;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int, k as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(x as int, k as int);
    assert(0 <= d <= x) by (nonlinear_arith) requires d == x as int / k as int, k > 0, x >= 0;
    assert(k * d >= 0) by (nonlinear_arith) requires k > 0, d >= 0;
    vstd::arithmetic::div_mod::lemma_small_mod((k * d) as nat, 0x1_0000_0000_0000_0000);
    vstd::arithmetic::div_mod::lemma_small_mod((x - k * d) as nat, 0x1_0000_0000_0000_0000);
}

/// `x - k * (x / k)`, how MIR's remainder is written, is `x & (k - 1)` for a `k` that is 1 shifted.
pub fn r_rem(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Sub) { return None; }
    let (u, v) = match a.ns[y] { Node::Bin(Op::Mul, u, v) => (u, v), _ => return None };
    proof { lemma_node_bin(*a, y, Op::Mul, u, v); }
    let turned = matches!(a.ns[u], Node::Bin(Op::Div, _, _));
    let (k, d) = if turned { (v, u) } else { (u, v) };
    let (z, w) = match a.ns[d] { Node::Bin(Op::Div, z, w) => (z, w), _ => return None };
    proof { lemma_node_bin(*a, d, Op::Div, z, w); }
    if z != x || w != k { return None; }
    let (c, e) = power(a, k)?;
    if c != 1 { return None; }
    proof {
        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Rm(x, k)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
            let (vx, vk, vd, j) = (val(a.ns@, q, x), val(a.ns@, q, k), val(a.ns@, q, d), (val(a.ns@, q, e) % 64) as nat);
            crate::tv_bits::lemma_pow2_u64(j);
            assert(1 * pow2(j) == pow2(j));
            vstd::arithmetic::div_mod::lemma_small_mod(pow2(j), 0x1_0000_0000_0000_0000);
            assert(vk == pow2(j));
            assert(op_val(Op::Mul, vk, vd) == op_val(Op::Mul, vd, vk)) by { assert(vk * vd == vd * vk) by (nonlinear_arith); }
            lemma_rem(vx, vk, j);
        }
    }
    Some(Rw::Rm(x, k))
}

proof fn lemma_shift(k: u64, v: u64, w: u64, d: u64, m: u64)
    requires d < 64, v % 64 == w % 64 + d, m == wrap(k * pow2(d as nat)),
    ensures wrap(k * pow2((v % 64) as nat)) == op_val(Op::Mul, op_val(Op::Shl, 1, w & 63), m),
{
    let j = (w % 64) as nat;
    let (p, s) = (pow2(j) as int, pow2(d as nat) as int);
    assert((w & 63) % 64 == w % 64) by (bit_vector);
    vstd::arithmetic::power2::lemma_pow2_adds(j, d as nat);
    assert(1 * pow2(j) == p);
    lemma_cg_wrap(p);
    lemma_cg_wrap(k * s);
    lemma_cg_mul(wrap(p) as int, p, m as int, k * s);
    assert(p * (k * s) == k * (p * s)) by (nonlinear_arith);
    assert(k * pow2((v % 64) as nat) == k * (p * s));
}

/// A shift of a constant as a multiple of a power whose count is no sum with a small constant, where the facts say that such a one wraps nowhere: `2 << b` and `1 << (b + 1)` are one term.
#[verifier::spinoff_prover]
pub fn shift(a: &mut Arena, fs: &Vec<Fact>, t: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(t), facts_in(old(a).ns@, fs@),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, t),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let (k, e) = match power(a, t) { Some(x) => x, None => return sum_of(a, fs, t) };
    let p = crate::tv_simp::low_in(a, fs, 1, e);
    let ghost a1 = *a;
    proof { lemma_facts_ext(a0, a1, fs@); assert(node_ok(a.ns@[p as int], p as int)); }
    let z = match a.ns[p] { Node::Low(1, z) => z, _ => p };
    proof {
        assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies #[trigger] val(a1.ns@, q, z) % 64 == val(a0.ns@, q, e) % 64 by {
            assert(val(a1.ns@, q, p) == val(a0.ns@, q, e) as nat % 0x100);
            lemma_to64(val(a1.ns@, q, z) as int, val(a0.ns@, q, e) as int);
        }
        assert(node_ok(a.ns@[z as int], z as int));
    }
    let (y, d) = match a.ns[z] { Node::Bin(Op::Add, y, w) => match as_const(a, w) { Some(d) => if d < 64 { proof { lemma_node_bin(a1, z, Op::Add, y, w); lemma_node_const(a1, w, d); } (y, d) } else { (z, 0) }, None => (z, 0) }, _ => (z, 0) };
    let (y, d) = if d > 0 && below(a, fs, y, d) { (y, d) } else { (z, 0) };
    let m = crate::tv_bits::shl_x(k, d);
    let one = konst(a, 1);
    let ghost a2 = *a;
    let c = bin_c(a, Op::And, y, 63, 8);
    let ghost a3 = *a;
    proof { lemma_ext(a1, a2); lemma_ext(a2, a3); lemma_ext_trans(a1, a2, a3); lemma_ext_trans(a0, a1, a3); }
    let s = intern(a, Node::Bin(Op::Shl, one, c));
    let ghost a4 = *a;
    proof { lemma_node_bin(a4, s, Op::Shl, one, c); lemma_ext_trans(a0, a3, a4); }
    let r = bin_c(a, Op::Mul, s, m, 8);
    proof {
        lemma_ext_trans(a0, a4, *a);
        assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, t) by {
            assert(facts_ok(a1.ns@, q, fs@));
            let (ve, vz, vy) = (val(a0.ns@, q, e), val(a1.ns@, q, z), val(a1.ns@, q, y));
            lemma_ext_val(a1, a2, q, y);
            lemma_ext_val(a2, a3, q, one);
            lemma_ext_val(a3, a4, q, one);
            lemma_ext_val(a3, a4, q, c);
            assert(vz % 64 == ve % 64);
            assert(ve % 64 == vy % 64 + d) by {
                if d > 0 { let g = vy; assert(vy & 63 < 64 - d); assert(g & 63 == g % 64) by (bit_vector); crate::tv_simp::lemma_mod64(vy + d, 0x100); lemma_to64(vz as int, vy + d); lemma_plus64(vy as int, d as int); }
            }
            lemma_shift(k, ve, vy, d, m);
        }
    }
    r
}

proof fn lemma_apart(r: u64, c: u64, w: u64)
    requires r <= w, w & c == 0, w & add(w, 1) == 0,
    ensures op_val(Op::Or, r, c) == op_val(Op::Add, r, c),
{
    assert(r & c == 0) by (bit_vector) requires r <= w, w & c == 0, w & add(w, 1) == 0;
    assert(r | c == add(r, c) && add(r, c) >= r) by (bit_vector) requires r & c == 0;
    assert(r + c <= u64::MAX) by (bit_vector) requires r & c == 0;
    vstd::arithmetic::div_mod::lemma_small_mod((r + c) as nat, 0x1_0000_0000_0000_0000);
}

/// The least of a few masks that holds all up to `h` and none of the bits of `c`.
fn over(h: u64, c: u64) -> (r: Option<u64>)
    ensures r matches Some(w) ==> h <= w && w & c == 0 && w & add(w, 1) == 0,
{
    proof { assert(15u64 & add(15, 1) == 0 && 255u64 & add(255, 1) == 0 && 0xffffu64 & add(0xffff, 1) == 0) by (bit_vector); }
    let w = if h <= 15 { 15u64 } else if h <= 255 { 255 } else if h <= 0xffff { 0xffff } else { return None };
    if w & c == 0 { Some(w) } else { None }
}

/// `t` as a sum, if it is `x | c` and the facts leave `x` no bit of `c`.
pub fn sum_of(a: &mut Arena, fs: &Vec<Fact>, t: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(t), facts_in(old(a).ns@, fs@),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, t),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let (x, y) = match a.ns[t] { Node::Bin(Op::Or, x, y) => (x, y), _ => return t };
    proof { lemma_node_bin(a0, t, Op::Or, x, y); }
    let c = match as_const(a, y) { Some(c) => c, None => return t };
    proof { lemma_node_const(a0, y, c); }
    let h = crate::tv_term::range(a, fs, x).1;
    match over(h, c) {
        None => t,
        Some(w) => {
            let r = bin_c(a, Op::Add, x, c, 8);
            proof {
                assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, t) by { lemma_apart(val(a0.ns@, q, x), c, w); }
            }
            r
        },
    }
}

proof fn lemma_digit(v: u64, k: u64, c: u64, w: u64)
    requires k > 0, k - 1 <= w, w & c == 0, w & add(w, 1) == 0,
    ensures ({ let r = op_val(Op::Sub, v, op_val(Op::Mul, op_val(Op::Div, v, k), k)); op_val(Op::Or, r, c) == op_val(Op::Add, r, c) }),
{
    let d = v as int / k as int;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(v as int, k as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(v as int, k as int);
    assert(0 <= d <= v) by (nonlinear_arith) requires d == v as int / k as int, k > 0, v >= 0;
    assert(d * k == k * d && d * k >= 0) by (nonlinear_arith) requires k > 0, d >= 0;
    vstd::arithmetic::div_mod::lemma_small_mod((d * k) as nat, 0x1_0000_0000_0000_0000);
    vstd::arithmetic::div_mod::lemma_small_mod((v - d * k) as nat, 0x1_0000_0000_0000_0000);
    let r = op_val(Op::Sub, v, op_val(Op::Mul, op_val(Op::Div, v, k), k));
    assert(r <= w);
    lemma_apart(r, c, w);
}

/// `x % k | c` is a sum where `c` has none of the bits that a remainder has: how LLVM adds the `0` of ASCII to a digit.
pub fn r_digit(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Or) { return None; }
    let c = as_const(a, y)?;
    let (v, t) = match a.ns[x] { Node::Bin(Op::Sub, v, t) => (v, t), _ => return None };
    proof { lemma_node_const(*a, y, c); lemma_node_bin(*a, x, Op::Sub, v, t); }
    let (d, u) = match a.ns[t] { Node::Bin(Op::Mul, d, u) => (d, u), _ => return None };
    proof { lemma_node_bin(*a, t, Op::Mul, d, u); }
    let (z, l) = match a.ns[d] { Node::Bin(Op::Div, z, l) => (z, l), _ => return None };
    proof { lemma_node_bin(*a, d, Op::Div, z, l); }
    let k = as_const(a, u)?;
    proof { lemma_node_const(*a, u, k); }
    if z != v || l != u || k == 0 { return None; }
    let w = over(k - 1, c)?;
    proof {
        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Bc(Op::Add, x, c)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { lemma_digit(val(a.ns@, q, v), k, c, w); }
    }
    Some(Rw::Bc(Op::Add, x, c))
}

} // verus!
