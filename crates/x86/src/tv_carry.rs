//! Sums of several words and their carries (docs/x86/design.md §8.4). Compiled code adds the words of a column in any order, and each order has other
//! carries: `(a + b < b) + (a + b + c < c)` is `(a + c < c) + (a + c + b < b)`. Every carry and borrow is
//! `2^64 * (u < y) == (u - y) + y - u`, `u - y` the wrapped difference, so a sum of them is a sum of words over 2^64 (`scaled`), exactly and not
//! only modulo 2^64; words cancel there, and the carries among those that are left are taken for their words again (`zero`). A word that is
//! itself a sum is taken apart if that sum does not wrap (`nov`), which `bnd` finds: `2^64 * mulh(x, y)` is `x * y` less its low word, so a
//! high word has room for the carries out of its low word. Two sums cancel only as one term, so each has a representative (`find`): the
//! first term seen that it is proved equal to, tried only if both have the same values under a few valuations.
use crate::tv_canon::CM;
#[cfg(verus_keep_ghost)]
use crate::tv_canon::{lemma_same_ext, same_ok};
use crate::tv_lin::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use vstd::prelude::*;

verus! {

/// `k + c0 * t0 + ..` over the integers.
pub struct Wd { pub ts: Vec<(usize, i64)>, pub k: i128 }

pub open spec fn isum(ns: Seq<Node>, q: Rho, s: Seq<(usize, i64)>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { isum(ns, q, s.drop_last()) + s.last().1 * val(ns, q, s.last().0) }
}

pub open spec fn iv(ns: Seq<Node>, q: Rho, w: Wd) -> int { w.k + isum(ns, q, w.ts@) }

pub open spec fn w_in(ns: Seq<Node>, w: Wd) -> bool { forall|i: int| 0 <= i < w.ts@.len() ==> (#[trigger] w.ts@[i]).0 < ns.len() }

/// The sum `t` over the integers.
pub open spec fn psum(ns: Seq<Node>, q: Rho, t: usize) -> int
    decreases t,
{
    match ns[t as int] {
        Node::Bin(Op::Add, x, y) => if t < ns.len() && x < t && y < t { psum(ns, q, x) + psum(ns, q, y) } else { val(ns, q, t) as int },
        _ => val(ns, q, t) as int,
    }
}

/// What is known already: `nv`, terms whose sum does not wrap; `nm`, terms and their form.
/// `sg` with `ix`, and `hb`, which nothing is claimed of: values of the terms, and the representatives by their hash.
pub struct Mm { pub nv: Vec<(usize, bool)>, pub nm: Vec<(usize, usize)>, pub sg: Vec<[u64; LANES]>, pub ix: Vec<usize>, pub hb: Vec<(u64, usize)> }

pub open spec fn nv_ok(ns: Seq<Node>, c: Seq<(usize, bool)>) -> bool {
    &&& c.len() == CM
    &&& forall|k: int| 0 <= k < c.len() && (#[trigger] c[k]).1 ==> c[k].0 < ns.len() && forall|q: Rho| #[trigger] psum(ns, q, c[k].0) == val(ns, q, c[k].0)
}

pub open spec fn mm_ok(ns: Seq<Node>, m: Mm) -> bool { nv_ok(ns, m.nv@) && same_ok(ns, m.nm@) }

proof fn lemma_isum_ext(a: Arena, b: Arena, q: Rho, s: Seq<(usize, i64)>)
    requires ext(a, b), forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).0 < a.ns@.len(),
    ensures isum(b.ns@, q, s) == isum(a.ns@, q, s),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(s[s.len() - 1].0 < a.ns@.len());
        assert forall|i: int| 0 <= i < s.len() - 1 implies (#[trigger] s.drop_last()[i]).0 < a.ns@.len() by { assert(s[i].0 < a.ns@.len()); }
        lemma_isum_ext(a, b, q, s.drop_last());
        lemma_ext_val(a, b, q, s.last().0);
    }
}

proof fn lemma_w_ext(a: Arena, b: Arena, w: Wd)
    requires ext(a, b), w_in(a.ns@, w),
    ensures w_in(b.ns@, w), forall|q: Rho| #[trigger] iv(b.ns@, q, w) == iv(a.ns@, q, w),
{
    assert forall|i: int| 0 <= i < w.ts@.len() implies (#[trigger] w.ts@[i]).0 < b.ns@.len() by { assert(w.ts@[i].0 < a.ns@.len()); }
    assert forall|q: Rho| #[trigger] iv(b.ns@, q, w) == iv(a.ns@, q, w) by { lemma_isum_ext(a, b, q, w.ts@); }
}

proof fn lemma_psum_ext(a: Arena, b: Arena, q: Rho, t: usize)
    requires ext(a, b), a.has(t),
    ensures psum(b.ns@, q, t) == psum(a.ns@, q, t),
    decreases t,
{
    assert(a.ns@[t as int] == b.ns@[t as int]);
    lemma_ext_val(a, b, q, t);
    match a.ns@[t as int] { Node::Bin(Op::Add, x, y) => if x < t && y < t { lemma_psum_ext(a, b, q, x); lemma_psum_ext(a, b, q, y); }, _ => {} }
}

pub proof fn lemma_mm_ext(a: Arena, b: Arena, m: Mm)
    requires ext(a, b), mm_ok(a.ns@, m),
    ensures mm_ok(b.ns@, m),
{
    lemma_same_ext(a, b, m.nm@);
    let c = m.nv@;
    assert forall|k: int| 0 <= k < c.len() && (#[trigger] c[k]).1 implies c[k].0 < b.ns@.len() && forall|q: Rho| #[trigger] psum(b.ns@, q, c[k].0) == val(b.ns@, q, c[k].0) by {
        assert forall|q: Rho| #[trigger] psum(b.ns@, q, c[k].0) == val(b.ns@, q, c[k].0) by {
            lemma_psum_ext(a, b, q, c[k].0);
            lemma_ext_val(a, b, q, c[k].0);
            assert(psum(a.ns@, q, c[k].0) == val(a.ns@, q, c[k].0));
        }
    }
}

/// `psum` is the value but for the wraps.
proof fn lemma_psum(a: Arena, q: Rho, t: usize)
    requires a.wf(), a.has(t),
    ensures psum(a.ns@, q, t) >= 0, cg(psum(a.ns@, q, t), val(a.ns@, q, t) as int),
    decreases t,
{
    match a.ns@[t as int] {
        Node::Bin(Op::Add, x, y) => {
            lemma_node_bin(a, t, Op::Add, x, y);
            lemma_psum(a, q, x);
            lemma_psum(a, q, y);
            let (v, w) = (val(a.ns@, q, x), val(a.ns@, q, y));
            assert(val(a.ns@, q, t) == op_val(Op::Add, v, w));
            lemma_cg_add(psum(a.ns@, q, x), v as int, psum(a.ns@, q, y), w as int);
            lemma_cg_wrap(v + w);
        },
        _ => {},
    }
}

/// The carry and the borrow, exactly.
proof fn lemma_lt(u: u64, y: u64)
    ensures md() * b2u(u < y) == wrap(u - y) + y - u,
{
    let d = u - y;
    if d >= 0 { vstd::arithmetic::div_mod::lemma_small_mod(d as nat, md() as nat); } else {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(d, md());
        vstd::arithmetic::div_mod::lemma_small_mod((d + md()) as nat, md() as nat);
    }
}

proof fn lemma_isum_insert(ns: Seq<Node>, q: Rho, s: Seq<(usize, i64)>, i: int, x: (usize, i64))
    requires 0 <= i <= s.len(),
    ensures isum(ns, q, s.insert(i, x)) == isum(ns, q, s) + x.1 * val(ns, q, x.0),
    decreases s.len(),
{
    let t = s.insert(i, x);
    if i == s.len() { assert(t.drop_last() =~= s); } else {
        assert(t.drop_last() =~= s.drop_last().insert(i, x));
        assert(t.last() == s.last());
        lemma_isum_insert(ns, q, s.drop_last(), i, x);
    }
}

/// `w` is worth `c * t` more than `w0`.
pub open spec fn plus(ns: Seq<Node>, w0: Wd, w: Wd, c: int, t: usize) -> bool { forall|q: Rho| #[trigger] iv(ns, q, w) == iv(ns, q, w0) + c * val(ns, q, t) }

/// Adds `c * t` for a term taken whole; false if a coefficient has no room.
fn put(a: &Arena, w: &mut Wd, t: usize, c: i64) -> (o: bool)
    requires a.wf(), a.has(t), w_in(a.ns@, *old(w)),
    ensures w_in(a.ns@, *final(w)), o ==> plus(a.ns@, *old(w), *final(w), c as int, t),
{
    let ghost s0 = w.ts@;
    let mut i: usize = 0;
    while i < w.ts.len() && w.ts[i].0 < t
        invariant i <= w.ts@.len(), w.ts@ == s0,
        decreases w.ts@.len() - i,
    {
        i += 1;
    }
    if i < w.ts.len() && w.ts[i].0 == t {
        let ghost u = s0.remove(i as int);
        let d = w.ts[i].1;
        let e = match d.checked_add(c) { Some(e) => e, None => return false };
        w.ts.remove(i);
        proof {
            assert(u.insert(i as int, (t, d)) =~= s0);
            assert forall|j: int| 0 <= j < u.len() implies (#[trigger] u[j]).0 < a.ns@.len() by { assert(u[j] == s0[if j < i { j } else { j + 1 }]); }
        }
        if e != 0 { w.ts.insert(i, (t, e)); }
        proof {
            assert forall|q: Rho| #[trigger] iv(a.ns@, q, *w) == iv(a.ns@, q, *old(w)) + c * val(a.ns@, q, t) by {
                let v = val(a.ns@, q, t) as int;
                lemma_isum_insert(a.ns@, q, u, i as int, (t, d));
                if e != 0 { lemma_isum_insert(a.ns@, q, u, i as int, (t, e)); }
                assert(e * v == d * v + c * v) by (nonlinear_arith) requires e == d + c;
            }
        }
        return true;
    }
    if c != 0 {
        w.ts.insert(i, (t, c));
        proof {
            assert forall|j: int| 0 <= j < w.ts@.len() implies (#[trigger] w.ts@[j]).0 < a.ns@.len() by { if j < i { assert(w.ts@[j] == s0[j]); } else if j > i { assert(w.ts@[j] == s0[j - 1]); } }
        }
    }
    proof {
        assert forall|q: Rho| #[trigger] iv(a.ns@, q, *w) == iv(a.ns@, q, *old(w)) + c * val(a.ns@, q, t) by {
            if c != 0 { lemma_isum_insert(a.ns@, q, s0, i as int, (t, c)); }
        }
    }
    true
}

/// Adds `c * psum(t)`.
fn pieces(a: &Arena, w: &mut Wd, t: usize, c: i64) -> (o: bool)
    requires a.wf(), a.has(t), w_in(a.ns@, *old(w)),
    ensures w_in(a.ns@, *final(w)), o ==> forall|q: Rho| #[trigger] iv(a.ns@, q, *final(w)) == iv(a.ns@, q, *old(w)) + c * psum(a.ns@, q, t),
    decreases t,
{
    hide(val);
    let ghost w0 = *w;
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Bin(Op::Add, x, y) => {
            if !pieces(a, w, x, c) { return false; }
            let ghost w1 = *w;
            let o = pieces(a, w, y, c);
            proof {
                if o {
                    assert forall|q: Rho| #[trigger] iv(a.ns@, q, *w) == iv(a.ns@, q, w0) + c * psum(a.ns@, q, t) by {
                        assert(iv(a.ns@, q, w1) == iv(a.ns@, q, w0) + c * psum(a.ns@, q, x));
                        assert(c * (psum(a.ns@, q, x) + psum(a.ns@, q, y)) == c * psum(a.ns@, q, x) + c * psum(a.ns@, q, y)) by (nonlinear_arith);
                    }
                }
            }
            o
        },
        Node::Const(v) => {
            proof {
                assert(-0x8000_0000_0000_0000 * 0xffff_ffff_ffff_ffff <= c * v <= 0x8000_0000_0000_0000 * 0xffff_ffff_ffff_ffff) by (nonlinear_arith) requires -0x8000_0000_0000_0000 <= c <= 0x8000_0000_0000_0000, 0 <= v <= 0xffff_ffff_ffff_ffff;
                lemma_node_const(*a, t, v);
            }
            let d = c as i128 * v as i128;
            match w.k.checked_add(d) { Some(k) => { w.k = k; true }, None => false }
        },
        _ => {
            let o = put(a, w, t, c);
            proof { if o { assert forall|q: Rho| #[trigger] iv(a.ns@, q, *w) == iv(a.ns@, q, w0) + c * psum(a.ns@, q, t) by { } } }
            o
        },
    }
}

/// The operands of `t` if it is `u < y`.
fn lt_of(a: &Arena, t: usize) -> (r: Option<(usize, usize)>)
    requires a.wf(), a.has(t),
    ensures r matches Some((u, y)) ==> a.has(u) && a.has(y) && forall|q: Rho| #[trigger] val(a.ns@, q, t) == b2u(val(a.ns@, q, u) < val(a.ns@, q, y)),
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] { Node::Bin(Op::Lt, u, y) => { proof { lemma_node_bin(*a, t, Op::Lt, u, y); } Some((u, y)) }, _ => None }
}

/// `w` is worth `2^64 * c * t` more than `w0`.
pub open spec fn plus_md(n0: Seq<Node>, w0: Wd, ns: Seq<Node>, w: Wd, t: usize, c: int) -> bool { forall|q: Rho| #[trigger] iv(ns, q, w) == iv(n0, q, w0) + md() * (c * val(n0, q, t)) }

/// Adds `2^64 * c * t` for `t`, which is `u < y`.
#[verifier::spinoff_prover]
fn scaled(a: &mut Arena, w: &mut Wd, m: &mut Mm, t: usize, u: usize, y: usize, c: i64, fuel: u8) -> (o: bool)
    requires
        c != i64::MIN, old(a).wf(), old(a).has(t), old(a).has(u), old(a).has(y), w_in(old(a).ns@, *old(w)), mm_ok(old(a).ns@, *old(m)),
        forall|q: Rho| #[trigger] val(old(a).ns@, q, t) == b2u(val(old(a).ns@, q, u) < val(old(a).ns@, q, y)),
    ensures final(a).wf(), ext(*old(a), *final(a)), w_in(final(a).ns@, *final(w)), mm_ok(final(a).ns@, *final(m)), o ==> plus_md(old(a).ns@, *old(w), final(a).ns@, *final(w), t, c as int),
    decreases fuel, 6nat,
{
    hide(val);
    hide(w_in);
    hide(mm_ok);
    hide(iv);
    let ghost (a0, w0) = (*a, *w);
    let d0 = bin(a, Op::Sub, u, y, 8);
    let ghost a1 = *a;
    proof { lemma_mm_ext(a0, a1, *m); }
    let d = find(a, m, d0, fuel);
    let ghost b1 = *a;
    proof { lemma_ext_trans(a0, a1, b1); lemma_ext(a0, b1); }
    let y1 = find(a, m, y, fuel);
    let ghost b2 = *a;
    proof { lemma_ext_trans(a0, b1, b2); lemma_ext(a0, b2); lemma_ext(b1, b2); }
    let u1 = find(a, m, u, fuel);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, b2, a2); lemma_w_ext(a0, a2, w0); lemma_ext_trans(b1, b2, a2); lemma_ext(b1, a2); lemma_ext(b2, a2); }
    if !flat(a, w, m, d, c, fuel) { proof { lemma_ext_trans(a0, a2, *a); } return false; }
    let ghost (a3, w3) = (*a, *w);
    proof { lemma_ext_trans(a0, a2, a3); }
    if !flat(a, w, m, y1, c, fuel) { proof { lemma_ext_trans(a0, a3, *a); } return false; }
    let ghost (a4, w4) = (*a, *w);
    proof { lemma_ext_trans(a0, a3, a4); }
    let o = flat(a, w, m, u1, -c, fuel);
    proof {
        lemma_ext_trans(a0, a4, *a);
        if o {
            assert forall|q: Rho| #[trigger] iv(a.ns@, q, *w) == iv(a0.ns@, q, w0) + md() * (c * val(a0.ns@, q, t)) by {
                let (vu, vy) = (val(a0.ns@, q, u), val(a0.ns@, q, y));
                lemma_lt(vu, vy);
                lemma_ext_val(a2, a3, q, y1);
                lemma_ext_trans(a2, a3, a4);
                lemma_ext_val(a2, a4, q, u1);
                assert(val(b2.ns@, q, y1) == val(b1.ns@, q, y) && val(a2.ns@, q, u1) == val(b2.ns@, q, u));
                assert(val(b1.ns@, q, y) == vy && val(b2.ns@, q, u) == vu);
                assert(val(b1.ns@, q, d) == val(a1.ns@, q, d0));
                assert(val(a1.ns@, q, d0) == op_val(Op::Sub, vu, vy));
                assert(val(a2.ns@, q, d) == wrap(vu - vy));
                let (x, z) = (wrap(vu - vy) as int, b2u(vu < vy) as int);
                assert(md() * (c * z) == c * x + c * vy + (-c) * vu) by (nonlinear_arith) requires md() * z == x + vy - vu;
                assert(iv(a2.ns@, q, w0) == iv(a0.ns@, q, w0));
                assert(iv(a3.ns@, q, w3) == iv(a2.ns@, q, w0) + c * val(a2.ns@, q, d));
                assert(iv(a4.ns@, q, w4) == iv(a3.ns@, q, w3) + c * val(a3.ns@, q, y1));
                assert(iv(a.ns@, q, *w) == iv(a4.ns@, q, w4) + (-c) * val(a4.ns@, q, u1));
            }
        }
    }
    o
}

/// Adds `c * t`, in pieces if `t` is a sum that does not wrap.
fn flat(a: &mut Arena, w: &mut Wd, m: &mut Mm, t: usize, c: i64, fuel: u8) -> (o: bool)
    requires old(a).wf(), old(a).has(t), w_in(old(a).ns@, *old(w)), mm_ok(old(a).ns@, *old(m)),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), w_in(final(a).ns@, *final(w)), mm_ok(final(a).ns@, *final(m)),
        o ==> forall|q: Rho| #[trigger] iv(final(a).ns@, q, *final(w)) == iv(old(a).ns@, q, *old(w)) + c * val(old(a).ns@, q, t),
    decreases fuel, 5nat,
{
    hide(val);
    hide(iv);
    hide(mm_ok);
    let ghost (a0, w0) = (*a, *w);
    let n = nov(a, m, t, fuel);
    proof { lemma_w_ext(a0, *a, w0); }
    let o = if n { pieces(a, w, t, c) } else { put(a, w, t, c) };
    proof {
        if o {
            assert forall|q: Rho| #[trigger] iv(a.ns@, q, *w) == iv(a0.ns@, q, w0) + c * val(a0.ns@, q, t) by {
                lemma_ext_val(a0, *a, q, t);
                assert(iv(a.ns@, q, w0) == iv(a0.ns@, q, w0));
                if n { assert(psum(a.ns@, q, t) == val(a.ns@, q, t)); }
            }
        }
    }
    o
}

/// Whether the sum `t` does not wrap.
#[verifier::spinoff_prover]
fn nov(a: &mut Arena, m: &mut Mm, t: usize, fuel: u8) -> (o: bool)
    requires old(a).wf(), old(a).has(t), mm_ok(old(a).ns@, *old(m)),
    ensures final(a).wf(), ext(*old(a), *final(a)), mm_ok(final(a).ns@, *final(m)), o ==> forall|q: Rho| #[trigger] psum(final(a).ns@, q, t) == val(final(a).ns@, q, t),
    decreases fuel, 4nat,
{
    hide(val);
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    if matches!(a.ns[t], Node::Const(_)) { return true; }
    if !matches!(a.ns[t], Node::Bin(Op::Add, _, _)) { return false; }
    let e = m.nv[t % CM];
    if e.0 == t { return e.1; }
    let mut w = Wd { ts: Vec::new(), k: 0 };
    let ghost w0 = w;
    if !pieces(a, &mut w, t, 1) { return false; }
    let ghost w1 = w;
    let o = match bnd(a, m, &w, fuel) { Some(b) => b <= u64::MAX as u128, None => false };
    proof {
        if o {
            assert forall|q: Rho| #[trigger] psum(a.ns@, q, t) == val(a.ns@, q, t) by {
                assert(iv(a0.ns@, q, w1) == iv(a0.ns@, q, w0) + 1 * psum(a0.ns@, q, t));
                assert(iv(a0.ns@, q, w0) == 0);
                lemma_psum_ext(a0, *a, q, t);
                lemma_psum(*a, q, t);
                let p = psum(a.ns@, q, t);
                assert(p <= u64::MAX);
                vstd::arithmetic::div_mod::lemma_small_mod(p as nat, md() as nat);
                vstd::arithmetic::div_mod::lemma_small_mod(val(a.ns@, q, t) as nat, md() as nat);
            }
        }
    }
    let ghost c0 = m.nv@;
    m.nv.set(t % CM, (t, o));
    proof {
        let c = m.nv@;
        assert forall|k: int| 0 <= k < c.len() && (#[trigger] c[k]).1 implies c[k].0 < a.ns@.len() && forall|q: Rho| #[trigger] psum(a.ns@, q, c[k].0) == val(a.ns@, q, c[k].0) by {
            if k != t as int % CM as int { assert(c[k] == c0[k]); }
        }
    }
    o
}

pub open spec fn below(ns: Seq<Node>, w: Wd, b: int) -> bool { forall|q: Rho| #[trigger] iv(ns, q, w) <= b }

/// The invariant of `bnd`: `2^64 * z` is at most `2^64 * t` and `h` and `n` whole products.
pub open spec fn held(z: int, t: int, h: int, n: int) -> bool { md() * z <= md() * t + h + n * ((md() - 1) * (md() - 1)) }

proof fn lemma_held(z: int, t: int, h: int, n: int, b: int)
    requires held(z, t, h, n), h <= b, n >= 0, b >= 0,
    ensures z <= t + n * (md() - 2) + (b + n) / md(),
{
    let g = md();
    assert((g - 1) * (g - 1) == g * (g - 2) + 1) by (nonlinear_arith);
    assert(n * (g * (g - 2) + 1) == g * (n * (g - 2)) + n) by (nonlinear_arith);
    let e = t + n * (g - 2);
    assert(g * z <= g * e + (b + n)) by (nonlinear_arith) requires g * z <= g * t + b + g * (n * (g - 2)) + n, e == t + n * (g - 2);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(b + n, g);
    let r = (b + n) / g;
    assert(g * z < g * (e + r + 1)) by (nonlinear_arith) requires g * z <= g * e + (b + n), b + n < g * r + g;
    assert(z < e + r + 1) by (nonlinear_arith) requires g * z < g * (e + r + 1), g > 0;
}

/// A term with a coefficient `c > 0` and a bound on its value; or the high word `v` of `x * y`, whose low word is `l`; or a comparison.
proof fn lemma_held_ub(z: int, t: int, h: int, n: int, c: int, v: int, u: int)
    requires held(z, t, h, n), c * v <= u,
    ensures held(z + c * v, t + u, h, n),
{
    let g = md();
    assert(g * (z + c * v) <= g * z + g * u) by (nonlinear_arith) requires c * v <= u, g > 0;
    assert(g * (t + u) == g * t + g * u) by (nonlinear_arith);
}

proof fn lemma_held_mulh(z: int, t: int, h: int, n: int, x: u64, y: u64)
    requires held(z, t, h, n),
    ensures held(z + op_val(Op::Mulh, x, y), t, h - op_val(Op::Mul, x, y), n + 1),
{
    let (g, p) = (md(), x * y);
    let k = (g - 1) * (g - 1);
    assert(0 <= p <= k) by (nonlinear_arith) requires p == x * y, k == (g - 1) * (g - 1), x <= g - 1, y <= g - 1, g > 0;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(p, g);
    let v = p / g;
    assert(0 <= v < g) by (nonlinear_arith) requires p == g * v + p % g, 0 <= p % g < g, 0 <= p <= (g - 1) * (g - 1), g > 1;
    assert(g * (z + v) == g * z + g * v) by (nonlinear_arith);
    assert((n + 1) * k == n * k + k) by (nonlinear_arith);
}

proof fn lemma_held_lt(z: int, t: int, h: int, n: int, v: int)
    requires held(z, t, h, n),
    ensures held(z + v, t, h + md() * v, n),
{
    assert(md() * (z + v) == md() * z + md() * v) by (nonlinear_arith);
}

const LIM: u128 = 0x1_0000_0000_0000_0000_0000_0000;

/// An upper bound of `w`.
#[verifier::spinoff_prover]
fn bnd(a: &mut Arena, m: &mut Mm, w: &Wd, fuel: u8) -> (r: Option<u128>)
    requires old(a).wf(), w_in(old(a).ns@, *w), mm_ok(old(a).ns@, *old(m)),
    ensures final(a).wf(), ext(*old(a), *final(a)), mm_ok(final(a).ns@, *final(m)), r matches Some(b) ==> below(old(a).ns@, *w, b as int),
    decreases fuel, 3nat,
{
    hide(val);
    hide(held);
    hide(mm_ok);
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    if w.k >= LIM as i128 { return None; }
    let mut t: u128 = if w.k < 0 { 0 } else { w.k as u128 };
    let mut h = Wd { ts: Vec::new(), k: 0 };
    let mut n: u64 = 0;
    let mut i: usize = 0;
    let ghost s = w.ts@;
    proof {
        assert forall|q: Rho| held(w.k + #[trigger] isum(a0.ns@, q, s.take(0)), t as int, iv(a.ns@, q, h), 0) by { reveal(held); assert(isum(a0.ns@, q, s.take(0)) == 0 && iv(a.ns@, q, h) == 0); }
    }
    while i < w.ts.len()
        invariant
            a0 == *old(a), i <= s.len(), s == w.ts@, w_in(a0.ns@, *w), a0.wf(), a.wf(), ext(a0, *a), mm_ok(a.ns@, *m), w_in(a.ns@, h), n <= i, t <= LIM,
            forall|q: Rho| held(w.k + #[trigger] isum(a0.ns@, q, s.take(i as int)), t as int, iv(a.ns@, q, h), n as int),
        decreases s.len() - i,
    {
        let (x, c) = w.ts[i];
        let ghost (a1, h1, t1, n1, si) = (*a, h, t, n, s.take(i as int));
        proof {
            assert(s[i as int] == (x, c));
            assert(a0.has(x));
            assert(s.take(i + 1).drop_last() =~= si && s.take(i + 1).last() == (x, c));
            assert forall|q: Rho| #[trigger] isum(a0.ns@, q, s.take(i + 1)) == isum(a0.ns@, q, si) + c * val(a1.ns@, q, x) by { lemma_ext_val(a0, a1, q, x); }
        }
        let p = if fuel > 0 && c == 1 { lt_of(a, x) } else { None };
        if let Some((u, y)) = p {
            if !scaled(a, &mut h, m, x, u, y, 1, fuel - 1) { proof { lemma_ext_trans(a0, a1, *a); } return None; }
            proof {
                lemma_ext_trans(a0, a1, *a);
                assert forall|q: Rho| held(w.k + #[trigger] isum(a0.ns@, q, s.take(i + 1)), t as int, iv(a.ns@, q, h), n as int) by {
                    let z = isum(a0.ns@, q, si);
                    assert(iv(a.ns@, q, h) == iv(a1.ns@, q, h1) + md() * (1 * val(a1.ns@, q, x)));
                    lemma_held_lt(w.k + z, t as int, iv(a1.ns@, q, h1), n as int, val(a1.ns@, q, x) as int);
                }
            }
            i += 1;
            continue;
        }
        proof { assert(node_ok(a.ns@[x as int], x as int)); }
        let p = match a.ns[x] { Node::Bin(Op::Mulh, u, y) => if fuel > 0 && c == 1 { Some((u, y)) } else { None }, _ => None };
        if let Some((u, y)) = p {
            proof { lemma_node_bin(a1, x, Op::Mulh, u, y); }
            let l = bin(a, Op::Mul, u, y, 8);
            let ghost a2 = *a;
            proof { lemma_ext_trans(a0, a1, a2); lemma_w_ext(a1, a2, h1); lemma_mm_ext(a1, a2, *m); }
            if !put(a, &mut h, l, -1) { return None; }
            n += 1;
            proof {
                assert forall|q: Rho| held(w.k + #[trigger] isum(a0.ns@, q, s.take(i + 1)), t as int, iv(a.ns@, q, h), n as int) by {
                    let z = isum(a0.ns@, q, si);
                    assert(iv(a2.ns@, q, h) == iv(a2.ns@, q, h1) + (-1) * val(a2.ns@, q, l));
                    assert(iv(a2.ns@, q, h1) == iv(a1.ns@, q, h1));
                    assert(val(a1.ns@, q, x) == op_val(Op::Mulh, val(a1.ns@, q, u), val(a1.ns@, q, y)));
                    lemma_held_mulh(w.k + z, t as int, iv(a1.ns@, q, h1), n1 as int, val(a1.ns@, q, u), val(a1.ns@, q, y));
                }
            }
            i += 1;
            continue;
        }
        if c > 0xffff_ffff { return None; }
        let b = ub(a, x, 8);
        let e = if c <= 0 { 0u128 } else { proof { assert(c * b <= 0xffff_ffff * u64::MAX) by (nonlinear_arith) requires 0 <= c <= 0xffff_ffff, 0 <= b <= u64::MAX; } c as u128 * b as u128 };
        if t + e > LIM { return None; }
        t = t + e;
        proof {
            assert forall|q: Rho| held(w.k + #[trigger] isum(a0.ns@, q, s.take(i + 1)), t as int, iv(a.ns@, q, h), n as int) by {
                let (z, v) = (isum(a0.ns@, q, si), val(a1.ns@, q, x) as int);
                assert(v <= b);
                assert(c * v <= e) by (nonlinear_arith) requires 0 <= v <= b, c <= 0 ==> e == 0, c > 0 ==> e == c * b;
                lemma_held_ub(w.k + z, t1 as int, iv(a.ns@, q, h), n as int, c as int, v, e as int);
            }
        }
        i += 1;
    }
    proof { assert(s.take(i as int) =~= s); }
    if n > 0xffff_ffff { return None; }
    let b = if h.ts.len() == 0 && h.k <= 0 {
        proof { assert forall|q: Rho| #[trigger] iv(a.ns@, q, h) <= 0 by { } }
        0
    } else if fuel == 0 { return None } else {
        let ghost a1 = *a;
        let b = match bnd(a, m, &h, fuel - 1) { Some(b) => b, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
        proof { lemma_ext_trans(a0, a1, *a); lemma_w_ext(a1, *a, h); }
        b
    };
    if b > LIM { return None; }
    let r = t + n as u128 * 0xffff_ffff_ffff_fffe + (b + n as u128) / 0x1_0000_0000_0000_0000;
    proof {
        assert forall|q: Rho| #[trigger] iv(a0.ns@, q, *w) <= r by {
            assert(isum(a0.ns@, q, s.take(i as int)) == isum(a0.ns@, q, s));
            lemma_held(iv(a0.ns@, q, *w), t as int, iv(a.ns@, q, h), n as int, b as int);
        }
    }
    Some(r)
}

/// The representative of `t`: of all terms seen that are proved equal to it, the first.
#[verifier::spinoff_prover]
fn find(a: &mut Arena, m: &mut Mm, t: usize, fuel: u8) -> (r: usize)
    requires old(a).wf(), old(a).has(t), mm_ok(old(a).ns@, *old(m)),
    ensures grew(*old(a), *final(a), r), mm_ok(final(a).ns@, *final(m)), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, t),
    decreases fuel, 2nat,
{
    hide(val);
    hide(mm_ok);
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    if !matches!(a.ns[t], Node::Bin(Op::Add | Op::Sub | Op::Lt, _, _)) { return t; }
    if let Some(r) = seen(a, m, t) { return r; }
    let x = as_sum(a, t);
    let ghost a1 = *a;
    proof { lemma_mm_ext(a0, a1, *m); lemma_ext(a0, a1); }
    if let Some(r) = seen(a, m, x) { note(a, m, t, r); return r; }
    let ghost m0 = *m;
    let h = hash_of(a, &mut m.ix, &mut m.sg, x);
    proof { assert(mm_ok(a.ns@, *m)) by { reveal(mm_ok); assert(mm_ok(a.ns@, m0)); } }
    let mut k: usize = 0;
    let mut tries: u8 = 0;
    while k < m.hb.len() && tries < 6
        invariant
            a0 == *old(a), a0.has(t), ext(a0, a1), a1.wf(), a.wf(), ext(a1, *a), a1.has(x), mm_ok(a.ns@, *m), forall|q: Rho| #[trigger] val(a1.ns@, q, x) == val(a0.ns@, q, t),
        decreases 6 - tries, m.hb@.len() - k,
    {
        let (g, c) = m.hb[k];
        k += 1;
        if g == h && c != x && c < a.ns.len() {
            let ghost a2 = *a;
            tries += 1;
            if same(a, m, x, c, fuel) {
                proof {
                    lemma_ext_trans(a1, a2, *a);
                    lemma_ext(a1, a2);
                    lemma_ext(a2, *a);
                    lemma_ext(a1, *a);
                    lemma_ext_trans(a0, a1, *a);
                    lemma_ext(a0, *a);
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, c) == val(a0.ns@, q, t) by {
                        assert(val(a1.ns@, q, x) == val(a0.ns@, q, t));
                        assert(val(a2.ns@, q, x) == val(a1.ns@, q, x));
                        assert(val(a2.ns@, q, c) == val(a2.ns@, q, x));
                    }
                }
                note(a, m, x, c);
                note(a, m, t, c);
                return c;
            }
            proof { lemma_ext_trans(a1, a2, *a); }
        }
    }
    proof { lemma_ext(a1, *a); lemma_ext_trans(a0, a1, *a); lemma_ext(a0, *a); }
    push(m, h, x, Ghost(a.ns@));
    note(a, m, x, x);
    note(a, m, t, x);
    x
}

fn push(m: &mut Mm, h: u64, x: usize, Ghost(ns): Ghost<Seq<Node>>)
    requires mm_ok(ns, *old(m)),
    ensures mm_ok(ns, *final(m)),
{
    m.hb.push((h, x));
}

/// The representative, if it is known.
fn seen(a: &Arena, m: &Mm, t: usize) -> (r: Option<usize>)
    requires a.wf(), a.has(t), mm_ok(a.ns@, *m),
    ensures r matches Some(r) ==> a.has(r) && forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a.ns@, q, t),
{
    let e = m.nm[t % CM];
    if e.0 == t && t != usize::MAX { Some(e.1) } else { None }
}

fn note(a: &Arena, m: &mut Mm, t: usize, r: usize)
    requires a.wf(), a.has(t), a.has(r), mm_ok(a.ns@, *old(m)), forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a.ns@, q, t),
    ensures mm_ok(a.ns@, *final(m)),
{
    let ghost c0 = m.nm@;
    m.nm.set(t % CM, (t, r));
    proof {
        let c = m.nm@;
        assert forall|k: int| 0 <= k < c.len() && (#[trigger] c[k]).0 != usize::MAX implies c[k].0 < a.ns@.len() && c[k].1 < a.ns@.len()
            && forall|q: Rho| #[trigger] val(a.ns@, q, c[k].1) == val(a.ns@, q, c[k].0) by {
            if k != t as int % CM as int { assert(c[k] == c0[k]); }
        }
    }
}

/// Lanes of values under which terms are compared before `same` tries to prove them equal.
pub const LANES: usize = 32;

/// A word that looks random, or in the later lanes often close to 0 or to the largest, so that carries differ.
fn mixed(x: u64, l: u64) -> u64 {
    let h = (x ^ l.wrapping_mul(0x9e37_79b9_7f4a_7c15)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let h = (h ^ (h >> 31)).wrapping_mul(0x94d0_49bb_1331_11eb);
    let h = h ^ (h >> 29);
    if l >= 20 && h % 4 == 0 { u64::MAX ^ (h >> 61) } else if l >= 20 && h % 4 == 1 { h >> 61 } else { h }
}

fn cut_to(n: u8, x: u64) -> u64 { if n == 1 { x & 0xff } else if n == 2 { x & 0xffff } else if n == 4 { x & 0xffff_ffff } else { x } }

/// The values of the term `i` in each lane. `sg` has those worked out so far and `ix`, by the term, where in `sg` they are, plus 1: only what is asked for is worked out, for an arena may
/// have far more terms than a comparison is of. Deeper than `fuel` a term counts as 0. A guide for `find`, with nothing to prove.
fn lanes(a: &Arena, ix: &mut Vec<usize>, sg: &mut Vec<[u64; LANES]>, i: usize, fuel: u16) -> [u64; LANES]
    decreases fuel,
{
    let mut v = [0u64; LANES];
    if i >= a.ns.len() || fuel == 0 { return v; }
    while ix.len() <= i
        decreases i + 1 - ix@.len(),
    { ix.push(0); }
    let k = ix[i];
    if k > 0 && k <= sg.len() { return sg[k - 1]; }
    let (y, z) = match a.ns[i] {
        Node::Bin(_, y, z) => (lanes(a, ix, sg, y, fuel - 1), lanes(a, ix, sg, z, fuel - 1)),
        Node::Low(_, y) | Node::Load(_, y) | Node::Can(_, y, _) | Node::Live(y, _) => (lanes(a, ix, sg, y, fuel - 1), v),
        _ => (v, v),
    };
    let mut l: usize = 0;
    while l < LANES
        invariant i < a.ns@.len(),
        decreases LANES - l,
    {
        let w = match a.ns[i] {
            Node::Var(k) => mixed(k as u64, l as u64),
            Node::Const(c) => c,
            Node::Bin(op, _, _) => op_x(op, y[l], z[l]),
            Node::Low(n, _) => cut_to(n, y[l]),
            Node::Load(n, _) => cut_to(n, mixed(y[l] ^ 0x5555, l as u64)),
            Node::Can(_, _, _) => mixed(y[l] ^ 0x3333, l as u64),
            Node::Live(_, _) => mixed(y[l] ^ 0x7777, l as u64),
        };
        v[l] = w;
        l += 1;
    }
    sg.push(v);
    if i < ix.len() { let n = sg.len(); ix.set(i, n); }
    v
}

/// A hash of the values of `x`.
fn hash_of(a: &Arena, ix: &mut Vec<usize>, sg: &mut Vec<[u64; LANES]>, x: usize) -> u64 {
    let v = lanes(a, ix, sg, x, 600);
    let mut h: u64 = 0;
    let mut l: usize = 0;
    while l < LANES
        decreases LANES - l,
    {
        h = (h ^ v[l]).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        h = h ^ (h >> 32);
        l += 1;
    }
    h
}

/// Whether `x` and `y` are equal: whether their difference is 0 once every carry in it is taken for its words, and the carries among those again.
#[verifier::spinoff_prover]
fn same(a: &mut Arena, m: &mut Mm, x: usize, y: usize, fuel: u8) -> (o: bool)
    requires old(a).wf(), old(a).has(x), old(a).has(y), mm_ok(old(a).ns@, *old(m)),
    ensures final(a).wf(), ext(*old(a), *final(a)), mm_ok(final(a).ns@, *final(m)), o ==> forall|q: Rho| #[trigger] val(old(a).ns@, q, y) == val(old(a).ns@, q, x),
    decreases fuel, 1nat,
{
    hide(val);
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let l = diff(a, x, y);
    let w = match signed(a, &l) { Some(w) => w, None => return false };
    let o = zero(a, m, &w, fuel);
    proof {
        if o {
            assert forall|q: Rho| #[trigger] val(a0.ns@, q, y) == val(a0.ns@, q, x) by {
                assert(iv(a0.ns@, q, w) == 0);
                assert(cg(lval(a0.ns@, q, l), val(a0.ns@, q, x) - val(a0.ns@, q, y)));
                lemma_zero(val(a0.ns@, q, x), val(a0.ns@, q, y));
            }
        }
    }
    o
}

/// A signed coefficient as a word.
proof fn lemma_coef(c: i64, neg: bool, e: u64)
    requires e == (if neg { 0u64.wrapping_sub(c as u64) } else { c as u64 }),
    ensures cg(e as int, (if neg { -1int } else { 1 }) * c),
{
    let d = c as u64;
    assert(d == if c >= 0 { c as int } else { c + md() }) by {
        assert(c >= 0 ==> (c as u64) as i64 == c && (c as u64) < 0x8000_0000_0000_0000) by (bit_vector);
        assert(c < 0 ==> (c as u64) == sub(0xffff_ffff_ffff_ffff, (-1 - c) as u64)) by (bit_vector);
    }
    let g: int = if neg { -c as int } else { c as int };
    assert(e == g || e == g + md() || e == g - md());
    vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(g, md());
    vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(g - md(), md());
    assert((if neg { -1int } else { 1 }) * c == g) by (nonlinear_arith) requires g == if neg { -c as int } else { c as int };
}

/// `l` with coefficients between -2^63 and 2^63.
fn signed(a: &Arena, l: &Lin) -> (r: Option<Wd>)
    requires a.wf(), lin_in(a.ns@, *l),
    ensures r matches Some(w) ==> w_in(a.ns@, w) && forall|q: Rho| cg(#[trigger] iv(a.ns@, q, w), lval(a.ns@, q, *l)),
{
    hide(val);
    let mut w = Wd { ts: Vec::new(), k: l.k as i64 as i128 };
    let ghost s = l.ts@;
    proof {
        lemma_coef(l.k as i64, false, (l.k as i64) as u64);
        let k = l.k;
        assert((k as i64) as u64 == k) by (bit_vector);
        assert forall|q: Rho| cg(#[trigger] iv(a.ns@, q, w), l.k + lsum(a.ns@, q, s.take(0))) by { assert(lsum(a.ns@, q, s.take(0)) == 0 && isum(a.ns@, q, w.ts@) == 0); }
    }
    let mut i: usize = 0;
    while i < l.ts.len()
        invariant a.wf(), s == l.ts@, lin_in(a.ns@, *l), w_in(a.ns@, w), i <= s.len(), forall|q: Rho| cg(#[trigger] iv(a.ns@, q, w), l.k + lsum(a.ns@, q, s.take(i as int))),
        decreases s.len() - i,
    {
        let ghost w0 = w;
        let (t, c) = l.ts[i];
        proof { assert(s[i as int] == (t, c) && s[i as int].0 < a.ns@.len()); }
        if !put(a, &mut w, t, c as i64) { return None; }
        proof {
            assert(s.take(i + 1).drop_last() =~= s.take(i as int) && s.take(i + 1).last() == (t, c));
            let d = c as i64;
            assert((c as i64) as u64 == c) by (bit_vector);
            lemma_coef(d, false, d as u64);
            assert forall|q: Rho| cg(#[trigger] iv(a.ns@, q, w), l.k + lsum(a.ns@, q, s.take(i + 1))) by {
                let v = val(a.ns@, q, t) as int;
                assert(iv(a.ns@, q, w) == iv(a.ns@, q, w0) + d * v);
                assert(cg(iv(a.ns@, q, w0), l.k + lsum(a.ns@, q, s.take(i as int))));
                lemma_cg_mul(d as int, c as int, v, v);
                lemma_cg_add(iv(a.ns@, q, w0), l.k + lsum(a.ns@, q, s.take(i as int)), d * v, c * v);
            }
        }
        i += 1;
    }
    proof { assert(s.take(i as int) =~= s); }
    Some(w)
}

/// Whether `w` is 0.
#[verifier::spinoff_prover]
fn zero(a: &mut Arena, m: &mut Mm, w: &Wd, fuel: u8) -> (o: bool)
    requires old(a).wf(), w_in(old(a).ns@, *w), mm_ok(old(a).ns@, *old(m)),
    ensures final(a).wf(), ext(*old(a), *final(a)), mm_ok(final(a).ns@, *final(m)), o ==> forall|q: Rho| #[trigger] iv(old(a).ns@, q, *w) == 0,
    decreases fuel, 0nat,
{
    hide(val);
    hide(mm_ok);
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    if w.ts.len() == 0 { return w.k == 0; }
    if fuel == 0 || w.k > 0xffff_ffff || w.k < -0xffff_ffff { return false; }
    let mut g = Wd { ts: Vec::new(), k: w.k * 0x1_0000_0000_0000_0000 };
    let ghost ts = w.ts@;
    let mut i: usize = 0;
    proof { assert forall|q: Rho| #[trigger] iv(a.ns@, q, g) == md() * (w.k + isum(a0.ns@, q, ts.take(0))) by { assert(isum(a0.ns@, q, ts.take(0)) == 0 && isum(a.ns@, q, g.ts@) == 0); } }
    while i < w.ts.len()
        invariant i <= w.ts@.len(), w_in(a.ns@, *w), a.wf(), *a == a0, a0 == *old(a), ext(a0, a0), mm_ok(a.ns@, *m),
        decreases w.ts@.len() - i,
    {
        proof { assert(w.ts@[i as int].0 < a.ns@.len()); }
        if lt_of(a, w.ts[i].0).is_none() { return false; }
        i += 1;
    }
    let mut i: usize = 0;
    while i < w.ts.len()
        invariant
            a0 == *old(a), fuel > 0, ts == w.ts@, i <= ts.len(), w_in(a0.ns@, *w), a0.wf(), a.wf(), ext(a0, *a), mm_ok(a.ns@, *m), w_in(a.ns@, g),
            forall|q: Rho| #[trigger] iv(a.ns@, q, g) == md() * (w.k + isum(a0.ns@, q, ts.take(i as int))),
        decreases ts.len() - i,
    {
        let ghost (a1, g1) = (*a, g);
        let (t, c) = w.ts[i];
        proof { assert(ts[i as int] == (t, c) && ts[i as int].0 < a0.ns@.len()); }
        if c == i64::MIN { return false; }
        let (u, y) = match lt_of(a, t) { Some(p) => p, None => return false };
        let o = scaled(a, &mut g, m, t, u, y, c, fuel - 1);
        proof { lemma_ext_trans(a0, a1, *a); }
        if !o { return false; }
        proof {
            assert(ts.take(i + 1).drop_last() =~= ts.take(i as int) && ts.take(i + 1).last() == (t, c));
            assert forall|q: Rho| #[trigger] iv(a.ns@, q, g) == md() * (w.k + isum(a0.ns@, q, ts.take(i + 1))) by {
                lemma_ext_val(a0, a1, q, t);
                let (z, v) = (w.k + isum(a0.ns@, q, ts.take(i as int)), c * val(a0.ns@, q, t));
                assert(iv(a.ns@, q, g) == iv(a1.ns@, q, g1) + md() * (c * val(a1.ns@, q, t)));
                assert(iv(a1.ns@, q, g1) == md() * z);
                assert(md() * (z + v) == md() * z + md() * v) by (nonlinear_arith);
            }
        }
        i += 1;
    }
    let ghost a2 = *a;
    let o = zero(a, m, &g, fuel - 1);
    proof {
        lemma_ext_trans(a0, a2, *a);
        assert(ts.take(i as int) =~= ts);
        if o {
            assert forall|q: Rho| #[trigger] iv(a0.ns@, q, *w) == 0 by {
                assert(iv(a2.ns@, q, g) == 0);
                let z = iv(a0.ns@, q, *w);
                assert(z == 0) by (nonlinear_arith) requires md() * z == 0, md() > 0;
            }
        }
    }
    o
}

proof fn lemma_back(y: u64, z: u64, k: u64, n: u8)
    requires y <= 1, n == 1 || n == 2 || n == 4, k == bmod(n) - 1 || k == u64::MAX, cg(k as int, z - y),
    ensures ((z as nat % bmod(n)) < y) == (y == 1),
{
    lemma_cg_add(k as int, z - y, y as int, y as int);
    let m = 0x1_0000_0000_0000_0000int;
    vstd::arithmetic::div_mod::lemma_small_mod(z as nat, m as nat);
    if k + y < m { vstd::arithmetic::div_mod::lemma_small_mod((k + y) as nat, m as nat); assert(z == k + y); } else { vstd::arithmetic::div_mod::lemma_mod_self_0(m); assert(z == 0); }
    if y == 1 { vstd::arithmetic::div_mod::lemma_mod_self_0(bmod(n) as int); vstd::arithmetic::div_mod::lemma_small_mod(0, bmod(n)); }
}

/// `y` for `low_n(y + 2^(8n) - 1) < y`: the carry of adding -1 to a register that holds a carry `y` gives it back to the flag.
#[verifier::spinoff_prover]
fn back(a: &mut Arena, m: &mut Mm, t: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(t), mm_ok(old(a).ns@, *old(m)),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), mm_ok(final(a).ns@, *final(m)),
        r matches Some(y) ==> final(a).has(y) && forall|q: Rho| #[trigger] val(final(a).ns@, q, y) == val(old(a).ns@, q, t),
{
    hide(val);
    hide(mm_ok);
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let (u, y) = match lt_of(a, t) { Some(p) => p, None => return None };
    proof { assert(node_ok(a.ns@[u as int], u as int)); }
    let (n, z) = match a.ns[u] { Node::Low(n, z) => (n, z), _ => return None };
    let b: u64 = if n == 1 { 0xff } else if n == 2 { 0xffff } else if n == 4 { 0xffff_ffff } else { return None };
    let d = diff(a, z, y);
    // -1 of `n` bytes, or as `tv_term::low` writes it
    if d.ts.len() != 0 || d.k != b && d.k != u64::MAX { return None; }
    let mut w = Wd { ts: Vec::new(), k: 0 };
    let ghost w0 = w;
    if !pieces(a, &mut w, y, 1) { return None; }
    match bnd(a, m, &w, 16) { Some(e) => if e > 1 { return None; }, None => return None }
    proof {
        lemma_ext(a0, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, y) == val(a0.ns@, q, t) by {
            let (vy, vz) = (val(a0.ns@, q, y), val(a0.ns@, q, z));
            assert(iv(a0.ns@, q, w) == iv(a0.ns@, q, w0) + 1 * psum(a0.ns@, q, y));
            assert(iv(a0.ns@, q, w0) == 0);
            lemma_psum(a0, q, y);
            vstd::arithmetic::div_mod::lemma_small_mod(psum(a0.ns@, q, y) as nat, md() as nat);
            vstd::arithmetic::div_mod::lemma_small_mod(vy as nat, md() as nat);
            assert(vy <= 1);
            assert(val(a0.ns@, q, u) == (vz as nat % bmod(n)) as u64) by { reveal(val); }
            assert(lval(a0.ns@, q, d) == d.k);
            lemma_back(vy, vz, d.k, n);
        }
    }
    Some(y)
}

/// Nothing known yet.
pub fn mm_new(a: &Arena) -> (m: Mm)
    ensures mm_ok(a.ns@, m),
{
    let mut nv: Vec<(usize, bool)> = Vec::with_capacity(CM);
    let mut nm: Vec<(usize, usize)> = Vec::with_capacity(CM);
    while nv.len() < CM
        invariant nv.len() <= CM, nm.len() == nv.len(), forall|k: int| 0 <= k < nv.len() ==> !(#[trigger] nv@[k]).1, forall|k: int| 0 <= k < nm.len() ==> (#[trigger] nm@[k]).0 == usize::MAX,
        decreases CM - nv.len(),
    {
        nv.push((0, false));
        nm.push((usize::MAX, 0));
    }
    Mm { nv, nm, sg: Vec::new(), ix: Vec::new(), hb: Vec::new() }
}

/// A sum, a difference or a comparison with its carries in one order.
pub fn carries(a: &mut Arena, m: &mut Mm, t: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(t), mm_ok(old(a).ns@, *old(m)),
    ensures grew(*old(a), *final(a), r), mm_ok(final(a).ns@, *final(m)), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, t),
{
    let ghost a0 = *a;
    if let Some(y) = back(a, m, t) { return y; }
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let r = find(a, m, t, 60);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, t) by { assert(val(a1.ns@, q, t) == val(a0.ns@, q, t)); }
    }
    r
}

} // verus!
