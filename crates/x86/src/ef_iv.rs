//! **No valuation meets the facts of a path** (docs/x86/calls.md §4, E6). The machine and MIR may compute one thing in two ways, so a pair that no run comes to has facts that contradict each other
//! without one deciding another. `refute` gives each term under the facts an interval (`iv`), and the term it is equal to if it is known, carries both up and down until nothing changes, and tries
//! the comparisons that are left: a value that leads to an empty interval is not the one.
use crate::iv::*;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, wrap};
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// A term with its operands' places in the list.
#[derive(Clone, Copy)]
pub enum Ln { Top, Is(u64), Bin(Op, usize, usize), Low(u8, usize), Load(u8, usize) }

pub open spec fn like(ns: Seq<Node>, ks: Seq<usize>, l: Ln, k: int) -> bool {
    ks[k] < ns.len() && match l {
        Ln::Top => true,
        Ln::Is(c) => ns[ks[k] as int] == Node::Const(c),
        Ln::Bin(op, x, y) => x < ks.len() && y < ks.len() && ns[ks[k] as int] == Node::Bin(op, ks[x as int], ks[y as int]),
        Ln::Low(n, x) => x < ks.len() && ns[ks[k] as int] == Node::Low(n, ks[x as int]),
        Ln::Load(n, x) => x < ks.len() && ns[ks[k] as int] == Node::Load(n, ks[x as int]),
    }
}

/// `ks` are terms of the arena, and `ls` says what they are.
pub open spec fn listed(a: Arena, ks: Seq<usize>, ls: Seq<Ln>) -> bool { a.wf() && ls.len() == ks.len() && forall|k: int| 0 <= k < ls.len() ==> like(a.ns@, ks, #[trigger] ls[k], k) }

/// The value of the `k`th.
pub open spec fn at(ns: Seq<Node>, ks: Seq<usize>, q: Rho, k: int) -> u64 { val(ns, q, ks[k]) }

/// Of each term an interval, and a term of the same value. `bad`: nothing meets the facts. `new`: something changed.
pub struct St { pub iv: Vec<Iv>, pub al: Vec<usize>, pub bad: bool, pub new: bool, pub twin: bool }

pub open spec fn shaped(ks: Seq<usize>, s: St) -> bool { s.iv@.len() == ks.len() && s.al@.len() == ks.len() && forall|k: int| 0 <= k < ks.len() ==> #[trigger] s.al@[k] < ks.len() }

pub open spec fn holds(ns: Seq<Node>, ks: Seq<usize>, s: St, q: Rho) -> bool {
    &&& !s.bad
    &&& forall|k: int| 0 <= k < ks.len() ==> isin(#[trigger] s.iv@[k], at(ns, ks, q, k))
    &&& forall|k: int| 0 <= k < ks.len() ==> at(ns, ks, q, #[trigger] s.al@[k] as int) == at(ns, ks, q, k)
}

/// **What the state says is so wherever the facts hold.**
pub open spec fn so(ns: Seq<Node>, fs: Seq<Fact>, ks: Seq<usize>, s: St) -> bool { shaped(ks, s) && forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> holds(ns, ks, s, q) }

pub open spec fn within(ns: Seq<Node>, fs: Seq<Fact>, ks: Seq<usize>, k: int, i: Iv) -> bool { forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> isin(i, at(ns, ks, q, k)) }

pub open spec fn same(ns: Seq<Node>, fs: Seq<Fact>, ks: Seq<usize>, k: int, j: int) -> bool { forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> at(ns, ks, q, k) == at(ns, ks, q, j) }

/// The value of a term from those of its operands.
proof fn lemma_ln(a: Arena, ks: Seq<usize>, ls: Seq<Ln>, q: Rho, k: int)
    requires listed(a, ks, ls), 0 <= k < ks.len(),
    ensures
        ({ let v = |x: usize| at(a.ns@, ks, q, x as int);
        match ls[k] {
            Ln::Top => true,
            Ln::Is(c) => at(a.ns@, ks, q, k) == c,
            Ln::Bin(op, x, y) => at(a.ns@, ks, q, k) == op_val(op, v(x), v(y)),
            Ln::Low(n, x) => at(a.ns@, ks, q, k) == (v(x) as nat % bmod(n)) as u64,
            Ln::Load(n, x) => at(a.ns@, ks, q, k) == le_bytes(q.mem, v(x), n as nat) as u64,
        } }),
{
    assert(like(a.ns@, ks, ls[k], k));
    assert(node_ok(a.ns@[ks[k] as int], ks[k] as int));
}

fn narrow(s: &mut St, k: usize, i: Iv, Ghost(ns): Ghost<Seq<Node>>, Ghost(fs): Ghost<Seq<Fact>>, Ghost(ks): Ghost<Seq<usize>>)
    requires so(ns, fs, ks, *old(s)), k < ks.len(), within(ns, fs, ks, k as int, i),
    ensures so(ns, fs, ks, *final(s)),
{
    let v = s.iv[k];
    let m = meet(v, i);
    if m.lo == v.lo && m.hi == v.hi { return; }
    let ghost s0 = *s;
    s.iv.set(k, m);
    s.new = true;
    if m.lo > m.hi { s.bad = true; }
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies holds(ns, ks, *s, q) by {
            assert(holds(ns, ks, s0, q));
            assert(isin(s0.iv@[k as int], at(ns, ks, q, k as int)));
            assert(isin(m, at(ns, ks, q, k as int)));
            assert forall|j: int| 0 <= j < ks.len() implies isin(#[trigger] s.iv@[j], at(ns, ks, q, j)) by { assert(isin(s0.iv@[j], at(ns, ks, q, j))); }
        }
    }
}

/// The two are equal.
fn join(s: &mut St, k: usize, j: usize, Ghost(ns): Ghost<Seq<Node>>, Ghost(fs): Ghost<Seq<Fact>>, Ghost(ks): Ghost<Seq<usize>>)
    requires so(ns, fs, ks, *old(s)), k < ks.len(), j < ks.len(), same(ns, fs, ks, k as int, j as int),
    ensures so(ns, fs, ks, *final(s)),
{
    let t = s.al[j];
    if s.al[k] == k && t != k {
        let ghost s0 = *s;
        s.al.set(k, t);
        s.new = true;
        s.twin = true;
        proof {
            assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies holds(ns, ks, *s, q) by {
                assert(holds(ns, ks, s0, q));
                assert(at(ns, ks, q, s0.al@[j as int] as int) == at(ns, ks, q, j as int));
                assert forall|i: int| 0 <= i < ks.len() implies at(ns, ks, q, #[trigger] s.al@[i] as int) == at(ns, ks, q, i) by { if i != k { assert(s.al@[i] == s0.al@[i]); } }
            }
        }
    }
    let (a, b) = (s.iv[k], s.iv[j]);
    proof { assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies isin(b, at(ns, ks, q, k as int)) && isin(a, at(ns, ks, q, j as int)) by { assert(holds(ns, ks, *s, q)); } }
    narrow(s, k, b, Ghost(ns), Ghost(fs), Ghost(ks));
    narrow(s, j, a, Ghost(ns), Ghost(fs), Ghost(ks));
}

/// The operand that the operation leaves as it is.
fn passed(op: Op, a: Iv, b: Iv) -> (r: Option<bool>)
    ensures match r { Some(l) => forall|x: u64, y: u64| isin(a, x) && isin(b, y) ==> #[trigger] op_val(op, x, y) == if l { x } else { y }, None => true },
{
    proof {
        assert(forall|x: u64| #[trigger] (x & 0xffff_ffff_ffff_ffffu64) == x) by (bit_vector);
        assert(forall|x: u64| #[trigger] (0xffff_ffff_ffff_ffffu64 & x) == x) by (bit_vector);
        assert(forall|x: u64| #[trigger] (x | 0u64) == x) by (bit_vector);
        assert(forall|x: u64| #[trigger] (0u64 | x) == x) by (bit_vector);
        assert(forall|x: u64| #[trigger] (x ^ 0u64) == x) by (bit_vector);
        assert(forall|x: u64| #[trigger] (0u64 ^ x) == x) by (bit_vector);
    }
    match op {
        Op::Add | Op::Or | Op::Xor => if is_pt(b, 0) { Some(true) } else if is_pt(a, 0) { Some(false) } else { None },
        Op::Sub => if is_pt(b, 0) { Some(true) } else { None },
        Op::And => if is_pt(b, u64::MAX) { Some(true) } else if is_pt(a, u64::MAX) { Some(false) } else { None },
        _ => None,
    }
}

/// `x ^ y` where `y` is `x ^ z`: `z`.
fn unmixed(ls: &Vec<Ln>, s: &St, x: usize, y: usize, Ghost(a): Ghost<Arena>, Ghost(fs): Ghost<Seq<Fact>>, Ghost(ks): Ghost<Seq<usize>>) -> (r: Option<usize>)
    requires listed(a, ks, ls@), so(a.ns@, fs, ks, *s), x < ks.len(), y < ks.len(),
    ensures r matches Some(z) ==> z < ks.len() && forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs) ==> (at(a.ns@, ks, q, x as int) ^ at(a.ns@, ks, q, y as int)) == at(a.ns@, ks, q, z as int),
{
    let t = s.al[y];
    if let Ln::Bin(Op::Xor, u, v) = ls[t] {
        proof { assert(like(a.ns@, ks, ls@[t as int], t as int)); }
        let l = s.al[u] == s.al[x];
        if !l && s.al[v] != s.al[x] { return None; }
        proof {
            assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs) implies (at(a.ns@, ks, q, x as int) ^ at(a.ns@, ks, q, y as int)) == at(a.ns@, ks, q, if l { v as int } else { u as int }) by {
                assert(holds(a.ns@, ks, *s, q));
                lemma_ln(a, ks, ls@, q, t as int);
                let w = |k: usize| at(a.ns@, ks, q, k as int);
                assert(w(s.al@[y as int]) == w(y) && w(s.al@[u as int]) == w(u) && w(s.al@[v as int]) == w(v) && w(s.al@[x as int]) == w(x));
                let (c, d) = (w(u), w(v));
                assert(c ^ (c ^ d) == d && d ^ (c ^ d) == c) by (bit_vector);
            }
        }
        return Some(if l { v } else { u });
    }
    None
}

/// The sum of the values of `s`.
pub open spec fn tot(ns: Seq<Node>, ks: Seq<usize>, q: Rho, s: Seq<usize>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { tot(ns, ks, q, s.drop_last()) + at(ns, ks, q, s.last() as int) }
}

proof fn lemma_tot_less(ns: Seq<Node>, ks: Seq<usize>, q: Rho, s: Seq<usize>, i: int)
    requires 0 <= i < s.len(),
    ensures tot(ns, ks, q, s) == tot(ns, ks, q, s.remove(i)) + at(ns, ks, q, s[i] as int),
    decreases s.len(),
{
    if i == s.len() - 1 { assert(s.remove(i) =~= s.drop_last()); } else {
        lemma_tot_less(ns, ks, q, s.drop_last(), i);
        assert(s.remove(i).drop_last() =~= s.drop_last().remove(i));
        assert(s.remove(i).last() == s.last());
    }
}

/// What `x` is the sum of modulo 2^64: `out` and then `x`.
fn addends(ls: &Vec<Ln>, x: usize, depth: u8, out: &mut Vec<usize>, Ghost(a): Ghost<Arena>, Ghost(ks): Ghost<Seq<usize>>)
    requires listed(a, ks, ls@), x < ks.len(), forall|j: int| 0 <= j < old(out)@.len() ==> #[trigger] old(out)@[j] < ks.len(),
    ensures
        forall|j: int| 0 <= j < final(out)@.len() ==> #[trigger] final(out)@[j] < ks.len(),
        forall|q: Rho| wrap(#[trigger] tot(a.ns@, ks, q, final(out)@)) == wrap(tot(a.ns@, ks, q, old(out)@) + at(a.ns@, ks, q, x as int)),
    decreases depth,
{
    let ghost (ns, o0) = (a.ns@, out@);
    if depth > 0 {
        proof { assert(like(ns, ks, ls@[x as int], x as int)); }
        if let Ln::Bin(Op::Add, u, v) = ls[x] {
            addends(ls, u, depth - 1, out, Ghost(a), Ghost(ks));
            let ghost o1 = out@;
            addends(ls, v, depth - 1, out, Ghost(a), Ghost(ks));
            proof {
                assert forall|q: Rho| wrap(#[trigger] tot(ns, ks, q, out@)) == wrap(tot(ns, ks, q, o0) + at(ns, ks, q, x as int)) by {
                    lemma_ln(a, ks, ls@, q, x as int);
                    let (t, c, d) = (tot(ns, ks, q, o0), at(ns, ks, q, u as int) as int, at(ns, ks, q, v as int) as int);
                    let m = 0x1_0000_0000_0000_0000int;
                    vstd::arithmetic::div_mod::lemma_add_mod_noop(tot(ns, ks, q, o1), d, m);
                    vstd::arithmetic::div_mod::lemma_add_mod_noop(t + c, d, m);
                    vstd::arithmetic::div_mod::lemma_add_mod_noop_right(t, c + d, m);
                }
            }
            return;
        }
    }
    out.push(x);
    proof { assert(out@.drop_last() =~= o0); }
}

/// The values of `s` add up to no more than 2^64.
fn small(s: &St, xs: &Vec<usize>, Ghost(a): Ghost<Arena>, Ghost(fs): Ghost<Seq<Fact>>, Ghost(ks): Ghost<Seq<usize>>) -> (r: bool)
    requires so(a.ns@, fs, ks, *s), forall|j: int| 0 <= j < xs@.len() ==> #[trigger] xs@[j] < ks.len(),
    ensures r ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs) ==> tot(a.ns@, ks, q, xs@) <= u64::MAX,
{
    let ghost ns = a.ns@;
    let mut t: u64 = 0;
    let mut i = 0;
    while i < xs.len()
        invariant i <= xs@.len(), so(a.ns@, fs, ks, *s), ns == a.ns@, forall|j: int| 0 <= j < xs@.len() ==> #[trigger] xs@[j] < ks.len(), forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> tot(ns, ks, q, xs@.take(i as int)) <= t,
        decreases xs@.len() - i,
    {
        proof { assert(xs@[i as int] < ks.len()); }
        let h = s.iv[xs[i]].hi;
        if h > u64::MAX - t { return false; }
        proof {
            assert(xs@.take(i + 1).drop_last() =~= xs@.take(i as int));
            assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies tot(ns, ks, q, xs@.take(i + 1)) <= t + h by { assert(holds(ns, ks, *s, q)); assert(isin(s.iv@[xs@[i as int] as int], at(ns, ks, q, xs@[i as int] as int))); }
        }
        t += h;
        i += 1;
    }
    proof { assert(xs@.take(xs@.len() as int) =~= xs@); }
    true
}

/// `x < y` is false for a sum `x` that does not wrap and has all that `y` is the sum of.
fn sums(ls: &Vec<Ln>, s: &St, x: usize, y: usize, Ghost(a): Ghost<Arena>, Ghost(fs): Ghost<Seq<Fact>>, Ghost(ks): Ghost<Seq<usize>>) -> (r: bool)
    requires listed(a, ks, ls@), so(a.ns@, fs, ks, *s), x < ks.len(), y < ks.len(),
    ensures r ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs) ==> op_val(Op::Lt, at(a.ns@, ks, q, x as int), at(a.ns@, ks, q, y as int)) == 0,
{
    let ghost ns = a.ns@;
    let (mut xs, mut ys): (Vec<usize>, Vec<usize>) = (Vec::new(), Vec::new());
    addends(ls, x, 5, &mut xs, Ghost(a), Ghost(ks));
    if xs.len() < 2 { return false; }
    addends(ls, y, 5, &mut ys, Ghost(a), Ghost(ks));
    if !small(s, &xs, Ghost(a), Ghost(fs), Ghost(ks)) { return false; }
    let ghost (x0, y0) = (xs@, ys@);
    let mut i = 0;
    while i < ys.len()
        invariant
            i <= ys@.len(), ns == a.ns@, so(ns, fs, ks, *s), ys@ == y0, forall|j: int| 0 <= j < ys@.len() ==> #[trigger] ys@[j] < ks.len(), forall|j: int| 0 <= j < xs@.len() ==> #[trigger] xs@[j] < ks.len(),
            forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> tot(ns, ks, q, x0) == tot(ns, ks, q, xs@) + tot(ns, ks, q, y0.take(i as int)),
        decreases ys@.len() - i,
    {
        let y1 = ys[i];
        proof { assert(ys@[i as int] < ks.len()); }
        let mut j = 0;
        while j < xs.len() && s.al[xs[j]] != s.al[y1]
            invariant j <= xs@.len(), y1 < ks.len(), shaped(ks, *s), forall|j: int| 0 <= j < xs@.len() ==> #[trigger] xs@[j] < ks.len(),
            decreases xs@.len() - j,
        { j += 1; }
        if j >= xs.len() { return false; }
        let ghost x1 = xs@;
        let _ = xs.remove(j);
        proof {
            assert forall|k: int| 0 <= k < xs@.len() implies #[trigger] xs@[k] < ks.len() by { assert(xs@[k] == x1[if k < j { k } else { k + 1 }]); }
            assert(y0.take(i + 1).drop_last() =~= y0.take(i as int));
            assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies tot(ns, ks, q, x0) == tot(ns, ks, q, xs@) + tot(ns, ks, q, y0.take(i + 1)) by {
                assert(holds(ns, ks, *s, q));
                lemma_tot_less(ns, ks, q, x1, j as int);
                assert(at(ns, ks, q, s.al@[x1[j as int] as int] as int) == at(ns, ks, q, x1[j as int] as int));
                assert(at(ns, ks, q, s.al@[y1 as int] as int) == at(ns, ks, q, y1 as int));
            }
        }
        i += 1;
    }
    proof {
        assert(y0.take(y0.len() as int) =~= y0);
        assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies op_val(Op::Lt, at(ns, ks, q, x as int), at(ns, ks, q, y as int)) == 0 by {
            lemma_tot_pos(ns, ks, q, xs@);
            lemma_tot_pos(ns, ks, q, y0);
            assert(tot(ns, ks, q, Seq::<usize>::empty()) == 0);
            let m = 0x1_0000_0000_0000_0000nat;
            vstd::arithmetic::div_mod::lemma_small_mod(tot(ns, ks, q, x0) as nat, m);
            vstd::arithmetic::div_mod::lemma_small_mod(tot(ns, ks, q, y0) as nat, m);
            vstd::arithmetic::div_mod::lemma_small_mod(at(ns, ks, q, x as int) as nat, m);
            vstd::arithmetic::div_mod::lemma_small_mod(at(ns, ks, q, y as int) as nat, m);
            assert(at(ns, ks, q, x as int) == tot(ns, ks, q, x0));
            assert(at(ns, ks, q, y as int) == tot(ns, ks, q, y0));
        }
    }
    true
}

proof fn lemma_tot_pos(ns: Seq<Node>, ks: Seq<usize>, q: Rho, s: Seq<usize>)
    ensures tot(ns, ks, q, s) >= 0,
    decreases s.len(),
{
    if s.len() > 0 { lemma_tot_pos(ns, ks, q, s.drop_last()); }
}

/// `x < z & (x - 1)` is false where `x` is not 0.
fn beyond(ls: &Vec<Ln>, s: &St, x: usize, y: usize, Ghost(a): Ghost<Arena>, Ghost(fs): Ghost<Seq<Fact>>, Ghost(ks): Ghost<Seq<usize>>) -> (r: bool)
    requires listed(a, ks, ls@), so(a.ns@, fs, ks, *s), x < ks.len(), y < ks.len(),
    ensures r ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs) ==> op_val(Op::Lt, at(a.ns@, ks, q, x as int), at(a.ns@, ks, q, y as int)) == 0,
{
    let ghost ns = a.ns@;
    proof { assert(like(ns, ks, ls@[y as int], y as int)); }
    let (z, m) = match ls[y] { Ln::Bin(Op::And, z, m) => (z, m), _ => return false };
    proof { assert(like(ns, ks, ls@[m as int], m as int)); }
    let (u, v) = match ls[m] { Ln::Bin(Op::Add, u, v) => (u, v), _ => return false };
    let r = s.al[u] == s.al[x] && is_pt(s.iv[v], u64::MAX) && s.iv[x].lo >= 1;
    proof {
        if r {
            assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies op_val(Op::Lt, at(ns, ks, q, x as int), at(ns, ks, q, y as int)) == 0 by {
                assert(holds(ns, ks, *s, q));
                lemma_ln(a, ks, ls@, q, y as int);
                lemma_ln(a, ks, ls@, q, m as int);
                let w = |k: usize| at(ns, ks, q, k as int);
                assert(w(s.al@[u as int]) == w(u) && w(s.al@[x as int]) == w(x));
                assert(isin(s.iv@[v as int], w(v)) && isin(s.iv@[x as int], w(x)));
                assert(w(m) == w(x) - 1);
                assert(forall|c: u64, d: u64| #[trigger] (c & d) <= d) by (bit_vector);
            }
        }
    }
    r
}

/// The tests for an overflow, `u + v < u` and `u + v < v`, are false where the sum does not wrap; and `beyond`.
fn over(ls: &Vec<Ln>, s: &St, x: usize, y: usize, Ghost(a): Ghost<Arena>, Ghost(fs): Ghost<Seq<Fact>>, Ghost(ks): Ghost<Seq<usize>>) -> (r: bool)
    requires listed(a, ks, ls@), so(a.ns@, fs, ks, *s), x < ks.len(), y < ks.len(),
    ensures r ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs) ==> op_val(Op::Lt, at(a.ns@, ks, q, x as int), at(a.ns@, ks, q, y as int)) == 0,
{
    let ghost ns = a.ns@;
    proof { assert(like(ns, ks, ls@[x as int], x as int)); }
    if beyond(ls, s, x, y, Ghost(a), Ghost(fs), Ghost(ks)) { return true; }
    sums(ls, s, x, y, Ghost(a), Ghost(fs), Ghost(ks))
}

proof fn lemma_turned(z: u64, c: u64)
    requires z <= c,
    ensures op_val(Op::Add, op_val(Op::Mul, z, u64::MAX), c) == c - z,
{
    let m = 0x1_0000_0000_0000_0000int;
    let p = z * u64::MAX;
    assert(p == z * m - z) by (nonlinear_arith) requires p == z * u64::MAX, m == u64::MAX + 1;
    vstd::arithmetic::div_mod::lemma_add_mod_noop(p % m, c as int, m);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(p, c as int, m);
    vstd::arithmetic::div_mod::lemma_mod_twice(p, m);
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(z as int, c - z, m);
    assert(p + c == m * z + (c - z)) by (nonlinear_arith) requires p == z * m - z;
    vstd::arithmetic::div_mod::lemma_small_mod((c - z) as nat, m as nat);
}

/// `x + y` is `y - z`, where `x` is `z * -1` and `z` is no more than `y`: MIR's index beside a counter that goes down.
fn less_it(ls: &Vec<Ln>, s: &St, x: usize, y: usize, Ghost(a): Ghost<Arena>, Ghost(fs): Ghost<Seq<Fact>>, Ghost(ks): Ghost<Seq<usize>>) -> (r: Option<Iv>)
    requires listed(a, ks, ls@), so(a.ns@, fs, ks, *s), x < ks.len(), y < ks.len(),
    ensures r matches Some(i) ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs) ==> isin(i, op_val(Op::Add, at(a.ns@, ks, q, x as int), at(a.ns@, ks, q, y as int))),
{
    let (z, w) = match ls[x] { Ln::Bin(Op::Mul, z, w) => (z, w), _ => return None };
    proof { assert(like(a.ns@, ks, ls@[x as int], x as int)); }
    match ls[w] { Ln::Is(c) => if c != u64::MAX { return None; }, _ => return None }
    let (t, c) = (s.iv[z], s.iv[y]);
    if t.lo > t.hi || t.hi > c.lo { return None; }
    let i = Iv { lo: c.lo - t.hi, hi: c.hi.wrapping_sub(t.lo) };
    if c.hi < c.lo { return None; }
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs) implies isin(i, op_val(Op::Add, at(a.ns@, ks, q, x as int), at(a.ns@, ks, q, y as int))) by {
            assert(holds(a.ns@, ks, *s, q));
            lemma_ln(a, ks, ls@, q, x as int);
            lemma_ln(a, ks, ls@, q, w as int);
            assert(isin(s.iv@[z as int], at(a.ns@, ks, q, z as int)) && isin(s.iv@[y as int], at(a.ns@, ks, q, y as int)));
            lemma_turned(at(a.ns@, ks, q, z as int), at(a.ns@, ks, q, y as int));
        }
    }
    Some(i)
}

/// Whether adding `c` goes past 64 bits, where it is one or the other for all of `i`.
fn wraps(i: Iv, c: u64) -> (r: Option<bool>)
    ensures r matches Some(b) ==> forall|v: u64| #[trigger] isin(i, v) ==> b == (v + c > u64::MAX),
{
    if i.lo > u64::MAX - c { Some(true) } else if i.hi <= u64::MAX - c { Some(false) } else { None }
}

/// The value of `x < y` for the sums `x` and `y` of one term with two constants: a length counted up by the machine is no more than an address, so one more does not wrap.
fn stepped(ls: &Vec<Ln>, s: &St, x: usize, y: usize, Ghost(a): Ghost<Arena>, Ghost(fs): Ghost<Seq<Fact>>, Ghost(ks): Ghost<Seq<usize>>) -> (r: Option<u64>)
    requires listed(a, ks, ls@), so(a.ns@, fs, ks, *s), x < ks.len(), y < ks.len(),
    ensures r matches Some(v) ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs) ==> op_val(Op::Lt, at(a.ns@, ks, q, x as int), at(a.ns@, ks, q, y as int)) == v,
{
    let ((z, c), (w, d)) = (as_sum(ls, x, Ghost(a), Ghost(ks)), as_sum(ls, y, Ghost(a), Ghost(ks)));
    if z != w { return None; }
    let i = s.iv[z];
    let (u, v) = match (wraps(i, c), wraps(i, d)) { (Some(u), Some(v)) => (u, v), _ => return None };
    let r = if u == v { c < d } else { u };
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs) implies op_val(Op::Lt, at(a.ns@, ks, q, x as int), at(a.ns@, ks, q, y as int)) == (if r { 1u64 } else { 0 }) by {
            let vz = at(a.ns@, ks, q, z as int);
            assert(holds(a.ns@, ks, *s, q));
            assert(isin(i, vz));
        }
    }
    Some(if r { 1 } else { 0 })
}

/// The term from its operands.
fn up1(ls: &Vec<Ln>, s: &mut St, k: usize, Ghost(a): Ghost<Arena>, Ghost(fs): Ghost<Seq<Fact>>, Ghost(ks): Ghost<Seq<usize>>)
    requires listed(a, ks, ls@), so(a.ns@, fs, ks, *old(s)), k < ks.len(),
    ensures so(a.ns@, fs, ks, *final(s)),
{
    let ghost ns = a.ns@;
    let ghost s0 = *s;
    proof {
        assert(like(ns, ks, ls@[k as int], k as int));
        assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies holds(ns, ks, s0, q) by {}
        assert forall|q: Rho| true implies match ls@[k as int] {
            Ln::Is(c) => #[trigger] at(ns, ks, q, k as int) == c,
            Ln::Bin(op, x, y) => at(ns, ks, q, k as int) == op_val(op, at(ns, ks, q, x as int), at(ns, ks, q, y as int)),
            Ln::Low(n, x) => at(ns, ks, q, k as int) == (at(ns, ks, q, x as int) as nat % bmod(n)) as u64,
            Ln::Load(n, x) => at(ns, ks, q, k as int) == le_bytes(q.mem, at(ns, ks, q, x as int), n as nat) as u64,
            _ => true,
        } by { lemma_ln(a, ks, ls@, q, k as int); }
    }
    match ls[k] {
        Ln::Top => {},
        Ln::Is(c) => { narrow(s, k, pt(c), Ghost(ns), Ghost(fs), Ghost(ks)); },
        Ln::Bin(op, x, y) => {
            let (u, v) = (s.iv[x], s.iv[y]);
            let r = up(op, u, v);
            proof { assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies isin(r, at(ns, ks, q, k as int)) && isin(u, at(ns, ks, q, x as int)) && isin(v, at(ns, ks, q, y as int)) by { assert(holds(ns, ks, s0, q)); } }
            narrow(s, k, r, Ghost(ns), Ghost(fs), Ghost(ks));
            if s.al[x] == s.al[y] && (op_eq(op, Op::Lt) || op_eq(op, Op::Eq) || op_eq(op, Op::Sub)) {
                let c = if op_eq(op, Op::Eq) { 1u64 } else { 0 };
                proof {
                    assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies at(ns, ks, q, k as int) == c by {
                        assert(holds(ns, ks, *s, q));
                        assert(at(ns, ks, q, s.al@[x as int] as int) == at(ns, ks, q, x as int));
                        assert(at(ns, ks, q, s.al@[y as int] as int) == at(ns, ks, q, y as int));
                    }
                }
                narrow(s, k, pt(c), Ghost(ns), Ghost(fs), Ghost(ks));
            }
            if op_eq(op, Op::Lt) { if let Some(c) = stepped(ls, s, x, y, Ghost(a), Ghost(fs), Ghost(ks)) { narrow(s, k, pt(c), Ghost(ns), Ghost(fs), Ghost(ks)); } }
            if op_eq(op, Op::Lt) && over(ls, s, x, y, Ghost(a), Ghost(fs), Ghost(ks)) { narrow(s, k, pt(0), Ghost(ns), Ghost(fs), Ghost(ks)); }
            if op_eq(op, Op::Sub) && beyond(ls, s, x, y, Ghost(a), Ghost(fs), Ghost(ks)) {
                let i = Iv { lo: 0, hi: u.hi };
                proof {
                    assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies isin(i, at(ns, ks, q, k as int)) by {
                        let (vx, vy) = (at(ns, ks, q, x as int), at(ns, ks, q, y as int));
                        assert(op_val(Op::Lt, vx, vy) == 0);
                        assert(isin(u, vx));
                        vstd::arithmetic::div_mod::lemma_small_mod((vx - vy) as nat, 0x1_0000_0000_0000_0000);
                    }
                }
                narrow(s, k, i, Ghost(ns), Ghost(fs), Ghost(ks));
            }
            if op_eq(op, Op::Add) { if let Some(i) = less_it(ls, s, x, y, Ghost(a), Ghost(fs), Ghost(ks)) { narrow(s, k, i, Ghost(ns), Ghost(fs), Ghost(ks)); } }
            if let Some(l) = passed(op, u, v) { join(s, k, if l { x } else { y }, Ghost(ns), Ghost(fs), Ghost(ks)); }
            else if op_eq(op, Op::Xor) {
                proof { assert(forall|c: u64, d: u64| #[trigger] (c ^ d) == (d ^ c)) by (bit_vector); }
                let z = match unmixed(ls, s, x, y, Ghost(a), Ghost(fs), Ghost(ks)) { Some(z) => Some(z), None => unmixed(ls, s, y, x, Ghost(a), Ghost(fs), Ghost(ks)) };
                if let Some(z) = z { join(s, k, z, Ghost(ns), Ghost(fs), Ghost(ks)); }
            }
        },
        Ln::Low(n, x) => {
            let u = s.iv[x];
            let r = low_up(n, u);
            proof { assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies isin(r, at(ns, ks, q, k as int)) && isin(u, at(ns, ks, q, x as int)) by { assert(holds(ns, ks, s0, q)); } }
            narrow(s, k, r, Ghost(ns), Ghost(fs), Ghost(ks));
            if u.hi <= mask_of(n) {
                proof { assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies at(ns, ks, q, k as int) == at(ns, ks, q, x as int) by { vstd::arithmetic::div_mod::lemma_small_mod(at(ns, ks, q, x as int) as nat, bmod(n)); } }
                join(s, k, x, Ghost(ns), Ghost(fs), Ghost(ks));
            }
        },
        Ln::Load(n, x) => {
            let m = mask_of(n);
            proof { assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies at(ns, ks, q, k as int) <= m by { crate::tv_bits::lemma_le_bmod(q.mem, at(ns, ks, q, x as int), n); } }
            narrow(s, k, Iv { lo: 0, hi: m }, Ghost(ns), Ghost(fs), Ghost(ks));
        },
    }
}

/// Its operands from the term, and the term equal to it.
fn down1(ls: &Vec<Ln>, s: &mut St, k: usize, Ghost(a): Ghost<Arena>, Ghost(fs): Ghost<Seq<Fact>>, Ghost(ks): Ghost<Seq<usize>>)
    requires listed(a, ks, ls@), so(a.ns@, fs, ks, *old(s)), k < ks.len(),
    ensures so(a.ns@, fs, ks, *final(s)),
{
    let ghost ns = a.ns@;
    let t = s.al[k];
    if t != k {
        proof { assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies at(ns, ks, q, k as int) == at(ns, ks, q, t as int) by { assert(holds(ns, ks, *s, q)); assert(at(ns, ks, q, s.al@[k as int] as int) == at(ns, ks, q, k as int)); } }
        join(s, k, t, Ghost(ns), Ghost(fs), Ghost(ks));
    }
    let ghost s0 = *s;
    proof { assert(like(ns, ks, ls@[k as int], k as int)); }
    match ls[k] {
        Ln::Bin(op, x, y) => {
            let (r, u, v) = (s.iv[k], s.iv[x], s.iv[y]);
            let (c, d) = down(op, r, u, v);
            proof {
                assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies isin(c, at(ns, ks, q, x as int)) && isin(d, at(ns, ks, q, y as int)) by {
                    assert(holds(ns, ks, s0, q));
                    lemma_ln(a, ks, ls@, q, k as int);
                    assert(isin(s0.iv@[k as int], at(ns, ks, q, k as int)));
                    assert(isin(s0.iv@[x as int], at(ns, ks, q, x as int)));
                    assert(isin(s0.iv@[y as int], at(ns, ks, q, y as int)));
                }
            }
            narrow(s, x, c, Ghost(ns), Ghost(fs), Ghost(ks));
            narrow(s, y, d, Ghost(ns), Ghost(fs), Ghost(ks));
            if (op_eq(op, Op::Eq) && r.lo >= 1) || (op_eq(op, Op::Xor) && r.hi == 0) {
                proof {
                    assert(forall|c: u64, d: u64| #[trigger] (c ^ d) == 0 ==> c == d) by (bit_vector);
                    assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies at(ns, ks, q, x as int) == at(ns, ks, q, y as int) by {
                        assert(holds(ns, ks, s0, q));
                        lemma_ln(a, ks, ls@, q, k as int);
                        assert(isin(s0.iv@[k as int], at(ns, ks, q, k as int)));
                    }
                }
                join(s, if x < y { y } else { x }, if x < y { x } else { y }, Ghost(ns), Ghost(fs), Ghost(ks));
            }
        },
        Ln::Low(n, x) => {
            let (r, u) = (s.iv[k], s.iv[x]);
            let c = low_down(n, r, u);
            proof {
                assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies isin(c, at(ns, ks, q, x as int)) by {
                    assert(holds(ns, ks, s0, q));
                    lemma_ln(a, ks, ls@, q, k as int);
                    assert(isin(s0.iv@[k as int], at(ns, ks, q, k as int)));
                    assert(isin(s0.iv@[x as int], at(ns, ks, q, x as int)));
                }
            }
            narrow(s, x, c, Ghost(ns), Ghost(fs), Ghost(ks));
        },
        _ => {},
    }
}

spec fn p256(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 0x100 * p256((n - 1) as nat) }
}

/// The word's bytes from the `n`th on.
proof fn lemma_head(m: Map<u64, u8>, a: u64, n: nat, k: nat) -> (x: nat)
    requires n <= k,
    ensures le_bytes(m, a, k) == le_bytes(m, a, n) + p256(n) * x,
    decreases n,
{
    if n == 0 {
        assert(p256(0) * le_bytes(m, a, k) == le_bytes(m, a, k)) by (nonlinear_arith) requires p256(0) == 1;
        le_bytes(m, a, k)
    } else {
        let y = lemma_head(m, crate::state::wrap(a + 1), (n - 1) as nat, (k - 1) as nat);
        let p = p256((n - 1) as nat);
        assert(0x100 * (p * y) == (0x100 * p) * y) by (nonlinear_arith);
        y
    }
}

/// The first of a word's bytes are its low ones.
proof fn lemma_part(m: Map<u64, u8>, a: u64, n: u8, k: u8)
    requires n == 1 || n == 2 || n == 4, k == 2 || k == 4 || k == 8, n < k,
    ensures le_bytes(m, a, n as nat) as u64 == ((le_bytes(m, a, k as nat) as u64) as nat % bmod(n)) as u64,
{
    crate::tv_bits::lemma_le_bmod(m, a, k);
    crate::tv_bits::lemma_le_bmod(m, a, n);
    let x = lemma_head(m, a, n as nat, k as nat);
    assert(p256(n as nat) == bmod(n)) by { reveal_with_fuel(p256, 5); }
    let (u, b) = (le_bytes(m, a, n as nat), bmod(n));
    assert(b * x == x * b) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse((u + b * x) as int, b as int, x as int, u as int);
}

/// The low `n` bytes of a sum by those of another with the same first part.
proof fn lemma_shift(v: u64, c: u64, d: u64, n: u8)
    requires n == 1 || n == 2 || n == 4,
    ensures ({
        let m = bmod(n);
        wrap(v + c) as nat % m == (wrap(v + d) as nat % m + wrap(c - d) as nat % m) % m
    }),
{
    crate::ef_wide::lemma_sum(v, c);
    crate::ef_wide::lemma_sum(v, d);
    crate::ef_wide::lemma_diff(c, d);
    let (x, y, z) = (add(v, c), add(v, d), sub(c, d));
    assert(x % 0x100 == ((y % 0x100) + (z % 0x100)) % 0x100 && x % 0x1_0000 == ((y % 0x1_0000) + (z % 0x1_0000)) % 0x1_0000 && x % 0x1_0000_0000 == ((y % 0x1_0000_0000) + (z % 0x1_0000_0000)) % 0x1_0000_0000) by (bit_vector)
        requires x == add(v, c), y == add(v, d), z == sub(c, d);
}

/// So with the numbers that `lows1` has.
proof fn lemma_lows(b: u64, c: u64, d: u64, n: u8, m: u64, e: u64, vk: u64, vj: u64)
    requires n == 1 || n == 2 || n == 4, m == bmod(n), e == sub(c, d) % m, vk == (wrap(b + c) as nat % bmod(n)) as u64, vj == (wrap(b + d) as nat % bmod(n)) as u64,
    ensures vk < m, vk == ((vj as nat + e as nat) % (m as nat)) as u64,
{
    lemma_shift(b, c, d, n);
    crate::ef_wide::lemma_diff(c, d);
}

/// `(v + d) % m` for the `v` of an interval below `m`.
fn turned(i: Iv, d: u64, m: u64) -> (r: Iv)
    requires d < m <= 0x1_0000_0000,
    ensures forall|v: u64| isin(i, v) && v < m ==> isin(r, #[trigger] ((v as nat + d as nat) % (m as nat)) as u64),
{
    let hi = if i.hi < m { i.hi } else { m - 1 };
    let r = if i.lo > hi { top() } else if hi + d < m { Iv { lo: i.lo + d, hi: hi + d } } else if i.lo + d >= m { Iv { lo: i.lo + d - m, hi: hi + d - m } } else { Iv { lo: 0, hi: m - 1 } };
    proof {
        assert forall|v: u64| isin(i, v) && v < m implies isin(r, #[trigger] ((v as nat + d as nat) % (m as nat)) as u64) by {
            let t = v as nat + d as nat;
            if t < m { vstd::arithmetic::div_mod::lemma_small_mod(t, m as nat); } else {
                vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(t - m, m as int);
                vstd::arithmetic::div_mod::lemma_small_mod((t - m) as nat, m as nat);
            }
        }
    }
    r
}

/// The `x`th as the sum of another and a constant.
fn as_sum(ls: &Vec<Ln>, x: usize, Ghost(a): Ghost<Arena>, Ghost(ks): Ghost<Seq<usize>>) -> (r: (usize, u64))
    requires listed(a, ks, ls@), x < ks.len(),
    ensures r.0 < ks.len(), forall|q: Rho| #[trigger] at(a.ns@, ks, q, x as int) == wrap(at(a.ns@, ks, q, r.0 as int) + r.1),
{
    if let Ln::Bin(Op::Add, y, z) = ls[x] {
        proof { assert(like(a.ns@, ks, ls@[x as int], x as int)); }
        if let Ln::Is(c) = ls[z] {
            proof {
                assert(like(a.ns@, ks, ls@[z as int], z as int));
                assert forall|q: Rho| #[trigger] at(a.ns@, ks, q, x as int) == wrap(at(a.ns@, ks, q, y as int) + c) by { lemma_ln(a, ks, ls@, q, x as int); lemma_ln(a, ks, ls@, q, z as int); }
            }
            return (y, c);
        }
    }
    proof { assert forall|q: Rho| #[trigger] at(a.ns@, ks, q, x as int) == wrap(at(a.ns@, ks, q, x as int) + 0u64) by { crate::tv_step_rg::lemma_wrap_id(at(a.ns@, ks, q, x as int)); } }
    (x, 0)
}

fn minus(c: u64, d: u64) -> (r: u64)
    ensures r == sub(c, d),
{
    let r = c.wrapping_sub(d);
    proof { crate::ef_wide::lemma_diff(c, d); crate::ef_wide::lemma_wrap_sub(c, d); }
    r
}

/// The low bytes `k` of a sum and those, `j`, of another that differs by a constant.
fn lows1(ls: &Vec<Ln>, s: &mut St, k: usize, j: usize, Ghost(a): Ghost<Arena>, Ghost(fs): Ghost<Seq<Fact>>, Ghost(ks): Ghost<Seq<usize>>)
    requires listed(a, ks, ls@), so(a.ns@, fs, ks, *old(s)), k < ks.len(), j < ks.len(),
    ensures so(a.ns@, fs, ks, *final(s)),
{
    let ghost ns = a.ns@;
    let ghost s0 = *s;
    proof { assert(like(ns, ks, ls@[k as int], k as int) && like(ns, ks, ls@[j as int], j as int)); }
    let (n, x, y) = match (ls[k], ls[j]) { (Ln::Low(n, x), Ln::Low(w, y)) => if n == w && (n == 1 || n == 2 || n == 4) { (n, x, y) } else { return }, _ => return };
    let ((u, c), (v, d)) = (as_sum(ls, x, Ghost(a), Ghost(ks)), as_sum(ls, y, Ghost(a), Ghost(ks)));
    if s.al[u] != s.al[v] { return; }
    let m = mask_of(n) + 1;
    let (e, g) = (minus(c, d) % m, minus(d, c) % m);
    let (r, i) = (turned(s.iv[j], e, m), turned(s.iv[k], g, m));
    proof {
        assert(m == bmod(n));
        assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies isin(r, at(ns, ks, q, k as int)) && isin(i, at(ns, ks, q, j as int)) by {
            assert(holds(ns, ks, s0, q));
            lemma_ln(a, ks, ls@, q, k as int);
            lemma_ln(a, ks, ls@, q, j as int);
            assert(at(ns, ks, q, s0.al@[u as int] as int) == at(ns, ks, q, u as int) && at(ns, ks, q, s0.al@[v as int] as int) == at(ns, ks, q, v as int));
            let b = at(ns, ks, q, u as int);
            assert(at(ns, ks, q, x as int) == wrap(b + c) && at(ns, ks, q, y as int) == wrap(b + d));
            let (vk, vj) = (at(ns, ks, q, k as int), at(ns, ks, q, j as int));
            lemma_lows(b, c, d, n, m, e, vk, vj);
            lemma_lows(b, d, c, n, m, g, vj, vk);
            assert(isin(s0.iv@[k as int], vk) && isin(s0.iv@[j as int], vj));
        }
    }
    narrow(s, k, r, Ghost(ns), Ghost(fs), Ghost(ks));
    narrow(s, j, i, Ghost(ns), Ghost(fs), Ghost(ks));
}

/// `x * y` where it is exact, from what its factors are: at least the least of them.
proof fn lemma_exact(x: u64, y: u64, u: Iv, v: Iv)
    requires isin(u, x), isin(v, y), op_val(Op::Mulh, x, y) == 0,
    ensures op_val(Op::Mul, x, y) == x * y, u.lo * v.lo <= x * y <= u64::MAX,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x * y, 0x1_0000_0000_0000_0000);
    assert(0 <= u.lo * v.lo <= x * y) by (nonlinear_arith) requires 0 <= u.lo <= x, 0 <= v.lo <= y;
    assert((x * y) / 0x1_0000_0000_0000_0000 <= u64::MAX) by (nonlinear_arith) requires x <= u64::MAX, y <= u64::MAX;
    vstd::arithmetic::div_mod::lemma_small_mod((x * y) as nat, 0x1_0000_0000_0000_0000);
}

/// The product `k` whose high half `j` is 0.
fn exact(ls: &Vec<Ln>, s: &mut St, k: usize, j: usize, Ghost(a): Ghost<Arena>, Ghost(fs): Ghost<Seq<Fact>>, Ghost(ks): Ghost<Seq<usize>>)
    requires listed(a, ks, ls@), so(a.ns@, fs, ks, *old(s)), k < ks.len(), j < ks.len(),
    ensures so(a.ns@, fs, ks, *final(s)),
{
    let ghost ns = a.ns@;
    let ghost s0 = *s;
    proof { assert(like(ns, ks, ls@[k as int], k as int) && like(ns, ks, ls@[j as int], j as int)); }
    let (x, y, g, h) = match (ls[k], ls[j]) { (Ln::Bin(Op::Mul, x, y), Ln::Bin(Op::Mulh, g, h)) => (x, y, g, h), _ => return };
    let (ax, ay, ag, ah) = (s.al[x], s.al[y], s.al[g], s.al[h]);
    if s.iv[j].hi != 0 || !(ax == ag && ay == ah || ax == ah && ay == ag) { return; }
    let (u, v, r) = (s.iv[x], s.iv[y], s.iv[k]);
    assert(0 <= u.lo * v.lo <= u64::MAX * u64::MAX) by (nonlinear_arith) requires u.lo <= u64::MAX, v.lo <= u64::MAX;
    let p = u.lo as u128 * v.lo as u128;
    let i = Iv { lo: if p > u64::MAX as u128 { u64::MAX } else { p as u64 }, hi: u64::MAX };
    let c = Iv { lo: 0, hi: if v.lo >= 1 { r.hi / v.lo } else { u64::MAX } };
    let d = Iv { lo: 0, hi: if u.lo >= 1 { r.hi / u.lo } else { u64::MAX } };
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies isin(i, at(ns, ks, q, k as int)) && isin(c, at(ns, ks, q, x as int)) && isin(d, at(ns, ks, q, y as int)) by {
            assert(holds(ns, ks, s0, q));
            lemma_ln(a, ks, ls@, q, k as int);
            lemma_ln(a, ks, ls@, q, j as int);
            let w = |k: usize| at(ns, ks, q, k as int);
            assert(w(s0.al@[x as int]) == w(x) && w(s0.al@[y as int]) == w(y) && w(s0.al@[g as int]) == w(g) && w(s0.al@[h as int]) == w(h));
            assert(isin(s0.iv@[k as int], w(k)) && isin(s0.iv@[j as int], w(j)) && isin(s0.iv@[x as int], w(x)) && isin(s0.iv@[y as int], w(y)));
            let (m, n) = (w(x), w(y));
            assert(m * n == n * m) by (nonlinear_arith);
            lemma_exact(m, n, u, v);
            if v.lo >= 1 {
                assert(m * v.lo <= m * n) by (nonlinear_arith) requires v.lo <= n, 0 <= m;
                vstd::arithmetic::div_mod::lemma_div_is_ordered(m * v.lo, r.hi as int, v.lo as int);
                vstd::arithmetic::div_mod::lemma_div_multiples_vanish(m as int, v.lo as int);
                assert(v.lo * m == m * v.lo) by (nonlinear_arith);
            }
            if u.lo >= 1 {
                assert(u.lo * n <= m * n) by (nonlinear_arith) requires u.lo <= m, 0 <= n;
                vstd::arithmetic::div_mod::lemma_div_is_ordered(u.lo * n, r.hi as int, u.lo as int);
                vstd::arithmetic::div_mod::lemma_div_multiples_vanish(n as int, u.lo as int);
            }
        }
    }
    narrow(s, k, i, Ghost(ns), Ghost(fs), Ghost(ks));
    narrow(s, x, c, Ghost(ns), Ghost(fs), Ghost(ks));
    narrow(s, y, d, Ghost(ns), Ghost(fs), Ghost(ks));
}

/// The difference `k` of what `j` compares: it does not wrap where the subtrahend is not the greater.
fn apart(ls: &Vec<Ln>, s: &mut St, k: usize, j: usize, Ghost(a): Ghost<Arena>, Ghost(fs): Ghost<Seq<Fact>>, Ghost(ks): Ghost<Seq<usize>>)
    requires listed(a, ks, ls@), so(a.ns@, fs, ks, *old(s)), k < ks.len(), j < ks.len(),
    ensures so(a.ns@, fs, ks, *final(s)),
{
    let ghost ns = a.ns@;
    let ghost s0 = *s;
    proof { assert(like(ns, ks, ls@[k as int], k as int) && like(ns, ks, ls@[j as int], j as int)); }
    let (x, y, g, h) = match (ls[k], ls[j]) { (Ln::Bin(Op::Sub, x, y), Ln::Bin(Op::Lt, g, h)) => (x, y, g, h), _ => return };
    let (ax, ay, ag, ah) = (s.al[x], s.al[y], s.al[g], s.al[h]);
    let lo: u64 = if ax == ag && ay == ah && s.iv[j].hi == 0 { 0 } else if ax == ah && ay == ag && s.iv[j].lo >= 1 { 1 } else { return };
    let (u, v) = (s.iv[x], s.iv[y]);
    let i = Iv { lo, hi: u.hi.saturating_sub(v.lo) };
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies isin(i, at(ns, ks, q, k as int)) by {
            assert(holds(ns, ks, s0, q));
            lemma_ln(a, ks, ls@, q, k as int);
            lemma_ln(a, ks, ls@, q, j as int);
            let w = |k: usize| at(ns, ks, q, k as int);
            assert(w(s0.al@[x as int]) == w(x) && w(s0.al@[y as int]) == w(y) && w(s0.al@[g as int]) == w(g) && w(s0.al@[h as int]) == w(h));
            assert(isin(s0.iv@[j as int], w(j)) && isin(s0.iv@[x as int], w(x)) && isin(s0.iv@[y as int], w(y)));
            vstd::arithmetic::div_mod::lemma_small_mod((w(x) - w(y)) as nat, 0x1_0000_0000_0000_0000);
        }
    }
    narrow(s, k, i, Ghost(ns), Ghost(fs), Ghost(ks));
}

/// `x & m` for a mask `m` of `n` bytes at most is a part of what the low `n` bytes of `x` are.
proof fn lemma_mask_low(x: u64, m: u64, n: u8)
    requires m <= mask_of_spec(n),
    ensures (x & m) <= x as nat % bmod(n),
{
    if n == 1 { assert(m <= 0xff ==> x & m <= x % 0x100) by (bit_vector); }
    else if n == 2 { assert(m <= 0xffff ==> x & m <= x % 0x1_0000) by (bit_vector); }
    else if n == 4 { assert(m <= 0xffff_ffff ==> x & m <= x % 0x1_0000_0000) by (bit_vector); }
    else { assert(x & m <= x) by (bit_vector); vstd::arithmetic::div_mod::lemma_small_mod(x as nat, bmod(n)); }
}

/// The mask `k` of what `j` has the low bytes of.
fn masked(ls: &Vec<Ln>, s: &mut St, k: usize, j: usize, Ghost(a): Ghost<Arena>, Ghost(fs): Ghost<Seq<Fact>>, Ghost(ks): Ghost<Seq<usize>>)
    requires listed(a, ks, ls@), so(a.ns@, fs, ks, *old(s)), k < ks.len(), j < ks.len(),
    ensures so(a.ns@, fs, ks, *final(s)),
{
    let ghost ns = a.ns@;
    let ghost s0 = *s;
    proof { assert(like(ns, ks, ls@[k as int], k as int) && like(ns, ks, ls@[j as int], j as int)); }
    let (x, y, n, z) = match (ls[k], ls[j]) { (Ln::Bin(Op::And, x, y), Ln::Low(n, z)) => (x, y, n, z), _ => return };
    if s.al[x] != s.al[z] || s.iv[y].hi > mask_of(n) { return; }
    let i = Iv { lo: 0, hi: s.iv[j].hi };
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies isin(i, at(ns, ks, q, k as int)) by {
            assert(holds(ns, ks, s0, q));
            lemma_ln(a, ks, ls@, q, k as int);
            lemma_ln(a, ks, ls@, q, j as int);
            let w = |k: usize| at(ns, ks, q, k as int);
            assert(w(s0.al@[x as int]) == w(x) && w(s0.al@[z as int]) == w(z));
            assert(isin(s0.iv@[j as int], w(j)) && isin(s0.iv@[y as int], w(y)));
            lemma_mask_low(w(x), w(y), n);
        }
    }
    narrow(s, k, i, Ghost(ns), Ghost(fs), Ghost(ks));
}

/// `x & c` is 0 where `x & d` is, and `x` is below the bits of `c` that `d` lacks.
proof fn lemma_bits(x: u64, c: u64, d: u64, h: u64)
    requires x & d == 0, x <= h, c & !d == 0 || h < (c & !d) & sub(0, c & !d),
    ensures x & c == 0,
{
    let e = c & !d;
    let l = e & sub(0, e);
    assert(x & e == 0) by (bit_vector) requires x <= h, l == e & sub(0, e), e == 0 || h < l;
    assert(x & c == 0) by (bit_vector) requires x & d == 0, x & e == 0, e == c & !d;
}

/// Two masks of one term: LLVM tests the low bits of an address and its high ones at once.
fn masks(ls: &Vec<Ln>, s: &mut St, k: usize, j: usize, Ghost(a): Ghost<Arena>, Ghost(fs): Ghost<Seq<Fact>>, Ghost(ks): Ghost<Seq<usize>>)
    requires listed(a, ks, ls@), so(a.ns@, fs, ks, *old(s)), k < ks.len(), j < ks.len(),
    ensures so(a.ns@, fs, ks, *final(s)),
{
    let ghost ns = a.ns@;
    let ghost s0 = *s;
    proof { assert(like(ns, ks, ls@[k as int], k as int) && like(ns, ks, ls@[j as int], j as int)); }
    let (x, y, u, v) = match (ls[k], ls[j]) { (Ln::Bin(Op::And, x, y), Ln::Bin(Op::And, u, v)) => (x, y, u, v), _ => return };
    let (c, d) = (s.iv[y], s.iv[v]);
    if s.al[x] != s.al[u] || c.lo != c.hi || d.lo != d.hi || s.iv[j].hi != 0 { return; }
    let e = c.lo & !d.lo;
    if e != 0 && s.iv[x].hi >= e & 0u64.wrapping_sub(e) { return; }
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies at(ns, ks, q, k as int) == 0 by {
            assert(holds(ns, ks, s0, q));
            lemma_ln(a, ks, ls@, q, k as int);
            lemma_ln(a, ks, ls@, q, j as int);
            let w = |k: usize| at(ns, ks, q, k as int);
            assert(w(s0.al@[x as int]) == w(x) && w(s0.al@[u as int]) == w(u));
            assert(isin(s0.iv@[j as int], w(j)) && isin(s0.iv@[y as int], w(y)) && isin(s0.iv@[v as int], w(v)) && isin(s0.iv@[x as int], w(x)));
            crate::iv::lemma_neg(e);
            lemma_bits(w(x), w(y), w(v), s0.iv@[x as int].hi);
        }
    }
    narrow(s, k, pt(0), Ghost(ns), Ghost(fs), Ghost(ks));
}

/// Two comparisons of the same values, two loads of one place, and the halves of a product.
fn pair1(ls: &Vec<Ln>, s: &mut St, k: usize, j: usize, Ghost(a): Ghost<Arena>, Ghost(fs): Ghost<Seq<Fact>>, Ghost(ks): Ghost<Seq<usize>>)
    requires listed(a, ks, ls@), so(a.ns@, fs, ks, *old(s)), k < ks.len(), j < ks.len(),
    ensures so(a.ns@, fs, ks, *final(s)),
{
    let ghost ns = a.ns@;
    let ghost s0 = *s;
    proof {
        assert(like(ns, ks, ls@[k as int], k as int) && like(ns, ks, ls@[j as int], j as int));
        assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies forall|i: int| 0 <= i < ks.len() ==> at(ns, ks, q, #[trigger] s0.al@[i] as int) == at(ns, ks, q, i) by { assert(holds(ns, ks, s0, q)); }
    }
    match (ls[k], ls[j]) {
        (Ln::Bin(Op::Mul, _, _), Ln::Bin(Op::Mulh, _, _)) => { exact(ls, s, k, j, Ghost(a), Ghost(fs), Ghost(ks)); },
        (Ln::Bin(Op::And, _, _), Ln::Bin(Op::And, _, _)) => { masks(ls, s, k, j, Ghost(a), Ghost(fs), Ghost(ks)); },
        (Ln::Bin(Op::Sub, _, _), Ln::Bin(Op::Lt, _, _)) => { apart(ls, s, k, j, Ghost(a), Ghost(fs), Ghost(ks)); },
        (Ln::Bin(op, x, y), Ln::Bin(p, u, v)) => {
            if op_eq(op, p) && s.al[x] == s.al[u] && s.al[y] == s.al[v] {
                proof {
                    assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies at(ns, ks, q, k as int) == at(ns, ks, q, j as int) by {
                        lemma_ln(a, ks, ls@, q, k as int);
                        lemma_ln(a, ks, ls@, q, j as int);
                        assert(at(ns, ks, q, s0.al@[x as int] as int) == at(ns, ks, q, x as int) && at(ns, ks, q, s0.al@[y as int] as int) == at(ns, ks, q, y as int));
                        assert(at(ns, ks, q, s0.al@[u as int] as int) == at(ns, ks, q, u as int) && at(ns, ks, q, s0.al@[v as int] as int) == at(ns, ks, q, v as int));
                    }
                }
                join(s, k, j, Ghost(ns), Ghost(fs), Ghost(ks));
            }
        },
        (Ln::Load(n, x), Ln::Load(w, u)) => {
            if s.al[x] == s.al[u] && n < w && (n == 1 || n == 2 || n == 4) && (w == 2 || w == 4 || w == 8) {
                let (r, i) = (s.iv[k], s.iv[j]);
                let (d, e) = (low_up(n, i), low_down(n, r, i));
                let whole = i.hi <= mask_of(n);
                proof {
                    assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies isin(d, at(ns, ks, q, k as int)) && isin(e, at(ns, ks, q, j as int)) && (whole ==> at(ns, ks, q, k as int) == at(ns, ks, q, j as int)) by {
                        assert(holds(ns, ks, s0, q));
                        lemma_ln(a, ks, ls@, q, k as int);
                        lemma_ln(a, ks, ls@, q, j as int);
                        assert(at(ns, ks, q, s0.al@[x as int] as int) == at(ns, ks, q, x as int) && at(ns, ks, q, s0.al@[u as int] as int) == at(ns, ks, q, u as int));
                        lemma_part(q.mem, at(ns, ks, q, x as int), n, w);
                        assert(isin(s0.iv@[k as int], at(ns, ks, q, k as int)));
                        assert(isin(s0.iv@[j as int], at(ns, ks, q, j as int)));
                        if whole { vstd::arithmetic::div_mod::lemma_small_mod(at(ns, ks, q, j as int) as nat, bmod(n)); }
                    }
                }
                narrow(s, k, d, Ghost(ns), Ghost(fs), Ghost(ks));
                narrow(s, j, e, Ghost(ns), Ghost(fs), Ghost(ks));
                if whole { join(s, k, j, Ghost(ns), Ghost(fs), Ghost(ks)); }
            }
        },
        (Ln::Bin(Op::And, _, _), Ln::Low(..)) => { masked(ls, s, k, j, Ghost(a), Ghost(fs), Ghost(ks)); },
        (Ln::Low(..), Ln::Low(..)) => { lows1(ls, s, k, j, Ghost(a), Ghost(fs), Ghost(ks)); },
        _ => {},
    }
}

/// Both ways, until nothing changes, or `n` times. `ps`: the pairs worth a look (`pair1`); `cs`: the comparisons.
fn carry(ls: &Vec<Ln>, s: &mut St, ps: &Vec<(usize, usize)>, cs: &Vec<usize>, n: u32, Ghost(a): Ghost<Arena>, Ghost(fs): Ghost<Seq<Fact>>, Ghost(ks): Ghost<Seq<usize>>)
    requires listed(a, ks, ls@), so(a.ns@, fs, ks, *old(s)), n < 1000,
    ensures so(a.ns@, fs, ks, *final(s)),
{
    let mut i = 0;
    let l = ls.len();
    while i < n
        invariant listed(a, ks, ls@), so(a.ns@, fs, ks, *s), l == ks.len(), i <= n, n < 1000,
        decreases n - i,
    {
        s.new = false;
        let mut k = 0;
        while k < l
            invariant listed(a, ks, ls@), so(a.ns@, fs, ks, *s), l == ks.len(), k <= l,
            decreases l - k,
        {
            up1(ls, s, k, Ghost(a), Ghost(fs), Ghost(ks));
            k += 1;
        }
        let mut j = 0;
        while j < ps.len()
            invariant listed(a, ks, ls@), so(a.ns@, fs, ks, *s), l == ks.len(), k <= l,
            decreases ps.len() - j,
        {
            let p = ps[j];
            if p.0 < l && p.1 < l { pair1(ls, s, p.0, p.1, Ghost(a), Ghost(fs), Ghost(ks)); }
            j += 1;
        }
        if s.twin { twins(ls, s, cs, Ghost(a), Ghost(fs), Ghost(ks)); }
        while k > 0
            invariant listed(a, ks, ls@), so(a.ns@, fs, ks, *s), l == ks.len(), k <= l,
            decreases k,
        {
            k -= 1;
            down1(ls, s, k, Ghost(a), Ghost(fs), Ghost(ks));
        }
        if s.bad || !s.new { return; }
        i += 1;
    }
}

/// Each comparison with those before it whose sides may have the same values: `head` has the last one of these by a number made of the two values', `prev` the one before.
fn twins(ls: &Vec<Ln>, s: &mut St, cs: &Vec<usize>, Ghost(a): Ghost<Arena>, Ghost(fs): Ghost<Seq<Fact>>, Ghost(ks): Ghost<Seq<usize>>)
    requires listed(a, ks, ls@), so(a.ns@, fs, ks, *old(s)),
    ensures so(a.ns@, fs, ks, *final(s)),
{
    let l = ls.len();
    let (mut head, mut prev): (Vec<usize>, Vec<usize>) = (Vec::with_capacity(l), Vec::with_capacity(cs.len()));
    while head.len() < l
        decreases l - head.len(),
    {
        head.push(0);
    }
    let mut i = 0;
    while i < cs.len()
        invariant listed(a, ks, ls@), so(a.ns@, fs, ks, *s), l == ks.len(), i <= cs@.len(), prev@.len() == i,
        decreases cs.len() - i,
    {
        let c = cs[i];
        let x = if c < l { if let Ln::Bin(_, x, y) = ls[c] { if x < s.al.len() && y < s.al.len() { s.al[x].wrapping_mul(31).wrapping_add(s.al[y]) % l } else { l } } else { l } } else { l };
        // one more than the place in `cs`
        let mut j = if x < head.len() { head[x] } else { 0 };
        prev.push(j);
        if x < head.len() { head.set(x, i + 1); }
        while j > 0
            invariant listed(a, ks, ls@), so(a.ns@, fs, ks, *s), l == ks.len(), i < cs@.len(), prev@.len() == i + 1, c == cs@[i as int],
            decreases j,
        {
            if j - 1 >= prev.len() { break; }
            let d = cs[j - 1];
            if c < l && d < l {
                pair1(ls, s, c, d, Ghost(a), Ghost(fs), Ghost(ks));
                // the others that it is alike have been put with that one
                if s.al[c] == s.al[d] { break; }
            }
            let k = prev[j - 1];
            j = if k < j { k } else { 0 };
        }
        i += 1;
    }
}

fn copy(s: &St, Ghost(ks): Ghost<Seq<usize>>) -> (r: St)
    requires shaped(ks, *s),
    ensures r.iv@ == s.iv@, r.al@ == s.al@, r.bad == s.bad,
{
    let (mut iv, mut al): (Vec<Iv>, Vec<usize>) = (Vec::with_capacity(s.iv.len()), Vec::with_capacity(s.iv.len()));
    let mut k = 0;
    while k < s.iv.len()
        invariant shaped(ks, *s), k <= s.iv@.len(), iv@ =~= s.iv@.take(k as int), al@ =~= s.al@.take(k as int),
        decreases s.iv.len() - k,
    {
        iv.push(s.iv[k]);
        al.push(s.al[k]);
        k += 1;
    }
    proof { assert(iv@ =~= s.iv@); assert(al@ =~= s.al@); }
    St { iv, al, bad: s.bad, new: false, twin: s.twin }
}

/// The `k`th is not `v`: it would leave nothing.
fn not_so(ls: &Vec<Ln>, s: &St, ps: &Vec<(usize, usize)>, cs: &Vec<usize>, k: usize, v: u64, Ghost(a): Ghost<Arena>, Ghost(fs): Ghost<Seq<Fact>>, Ghost(ks): Ghost<Seq<usize>>) -> (r: bool)
    requires listed(a, ks, ls@), so(a.ns@, fs, ks, *s), k < ks.len(),
    ensures r ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs) ==> at(a.ns@, ks, q, k as int) != v,
{
    let ghost ns = a.ns@;
    let ghost f2 = fs.push(Fact { t: ks[k as int], v });
    let mut s2 = copy(s, Ghost(ks));
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(ns, q, f2) implies facts_ok(ns, q, fs) && at(ns, ks, q, k as int) == v by {
            assert(f2[fs.len() as int].t == ks[k as int]);
            assert forall|j: int| 0 <= j < fs.len() implies val(ns, q, (#[trigger] fs[j]).t) == fs[j].v by { assert(f2[j] == fs[j]); }
        }
        assert forall|q: Rho| #[trigger] facts_ok(ns, q, f2) implies holds(ns, ks, s2, q) by { assert(holds(ns, ks, *s, q)); }
    }
    narrow(&mut s2, k, pt(v), Ghost(ns), Ghost(f2), Ghost(ks));
    if !s2.bad { carry(ls, &mut s2, ps, cs, 12, Ghost(a), Ghost(f2), Ghost(ks)); }
    proof {
        if s2.bad {
            assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies at(ns, ks, q, k as int) != v by {
                if at(ns, ks, q, k as int) == v {
                    assert forall|j: int| 0 <= j < f2.len() implies val(ns, q, (#[trigger] f2[j]).t) == f2[j].v by { if j < fs.len() { assert(f2[j] == fs[j]); } }
                    assert(facts_ok(ns, q, f2));
                    assert(holds(ns, ks, s2, q));
                }
            }
        }
    }
    s2.bad
}

/// The places of the terms that the facts speak of.
struct Lst { ks: Vec<usize>, ls: Vec<Ln>, pos: Vec<usize> }

/// A product of two terms of which none is a constant: `this * that == 0` says that one of the two is.
fn product(a: &Arena, t: usize) -> (r: bool) {
    if t >= a.ns.len() { return false; }
    match a.ns[t] { Node::Bin(Op::Mul, x, y) => x < a.ns.len() && y < a.ns.len() && !matches!(a.ns[x], Node::Const(_)) && !matches!(a.ns[y], Node::Const(_)), _ => false }
}

/// The facts that the high half of a product is 0.
fn halves(a: &Arena, fs: &Vec<Fact>) -> (r: Vec<(usize, usize)>)
    requires a.wf(), facts_in(a.ns@, fs@),
{
    let mut r: Vec<(usize, usize)> = Vec::new();
    let mut j = 0;
    while j < fs.len()
        invariant facts_in(a.ns@, fs@),
        decreases fs.len() - j,
    {
        if fs[j].v == 0 { if let Node::Bin(Op::Mulh, x, y) = a.ns[fs[j].t] { r.push((x, y)); } }
        j += 1;
    }
    r
}

/// The product at `t` is one of those.
fn halved(a: &Arena, hs: &Vec<(usize, usize)>, t: usize) -> (r: bool) {
    if t >= a.ns.len() { return false; }
    let (x, y) = match a.ns[t] { Node::Bin(_, x, y) => (x, y), _ => return false };
    let mut j = 0;
    while j < hs.len()
        decreases hs.len() - j,
    {
        let (u, v) = hs[j];
        if u == x && v == y || u == y && v == x { return true; }
        j += 1;
    }
    false
}

fn list(a: &Arena, fs: &Vec<Fact>) -> (r: Lst)
    requires a.wf(), facts_in(a.ns@, fs@),
    ensures listed(*a, r.ks@, r.ls@), r.pos@.len() == a.ns@.len(),
{
    let n = a.ns.len();
    let mut on: Vec<bool> = Vec::with_capacity(n);
    let mut pos: Vec<usize> = Vec::with_capacity(n);
    let mut i = 0;
    while i < n
        invariant i <= n, on@.len() == i, pos@.len() == i, n == a.ns@.len(),
        decreases n - i,
    {
        on.push(false);
        pos.push(0);
        i += 1;
    }
    let hs = halves(a, fs);
    let mut j = 0;
    while j < fs.len()
        invariant on@.len() == n, n == a.ns@.len(), facts_in(a.ns@, fs@),
        decreases fs.len() - j,
    {
        // what is so only if something else is tells of memory: that a new block is apart from the others, what is in a place; not so a product of numbers, whose high half is known to be 0
        if !(fs[j].v == 0 && product(a, fs[j].t)) || halved(a, &hs, fs[j].t) { on.set(fs[j].t, true); }
        j += 1;
    }
    while i > 0
        invariant i <= n, on@.len() == n, n == a.ns@.len(), a.wf(),
        decreases i,
    {
        i -= 1;
        if on[i] {
            proof { assert(node_ok(a.ns@[i as int], i as int)); }
            match a.ns[i] {
                Node::Bin(_, x, y) => { on.set(x, true); on.set(y, true); },
                Node::Low(_, x) | Node::Load(_, x) => { on.set(x, true); },
                _ => {},
            }
        }
    }
    let (mut ks, mut ls): (Vec<usize>, Vec<Ln>) = (Vec::new(), Vec::new());
    while i < n
        invariant i <= n, on@.len() == n, pos@.len() == n, n == a.ns@.len(), listed(*a, ks@, ls@),
        decreases n - i,
    {
        if on[i] {
            proof { assert(node_ok(a.ns@[i as int], i as int)); }
            let k = ks.len();
            let l = match a.ns[i] {
                Node::Const(c) => Ln::Is(c),
                Node::Bin(op, x, y) => { let (u, v) = (pos[x], pos[y]); if u < k && v < k && ks[u] == x && ks[v] == y { Ln::Bin(op, u, v) } else { Ln::Top } },
                Node::Low(w, x) => { let u = pos[x]; if u < k && ks[u] == x { Ln::Low(w, u) } else { Ln::Top } },
                Node::Load(w, x) => { let u = pos[x]; if u < k && ks[u] == x { Ln::Load(w, u) } else { Ln::Top } },
                _ => Ln::Top,
            };
            let ghost (k0, l0) = (ks@, ls@);
            pos.set(i, k);
            ks.push(i);
            ls.push(l);
            proof { assert forall|m: int| 0 <= m < ls@.len() implies like(a.ns@, ks@, #[trigger] ls@[m], m) by { if m < k { assert(like(a.ns@, k0, l0[m], m)); } } }
        }
        i += 1;
    }
    Lst { ks, ls, pos }
}

/// What the `x`th is, without a constant that is added.
fn first(ls: &Vec<Ln>, x: usize) -> (r: usize) {
    if x < ls.len() { if let Ln::Bin(Op::Add, y, z) = ls[x] { if z < ls.len() { if let Ln::Is(_) = ls[z] { return y; } } } }
    x
}

/// What the `x`th is a truncation of.
fn whole(ls: &Vec<Ln>, x: usize) -> (r: usize) {
    if x < ls.len() { if let Ln::Low(_, y) = ls[x] { return y; } }
    x
}

/// The comparisons, and the pairs of loads of one place, of low bytes of sums that differ by a constant, of the halves of a product, of a difference and the comparison of its operands, and of a mask and a truncation or another mask.
fn picks(ls: &Vec<Ln>) -> (r: (Vec<usize>, Vec<(usize, usize)>))
{
    let (mut cs, mut ld, mut ps): (Vec<usize>, Vec<usize>, Vec<(usize, usize)>) = (Vec::new(), Vec::new(), Vec::new());
    let (mut lo, mut mu, mut su, mut an): (Vec<usize>, Vec<usize>, Vec<usize>, Vec<usize>) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let mut k = 0;
    while k < ls.len()
        decreases ls.len() - k,
    {
        match ls[k] {
            Ln::Bin(Op::Lt, _, _) | Ln::Bin(Op::Eq, _, _) | Ln::Bin(Op::Slt, _, _) => { cs.push(k); },
            Ln::Load(n, x) => {
                let mut j = 0;
                while j < ld.len()
                    invariant k < ls@.len(),
                    decreases ld.len() - j,
                {
                    let i = ld[j];
                    if i < ls.len() { if let Ln::Load(w, y) = ls[i] { if x == y { if n < w { ps.push((k, i)); } else { ps.push((i, k)); } } } }
                    j += 1;
                }
                ld.push(k);
            },
            Ln::Bin(Op::Mul, x, y) | Ln::Bin(Op::Mulh, x, y) => {
                let mut j = 0;
                while j < mu.len()
                    invariant k < ls@.len(),
                    decreases mu.len() - j,
                {
                    let i = mu[j];
                    if i < ls.len() {
                        let l = matches!(ls[k], Ln::Bin(Op::Mul, _, _));
                        if let Ln::Bin(o, u, v) = ls[i] { if (x == u && y == v || x == v && y == u) && l != matches!(o, Op::Mul) { if l { ps.push((k, i)); } else { ps.push((i, k)); } } }
                    }
                    j += 1;
                }
                mu.push(k);
            },
            Ln::Low(n, x) => {
                let b = first(ls, x);
                let mut j = 0;
                while j < lo.len()
                    invariant k < ls@.len(),
                    decreases lo.len() - j,
                {
                    let i = lo[j];
                    if i < ls.len() { if let Ln::Low(w, y) = ls[i] { if n == w && first(ls, y) == b { ps.push((k, i)); } } }
                    j += 1;
                }
                lo.push(k);
            },
            Ln::Bin(Op::Sub, _, _) => { su.push(k); },
            Ln::Bin(Op::And, _, _) => { an.push(k); },
            _ => {},
        }
        k += 1;
    }
    let mut k = 0;
    while k < su.len()
        decreases su.len() - k,
    {
        if su[k] < ls.len() { if let Ln::Bin(_, x, y) = ls[su[k]] {
            let (x, y) = (whole(ls, x), whole(ls, y));
            let mut j = 0;
            while j < cs.len()
                invariant k < su@.len(),
                decreases cs.len() - j,
            {
                if cs[j] < ls.len() { if let Ln::Bin(Op::Lt, u, v) = ls[cs[j]] {
                    let (u, v) = (whole(ls, u), whole(ls, v));
                    if x == u && y == v || x == v && y == u { ps.push((su[k], cs[j])); }
                } }
                j += 1;
            }
        } }
        k += 1;
    }
    let mut k = 0;
    while k < an.len()
        decreases an.len() - k,
    {
        if an[k] < ls.len() { if let Ln::Bin(_, x, _) = ls[an[k]] {
            let mut j = 0;
            while j < lo.len()
                invariant k < an@.len(),
                decreases lo.len() - j,
            {
                if lo[j] < ls.len() { if let Ln::Low(_, z) = ls[lo[j]] { if x == z { ps.push((an[k], lo[j])); } } }
                j += 1;
            }
            let mut j = 0;
            while j < an.len()
                invariant k < an@.len(),
                decreases an.len() - j,
            {
                if j != k && an[j] < ls.len() { if let Ln::Bin(_, z, _) = ls[an[j]] { if x == z { ps.push((an[k], an[j])); } } }
                j += 1;
            }
        } }
        k += 1;
    }
    (cs, ps)
}

fn begin(ls: &Vec<Ln>, fs: &Vec<Fact>, pos: &Vec<usize>, ks: &Vec<usize>, Ghost(a): Ghost<Arena>) -> (s: St)
    requires listed(a, ks@, ls@), facts_in(a.ns@, fs@), pos@.len() == a.ns@.len(),
    ensures so(a.ns@, fs@, ks@, s),
{
    let ghost ns = a.ns@;
    let (mut iv, mut al): (Vec<Iv>, Vec<usize>) = (Vec::new(), Vec::new());
    let t = top();
    let mut k = 0;
    while k < ks.len()
        invariant k <= ks@.len(), iv@.len() == k, al@.len() == k, forall|j: int| 0 <= j < k ==> #[trigger] iv@[j] == t, forall|j: int| 0 <= j < k ==> #[trigger] al@[j] == j,
        decreases ks.len() - k,
    {
        iv.push(t);
        al.push(k);
        k += 1;
    }
    let mut s = St { iv, al, bad: false, new: false, twin: false };
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs@) implies holds(ns, ks@, s, q) by {
            assert forall|j: int| 0 <= j < ks@.len() implies isin(#[trigger] s.iv@[j], at(ns, ks@, q, j)) by { assert(isin(t, at(ns, ks@, q, j))); }
        }
    }
    let mut j = 0;
    while j < fs.len()
        invariant so(ns, fs@, ks@, s), pos@.len() == ns.len(), facts_in(ns, fs@), ns == a.ns@,
        decreases fs.len() - j,
    {
        let f = fs[j];
        let k = pos[f.t];
        if k < ks.len() && ks[k] == f.t { narrow(&mut s, k, pt(f.v), Ghost(ns), Ghost(fs@), Ghost(ks@)); }
        j += 1;
    }
    s
}

/// **No valuation meets the facts.** `n`: how many comparisons may be tried.
pub fn refute(a: &Arena, fs: &Vec<Fact>, n: u32) -> (r: bool)
    requires a.wf(), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| !#[trigger] facts_ok(a.ns@, q, fs@),
{
    let Lst { ks, ls, pos } = list(a, fs);
    let (cs, ps) = picks(&ls);
    let mut s = begin(&ls, fs, &pos, &ks, Ghost(*a));
    // a bound that doubles from round to round, as from `2 * x <= x + 1`, is through all 64 bits after that many
    if !s.bad { carry(&ls, &mut s, &ps, &cs, 160, Ghost(*a), Ghost(fs@), Ghost(ks@)); }
    let mut left = n;
    let mut more = true;
    while more && !s.bad && left > 0
        invariant a.wf(), listed(*a, ks@, ls@), so(a.ns@, fs@, ks@, s),
        decreases left,
    {
        more = false;
        let ghost l0 = left;
        let mut i = 0;
        while i < cs.len() && !s.bad && left > 0
            invariant a.wf(), listed(*a, ks@, ls@), so(a.ns@, fs@, ks@, s), i <= cs@.len(), left <= l0,
            decreases cs.len() - i,
        {
            let c = cs[i];
            i += 1;
            if c < ks.len() && s.iv[c].lo == 0 && s.iv[c].hi == 1 {
                left -= 1;
                let v: u64 = if not_so(&ls, &s, &ps, &cs, c, 1, Ghost(*a), Ghost(fs@), Ghost(ks@)) { 0 } else if not_so(&ls, &s, &ps, &cs, c, 0, Ghost(*a), Ghost(fs@), Ghost(ks@)) { 1 } else { continue; };
                proof { assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies at(a.ns@, ks@, q, c as int) == v by { assert(holds(a.ns@, ks@, s, q)); assert(isin(s.iv@[c as int], at(a.ns@, ks@, q, c as int))); } }
                narrow(&mut s, c, pt(v), Ghost(a.ns@), Ghost(fs@), Ghost(ks@));
                carry(&ls, &mut s, &ps, &cs, 12, Ghost(*a), Ghost(fs@), Ghost(ks@));
                more = true;
            }
        }
        if left == 0 { more = false; }
        else { left -= 1; }
    }
    proof { if s.bad { assert forall|q: Rho| !#[trigger] facts_ok(a.ns@, q, fs@) by { if facts_ok(a.ns@, q, fs@) { assert(holds(a.ns@, ks@, s, q)); } } } }
    s.bad
}

} // verus!
