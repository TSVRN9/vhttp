//! **Two places whose distance the facts bound** (docs/x86/calls.md §2.4a): a store to `v[len]` with `len < 4` is before the field `len` itself, which lies after the four elements. The distance of the two
//! addresses is a sum of terms with constant factors (`tv_lin::diff`); the factors are taken with their sign, and an interval for each term gives one for the sum.
#[cfg(verus_keep_ghost)]
use crate::ef_apart::none_shared;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_lin::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// `c` as a signed number.
pub open spec fn sgn(c: u64) -> int { if c < 0x8000_0000_0000_0000 { c as int } else { c - md() } }

pub open spec fn ssum(ns: Seq<Node>, q: Rho, s: Seq<(usize, u64)>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { ssum(ns, q, s.drop_last()) + sgn(s.last().1) * val(ns, q, s.last().0) }
}

proof fn lemma_sgn(c: u64)
    ensures cg(sgn(c), c as int),
{
    if c >= 0x8000_0000_0000_0000 { vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(c - md(), md()); }
}

proof fn lemma_ssum(ns: Seq<Node>, q: Rho, s: Seq<(usize, u64)>)
    ensures cg(ssum(ns, q, s), lsum(ns, q, s)),
    decreases s.len(),
{
    if s.len() > 0 {
        let (c, v) = (s.last().1, val(ns, q, s.last().0) as int);
        lemma_ssum(ns, q, s.drop_last());
        lemma_sgn(c);
        lemma_cg_mul(sgn(c), c as int, v, v);
        lemma_cg_add(ssum(ns, q, s.drop_last()), lsum(ns, q, s.drop_last()), sgn(c) * v, c * v);
    }
}

fn sgn_x(c: u64) -> (r: i128)
    ensures r == sgn(c),
{
    if c < 0x8000_0000_0000_0000 { c as i128 } else { c as i128 - 0x1_0000_0000_0000_0000 }
}

/// A distance `d` between the two, and no byte is in both.
proof fn lemma_apart(y: u64, n: int, at: u64, k: int, d: int)
    requires cg(d, at - y), 0 <= n < 256, 0 <= k < 256, n <= d <= md() - k || n - md() <= d <= -k,
    ensures none_shared(y, n, at, k),
{
    assert forall|b: int, c: int| 0 <= b < n && 0 <= c < k implies #[trigger] wrap(y + b) != #[trigger] wrap(at + c) by {
        if wrap(y + b) == wrap(at + c) {
            lemma_cg_add(at + c, y + b, y + b, y + b);
            lemma_cg_add(d, at - y, c - b, c - b);
            assert((at + c) - (y + b) == (at - y) + (c - b));
            let e = d + (c - b);
            assert(cg(e, 0));
            assert(0int % md() == 0) by { vstd::arithmetic::div_mod::lemma_small_mod(0, md() as nat); }
            if e > 0 { vstd::arithmetic::div_mod::lemma_small_mod(e as nat, md() as nat); } else {
                vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(e, md());
                vstd::arithmetic::div_mod::lemma_small_mod((e + md()) as nat, md() as nat);
            }
        }
    }
}

/// How large a term and its factor may be.
const TERM: u64 = 0x100_0000_0000;
const FACTOR: i128 = 0x10_0000;

/// One more term of the sum.
proof fn lemma_term(s: int, v: int, l: int, h: int)
    requires -0x10_0000 < s < 0x10_0000, 0 <= l <= v <= h < 0x100_0000_0000,
    ensures
        s >= 0 ==> s * l <= s * v <= s * h, s < 0 ==> s * h <= s * v <= s * l, -0x1000_0000_0000_0000 < s * l < 0x1000_0000_0000_0000, -0x1000_0000_0000_0000 < s * h < 0x1000_0000_0000_0000,
{
    if s >= 0 {
        assert(s * l <= s * v <= s * h) by (nonlinear_arith) requires s >= 0, l <= v <= h;
        assert(0 <= s * l && s * h < 0x1000_0000_0000_0000) by (nonlinear_arith) requires 0 <= s < 0x10_0000, 0 <= l, 0 <= h < 0x100_0000_0000;
    } else {
        assert(s * h <= s * v <= s * l) by (nonlinear_arith) requires s < 0, l <= v <= h;
        assert(s * l <= 0 && s * h > -0x1000_0000_0000_0000) by (nonlinear_arith) requires -0x10_0000 < s < 0, 0 <= l, 0 <= h < 0x100_0000_0000;
    }
}

/// Between which numbers the facts have a sum, its factors with their sign.
pub fn spread(a: &Arena, fs: &Vec<Fact>, l: &Lin) -> (r: Option<(i128, i128)>)
    requires a.wf(), facts_in(a.ns@, fs@), lin_in(a.ns@, *l),
    ensures r matches Some((lo, hi)) ==> -0xf000_0000_0000_0000 <= lo <= hi <= 0xf000_0000_0000_0000 && forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> lo <= sgn(l.k) + ssum(a.ns@, q, l.ts@) <= hi,
{
    if l.ts.len() > 4 { return None; }
    let z = sgn_x(l.k);
    let (mut lo, mut hi) = (z, z);
    let mut i: usize = 0;
    while i < l.ts.len()
        invariant
            i <= l.ts@.len() <= 4, a.wf(), facts_in(a.ns@, fs@), lin_in(a.ns@, *l), z == sgn(l.k), -0x8000_0000_0000_0000 <= z < 0x8000_0000_0000_0000,
            z - i * 0x1000_0000_0000_0000 <= lo <= hi <= z + i * 0x1000_0000_0000_0000,
            forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> lo <= z + ssum(a.ns@, q, l.ts@.take(i as int)) <= hi,
        decreases l.ts@.len() - i,
    {
        let (t, c) = l.ts[i];
        proof { assert(l.ts@[i as int].0 < a.ns@.len()); }
        let s = sgn_x(c);
        let (x0, x1) = range(a, fs, t);
        if x1 >= TERM || x0 > x1 || s >= FACTOR || s <= -FACTOR { return None; }
        let ghost (lo0, hi0) = (lo, hi);
        proof { lemma_term(s as int, x0 as int, x0 as int, x1 as int); }
        if s >= 0 { lo = lo + s * x0 as i128; hi = hi + s * x1 as i128; } else { lo = lo + s * x1 as i128; hi = hi + s * x0 as i128; }
        proof {
            let (t0, t1) = (l.ts@.take(i as int), l.ts@.take(i + 1));
            assert(t1.drop_last() =~= t0 && t1.last() == l.ts@[i as int]);
            assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies lo <= z + ssum(a.ns@, q, t1) <= hi by {
                assert(lo0 <= z + ssum(a.ns@, q, t0) <= hi0);
                lemma_term(s as int, val(a.ns@, q, t) as int, x0 as int, x1 as int);
            }
        }
        i += 1;
    }
    proof { assert(l.ts@.take(i as int) =~= l.ts@); }
    Some((lo, hi))
}

/// The facts show that the `n` bytes at `y` and the `k` at `at` share none.
pub fn apart(a: &Arena, fs: &Vec<Fact>, y: usize, n: u8, at: usize, k: u8) -> (r: bool)
    requires a.wf(), a.has(y), a.has(at), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> none_shared(val(a.ns@, q, y), n as int, val(a.ns@, q, at), k as int),
{
    let l = diff(a, at, y);
    let Some((lo, hi)) = spread(a, fs, &l) else { return false; };
    let (n0, k0) = (n as i128, k as i128);
    if !((n0 <= lo && hi <= 0x1_0000_0000_0000_0000 - k0) || (n0 - 0x1_0000_0000_0000_0000 <= lo && hi <= -k0)) || n == 255 || k == 255 { return false; }
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies none_shared(val(a.ns@, q, y), n as int, val(a.ns@, q, at), k as int) by {
            let d = lemma_sum_is(a.ns@, q, l, val(a.ns@, q, at) - val(a.ns@, q, y));
            lemma_apart(val(a.ns@, q, y), n as int, val(a.ns@, q, at), k as int, d);
        }
    }
    true
}

/// The sum with signs is the sum.
proof fn lemma_sum_is(ns: Seq<Node>, q: Rho, l: Lin, x: int) -> (d: int)
    requires cg(lval(ns, q, l), x),
    ensures d == sgn(l.k) + ssum(ns, q, l.ts@), cg(d, x),
{
    lemma_ssum(ns, q, l.ts@);
    lemma_sgn(l.k);
    lemma_cg_add(sgn(l.k), l.k as int, ssum(ns, q, l.ts@), lsum(ns, q, l.ts@));
    sgn(l.k) + ssum(ns, q, l.ts@)
}

/// `y` is `lo` to `hi` bytes past `p`.
pub open spec fn off_in(ns: Seq<Node>, fs: Seq<Fact>, y: usize, p: usize, lo: int, hi: int) -> bool {
    forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> exists|i: int| lo <= i <= hi && val(ns, q, y) == #[trigger] wrap(val(ns, q, p) + i)
}

/// How far `y` is past `p`, by what the facts say of its index.
pub fn off_of(a: &Arena, fs: &Vec<Fact>, y: usize, p: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(y), a.has(p), facts_in(a.ns@, fs@),
    ensures r matches Some(hi) ==> off_in(a.ns@, fs@, y, p, 0, hi as int),
{
    let l = diff(a, y, p);
    let (lo, hi) = spread(a, fs, &l)?;
    if lo < 0 { return None; }
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies exists|i: int| 0 <= i <= hi && val(a.ns@, q, y) == #[trigger] wrap(val(a.ns@, q, p) + i) by {
            let (u, v) = (val(a.ns@, q, y), val(a.ns@, q, p));
            let d = lemma_sum_is(a.ns@, q, l, u - v);
            lemma_cg_add(d, u - v, v as int, v as int);
            vstd::arithmetic::div_mod::lemma_small_mod(u as nat, md() as nat);
            assert(wrap(v + d) == u);
        }
    }
    Some(hi as u64)
}

} // verus!
