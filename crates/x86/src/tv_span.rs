//! **Sums as integers** (docs/x86/calls.md §2.4a). MIR computes `0x100 + a - b - e` in 16 bits and LLVM `a - (b + e) + 0x100` in 32, each cut to its width at every step. Where the integer that the sum
//! stands for lies between 0 and the largest word of the width, whatever the parts may be, the cuts take nothing away and both are the plain sum.
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// The constant `c` in `n` bytes, with a sign.
pub open spec fn signed(n: u8, c: u64) -> int { let r = c as int % bmod(n) as int; if r > bmod(n) / 2 { r - bmod(n) } else { r } }

/// What `t` stands for as a sum of `n` bytes.
pub open spec fn iv(ns: Seq<Node>, q: Rho, n: u8, t: usize, fuel: nat) -> int
    decreases fuel,
{
    if fuel == 0 { val(ns, q, t) as int } else {
        match ns[t as int] {
            Node::Const(c) => signed(n, c),
            Node::Low(k, x) => if k >= n && k <= 4 { iv(ns, q, n, x, (fuel - 1) as nat) } else { val(ns, q, t) as int },
            Node::Bin(Op::Add, x, y) => iv(ns, q, n, x, (fuel - 1) as nat) + iv(ns, q, n, y, (fuel - 1) as nat),
            Node::Bin(Op::Sub, x, y) => iv(ns, q, n, x, (fuel - 1) as nat) - iv(ns, q, n, y, (fuel - 1) as nat),
            _ => val(ns, q, t) as int,
        }
    }
}

pub open spec fn like(n: u8, x: int, y: int) -> bool { x % bmod(n) as int == y % bmod(n) as int }

pub open spec fn n1248(n: u8) -> bool { n == 1 || n == 2 || n == 4 || n == 8 }

proof fn lemma_down(n: u8, k: u8, x: int)
    requires n1248(n), n1248(k), n <= k,
    ensures like(n, x % bmod(k) as int, x),
{
    let (m, w) = (bmod(n) as int, bmod(k) as int);
    let f = if n == 1 { if k == 1 { 1int } else if k == 2 { 0x100 } else if k == 4 { 0x100_0000 } else { 0x100_0000_0000_0000 } }
        else if n == 2 { if k == 2 { 1 } else if k == 4 { 0x1_0000 } else { 0x1_0000_0000_0000 } }
        else if n == 4 { if k == 4 { 1 } else { 0x1_0000_0000 } } else { 1 };
    assert(w == m * f);
    vstd::arithmetic::div_mod::lemma_mod_mod(x, m, f);
}

proof fn lemma_like_two(n: u8, x: int, y: int, u: int, v: int)
    requires n1248(n), like(n, x, u), like(n, y, v),
    ensures like(n, x + y, u + v), like(n, x - y, u - v),
{
    let m = bmod(n) as int;
    vstd::arithmetic::div_mod::lemma_add_mod_noop(x, y, m);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(u, v, m);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(x, y, m);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(u, v, m);
}

proof fn lemma_signed(n: u8, c: u64)
    requires n1248(n),
    ensures like(n, signed(n, c), c as int),
{
    let (m, r) = (bmod(n) as int, c as int % bmod(n) as int);
    vstd::arithmetic::div_mod::lemma_mod_twice(c as int, m);
    if r > m / 2 { vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(-1, r, m); assert(m * -1 + r == r - m) by (nonlinear_arith); }
}

/// The integer is the term, as far as its `n` bytes go.
pub proof fn lemma_iv(a: Arena, q: Rho, n: u8, t: usize, fuel: nat)
    requires a.wf(), a.has(t), n1248(n),
    ensures like(n, iv(a.ns@, q, n, t, fuel), val(a.ns@, q, t) as int),
    decreases fuel,
{
    if fuel > 0 {
        assert(node_ok(a.ns@[t as int], t as int));
        let f = (fuel - 1) as nat;
        match a.ns@[t as int] {
            Node::Const(c) => { lemma_node_const(a, t, c); lemma_signed(n, c); },
            Node::Low(k, x) => if k >= n && k <= 4 {
                lemma_iv(a, q, n, x, f);
                let v = val(a.ns@, q, x);
                let k2 = if k == 3 { 8u8 } else { k };
                assert(val(a.ns@, q, t) == v as nat % bmod(k));
                assert(bmod(k) == bmod(k2));
                lemma_down(n, k2, v as int);
            },
            Node::Bin(Op::Add, x, y) => {
                lemma_node_bin(a, t, Op::Add, x, y);
                lemma_iv(a, q, n, x, f); lemma_iv(a, q, n, y, f);
                let (u, v) = (val(a.ns@, q, x) as int, val(a.ns@, q, y) as int);
                lemma_like_two(n, iv(a.ns@, q, n, x, f), iv(a.ns@, q, n, y, f), u, v);
                lemma_down(n, 8, u + v);
            },
            Node::Bin(Op::Sub, x, y) => {
                lemma_node_bin(a, t, Op::Sub, x, y);
                lemma_iv(a, q, n, x, f); lemma_iv(a, q, n, y, f);
                let (u, v) = (val(a.ns@, q, x) as int, val(a.ns@, q, y) as int);
                lemma_like_two(n, iv(a.ns@, q, n, x, f), iv(a.ns@, q, n, y, f), u, v);
                lemma_down(n, 8, u - v);
            },
            _ => {},
        }
    }
}

/// `signed`, if it is not large.
fn signed_x(n: u8, c: u64) -> (r: Option<i64>)
    requires n1248(n),
    ensures r matches Some(v) ==> v == signed(n, c) && -0x1_0000_0000 <= v <= 0x1_0000_0000,
{
    let m = mask_of(n);
    let r = if n == 8 { c } else { c % (m + 1) };
    proof { if n == 8 { vstd::arithmetic::div_mod::lemma_small_mod(c as nat, bmod(8)); } }
    if r > m / 2 + 1 {
        let d = m - r;
        if d < 0x1_0000_0000 { Some(0 - (d as i64) - 1) } else { None }
    } else if r <= 0x1_0000_0000 { Some(r as i64) } else { None }
}

/// Between what two numbers the integer lies.
pub fn span(a: &Arena, fs: &Vec<Fact>, n: u8, t: usize, fuel: u8) -> (r: Option<(i64, i64)>)
    requires a.wf(), a.has(t), facts_in(a.ns@, fs@), n1248(n),
    ensures r matches Some((l, h)) ==> -0x100_0000_0000_0000 <= l <= h <= 0x100_0000_0000_0000 && forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> l <= #[trigger] iv(a.ns@, q, n, t, fuel as nat) <= h,
    decreases fuel, 1nat,
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    if fuel > 0 {
        match a.ns[t] {
            Node::Const(c) => { let v = signed_x(n, c)?; return Some((v, v)); },
            Node::Low(k, x) => if k >= n && k <= 4 {
                let r = span(a, fs, n, x, fuel - 1);
                proof { assert forall|q: Rho| #[trigger] iv(a.ns@, q, n, t, fuel as nat) == iv(a.ns@, q, n, x, (fuel - 1) as nat) by {} }
                return r;
            },
            Node::Bin(op, x, y) => if matches!(op, Op::Add | Op::Sub) {
                let (l, h) = span(a, fs, n, x, fuel - 1)?;
                let (l2, h2) = span(a, fs, n, y, fuel - 1)?;
                let (l3, h3) = if matches!(op, Op::Add) { (l + l2, h + h2) } else { (l - h2, h - l2) };
                if l3 < -0x100_0000_0000_0000 || h3 > 0x100_0000_0000_0000 { return None; }
                proof {
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies l3 <= #[trigger] iv(a.ns@, q, n, t, fuel as nat) <= h3 by {
                        let (u, v) = (iv(a.ns@, q, n, x, (fuel - 1) as nat), iv(a.ns@, q, n, y, (fuel - 1) as nat));
                        assert(l <= u <= h && l2 <= v <= h2);
                    }
                }
                return Some((l3, h3));
            },
            _ => {},
        }
    }
    let (lo, hi) = part(a, fs, t, fuel);
    if hi > 0x1_0000_0000 { return None; }
    if lo > hi { return None; }
    proof { assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies lo <= #[trigger] iv(a.ns@, q, n, t, fuel as nat) <= hi by { assert(iv(a.ns@, q, n, t, fuel as nat) == val(a.ns@, q, t)); } }
    Some((lo as i64, hi as i64))
}

/// The bounds of a term taken whole: of a sum shifted down those of the sum, shifted.
fn part(a: &Arena, fs: &Vec<Fact>, t: usize, fuel: u8) -> (r: (u64, u64))
    requires a.wf(), a.has(t), facts_in(a.ns@, fs@),
    ensures forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> r.0 <= #[trigger] val(a.ns@, q, t) <= r.1,
    decreases fuel, 0nat,
{
    let (lo, hi) = range0(a, fs, t);
    if fuel == 0 || hi <= 1 { return (lo, hi); }
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    if let Node::Bin(Op::Shr, x, y) = a.ns[t] {
        if let Some(c) = as_const(a, y) {
            if c < 64 {
                if let Some((l, h)) = whole(a, fs, x, fuel - 1) {
                    proof {
                        lemma_node_bin(*a, t, Op::Shr, x, y);
                        lemma_node_const(*a, y, c);
                        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies l >> c <= #[trigger] val(a.ns@, q, t) <= h >> c by {
                            let v = val(a.ns@, q, x);
                            assert(l <= v <= h);
                            crate::tv_rule_msk::lemma_shr_is(v, c);
                            assert(l >> c <= v >> c && v >> c <= h >> c) by (bit_vector) requires l <= v, v <= h, c < 64;
                        }
                    }
                    let (l2, h2) = (l >> c, h >> c);
                    return (if l2 > lo { l2 } else { lo }, if h2 < hi { h2 } else { hi });
                }
            }
        }
    }
    (lo, hi)
}

/// The bounds of a sum of 8 bytes that does not wrap.
pub fn whole(a: &Arena, fs: &Vec<Fact>, t: usize, fuel: u8) -> (r: Option<(u64, u64)>)
    requires a.wf(), a.has(t), facts_in(a.ns@, fs@),
    ensures r matches Some((l, h)) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> l <= #[trigger] val(a.ns@, q, t) <= h,
    decreases fuel, 2nat,
{
    let (l, h) = span(a, fs, 8, t, fuel)?;
    if l < 0 { return None; }
    proof { assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies l <= #[trigger] val(a.ns@, q, t) <= h by { lemma_same(*a, q, 8, t, fuel as nat); } }
    Some((l as u64, h as u64))
}

/// The bounds of `x`, if it is a sum or one shifted down.
pub fn least(a: &Arena, fs: &Vec<Fact>, x: usize) -> (r: (u64, u64))
    requires a.wf(), a.has(x), facts_in(a.ns@, fs@),
    ensures forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> r.0 <= #[trigger] val(a.ns@, q, x) <= r.1,
{
    match whole(a, fs, x, 6) { Some(r) => r, None => (0, u64::MAX) }
}

/// Where the integer is a number of `n` bytes it is what the term has in them.
proof fn lemma_same(a: Arena, q: Rho, n: u8, t: usize, fuel: nat)
    requires a.wf(), a.has(t), n1248(n), 0 <= iv(a.ns@, q, n, t, fuel) < bmod(n),
    ensures val(a.ns@, q, t) as nat % bmod(n) == iv(a.ns@, q, n, t, fuel), n == 8 ==> val(a.ns@, q, t) == iv(a.ns@, q, n, t, fuel),
{
    lemma_iv(a, q, n, t, fuel);
    vstd::arithmetic::div_mod::lemma_small_mod(iv(a.ns@, q, n, t, fuel) as nat, bmod(n));
    if n == 8 { vstd::arithmetic::div_mod::lemma_small_mod(val(a.ns@, q, t) as nat, bmod(8)); }
}

/// The sum without the cuts.
fn plain(a: &mut Arena, n: u8, t: usize, fuel: u8) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(t), n1248(n),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(u) ==> grew(*old(a), *final(a), u) && forall|q: Rho| #[trigger] val(final(a).ns@, q, u) == wrap(iv(old(a).ns@, q, n, t, fuel as nat)),
    decreases fuel,
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[t as int], t as int)); }
    if fuel > 0 {
        match a.ns[t] {
            Node::Const(c) => {
                let v = signed_x(n, c)?;
                let w: u64 = if v >= 0 { v as u64 } else { u64::MAX - ((0 - (v + 1)) as u64) };
                let r = konst(a, w);
                proof {
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == wrap(iv(a0.ns@, q, n, t, fuel as nat)) by {
                        assert(iv(a0.ns@, q, n, t, fuel as nat) == v);
                        if v >= 0 { vstd::arithmetic::div_mod::lemma_small_mod(v as nat, 0x1_0000_0000_0000_0000); } else { vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(v as int, 0x1_0000_0000_0000_0000, -1, v + 0x1_0000_0000_0000_0000); }
                    }
                }
                return Some(r);
            },
            Node::Low(k, x) => if k >= n && k <= 4 {
                let r = plain(a, n, x, fuel - 1);
                proof { assert forall|q: Rho| #[trigger] iv(a0.ns@, q, n, t, fuel as nat) == iv(a0.ns@, q, n, x, (fuel - 1) as nat) by {} }
                return r;
            },
            Node::Bin(op, x, y) => if matches!(op, Op::Add | Op::Sub) {
                let u = plain(a, n, x, fuel - 1)?;
                let ghost a1 = *a;
                let v = plain(a, n, y, fuel - 1);
                let ghost a2 = *a;
                proof { lemma_ext_trans(a0, a1, a2); }
                let v = v?;
                let r = bin(a, op, u, v, 8);
                proof {
                    lemma_ext_trans(a0, a2, *a);
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == wrap(iv(a0.ns@, q, n, t, fuel as nat)) by {
                        let f = (fuel - 1) as nat;
                        let (i, j) = (iv(a0.ns@, q, n, x, f), iv(a0.ns@, q, n, y, f));
                        lemma_iv_ext(a0, a1, q, n, y, f);
                        lemma_ext_val(a1, a2, q, u);
                        assert(val(a2.ns@, q, u) == wrap(i) && val(a2.ns@, q, v) == wrap(j));
                        lemma_wraps(i, j);
                    }
                }
                return Some(r);
            },
            _ => {},
        }
    }
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(iv(a0.ns@, q, n, t, fuel as nat)) by {
            assert(iv(a0.ns@, q, n, t, fuel as nat) == val(a.ns@, q, t));
            vstd::arithmetic::div_mod::lemma_small_mod(val(a.ns@, q, t) as nat, 0x1_0000_0000_0000_0000);
        }
    }
    Some(t)
}

proof fn lemma_wraps(i: int, j: int)
    ensures wrap(wrap(i) + wrap(j)) == wrap(i + j), wrap(wrap(i) - wrap(j)) == wrap(i - j),
{
    vstd::arithmetic::div_mod::lemma_add_mod_noop(i, j, 0x1_0000_0000_0000_0000);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(i, j, 0x1_0000_0000_0000_0000);
}

proof fn lemma_iv_ext(a: Arena, b: Arena, q: Rho, n: u8, t: usize, fuel: nat)
    requires a.wf(), a.has(t), b.wf(), ext(a, b),
    ensures iv(b.ns@, q, n, t, fuel) == iv(a.ns@, q, n, t, fuel),
    decreases fuel,
{
    lemma_ext_val(a, b, q, t);
    assert(node_ok(a.ns@[t as int], t as int));
    if fuel > 0 {
        match a.ns@[t as int] {
            Node::Low(k, x) => { lemma_iv_ext(a, b, q, n, x, (fuel - 1) as nat); },
            Node::Bin(op, x, y) => if op is Add || op is Sub { lemma_node_bin(a, t, op, x, y); lemma_iv_ext(a, b, q, n, x, (fuel - 1) as nat); lemma_iv_ext(a, b, q, n, y, (fuel - 1) as nat); },
            _ => {},
        }
    }
}

const DEEP: u8 = 10;

/// `b == 0`, for a bit `b` that a sum gives.
fn none(a: &mut Arena, fs: &Vec<Fact>, b: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(b), facts_in(old(a).ns@, fs@),
    ensures r is None ==> *final(a) == *old(a), r matches Some(r) ==> grew(*old(a), *final(a), r) && forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> val(old(a).ns@, q, b) <= 1 && #[trigger] val(final(a).ns@, q, r) == 1 - val(old(a).ns@, q, b),
{
    if !matches!(a.ns[b], Node::Bin(Op::Add | Op::Sub | Op::Shr, _, _)) { return None; }
    if part(a, fs, b, DEEP).1 > 1 { match whole(a, fs, b, DEEP) { Some((_, h)) => if h > 1 { return None; }, None => return None } }
    let r = bin_c(a, Op::Eq, b, 0, 8);
    Some(r)
}

proof fn lemma_upper(v: u64, n: u8, c: u64, m: u8)
    requires n == 1 && c == 8 && m == 2 || n == 2 && c == 16 && m == 4 || n == 1 && c == 24 && m == 4,
    ensures (v >> c) as nat % bmod(n) == ((v as nat % bmod(m)) as u64) >> c,
{
    if m == 2 { assert((v >> 8) % 0x100 == (v % 0x1_0000) >> 8) by (bit_vector); }
    else if n == 2 { assert((v >> 16) % 0x1_0000 == (v % 0x1_0000_0000) >> 16) by (bit_vector); }
    else { assert((v >> 24) % 0x100 == (v % 0x1_0000_0000) >> 24) by (bit_vector); }
}

/// The upper bytes of a sum of 2 or 4 bytes that is not cut.
fn upper(a: &mut Arena, fs: &Vec<Fact>, i: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(i), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r is None ==> *final(a) == *old(a), r matches Some(r) ==> grew(*old(a), *final(a), r) && forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[i as int], i as int)); }
    let (n, t) = match a.ns[i] { Node::Low(n, t) => (n, t), _ => return None };
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    let (x, y) = match a.ns[t] { Node::Bin(Op::Shr, x, y) => (x, y), _ => return None };
    let c = as_const(a, y)?;
    let m: u8 = if n == 1 && c == 8 { 2 } else if n == 2 && c == 16 || n == 1 && c == 24 { 4 } else { return None };
    if !matches!(a.ns[x], Node::Bin(Op::Add | Op::Sub, _, _) | Node::Low(..)) { return None; }
    let (l, h) = span(a, fs, m, x, DEEP)?;
    if l < 0 || h as u64 > mask_of(m) { return None; }
    let u = match plain(a, m, x, DEEP) { Some(u) => u, None => {
        proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, i) == val(a0.ns@, q, i) by { lemma_ext_val(a0, *a, q, i); } }
        return Some(i);
    } };
    let ghost a1 = *a;
    let r = bin_c(a, Op::Shr, u, c, 8);
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_node_bin(a0, t, Op::Shr, x, y);
        lemma_node_const(a0, y, c);
        assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
            let (v, w) = (val(a0.ns@, q, x), iv(a0.ns@, q, m, x, DEEP as nat));
            assert(l <= w <= h);
            lemma_same(a0, q, m, x, DEEP as nat);
            vstd::arithmetic::div_mod::lemma_small_mod(w as nat, 0x1_0000_0000_0000_0000);
            assert(val(a1.ns@, q, u) == w);
            lemma_upper(v, n, c, m);
            crate::tv_rule_msk::lemma_shr_is(v, c);
            crate::tv_rule_msk::lemma_shr_is(w as u64, c);
            let _ = val(a0.ns@, q, t);
        }
    }
    Some(r)
}

/// `i` without its cut where that takes nothing away; and `b ^ 1` or `1 - b` for a bit `b` that a sum gives, which asks whether it is 0.
fn uncut(a: &mut Arena, fs: &Vec<Fact>, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i), facts_in(old(a).ns@, fs@),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[i as int], i as int)); }
    match a.ns[i] {
        Node::Low(n, t) => {
            if !(n == 1 || n == 2 || n == 4) || !matches!(a.ns[t], Node::Bin(Op::Add | Op::Sub | Op::Shr, _, _)) { return i; }
            if let Some(r) = upper(a, fs, i) { return r; }
            let (l, h) = match span(a, fs, n, t, DEEP) { Some(x) => x, None => return i };
            if l < 0 || h as u64 > mask_of(n) { return i; }
            let r = match plain(a, n, t, DEEP) { Some(r) => r, None => {
                proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, i) == val(a0.ns@, q, i) by { lemma_ext_val(a0, *a, q, i); } }
                return i;
            } };
            proof {
                assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
                    let v = iv(a0.ns@, q, n, t, DEEP as nat);
                    assert(l <= v <= h);
                    lemma_same(a0, q, n, t, DEEP as nat);
                    vstd::arithmetic::div_mod::lemma_small_mod(v as nat, 0x1_0000_0000_0000_0000);
                }
            }
            r
        },
        Node::Bin(Op::Xor, b, o) => if matches!(as_const(a, o), Some(1)) {
            proof { lemma_node_bin(*a, i, Op::Xor, b, o); lemma_node_const(*a, o, 1); }
            match none(a, fs, b) { Some(r) => {
                proof {
                    assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
                        let v = val(a0.ns@, q, b);
                        assert(v <= 1 ==> v ^ 1 == 1 - v) by (bit_vector);
                    }
                }
                r
            }, None => i }
        } else { i },
        Node::Bin(Op::Sub, o, b) => if matches!(as_const(a, o), Some(1)) {
            proof { lemma_node_bin(*a, i, Op::Sub, o, b); lemma_node_const(*a, o, 1); }
            match none(a, fs, b) { Some(r) => {
                proof {
                    assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
                        let v = val(a0.ns@, q, b);
                        if v <= 1 { vstd::arithmetic::div_mod::lemma_small_mod((1 - v) as nat, 0x1_0000_0000_0000_0000); }
                    }
                }
                r
            }, None => i }
        } else { i },
        _ => i,
    }
}

/// `v` is `s` in its low `n` bytes, by way of the plain sum `p`.
proof fn lemma_plain(a: Arena, q: Rho, n: u8, s: usize, p: u64)
    requires a.wf(), a.has(s), n1248(n), p == wrap(iv(a.ns@, q, n, s, DEEP as nat)),
    ensures like(n, p as int, val(a.ns@, q, s) as int),
{
    lemma_iv(a, q, n, s, DEEP as nat);
    lemma_down(n, 8, iv(a.ns@, q, n, s, DEEP as nat));
}

/// The sum `t` with its products, and the addresses of the words that it reads, in one order.
fn placed(a: &mut Arena, t: usize, fuel: u8) -> (r: usize)
    requires old(a).wf(), old(a).has(t),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, t),
    decreases fuel,
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[t as int], t as int)); }
    if fuel == 0 { return t; }
    match a.ns[t] {
        Node::Load(n, p) => {
            let s = crate::tv_lin::as_sum(a, p);
            let ghost a1 = *a;
            let r = intern(a, Node::Load(n, s));
            proof {
                lemma_ext(a1, *a);
                lemma_ext_trans(a0, a1, *a);
                assert(a.ns@[r as int] == Node::Load(n, s));
                assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, t) by { lemma_ext_val(a1, *a, q, s); assert(val(a1.ns@, q, s) == val(a0.ns@, q, p)); }
            }
            r
        },
        Node::Bin(op, x, y) => if matches!(op, Op::Add | Op::Sub) {
            proof { lemma_node_bin(*a, t, op, x, y); }
            let u = placed(a, x, fuel - 1);
            let ghost a1 = *a;
            let w = placed(a, y, fuel - 1);
            let ghost a2 = *a;
            let r = bin(a, op, u, w, 8);
            proof {
                lemma_ext_trans(a0, a1, a2);
                lemma_ext_trans(a0, a2, *a);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, t) by {
                    lemma_ext_val(a1, a2, q, u);
                    lemma_ext_val(a0, a1, q, y);
                    assert(val(a2.ns@, q, w) == val(a1.ns@, q, y));
                }
            }
            r
        } else if matches!(op, Op::Mul) {
            proof { lemma_node_bin(*a, t, op, x, y); }
            let u = placed(a, x, fuel - 1);
            let ghost a1 = *a;
            let w = placed(a, y, fuel - 1);
            let ghost a2 = *a;
            let r = if u <= w { intern(a, Node::Bin(Op::Mul, u, w)) } else { intern(a, Node::Bin(Op::Mul, w, u)) };
            proof {
                lemma_ext_trans(a0, a1, a2);
                lemma_ext_trans(a0, a2, *a);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, t) by {
                    lemma_ext_val(a1, a2, q, u);
                    lemma_ext_val(a0, a1, q, y);
                    lemma_ext_val(a2, *a, q, u);
                    lemma_ext_val(a2, *a, q, w);
                    let (i, j) = (val(a0.ns@, q, x), val(a0.ns@, q, y));
                    assert(val(a.ns@, q, u) == i && val(a.ns@, q, w) == j);
                    assert(i as int * j as int == j as int * i as int) by (nonlinear_arith);
                    assert(op_val(Op::Mul, i, j) == op_val(Op::Mul, j, i));
                }
            }
            r
        } else { t },
        Node::Low(n, x) => {
            let u = placed(a, x, fuel - 1);
            let ghost a1 = *a;
            let r = intern(a, Node::Low(n, u));
            proof {
                lemma_ext_trans(a0, a1, *a);
                assert(a.ns@[r as int] == Node::Low(n, u));
                assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, t) by { lemma_ext_val(a1, *a, q, u); assert(val(a1.ns@, q, u) == val(a0.ns@, q, x)); }
            }
            r
        },
        _ => t,
    }
}

/// `x` and `y` are the low bytes of one sum, whose parts are cut to other widths and added up in another order.
pub fn one_sum(a: &mut Arena, x: usize, y: usize, fuel: u8) -> (r: bool)
    requires old(a).wf(), old(a).has(x), old(a).has(y),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> forall|q: Rho| #[trigger] val(old(a).ns@, q, x) == val(old(a).ns@, q, y),
    decreases fuel,
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[x as int], x as int) && node_ok(a.ns@[y as int], y as int)); }
    if fuel == 0 { return false; }
    let (n, s, t) = match (a.ns[x], a.ns[y]) {
        (Node::Low(n, s), Node::Low(m, t)) => if n == m && (n == 1 || n == 2 || n == 4) { (n, s, t) } else { return false },
        (Node::Bin(o1, s, c), Node::Bin(o2, t, d)) => if matches!((o1, o2), (Op::Shr, Op::Shr) | (Op::Eq, Op::Eq) | (Op::Lt, Op::Lt)) && c == d {
            // the same is asked of both
            let r = one_sum(a, s, t, fuel - 1);
            proof {
                if r { assert forall|q: Rho| #[trigger] val(a0.ns@, q, x) == val(a0.ns@, q, y) by {
                    lemma_node_bin(a0, x, o1, s, c);
                    lemma_node_bin(a0, y, o2, t, d);
                    assert(val(a0.ns@, q, s) == val(a0.ns@, q, t));
                } }
            }
            return r;
        } else { (8, x, y) },
        _ => return false,
    };
    if n != 8 && matches!(a.ns[s], Node::Bin(Op::Shr, _, _)) && matches!(a.ns[t], Node::Bin(Op::Shr, _, _)) {
        // the carry of one sum, cut
        let r = one_sum(a, s, t, fuel - 1);
        proof {
            if r { assert forall|q: Rho| #[trigger] val(a0.ns@, q, x) == val(a0.ns@, q, y) by {
                assert(a0.ns@[x as int] == Node::Low(n, s) && a0.ns@[y as int] == Node::Low(n, t));
                assert(val(a0.ns@, q, s) == val(a0.ns@, q, t));
            } }
        }
        return r;
    }
    if !matches!(a.ns[s], Node::Bin(Op::Add | Op::Sub, _, _)) || !matches!(a.ns[t], Node::Bin(Op::Add | Op::Sub, _, _)) { return false; }
    let u = match plain(a, n, s, DEEP) { Some(u) => u, None => return false };
    let ghost a1 = *a;
    let w = plain(a, n, t, DEEP);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); }
    let w = match w { Some(w) => w, None => return false };
    let ghost (u0, w0) = (u, w);
    let u = placed(a, u, DEEP);
    let ghost a3 = *a;
    let w = placed(a, w, DEEP);
    let ghost a4 = *a;
    proof { lemma_ext_trans(a0, a2, a3); lemma_ext_trans(a0, a3, a4); }
    let d = crate::tv_lin::diff(a, u, w);
    if d.ts.len() != 0 || d.k & mask_of(n) != 0 { return false; }
    proof {
        assert forall|q: Rho| #[trigger] val(a0.ns@, q, x) == val(a0.ns@, q, y) by {
            let (vs, vt, vu, vw) = (val(a0.ns@, q, s) as int, val(a0.ns@, q, t) as int, val(a4.ns@, q, u) as int, val(a4.ns@, q, w) as int);
            lemma_ext_val(a1, a2, q, u0);
            lemma_ext_val(a3, a4, q, u);
            lemma_ext_val(a2, a3, q, w0);
            assert(vu == val(a1.ns@, q, u0) && vw == val(a2.ns@, q, w0));
            lemma_iv_ext(a0, a1, q, n, t, DEEP as nat);
            lemma_plain(a0, q, n, s, vu as u64);
            lemma_plain(a0, q, n, t, vw as u64);
            assert(crate::tv_lin::lval(a4.ns@, q, d) == d.k);
            assert(crate::tv_lin::cg(d.k as int, vu - vw));
            lemma_down(n, 8, d.k as int);
            lemma_down(n, 8, vu - vw);
            let (k, m) = (d.k, mask_of_spec(n));
            assert(k & 0xff == k % 0x100 && k & 0xffff == k % 0x1_0000 && k & 0xffff_ffff == k % 0x1_0000_0000) by (bit_vector);
            assert(k & 0xffff_ffff_ffff_ffff == k) by (bit_vector);
            assert(like(n, vu - vw, 0));
            lemma_like_two(n, vu - vw, vw, 0, vw);
            if n == 8 { vstd::arithmetic::div_mod::lemma_small_mod(vs as nat, bmod(8)); vstd::arithmetic::div_mod::lemma_small_mod(vt as nat, bmod(8)); }
        }
    }
    true
}

/// The rules of `ef_shls` and of this file.
pub fn sums(a: &mut Arena, fs: &Vec<Fact>, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i), facts_in(old(a).ns@, fs@),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    let r = crate::ef_shls::shift(a, fs, i);
    let ghost a1 = *a;
    proof { crate::tv_cut::lemma_facts_ext(a0, a1, fs@); }
    let s = uncut(a, fs, r);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); crate::tv_cut::lemma_facts_ext(a0, a2, fs@); }
    let t = crate::tv_rule_brw::goes_on(a, fs, s);
    proof { lemma_ext_trans(a0, a2, *a); }
    t
}

} // verus!
