//! Order under the facts of a path (docs/x86/design.md §8.4): `le` proves `u <= v + k` over the integers from the facts `x < y`, `x == y` and their
//! negations, through sums and differences with constants whose wrap-around it settles first, truncations, shifts and masks. `ord` decides a comparison
//! by it. A search of bounded depth: "no" says nothing.
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

pub open spec fn le_at(ns: Seq<Node>, q: Rho, u: usize, v: usize, k: int) -> bool { val(ns, q, u) <= val(ns, q, v) + k }

/// On every valuation the facts allow, `u <= v + k`.
pub open spec fn le_ok(ns: Seq<Node>, fs: Seq<Fact>, u: usize, v: usize, k: int) -> bool { forall|q: Rho| facts_ok(ns, q, fs) ==> #[trigger] le_at(ns, q, u, v, k) }

/// The numbers the search keeps to.
const FAR: i128 = 0x8_0000_0000_0000_0000;

pub const ODEPTH: u8 = 7;

/// How many steps one question may take: the depth alone lets a path with many facts ask for ever.
const WORK: u32 = 3000;

/// `u <= v + k`, with a budget of its own.
pub fn le(a: &Arena, fs: &Vec<Fact>, u: usize, v: usize, k: i128, fuel: u8) -> (r: bool)
    requires a.wf(), a.has(u), a.has(v), facts_in(a.ns@, fs@),
    ensures r ==> le_ok(a.ns@, fs@, u, v, k as int),
{
    let mut w = Tried { left: WORK, no: Vec::new() };
    le_in(a, fs, u, v, k, fuel, &mut w) || le_level(a, fs, u, v, k) || le_apart(a, fs, u, v, k)
}

/// What is left of the search, and the questions `u <= v + k` that it found no answer to, with the depth it had: the ways from one term to another are many, and most meet again.
struct Tried { left: u32, no: Vec<(usize, usize, i128, u8)> }

/// The question, or an easier one, was asked before at this depth or more.
fn tried(w: &Tried, u: usize, v: usize, k: i128, fuel: u8) -> bool {
    let mut i: usize = 0;
    while i < w.no.len()
        decreases w.no.len() - i,
    {
        let e = w.no[i];
        if e.0 == u && e.1 == v && e.2 >= k && e.3 >= fuel { return true; }
        i += 1;
    }
    false
}

/// `x` and `c` for the term `x + c`; `c` is negative if its word is.
fn plus(a: &Arena, t: usize) -> (r: Option<(usize, i128)>)
    requires a.wf(), a.has(t),
    ensures r matches Some((x, c)) ==> x < t && -0x8000_0000_0000_0000 <= c < 0x8000_0000_0000_0000 && forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(val(a.ns@, q, x) + c),
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    let (x, y) = match a.ns[t] { Node::Bin(Op::Add, x, y) => (x, y), _ => return None };
    let c = match as_const(a, y) { Some(c) => c, None => return None };
    proof { lemma_node_bin(*a, t, Op::Add, x, y); lemma_node_const(*a, y, c); }
    if c < 0x8000_0000_0000_0000 { Some((x, c as i128)) } else {
        proof {
            assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(val(a.ns@, q, x) + (c - 0x1_0000_0000_0000_0000)) by {
                vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(val(a.ns@, q, x) + (c - 0x1_0000_0000_0000_0000), 0x1_0000_0000_0000_0000);
            }
        }
        Some((x, c as i128 - 0x1_0000_0000_0000_0000))
    }
}

/// `wrap(x + c)` against `x + c`.
proof fn lemma_plus(x: u64, c: int)
    requires -0x8000_0000_0000_0000 <= c < 0x8000_0000_0000_0000,
    ensures
        c >= 0 ==> wrap(x + c) <= x + c,
        c <= 0 ==> wrap(x + c) >= x + c,
        0 <= x + c <= u64::MAX ==> wrap(x + c) == x + c,
{
    let m = 0x1_0000_0000_0000_0000int;
    if 0 <= x + c < m { vstd::arithmetic::div_mod::lemma_small_mod((x + c) as nat, m as nat); }
    else if x + c >= m { vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x + c, m, 1, x + c - m); }
    else { vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x + c, m, -1, x + c + m); }
}

/// A term that is never more than `t`'s parts make it: `x >= t`.
fn above(a: &Arena, t: usize) -> (r: Option<usize>)
    requires a.wf(), a.has(t),
    ensures r matches Some(x) ==> x < t && forall|q: Rho| #[trigger] val(a.ns@, q, t) <= val(a.ns@, q, x),
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Low(n, x) => {
            proof {
                assert forall|q: Rho| #[trigger] val(a.ns@, q, t) <= val(a.ns@, q, x) by {
                    let v = val(a.ns@, q, x);
                    vstd::arithmetic::div_mod::lemma_mod_decreases(v as nat, bmod(n));
                }
            }
            Some(x)
        },
        Node::Bin(Op::Shr, x, y) => {
            proof {
                lemma_node_bin(*a, t, Op::Shr, x, y);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, t) <= val(a.ns@, q, x) by {
                    let (v, p) = (val(a.ns@, q, x), pow2((val(a.ns@, q, y) % 64) as nat));
                    vstd::arithmetic::power2::lemma_pow2_pos((val(a.ns@, q, y) % 64) as nat);
                    vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(v as int, 1, p as int);
                    vstd::arithmetic::div_mod::lemma_div_basics(v as int);
                }
            }
            Some(x)
        },
        Node::Bin(Op::And, x, y) => {
            proof {
                lemma_node_bin(*a, t, Op::And, x, y);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, t) <= val(a.ns@, q, x) by { let (v, w) = (val(a.ns@, q, x), val(a.ns@, q, y)); assert(v & w <= v) by (bit_vector); }
            }
            Some(x)
        },
        _ => None,
    }
}

/// What the fact `f` says as `p <= w + j`, in the direction `way`.
pub fn says(a: &Arena, f: Fact, way: bool) -> (r: Option<(usize, usize, i128)>)
    requires a.wf(), a.has(f.t),
    ensures r matches Some((p, w, j)) ==> a.has(p) && a.has(w) && -1 <= j <= 0 && forall|q: Rho| val(a.ns@, q, f.t) == f.v ==> #[trigger] le_at(a.ns@, q, p, w, j as int),
{
    proof { assert(node_ok(a.ns@[f.t as int], f.t as int)); }
    match a.ns[f.t] {
        Node::Bin(Op::Lt, x, y) => {
            proof { lemma_node_bin(*a, f.t, Op::Lt, x, y); }
            if !way { None } else if f.v == 1 { Some((x, y, -1)) } else if f.v == 0 { Some((y, x, 0)) } else { None }
        },
        Node::Bin(Op::Eq, x, y) => {
            proof { lemma_node_bin(*a, f.t, Op::Eq, x, y); }
            if f.v != 1 { None } else if way { Some((x, y, 0)) } else { Some((y, x, 0)) }
        },
        _ => None,
    }
}

/// `t <= c`, by its shape or the facts.
fn at_most(a: &Arena, fs: &Vec<Fact>, t: usize, c: u64, fuel: u8) -> (r: bool)
    requires a.wf(), a.has(t), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, t) <= c,
    decreases fuel, 1nat,
{
    let (_, hi) = range(a, fs, t);
    if hi <= c { return true; }
    if fuel == 0 { return false; }
    // below something: `t <= w + j` with `j` negative
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(t), facts_in(a.ns@, fs@), k <= fs@.len(), fuel > 0,
        decreases fs@.len() - k,
    {
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        if let Some((p, w, j)) = says(a, fs[k], true) {
            if p == t && j == -1 && c == u64::MAX - 1 {
                proof {
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) <= c by { assert(val(a.ns@, q, fs@[k as int].t) == fs@[k as int].v); assert(le_at(a.ns@, q, p, w, j as int)); }
                }
                return true;
            }
            if p == t && w < t && at_most(a, fs, w, c, fuel - 1) {
                proof {
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) <= c by {
                        assert(val(a.ns@, q, fs@[k as int].t) == fs@[k as int].v);
                        assert(le_at(a.ns@, q, p, w, j as int));
                        assert(val(a.ns@, q, w) <= c);
                    }
                }
                return true;
            }
        }
        k += 1;
    }
    false
}

/// `t >= d`, by its shape or the facts.
fn at_least(a: &Arena, fs: &Vec<Fact>, t: usize, d: u64) -> (r: bool)
    requires a.wf(), a.has(t), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, t) >= d,
{
    if range(a, fs, t).0 >= d { return true; }
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(t), facts_in(a.ns@, fs@), k <= fs@.len(),
        decreases fs@.len() - k,
    {
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        let f = fs[k];
        // not 0
        if let Node::Bin(Op::Eq, x, y) = a.ns[f.t] {
            if x == t && f.v == 0 && d <= 1 && matches!(as_const(a, y), Some(0)) {
                proof {
                    lemma_node_bin(*a, f.t, Op::Eq, x, y);
                    lemma_node_const(*a, y, 0);
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) >= d by { assert(val(a.ns@, q, fs@[k as int].t) == fs@[k as int].v); }
                }
                return true;
            }
            // `x != y` for `x - y`
            if f.v == 0 && d <= 1 && (is_sub(a, t, x, y) || is_sub(a, t, y, x)) {
                proof {
                    lemma_node_bin(*a, f.t, Op::Eq, x, y);
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) >= d by {
                        assert(val(a.ns@, q, fs@[k as int].t) == fs@[k as int].v);
                        let (v, w) = (val(a.ns@, q, x), val(a.ns@, q, y));
                        assert(v != w);
                        if wrap(v - w) == 0 { crate::tv_lin::lemma_zero(v, w); }
                        if wrap(w - v) == 0 { crate::tv_lin::lemma_zero(w, v); }
                    }
                }
                return true;
            }
        }
        // `y < x` for `x - y`
        if let Node::Bin(Op::Lt, y, x) = a.ns[f.t] {
            if f.v == 1 && d <= 1 && is_sub(a, t, x, y) {
                proof {
                    lemma_node_bin(*a, f.t, Op::Lt, y, x);
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) >= d by {
                        assert(val(a.ns@, q, fs@[k as int].t) == fs@[k as int].v);
                        lemma_minus(val(a.ns@, q, x), val(a.ns@, q, y));
                    }
                }
                return true;
            }
        }
        if let Some((p, w, j)) = says(a, f, true) {
            if w == t && range(a, fs, p).0 as i128 - j >= d as i128 {
                proof {
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) >= d by {
                        assert(val(a.ns@, q, fs@[k as int].t) == fs@[k as int].v);
                        assert(le_at(a.ns@, q, p, w, j as int));
                        assert(val(a.ns@, q, p) >= 0);
                    }
                }
                return true;
            }
        }
        k += 1;
    }
    false
}

/// `u <= v + k`.
#[verifier::spinoff_prover]
fn le_in(a: &Arena, fs: &Vec<Fact>, u: usize, v: usize, k: i128, fuel: u8, w: &mut Tried) -> (r: bool)
    requires a.wf(), a.has(u), a.has(v), facts_in(a.ns@, fs@),
    ensures r ==> le_ok(a.ns@, fs@, u, v, k as int),
    decreases fuel, 2nat,
{
    hide(val);
    hide(facts_ok);
    if k > FAR || k < -FAR { return false; }
    if u == v && k >= 0 { return true; }
    let (lo, _) = range(a, fs, v);
    let (_, hi) = range(a, fs, u);
    if hi as i128 <= lo as i128 + k { return true; }
    if fuel == 0 || w.left == 0 || tried(w, u, v, k, fuel) { return false; }
    w.left = w.left - 1;
    let r = le_new(a, fs, u, v, k, fuel, w);
    if !r { w.no.push((u, v, k, fuel)); }
    r
}

/// `le_in` for what was not asked before.
fn le_new(a: &Arena, fs: &Vec<Fact>, u: usize, v: usize, k: i128, fuel: u8, w: &mut Tried) -> (r: bool)
    requires a.wf(), a.has(u), a.has(v), facts_in(a.ns@, fs@), -FAR <= k <= FAR, fuel > 0,
    ensures r ==> le_ok(a.ns@, fs@, u, v, k as int),
    decreases fuel, 1nat,
{
    hide(val);
    hide(facts_ok);
    // what `u` is no more than
    if let Some(x) = above(a, u) {
        if le_in(a, fs, x, v, k, fuel - 1, w) {
            proof { assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] le_at(a.ns@, q, u, v, k as int) by { assert(le_at(a.ns@, q, x, v, k as int)); assert(val(a.ns@, q, u) <= val(a.ns@, q, x)); } }
            return true;
        }
    }
    if let Some((x, c)) = plus(a, u) {
        if (c >= 0 || at_least(a, fs, x, (-c) as u64)) && le_in(a, fs, x, v, k - c, fuel - 1, w) {
            proof {
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] le_at(a.ns@, q, u, v, k as int) by {
                    assert(le_at(a.ns@, q, x, v, k - c));
                    lemma_plus(val(a.ns@, q, x), c as int);
                    assert(val(a.ns@, q, u) == wrap(val(a.ns@, q, x) + c));
                    if c < 0 { assert(val(a.ns@, q, x) >= (-c) as u64); }
                }
            }
            return true;
        }
    }
    if le_less(a, fs, u, v, k, fuel, w) || le_onward(a, fs, u, v, k, fuel, w) { return true; }
    // what `v` is no less than
    if let Some((x, c)) = plus(a, v) {
        if (c <= 0 || at_most(a, fs, x, u64::MAX - c as u64, 3)) && le_in(a, fs, u, x, k + c, fuel - 1, w) {
            proof {
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] le_at(a.ns@, q, u, v, k as int) by {
                    assert(le_at(a.ns@, q, u, x, k + c));
                    lemma_plus(val(a.ns@, q, x), c as int);
                    assert(val(a.ns@, q, v) == wrap(val(a.ns@, q, x) + c));
                    if c > 0 { assert(val(a.ns@, q, x) <= (u64::MAX - c) as u64); }
                }
            }
            return true;
        }
    }
    le_part(a, fs, u, v, k, fuel, w) || le_sub(a, fs, u, v, k, fuel, w) || le_facts(a, fs, u, v, k, fuel, w) || le_top(a, fs, u, v, k)
}

/// The facts say that the sum `t` of `x` and `y` is no less than one of them: it does not wrap.
fn no_wrap(a: &Arena, fs: &Vec<Fact>, t: usize, x: usize, y: usize) -> (r: bool)
    requires a.wf(), a.has(t), a.has(x), a.has(y), a.ns@[t as int] == Node::Bin(Op::Add, x, y), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, t) == val(a.ns@, q, x) + val(a.ns@, q, y),
{
    hide(val);
    let mut i: usize = 0;
    while i < fs.len()
        invariant a.wf(), a.has(t), a.has(x), a.has(y), a.ns@[t as int] == Node::Bin(Op::Add, x, y), facts_in(a.ns@, fs@), i <= fs@.len(),
        decreases fs@.len() - i,
    {
        proof { assert(fs@[i as int].t < a.ns@.len()); }
        if let Some((p, w, j)) = says(a, fs[i], true) {
            if w == t && (p == x || p == y) {
                proof {
                    lemma_node_bin(*a, t, Op::Add, x, y);
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) == val(a.ns@, q, x) + val(a.ns@, q, y) by {
                        assert(val(a.ns@, q, fs@[i as int].t) == fs@[i as int].v);
                        assert(le_at(a.ns@, q, p, w, j as int));
                        lemma_sum(val(a.ns@, q, x), val(a.ns@, q, y));
                    }
                }
                return true;
            }
        }
        i += 1;
    }
    false
}

/// `wrap(x + y)` against `x + y`.
proof fn lemma_sum(x: u64, y: u64)
    ensures wrap(x + y) == x + y || wrap(x + y) < x && wrap(x + y) < y,
{
    let m = 0x1_0000_0000_0000_0000int;
    if x + y < m { vstd::arithmetic::div_mod::lemma_small_mod((x + y) as nat, m as nat); }
    else { vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x + y, m, 1, x + y - m); }
}

/// `u <= v + k` for `v` a sum or a product that does not wrap: it is no less than what it is made of.
fn le_part(a: &Arena, fs: &Vec<Fact>, u: usize, v: usize, k: i128, fuel: u8, z: &mut Tried) -> (r: bool)
    requires a.wf(), a.has(u), a.has(v), facts_in(a.ns@, fs@), -FAR <= k <= FAR, fuel > 0,
    ensures r ==> le_ok(a.ns@, fs@, u, v, k as int),
    decreases fuel, 0nat,
{
    hide(val);
    hide(facts_ok);
    proof { assert(node_ok(a.ns@[v as int], v as int)); }
    match a.ns[v] {
        Node::Bin(Op::Add, x, y) => {
            if !no_wrap(a, fs, v, x, y) { return false; }
            if le_in(a, fs, u, x, k, fuel - 1, z) {
                proof { assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] le_at(a.ns@, q, u, v, k as int) by { assert(le_at(a.ns@, q, u, x, k as int)); assert(val(a.ns@, q, v) == val(a.ns@, q, x) + val(a.ns@, q, y)); } }
                return true;
            }
            if le_in(a, fs, u, y, k, fuel - 1, z) {
                proof { assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] le_at(a.ns@, q, u, v, k as int) by { assert(le_at(a.ns@, q, u, y, k as int)); assert(val(a.ns@, q, v) == val(a.ns@, q, x) + val(a.ns@, q, y)); } }
                return true;
            }
            false
        },
        Node::Bin(Op::Mul, x, y) => {
            let c = match as_const(a, y) { Some(c) => c, None => return false };
            if c == 0 || range(a, fs, x).1 > u64::MAX / c || !le_in(a, fs, u, x, k, fuel - 1, z) { return false; }
            proof {
                lemma_node_bin(*a, v, Op::Mul, x, y);
                lemma_node_const(*a, y, c);
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] le_at(a.ns@, q, u, v, k as int) by {
                    assert(le_at(a.ns@, q, u, x, k as int));
                    let w = val(a.ns@, q, x);
                    assert(w <= u64::MAX / c);
                    assert(val(a.ns@, q, y) == c);
                    assert(w <= w * c <= u64::MAX) by (nonlinear_arith) requires c > 0, w <= u64::MAX / c;
                    vstd::arithmetic::div_mod::lemma_small_mod((w * c) as nat, 0x1_0000_0000_0000_0000);
                }
            }
            true
        },
        _ => false,
    }
}

/// `wrap(x - y)` against `x - y`.
proof fn lemma_minus(x: u64, y: u64)
    ensures y <= x ==> wrap(x - y) == x - y, wrap(x - y) >= x - y,
{
    if y <= x { vstd::arithmetic::div_mod::lemma_small_mod((x - y) as nat, 0x1_0000_0000_0000_0000); }
}

/// `y` is not 0, by the facts or as the difference of two of which one is more than the other: what a count has left to go.
fn some(a: &Arena, fs: &Vec<Fact>, y: usize, fuel: u8, z: &mut Tried) -> (r: bool)
    requires a.wf(), a.has(y), facts_in(a.ns@, fs@), fuel > 0,
    ensures r ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, y) >= 1,
    decreases fuel, 0nat, 0nat,
{
    hide(val);
    hide(facts_ok);
    if at_least(a, fs, y, 1) { return true; }
    proof { assert(node_ok(a.ns@[y as int], y as int)); }
    let (g, h) = match a.ns[y] { Node::Bin(Op::Sub, g, h) => (g, h), _ => return false };
    if !le_in(a, fs, h, g, -1, fuel - 1, z) { return false; }
    proof {
        lemma_node_bin(*a, y, Op::Sub, g, h);
        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, y) >= 1 by {
            assert(le_at(a.ns@, q, h, g, -1));
            lemma_minus(val(a.ns@, q, g), val(a.ns@, q, h));
        }
    }
    true
}

/// `u <= v + k` for `u` a difference `x - y` that does not wrap: it is no more than `x`.
fn le_less(a: &Arena, fs: &Vec<Fact>, u: usize, v: usize, k: i128, fuel: u8, z: &mut Tried) -> (r: bool)
    requires a.wf(), a.has(u), a.has(v), facts_in(a.ns@, fs@), -FAR <= k <= FAR, fuel > 0,
    ensures r ==> le_ok(a.ns@, fs@, u, v, k as int),
    decreases fuel, 0nat, 1nat,
{
    hide(val);
    hide(facts_ok);
    proof { assert(node_ok(a.ns@[u as int], u as int)); }
    let (x, y) = match a.ns[u] { Node::Bin(Op::Sub, x, y) => (x, y), _ => return false };
    // less than `x`, where what is taken off is not 0
    let j: i128 = if some(a, fs, y, fuel, z) { k + 1 } else { k };
    if !le_in(a, fs, x, v, j, fuel - 1, z) || !le_in(a, fs, y, x, 0, fuel - 1, z) { return false; }
    proof {
        lemma_node_bin(*a, u, Op::Sub, x, y);
        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] le_at(a.ns@, q, u, v, k as int) by {
            assert(le_at(a.ns@, q, x, v, j as int));
            assert(j == k || val(a.ns@, q, y) >= 1);
            assert(le_at(a.ns@, q, y, x, 0));
            lemma_minus(val(a.ns@, q, x), val(a.ns@, q, y));
        }
    }
    true
}

/// `t` as `h + (x - g)`.
fn onward(a: &Arena, t: usize) -> (r: Option<(usize, usize, usize)>)
    requires a.wf(), a.has(t),
    ensures r matches Some(s) ==> a.has(s.0) && a.has(s.1) && a.has(s.2) && forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(val(a.ns@, q, s.0) + wrap(val(a.ns@, q, s.1) - val(a.ns@, q, s.2))),
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    let (p, y) = match a.ns[t] { Node::Bin(Op::Add, p, y) => (p, y), _ => return None };
    proof { lemma_node_bin(*a, t, Op::Add, p, y); assert(node_ok(a.ns@[p as int], p as int)); assert(node_ok(a.ns@[y as int], y as int)); }
    if let Node::Bin(Op::Sub, x, g) = a.ns[y] { proof { lemma_node_bin(*a, y, Op::Sub, x, g); } return Some((p, x, g)); }
    if let Node::Bin(Op::Sub, x, g) = a.ns[p] { proof { lemma_node_bin(*a, p, Op::Sub, x, g); } return Some((y, x, g)); }
    None
}

/// `u <= v + k` for `u` a sum `h + (x - g)` with `h` no more than `g`, or less: an index into the end of an array that is `g` long, of an array that is `x` long.
fn le_onward(a: &Arena, fs: &Vec<Fact>, u: usize, v: usize, k: i128, fuel: u8, z: &mut Tried) -> (r: bool)
    requires a.wf(), a.has(u), a.has(v), facts_in(a.ns@, fs@), -FAR <= k <= FAR, fuel > 0,
    ensures r ==> le_ok(a.ns@, fs@, u, v, k as int),
    decreases fuel, 0nat,
{
    hide(val);
    hide(facts_ok);
    let (h, x, g) = match onward(a, u) { Some(s) => s, None => return false };
    if !le_in(a, fs, g, x, 0, fuel - 1, z) { return false; }
    let j: i128 = if le_in(a, fs, h, g, -1, fuel - 1, z) { 1 } else { 0 };
    if j == 0 && !le_in(a, fs, h, g, 0, fuel - 1, z) || !le_in(a, fs, x, v, k + j, fuel - 1, z) { return false; }
    proof {
        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] le_at(a.ns@, q, u, v, k as int) by {
            assert(le_at(a.ns@, q, g, x, 0));
            assert(le_at(a.ns@, q, h, g, -j));
            assert(le_at(a.ns@, q, x, v, k + j));
            let (h, x, g) = (val(a.ns@, q, h), val(a.ns@, q, x), val(a.ns@, q, g));
            lemma_minus(x, g);
            vstd::arithmetic::div_mod::lemma_small_mod((h + (x - g)) as nat, 0x1_0000_0000_0000_0000);
        }
    }
    true
}

/// `t` is `x - y`.
fn is_sub(a: &Arena, t: usize, x: usize, y: usize) -> (r: bool)
    requires a.wf(), a.has(t),
    ensures r ==> forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(val(a.ns@, q, x) - val(a.ns@, q, y)),
{
    match a.ns[t] {
        Node::Bin(Op::Sub, p, q) => { proof { lemma_node_bin(*a, t, Op::Sub, p, q); } p == x && q == y },
        _ => false,
    }
}

proof fn lemma_beyond(v: u64, u: u64, k: int)
    ensures wrap(v - u) >= 0x1_0000_0000_0000_0000 - k && k <= u64::MAX ==> u <= v + k,
{
    if v >= u { vstd::arithmetic::div_mod::lemma_small_mod((v - u) as nat, 0x1_0000_0000_0000_0000); }
    else {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(v - u, 0x1_0000_0000_0000_0000);
        vstd::arithmetic::div_mod::lemma_small_mod((v - u + 0x1_0000_0000_0000_0000) as nat, 0x1_0000_0000_0000_0000);
    }
}

/// `u <= v + k` from what is known of `u - v`, or of `v - u` if `u <= v`.
#[verifier::spinoff_prover]
fn le_sub(a: &Arena, fs: &Vec<Fact>, u: usize, v: usize, k: i128, fuel: u8, z: &mut Tried) -> (r: bool)
    requires a.wf(), a.has(u), a.has(v), facts_in(a.ns@, fs@), -FAR <= k <= FAR, fuel > 0,
    ensures r ==> le_ok(a.ns@, fs@, u, v, k as int),
    decreases fuel, 0nat,
{
    hide(val);
    // a difference comes after what it is made of
    let mut t: usize = if u < v { v } else { u };
    while t < a.ns.len()
        invariant a.wf(), a.has(u), a.has(v), facts_in(a.ns@, fs@), t <= a.ns@.len(), fuel > 0, -FAR <= k <= FAR,
        decreases a.ns@.len() - t,
    {
        if k >= 0 && is_sub(a, t, u, v) && k <= u64::MAX as i128 && at_most(a, fs, t, k as u64, 2) {
            proof {
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] le_at(a.ns@, q, u, v, k as int) by {
                    lemma_minus(val(a.ns@, q, u), val(a.ns@, q, v));
                    assert(val(a.ns@, q, t) <= k as u64);
                }
            }
            return true;
        }
        // `v - u` is as far below 0 as `u` may be above `v`: a count from below 0 that is at its end
        if k > 0 && is_sub(a, t, v, u) && k <= u64::MAX as i128 && at_least(a, fs, t, 0u64.wrapping_sub(k as u64)) {
            proof {
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] le_at(a.ns@, q, u, v, k as int) by {
                    lemma_beyond(val(a.ns@, q, v), val(a.ns@, q, u), k as int);
                    assert(val(a.ns@, q, t) >= 0x1_0000_0000_0000_0000 - k);
                }
            }
            return true;
        }
        if k < 0 && is_sub(a, t, v, u) && -k <= u64::MAX as i128 && at_least(a, fs, t, (-k) as u64) && le_in(a, fs, u, v, 0, fuel - 1, z) {
            proof {
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] le_at(a.ns@, q, u, v, k as int) by {
                    lemma_minus(val(a.ns@, q, v), val(a.ns@, q, u));
                    assert(le_at(a.ns@, q, u, v, 0));
                    assert(val(a.ns@, q, t) >= (-k) as u64);
                }
            }
            return true;
        }
        t += 1;
    }
    false
}

/// `u <= v + k` through a fact `p <= w + j` where `w` is `v` or `v + c`.
#[verifier::spinoff_prover]
fn le_facts(a: &Arena, fs: &Vec<Fact>, u: usize, v: usize, k: i128, fuel: u8, z: &mut Tried) -> (r: bool)
    requires a.wf(), a.has(u), a.has(v), facts_in(a.ns@, fs@), -FAR <= k <= FAR, fuel > 0,
    ensures r ==> le_ok(a.ns@, fs@, u, v, k as int),
    decreases fuel, 0nat,
{
    hide(val);
    let mut i: usize = 0;
    while i < fs.len()
        invariant a.wf(), a.has(u), a.has(v), facts_in(a.ns@, fs@), i <= fs@.len(), fuel > 0, -FAR <= k <= FAR,
        decreases fs@.len() - i,
    {
        proof { assert(fs@[i as int].t < a.ns@.len()); }
        let mut n: u8 = 0;
        while n < 2
            invariant a.wf(), a.has(u), a.has(v), facts_in(a.ns@, fs@), i < fs@.len(), n <= 2, fuel > 0, fs@[i as int].t < a.ns@.len(), -FAR <= k <= FAR,
            decreases 2 - n,
        {
            if let Some((p, w, j)) = says(a, fs[i], n == 0) {
                // `w <= v + c`
                let c: Option<i128> = if w == v { Some(0) } else {
                    match plus(a, w) { Some((x, c)) => if x == v && (c >= 0 || at_least(a, fs, x, (-c) as u64)) { Some(c) } else { None }, None => None }
                };
                // or what `w` is no more than is `v`
                let up = c.is_none() && above(a, w) == Some(v);
                let c = if up { Some(0) } else { c };
                if let Some(c) = c {
                    if p != v && le_in(a, fs, u, p, k - c - j, fuel - 1, z) {
                        proof {
                            assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] le_at(a.ns@, q, u, v, k as int) by {
                                assert(val(a.ns@, q, fs@[i as int].t) == fs@[i as int].v);
                                assert(le_at(a.ns@, q, p, w, j as int));
                                assert(le_at(a.ns@, q, u, p, k - c - j));
                                if up { assert(val(a.ns@, q, w) <= val(a.ns@, q, v)); } else if w != v {
                                    lemma_plus(val(a.ns@, q, v), c as int);
                                    assert(val(a.ns@, q, w) == wrap(val(a.ns@, q, v) + c));
                                    if c < 0 { assert(val(a.ns@, q, v) >= (-c) as u64); }
                                }
                            }
                        }
                        return true;
                    }
                }
            }
            n += 1;
        }
        i += 1;
    }
    false
}

/// `u <= v + k` for a constant `v`, through a fact `u <= w + j` and the interval of `w`: a count that is no more than an address.
fn le_top(a: &Arena, fs: &Vec<Fact>, u: usize, v: usize, k: i128) -> (r: bool)
    requires a.wf(), a.has(u), a.has(v), facts_in(a.ns@, fs@), -FAR <= k <= FAR,
    ensures r ==> le_ok(a.ns@, fs@, u, v, k as int),
{
    let c = match as_const(a, v) { Some(c) => c, None => return false };
    proof { lemma_node_const(*a, v, c); }
    let mut i: usize = 0;
    while i < fs.len()
        invariant a.wf(), a.has(u), a.has(v), facts_in(a.ns@, fs@), -FAR <= k <= FAR, forall|q: Rho| #[trigger] val(a.ns@, q, v) == c,
        decreases fs@.len() - i,
    {
        proof { assert(fs@[i as int].t < a.ns@.len()); }
        let mut n: u8 = 0;
        while n < 2
            invariant a.wf(), a.has(u), a.has(v), facts_in(a.ns@, fs@), i < fs@.len(), n <= 2, fs@[i as int].t < a.ns@.len(), -FAR <= k <= FAR, forall|q: Rho| #[trigger] val(a.ns@, q, v) == c,
            decreases 2 - n,
        {
            if let Some((p, w, j)) = says(a, fs[i], n == 0) {
                if p == u && range(a, fs, w).1 as i128 + j <= c as i128 + k {
                    proof {
                        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] le_at(a.ns@, q, u, v, k as int) by {
                            assert(val(a.ns@, q, fs@[i as int].t) == fs@[i as int].v);
                            assert(le_at(a.ns@, q, p, w, j as int));
                            assert(val(a.ns@, q, v) == c);
                        }
                    }
                    return true;
                }
            }
            n += 1;
        }
        i += 1;
    }
    false
}

/// `u <= v + k` where an equation of the facts makes `u` and `v` one: of `e - 1 == b + i`, that `e - b` is `i + 1`.
fn le_level(a: &Arena, fs: &Vec<Fact>, u: usize, v: usize, k: i128) -> (r: bool)
    requires a.wf(), a.has(u), a.has(v), facts_in(a.ns@, fs@),
    ensures r ==> le_ok(a.ns@, fs@, u, v, k as int),
{
    if k < 0 || !matches!(a.ns[u], Node::Bin(Op::Add | Op::Sub, _, _)) || !matches!(a.ns[v], Node::Bin(Op::Add | Op::Sub, _, _)) { return false; }
    let r = match crate::tv_lin::off(a, fs, u, v) { Some(d) => d == 0, None => false };
    proof {
        if r {
            assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] le_at(a.ns@, q, u, v, k as int) by {
                assert(val(a.ns@, q, u) == wrap(val(a.ns@, q, v) + 0u64));
                vstd::arithmetic::div_mod::lemma_small_mod(val(a.ns@, q, v) as nat, 0x1_0000_0000_0000_0000);
            }
        }
    }
    r
}

/// `u <= v + k` through a fact `p <= w + j` where the facts say how far `u` is from `p`, and `v` is `w` or goes up from it: MIR's length `k + len` and the machine's `(n + len) - 1`, where
/// `n - k` is 1, against an address. `w` may be `v` and a constant too: a place in an array one longer than what is copied to its end.
#[verifier::spinoff_prover]
fn le_apart(a: &Arena, fs: &Vec<Fact>, u: usize, v: usize, k: i128) -> (r: bool)
    requires a.wf(), a.has(u), a.has(v), facts_in(a.ns@, fs@),
    ensures r ==> le_ok(a.ns@, fs@, u, v, k as int),
{
    hide(val);
    if k > FAR || k < -FAR || !matches!(a.ns[u], Node::Bin(Op::Add, _, _)) { return false; }
    let (x, c) = match plus(a, v) { Some((x, c)) => if c >= 0 && at_most(a, fs, x, u64::MAX - c as u64, 3) { (x, c) } else { (v, 0) }, None => (v, 0) };
    let (_, top) = range(a, fs, x);
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, v) == val(a.ns@, q, x) + c by {
            if x != v { lemma_plus(val(a.ns@, q, x), c as int); assert(val(a.ns@, q, v) == wrap(val(a.ns@, q, x) + c)); assert(val(a.ns@, q, x) <= (u64::MAX - c) as u64); }
        }
    }
    let mut i: usize = 0;
    while i < fs.len()
        invariant
            a.wf(), a.has(u), a.has(v), a.has(x), facts_in(a.ns@, fs@), -FAR <= k <= FAR, 0 <= c < 0x8000_0000_0000_0000,
            forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> val(a.ns@, q, v) == val(a.ns@, q, x) + c,
            forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, x) <= top,
        decreases fs@.len() - i,
    {
        proof { assert(fs@[i as int].t < a.ns@.len()); }
        let mut n: u8 = 0;
        while n < 2
            invariant
                a.wf(), a.has(u), a.has(v), a.has(x), facts_in(a.ns@, fs@), i < fs@.len(), n <= 2, fs@[i as int].t < a.ns@.len(), -FAR <= k <= FAR, 0 <= c < 0x8000_0000_0000_0000,
                forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> val(a.ns@, q, v) == val(a.ns@, q, x) + c,
                forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, x) <= top,
            decreases 2 - n,
        {
            if let Some((p, w, j)) = says(a, fs[i], n == 0) {
                // or `w` is `x + e`
                let e: Option<i128> = if w == x { Some(0) } else { match plus(a, w) { Some((y, e)) => if y == x && e >= 0 && e as i128 <= u64::MAX as i128 - top as i128 { Some(e) } else { None }, None => None } };
                if let (Some(e), true) = (e, p != u) {
                    if let Some(d) = crate::tv_lin::off(a, fs, u, p) {
                        // no way round the end: `p + d` is no more than `top + e + j + d`
                        if d < 0x8000_0000_0000_0000 && top as i128 + e + j + d as i128 <= u64::MAX as i128 && e + j + d as i128 <= c + k {
                            proof {
                                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] le_at(a.ns@, q, u, v, k as int) by {
                                    assert(val(a.ns@, q, fs@[i as int].t) == fs@[i as int].v);
                                    assert(le_at(a.ns@, q, p, w, j as int));
                                    assert(val(a.ns@, q, w) == val(a.ns@, q, x) + e) by {
                                        if w != x { assert(val(a.ns@, q, x) <= top); lemma_plus(val(a.ns@, q, x), e as int); assert(val(a.ns@, q, w) == wrap(val(a.ns@, q, x) + e)); }
                                    }
                                    assert(val(a.ns@, q, x) <= top);
                                    lemma_plus(val(a.ns@, q, p), d as int);
                                }
                            }
                            return true;
                        }
                    }
                }
            }
            n += 1;
        }
        i += 1;
    }
    false
}

/// `x` and `c` for a term that is `x + c`, `c` a word; `t` and 0 if it is no sum.
fn split(a: &Arena, t: usize) -> (r: (usize, u64))
    requires a.wf(), a.has(t),
    ensures a.has(r.0), forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(val(a.ns@, q, r.0) + r.1),
{
    proof {
        assert(node_ok(a.ns@[t as int], t as int));
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(val(a.ns@, q, t) + 0u64) by { vstd::arithmetic::div_mod::lemma_small_mod(val(a.ns@, q, t) as nat, 0x1_0000_0000_0000_0000); }
    }
    if let Node::Bin(Op::Add, x, y) = a.ns[t] {
        if let Some(c) = as_const(a, y) {
            proof { lemma_node_bin(*a, t, Op::Add, x, y); lemma_node_const(*a, y, c); }
            return (x, c);
        }
    }
    (t, 0)
}

proof fn lemma_eq_sub(p: u64, q: u64, cp: u64, cq: u64)
    ensures (wrap(p + cp) == wrap(q + cq)) == (wrap(p - q) == cq.wrapping_sub(cp)),
{
    let m = 0x1_0000_0000_0000_0000int;
    let (a, b, d) = (p + cp, q + cq, p - q);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a, m);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(b, m);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(d, m);
    let e = cq.wrapping_sub(cp);
    let k = if cq >= cp { 0int } else { 1int };
    assert(e == cq - cp + k * m);
    if a % m == b % m {
        assert(d == m * (a / m - b / m + (-k)) + e) by (nonlinear_arith) requires a == m * (a / m) + b % m, b == m * (b / m) + b % m, d == a - b + (e - k * m);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(d, m, a / m - b / m - k, e as int);
    }
    if d % m == e {
        assert(a == m * (d / m + k + b / m) + b % m) by (nonlinear_arith) requires d == m * (d / m) + e, b == m * (b / m) + b % m, a == d + b - (e - k * m);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(a, m, d / m + k + b / m, b % m);
    }
}

pub open spec fn eq_at(ns: Seq<Node>, q: Rho, x: usize, y: usize) -> u64 { b2u(val(ns, q, x) == val(ns, q, y)) }

/// `x == y`, if the facts bound the difference of the two and it is a term already.
#[verifier::spinoff_prover]
fn eq_sub(a: &Arena, fs: &Vec<Fact>, x: usize, y: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(x), a.has(y), facts_in(a.ns@, fs@),
    ensures r matches Some(v) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] eq_at(a.ns@, q, x, y) == v,
{
    hide(val);
    let (p, cp) = split(a, x);
    let (o, co) = split(a, y);
    let mut t: usize = 0;
    while t < a.ns.len()
        invariant
            a.wf(), a.has(x), a.has(y), facts_in(a.ns@, fs@), t <= a.ns@.len(), a.has(p), a.has(o),
            forall|q: Rho| #[trigger] val(a.ns@, q, x) == wrap(val(a.ns@, q, p) + cp), forall|q: Rho| #[trigger] val(a.ns@, q, y) == wrap(val(a.ns@, q, o) + co),
        decreases a.ns@.len() - t,
    {
        let po = is_sub(a, t, p, o);
        if po || is_sub(a, t, o, p) {
            let c = if po { co.wrapping_sub(cp) } else { cp.wrapping_sub(co) };
            let (lo, hi) = range(a, fs, t);
            if c < lo || hi < c || (lo == c && hi == c) {
                proof {
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] eq_at(a.ns@, q, x, y) == (if lo == c && hi == c { 1u64 } else { 0 }) by {
                        let (vp, vo) = (val(a.ns@, q, p), val(a.ns@, q, o));
                        lemma_eq_sub(vp, vo, cp, co);
                        lemma_eq_sub(vo, vp, co, cp);
                        assert(lo <= val(a.ns@, q, t) <= hi);
                    }
                }
                return Some(if lo == c && hi == c { 1 } else { 0 });
            }
        }
        t += 1;
    }
    None
}

/// The facts say that `x` and `y` differ, by one of them on two terms with the same difference (`tv_lin::lin_eq`).
fn unlike(a: &Arena, fs: &Vec<Fact>, x: usize, y: usize) -> (r: bool)
    requires a.wf(), a.has(x), a.has(y), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] eq_at(a.ns@, q, x, y) == 0,
{
    match crate::tv_lin::lin_eq(a, fs, x, y) {
        Some(0) => {
            proof { assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] eq_at(a.ns@, q, x, y) == 0 by { assert(op_val(Op::Eq, val(a.ns@, q, x), val(a.ns@, q, y)) == 0); } }
            true
        },
        _ => false,
    }
}

/// The comparison `t`, if the order the facts give decides it.
#[verifier::spinoff_prover]
pub fn ord(a: &Arena, fs: &Vec<Fact>, t: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(t), facts_in(a.ns@, fs@),
    ensures r matches Some(v) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, t) == v,
    decreases t,
{
    if let Some(v) = crate::tv_lin::lin(a, fs, t) { return Some(v); }
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Bin(Op::Lt, x, y) => {
            proof { lemma_node_bin(*a, t, Op::Lt, x, y); }
            if le(a, fs, x, y, -1, ODEPTH) {
                proof { assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) == 1 by { assert(le_at(a.ns@, q, x, y, -1)); } }
                return Some(1);
            }
            if le(a, fs, y, x, 0, ODEPTH) {
                proof { assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) == 0 by { assert(le_at(a.ns@, q, y, x, 0)); } }
                return Some(0);
            }
            if le(a, fs, x, y, 0, ODEPTH) && unlike(a, fs, x, y) {
                proof { assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) == 1 by { assert(le_at(a.ns@, q, x, y, 0) && eq_at(a.ns@, q, x, y) == 0); } }
                return Some(1);
            }
            if crate::tv_beside::beside(a, fs, x, y) || crate::tv_beside::behind(a, fs, x, y) { return Some(1); }
            None
        },
        Node::Bin(Op::Eq, x, y) => {
            proof { lemma_node_bin(*a, t, Op::Eq, x, y); }
            if let Some(c) = as_const(a, y) {
                // a comparison against a constant: decide the comparison
                if matches!(a.ns[x], Node::Bin(Op::Lt | Op::Eq, _, _)) {
                    let r = match ord(a, fs, x) { Some(v) => Some(if v == c { 1u64 } else { 0 }), None => None };
                    proof { lemma_node_const(*a, y, c); assert forall|q: Rho| facts_ok(a.ns@, q, fs@) && r is Some implies #[trigger] val(a.ns@, q, t) == r->Some_0 by { let _ = val(a.ns@, q, x); } }
                    return r;
                }
            }
            let xy = le(a, fs, x, y, 0, ODEPTH);
            let yx = le(a, fs, y, x, 0, ODEPTH);
            if xy && yx {
                proof { assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) == 1 by { assert(le_at(a.ns@, q, x, y, 0) && le_at(a.ns@, q, y, x, 0)); } }
                return Some(1);
            }
            if xy && le(a, fs, x, y, -1, ODEPTH) {
                proof { assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) == 0 by { assert(le_at(a.ns@, q, x, y, -1)); } }
                return Some(0);
            }
            if yx && le(a, fs, y, x, -1, ODEPTH) {
                proof { assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) == 0 by { assert(le_at(a.ns@, q, y, x, -1)); } }
                return Some(0);
            }
            let r = eq_sub(a, fs, x, y);
            proof { assert forall|q: Rho| facts_ok(a.ns@, q, fs@) && r is Some implies #[trigger] val(a.ns@, q, t) == r->Some_0 by { assert(eq_at(a.ns@, q, x, y) == r->Some_0); } }
            r
        },
        _ => None,
    }
}

} // verus!
