//! **The rest of a word may be read with any part of it** (docs/x86/calls.md §2.4). LLVM reads a one-byte field through an aligned pointer with a load of four bytes. What a run may read
//! is closed under aligned words: a byte that is free lies in a word that is mapped whole (`eff_abi::full`), and the stack below is whole words. So from the facts that `p + c` may be
//! read and that `p` is a multiple of 4 or 8 follows the fact that the 4 or 8 bytes about `p + c` may be read, if the function's holes are whole such words too.
use crate::ef_act::{Fun, Tab};
#[cfg(verus_keep_ghost)]
use crate::ef_cut::{begun, footing, may_has, stands, We};
#[cfg(verus_keep_ghost)]
use crate::ef_seg::{free, pinned, Bk};
#[cfg(verus_keep_ghost)]
use crate::eff_abi::full;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_ret::x_off;
use crate::tv_seg::facts_clone;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// At every beginning of a piece of the function where the facts `f0` hold, `f1` do.
#[verifier::opaque]
pub open spec fn wider(t: Tab, f: nat, ns: Seq<Node>, f0: Seq<Fact>, f1: Seq<Fact>) -> bool {
    forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.lay.rsp % 16 == 8 && b.q.vars.len() >= V_CUT && facts_ok(ns, b.q, f0) ==> facts_ok(ns, b.q, f1)
}

/// One after the other.
pub proof fn lemma_wider_on(t: Tab, f: nat, a: Arena, a1: Arena, f0: Seq<Fact>, f1: Seq<Fact>, f2: Seq<Fact>)
    requires ext(a, a1), facts_in(a.ns@, f0), facts_in(a.ns@, f1), wider(t, f, a.ns@, f0, f1), wider(t, f, a1.ns@, f1, f2),
    ensures wider(t, f, a1.ns@, f0, f2),
{
    reveal(wider);
    crate::tv_cut::lemma_facts_ext(a, a1, f0);
    crate::tv_cut::lemma_facts_ext(a, a1, f1);
    assert forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.lay.rsp % 16 == 8 && b.q.vars.len() >= V_CUT && facts_ok(a1.ns@, b.q, f0) implies facts_ok(a1.ns@, b.q, f2) by {
        assert(facts_ok(a.ns@, b.q, f0));
        assert(facts_ok(a.ns@, b.q, f1));
        assert(facts_ok(a1.ns@, b.q, f1));
    }
}

/// The holes are whole blocks of `g` bytes from the stack pointer down.
pub open spec fn even_holes(hs: Seq<Hole>, g: u64) -> bool { forall|j: int| 0 <= j < hs.len() ==> (#[trigger] hs[j]).off % g == 0 && hs[j].n % g == 0 }

/// Two bytes of one block are on the same side of a bound that is a multiple of the block.
proof fn lemma_side(x: u64, y: u64, g: u64, e: int)
    requires g == 4 || g == 8, x / g == y / g, e % (g as int) == 0, 0 <= e,
    ensures (x < e) == (y < e),
{
    if g == 4 { assert((x < e) == (y < e)); } else { assert((x < e) == (y < e)); }
}

/// Of one block one byte may be read as well as another.
proof fn lemma_block(t: Tab, we: We, f: nat, b: Bk, x: u64, y: u64, g: u64)
    requires
        begun(t, we, f, b), b.lay.rsp % 16 == 8, g == 4 || g == 8, even_holes(t.funs[f as int].hs@, g), x / g == y / g, b.q.may.contains((x, false)),
    ensures b.q.may.contains((y, false)),
{
    let hs = t.funs[f as int].hs@;
    assert(footing(t, we, f, b)) by { reveal(begun); }
    assert(we.floor % 8 == 0) by { reveal(stands); }
    assert(may_has(b, hs));
    assert(x / 8 == y / 8) by { if g == 4 { assert(x / 4 / 2 == x / 8 && y / 4 / 2 == y / 8); } }
    if in_hole(hs, b.lay, x) {
        let j = choose|j: int| 0 <= j < hs.len() && b.lay.rsp - (#[trigger] hs[j]).off <= x < b.lay.rsp - hs[j].off + hs[j].n;
        let lo = b.lay.rsp - hs[j].off;
        lemma_ends(b.lay.rsp, hs[j].off, hs[j].n, g);
        assert(lo >= 0) by { reveal(stands); reveal(crate::ef_cut::fun_ok); }
        lemma_side(x, y, g, lo);
        lemma_side(x, y, g, lo + hs[j].n);
        assert(in_hole(hs, b.lay, y));
    } else {
        assert(free(b, x));
        crate::eff_abi::lemma_full(b.s0.mem.dom(), x, y);
        lemma_side(x, y, 8, we.floor as int);
        lemma_side(x, y, 8, b.lay.rsp as int);
        assert(free(b, y));
    }
}

proof fn lemma_ends_at(r: int, off: int, n: int, g: int)
    requires g == 4 || g == 8, r % g == 0, off % g == 0, n % g == 0,
    ensures (r - off) % g == 0, (r - off + n) % g == 0,
{
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(r, off, g);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(r - off, n, g);
    vstd::arithmetic::div_mod::lemma_small_mod(0, g as nat);
}

proof fn lemma_ends(r: u64, off: u64, n: u64, g: u64)
    requires r % 16 == 8, g == 4 || g == 8, off % g == 0, n % g == 0,
    ensures (r - off) % (g as int) == 0, (r - off + n) % (g as int) == 0,
{
    if g == 4 {
        assert(r % 4 == 0) by { assert(r == 16 * (r / 16) + 8); }
        lemma_ends_at(r as int, off as int, n as int, 4);
    } else {
        assert(r % 8 == 0) by { assert(r == 16 * (r / 16) + 8); }
        lemma_ends_at(r as int, off as int, n as int, 8);
    }
}

proof fn lemma_mask(y: u64, g: u64)
    requires g == 4 || g == 8, op_val(Op::And, y, (g - 1) as u64) == 0,
    ensures y % g == 0,
{
    if g == 4 { assert(y & 3 == 0 ==> y % 4 == 0) by (bit_vector); } else { assert(y & 7 == 0 ==> y % 8 == 0) by (bit_vector); }
}

pub proof fn lemma_sum(x: u64, y: u64)
    ensures wrap(x + y) == add(x, y),
{
    assert(add(x, y) == ((x as u128 + y as u128) % 0x1_0000_0000_0000_0000) as u64) by (bit_vector);
}

pub proof fn lemma_diff(x: u64, y: u64)
    ensures wrap(x - y) == sub(x, y),
{
    let m = 0x1_0000_0000_0000_0000int;
    assert(sub(x, y) == ((x as u128 + 0x1_0000_0000_0000_0000 - y as u128) % 0x1_0000_0000_0000_0000) as u64) by (bit_vector);
    vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(x - y, m);
}

/// What the machine's subtraction gives.
pub proof fn lemma_wrap_sub(x: u64, y: u64)
    ensures wrap(x - y) == if x >= y { x - y } else { x - y + 0x1_0000_0000_0000_0000 },
{
    let m = 0x1_0000_0000_0000_0000int;
    if x >= y { vstd::arithmetic::div_mod::lemma_small_mod((x - y) as nat, m as nat); } else {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(x - y, m);
        vstd::arithmetic::div_mod::lemma_small_mod((x - y + m) as nat, m as nat);
    }
}

/// The block about `y + c`, where `y` is a multiple of `g`.
proof fn lemma_about(y: u64, c: u64, d: u64, g: u64)
    requires g == 4 || g == 8, y % g == 0, d == c - c % g,
    ensures ({ let (p, q) = (wrap(y + c), wrap(y + d)); q % g == 0 && q + g <= 0x1_0000_0000_0000_0000 && q <= p < q + g }),
{
    lemma_sum(y, c);
    lemma_sum(y, d);
    if g == 4 {
        assert(y % 4 == 0 && d == sub(c, c % 4) ==> add(y, d) % 4 == 0 && add(y, d) <= 0xffff_ffff_ffff_fffc && add(y, d) <= add(y, c) && sub(add(y, c), add(y, d)) < 4) by (bit_vector);
    } else {
        assert(y % 8 == 0 && d == sub(c, c % 8) ==> add(y, d) % 8 == 0 && add(y, d) <= 0xffff_ffff_ffff_fff8 && add(y, d) <= add(y, c) && sub(add(y, c), add(y, d)) < 8) by (bit_vector);
    }
}

/// So the whole block may be.
proof fn lemma_wide(t: Tab, we: We, f: nat, b: Bk, y: u64, c: u64, d: u64, n: u64, g: u64)
    requires
        begun(t, we, f, b), b.lay.rsp % 16 == 8, g == 4 || g == 8, even_holes(t.funs[f as int].hs@, g), y % g == 0, d == c - c % g, n > 0, may_at(b.q.may, wrap(y + c), n, false),
    ensures may_at(b.q.may, wrap(y + d), g, false),
{
    let (p, q) = (wrap(y + c), wrap(y + d));
    lemma_about(y, c, d, g);
    assert(b.q.may.contains((p, false)));
    assert forall|z: u64| q <= z < q + g implies #[trigger] b.q.may.contains((z, false)) by {
        assert(p / g == z / g) by { if g == 4 { assert(p / 4 == z / 4); } else { assert(p / 8 == z / 8); } }
        lemma_block(t, we, f, b, p, z, g);
    }
}

fn even_x(hs: &Vec<Hole>, g: u64) -> (r: bool)
    requires g == 4 || g == 8,
    ensures r ==> even_holes(hs@, g),
{
    let mut j: usize = 0;
    while j < hs.len()
        invariant g == 4 || g == 8, j <= hs@.len(), forall|i: int| 0 <= i < j ==> (#[trigger] hs@[i]).off % g == 0 && hs@[i].n % g == 0,
        decreases hs.len() - j,
    {
        if hs[j].off % g != 0 || hs[j].n % g != 0 { return false; }
        j += 1;
    }
    true
}

/// Fact `x`: `y` is a multiple of 4 or 8.
fn level_of(a: &Arena, x: &Fact) -> (r: Option<(usize, u64)>)
    requires a.wf(), a.has(x.t),
    ensures r matches Some((y, g)) ==> a.has(y) && (g == 4 || g == 8) && forall|q: Rho| #[trigger] val(a.ns@, q, x.t) == x.v ==> val(a.ns@, q, y) % g == 0,
{
    if x.v != 0 { return None; }
    if let Node::Bin(Op::And, y, k) = a.ns[x.t] {
        proof { assert(node_ok(a.ns@[x.t as int], x.t as int)); }
        let g = match as_const(a, k) { Some(3) => 4u64, Some(7) => 8u64, _ => return None };
        proof {
            assert forall|q: Rho| #[trigger] val(a.ns@, q, x.t) == x.v implies val(a.ns@, q, y) % g == 0 by {
                assert(val(a.ns@, q, k) == (g - 1) as u64);
                lemma_mask(val(a.ns@, q, y), g);
            }
        }
        return Some((y, g));
    }
    None
}

/// Fact `x`: fewer than eight bytes may be read at a place.
pub fn part_at(a: &Arena, x: &Fact) -> (r: Option<(usize, u64)>)
    requires a.wf(), a.has(x.t),
    ensures r matches Some((p, n)) ==> a.has(p) && 0 < n < 8 && forall|q: Rho| #[trigger] val(a.ns@, q, x.t) == x.v ==> may_at(q.may, val(a.ns@, q, p), n, false),
{
    if x.v != 1 { return None; }
    if let Node::Can(false, p, k) = a.ns[x.t] {
        proof { assert(node_ok(a.ns@[x.t as int], x.t as int)); }
        let n = match as_const(a, k) { Some(n) => n, None => return None };
        if n == 0 || n >= 8 { return None; }
        proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, x.t) == x.v implies may_at(q.may, val(a.ns@, q, p), n, false) by { assert(val(a.ns@, q, k) == n); } }
        return Some((p, n));
    }
    None
}

pub fn there_x(fs: &Vec<Fact>, t: usize) -> (r: bool)
{
    let mut i: usize = 0;
    while i < fs.len()
        decreases fs.len() - i,
    {
        if fs[i].t == t { return true; }
        i += 1;
    }
    false
}

/// One more fact.
proof fn lemma_more(t: Tab, f: nat, a: Arena, a1: Arena, f0: Seq<Fact>, f1: Seq<Fact>, y: usize, c: u64, d: u64, n: u64, g: u64, p: usize, z: usize, i: int, j: int)
    requires
        ext(a, a1), facts_in(a.ns@, f0), facts_in(a.ns@, f1), wider(t, f, a.ns@, f0, f1), g == 4 || g == 8, d == c - c % g, 0 < n, even_holes(t.funs[f as int].hs@, g),
        0 <= i < f1.len(), 0 <= j < f1.len(), a.has(p), a.has(y),
        forall|q: Rho| #[trigger] val(a.ns@, q, f1[i].t) == f1[i].v ==> may_at(q.may, val(a.ns@, q, p), n, false),
        forall|q: Rho| #[trigger] val(a.ns@, q, f1[j].t) == f1[j].v ==> val(a.ns@, q, y) % g == 0,
        forall|q: Rho| #[trigger] val(a.ns@, q, p) == wrap(val(a.ns@, q, y) + c),
        forall|q: Rho| #[trigger] val(a1.ns@, q, z) == b2u(may_at(q.may, wrap(val(a.ns@, q, y) + d), g, false)),
    ensures wider(t, f, a1.ns@, f0, f1.push(Fact { t: z, v: 1 })),
{
    reveal(wider);
    crate::tv_cut::lemma_facts_ext(a, a1, f0);
    crate::tv_cut::lemma_facts_ext(a, a1, f1);
    let r = f1.push(Fact { t: z, v: 1 });
    assert forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.lay.rsp % 16 == 8 && b.q.vars.len() >= V_CUT && facts_ok(a1.ns@, b.q, f0) implies facts_ok(a1.ns@, b.q, r) by {
        assert(facts_ok(a.ns@, b.q, f0));
        assert(facts_ok(a.ns@, b.q, f1));
        assert(facts_ok(a1.ns@, b.q, f1));
        assert(val(a.ns@, b.q, f1[i].t) == f1[i].v && val(a.ns@, b.q, f1[j].t) == f1[j].v);
        assert(val(a.ns@, b.q, p) == wrap(val(a.ns@, b.q, y) + c));
        lemma_wide(t, we, f, b, val(a.ns@, b.q, y), c, d, n, g);
        assert(val(a1.ns@, b.q, z) == 1);
        assert forall|k: int| 0 <= k < r.len() implies val(a1.ns@, b.q, (#[trigger] r[k]).t) == r[k].v by { if k < f1.len() { assert(r[k] == f1[k]); } }
    }
}

/// The fact about the block for the facts `i` and `j`, if it is new.
fn widen(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, u: &Fun, a: &mut Arena, Ghost(f0): Ghost<Seq<Fact>>, r: &mut Vec<Fact>, i: usize, p: usize, n: u64, j: usize)
    requires
        old(a).wf(), f < t.funs.len(), t.funs[f as int] == *u, facts_in(old(a).ns@, f0), facts_in(old(a).ns@, old(r)@), wider(t, f, old(a).ns@, f0, old(r)@), i < old(r)@.len(), j < old(r)@.len(), old(a).has(p), 0 < n < 8,
        forall|q: Rho| #[trigger] val(old(a).ns@, q, old(r)@[i as int].t) == old(r)@[i as int].v ==> may_at(q.may, val(old(a).ns@, q, p), n, false),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, final(r)@), wider(t, f, final(a).ns@, f0, final(r)@), final(r)@.len() >= old(r)@.len(),
        forall|k: int| 0 <= k < old(r)@.len() ==> #[trigger] final(r)@[k] == old(r)@[k],
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    let x = Fact { t: r[j].t, v: r[j].v };
    proof { assert(a.has(r@[j as int].t)); }
    let (y, g) = match level_of(a, &x) { Some(e) => e, None => return };
    if n >= g || !even_x(&u.hs, g) { return; }
    let c = match x_off(a, p, y) { Some(c) => c, None => return };
    let d = c - c % g;
    let s = bin_c(a, Op::Add, y, d, 8);
    let ghost a1 = *a;
    let k = konst(a, g);
    let ghost a2 = *a;
    let z = intern(a, Node::Can(false, s, k));
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, *a);
        crate::tv_cut::lemma_facts_ext(a0, *a, f0);
        crate::tv_cut::lemma_facts_ext(a0, *a, r@);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, z) == b2u(may_at(q.may, wrap(val(a0.ns@, q, y) + d), g, false)) by {
            lemma_ext_trans(a1, a2, *a);
            lemma_ext_val(a1, *a, q, s);
            lemma_ext_val(a2, *a, q, k);
        }
        lemma_more(t, f, a0, *a, f0, r@, y, c, d, n, g, p, z, i as int, j as int);
    }
    if there_x(r, z) {
        proof { reveal(wider); }
        return;
    }
    r.push(Fact { t: z, v: 1 });
}

/// **The facts, with those about the blocks.**
pub fn wide_x(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, u: &Fun, a: &mut Arena, facts: Vec<Fact>) -> (r: Vec<Fact>)
    requires old(a).wf(), f < t.funs.len(), t.funs[f as int] == *u, facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), wider(t, f, final(a).ns@, facts@, r@),
{
    let ghost (a0, f0) = (*a, facts@);
    proof { lemma_ext_refl(*a); reveal(wider); }
    let mut r = facts;
    let n0 = r.len();
    let mut i: usize = 0;
    while i < n0
        invariant n0 <= r@.len(), a.wf(), ext(a0, *a), f < t.funs.len(), t.funs[f as int] == *u, facts_in(a0.ns@, f0), facts_in(a.ns@, f0), facts_in(a.ns@, r@), wider(t, f, a.ns@, f0, r@),
        decreases n0 - i,
    {
        let x = Fact { t: r[i].t, v: r[i].v };
        proof { assert(a.has(r@[i as int].t)); }
        if let Some((p, n)) = part_at(a, &x) {
            let mut j: usize = 0;
            while j < n0
                invariant
                    n0 <= r@.len(), i < n0, a.wf(), ext(a0, *a), f < t.funs.len(), t.funs[f as int] == *u, facts_in(a0.ns@, f0), facts_in(a.ns@, f0), facts_in(a.ns@, r@), wider(t, f, a.ns@, f0, r@),
                    r@[i as int] == x, a.has(x.t), a.has(p), 0 < n < 8, forall|q: Rho| #[trigger] val(a.ns@, q, x.t) == x.v ==> may_at(q.may, val(a.ns@, q, p), n, false),
                decreases n0 - j,
            {
                let ghost a1 = *a;
                widen(Ghost(t), Ghost(f), u, a, Ghost(f0), &mut r, i, p, n, j);
                proof {
                    lemma_ext_trans(a0, a1, *a);
                    crate::tv_cut::lemma_facts_ext(a1, *a, f0);
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, x.t) == x.v implies may_at(q.may, val(a.ns@, q, p), n, false) by { lemma_ext_val(a1, *a, q, x.t); lemma_ext_val(a1, *a, q, p); }
                }
                j += 1;
            }
        }
        i += 1;
    }
    r
}

} // verus!
