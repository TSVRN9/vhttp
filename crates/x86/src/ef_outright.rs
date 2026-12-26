//! **What is in a hole of the frame is there outright** (docs/x86/calls.md §2.4a). A cut says of a word in memory `live * (load ^ t) == 0` (`ef_cans::old_open`): the callee before it may have given
//! the block back that the word was in. The function's own frame is no block, so there the word is `t`.
use crate::ef_act::{Fun, Tab};
#[cfg(verus_keep_ghost)]
use crate::ef_cut::{begun, footing, may_has, stands, We};
use crate::ef_see::{down_x, holed};
#[cfg(verus_keep_ghost)]
use crate::ef_seg::{pinned, Bk};
use crate::ef_sight::Sp;
#[cfg(verus_keep_ghost)]
use crate::ef_sight::{down_of, lemma_down};
use crate::ef_wide::wide_x;
#[cfg(verus_keep_ghost)]
use crate::ef_wide::wider;
use crate::tv_mem::Wr;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::{log_in, wr_in};
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

pub open spec fn hole_has(u: Fun, c: u64, n: u64) -> bool { 0 < n <= c <= u.g.stk && exists|j: int| 0 <= j < u.hs@.len() && c <= (#[trigger] u.hs@[j]).off && u.hs@[j].off - u.hs@[j].n <= c - n }

/// The bytes of a hole are held.
proof fn lemma_held(t: Tab, we: We, f: nat, ns: Seq<Node>, b: Bk, p: usize, c: u64, n: u64)
    requires pinned(b), begun(t, we, f, b), down_of(ns, p) == Some(c), hole_has(t.funs[f as int], c, n),
    ensures lv_at(b.q.lv, val(ns, b.q, p), n), crate::tv_term::may_at(b.q.may, val(ns, b.q, p), n, false),
{
    let u = t.funs[f as int];
    assert(b.q.vars.len() > V_RSP && b.q.vars[V_RSP as int] == b.lay.rsp) by { reveal(pinned); }
    assert(footing(t, we, f, b)) by { reveal(begun); }
    assert(b.lay.stk == u.g.stk && we.floor + u.need <= b.lay.rsp && u.g.stk <= u.need) by { reveal(stands); }
    lemma_down(ns, b.q, p);
    crate::ef_place::lemma_wrap_id((b.lay.rsp - c) as u64);
    let a = val(ns, b.q, p);
    let j = choose|j: int| 0 <= j < u.hs@.len() && c <= (#[trigger] u.hs@[j]).off && u.hs@[j].off - u.hs@[j].n <= c - n;
    assert(may_has(b, u.hs@));
    assert forall|z: u64| a <= z < a + n implies #[trigger] b.q.lv.contains(z) by {
        assert(b.lay.rsp - u.hs@[j].off <= z < b.lay.rsp - u.hs@[j].off + u.hs@[j].n);
        assert(in_hole(u.hs@, b.lay, z));
        // names the byte for `may_has`
        assert(!b.lent.contains(z)) by { reveal(stands); }
        assert(crate::ef_seg::hid(b, z) || b.q.lv.contains(z));
    }
    assert forall|z: u64| a <= z < a + n implies #[trigger] b.q.may.contains((z, false)) by {
        assert(b.lay.rsp - u.hs@[j].off <= z < b.lay.rsp - u.hs@[j].off + u.hs@[j].n);
        assert(in_hole(u.hs@, b.lay, z));
    }
}

/// What fact `x` says, less that the place is held; the place, how far it is below the entry's stack pointer, and its size.
fn unguarded(u: &Fun, a: &Arena, x: &Fact) -> (r: Option<(usize, usize, u64, u64)>)
    requires a.wf(), a.has(x.t),
    ensures
        r matches Some((d, p, c, n)) ==> x.v == 0 && a.has(d) && down_of(a.ns@, p) == Some(c) && hole_has(*u, c, n)
            && forall|q: Rho| #[trigger] val(a.ns@, q, x.t) == 0 && lv_at(q.lv, val(a.ns@, q, p), n) ==> val(a.ns@, q, d) == 0,
{
    if x.v != 0 { return None; }
    if let Node::Bin(Op::Mul, l, d) = a.ns[x.t] {
        proof { lemma_node_bin(*a, x.t, Op::Mul, l, d); }
        if let Node::Live(p, k) = a.ns[l] {
            proof { assert(node_ok(a.ns@[l as int], l as int)); }
            let n = as_const(a, k)?;
            let c = down_x(a, p)?;
            if n == 0 || n > c || c > u.g.stk { return None; }
            let y = Sp { o: 0, n: n as usize, pos: c, x: p, fs: Ghost(Seq::empty()) };
            if y.n as u64 != n || !holed(u, &y) { return None; }
            proof {
                assert(hole_has(*u, c, n));
                assert forall|q: Rho| #[trigger] val(a.ns@, q, x.t) == 0 && lv_at(q.lv, val(a.ns@, q, p), n) implies val(a.ns@, q, d) == 0 by {
                    assert(val(a.ns@, q, k) == n);
                    assert(val(a.ns@, q, l) == 1);
                    let v = val(a.ns@, q, d);
                    assert(1 * v == v);
                    crate::ef_place::lemma_wrap_id(v);
                }
            }
            return Some((d, p, c, n));
        }
    }
    None
}

/// **The facts, with those of the frame outright.**
pub fn outright(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, u: &Fun, a: &Arena, facts: Vec<Fact>) -> (r: Vec<Fact>)
    requires a.wf(), f < t.funs.len(), t.funs[f as int] == *u, facts_in(a.ns@, facts@),
    ensures facts_in(a.ns@, r@), wider(t, f, a.ns@, facts@, r@),
{
    let ghost f0 = facts@;
    proof { reveal(wider); }
    let mut r = facts;
    let mut i: usize = 0;
    while i < r.len()
        invariant a.wf(), f < t.funs.len(), t.funs[f as int] == *u, facts_in(a.ns@, r@), wider(t, f, a.ns@, f0, r@),
        decreases r.len() - i,
    {
        let x = Fact { t: r[i].t, v: r[i].v };
        proof { assert(a.has(r@[i as int].t)); }
        if let Some((d, p, c, n)) = unguarded(u, a, &x) {
            let ghost r0 = r@;
            r.set(i, Fact { t: d, v: 0 });
            proof {
                reveal(wider);
                assert forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.lay.rsp % 16 == 8 && b.q.vars.len() >= V_CUT && facts_ok(a.ns@, b.q, f0) implies facts_ok(a.ns@, b.q, r@) by {
                    assert(facts_ok(a.ns@, b.q, r0));
                    assert(val(a.ns@, b.q, r0[i as int].t) == 0);
                    lemma_held(t, we, f, a.ns@, b, p, c, n);
                    assert forall|k: int| 0 <= k < r@.len() implies val(a.ns@, b.q, (#[trigger] r@[k]).t) == r@[k].v by { if k != i { assert(r@[k] == r0[k]); } }
                }
            }
        }
        i += 1;
    }
    r
}

/// One more fact: the bytes that the frame's write `w` went to are held.
fn live1(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, u: &Fun, a: &mut Arena, Ghost(f0): Ghost<Seq<Fact>>, r: &mut Vec<Fact>, w: Wr)
    requires old(a).wf(), f < t.funs.len(), t.funs[f as int] == *u, facts_in(old(a).ns@, f0), facts_in(old(a).ns@, old(r)@), wider(t, f, old(a).ns@, f0, old(r)@), old(a).has(w.at),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, final(r)@), wider(t, f, final(a).ns@, f0, final(r)@),
{
    let ghost (a0, r0) = (*a, r@);
    proof { lemma_ext_refl(*a); }
    let (p, n) = (w.at, w.n as u64);
    let c = match down_x(a, p) { Some(c) => c, None => return };
    if n == 0 || n > c || c > u.g.stk { return; }
    let y = Sp { o: 0, n: w.n as usize, pos: c, x: p, fs: Ghost(Seq::empty()) };
    if !holed(u, &y) || crate::ef_cans::has_live(a, r, p, n) { return; }
    let k = konst(a, n);
    let ghost a1 = *a;
    let z = intern(a, Node::Live(p, k));
    r.push(Fact { t: z, v: 1 });
    proof {
        reveal(wider);
        lemma_ext_trans(a0, a1, *a);
        crate::tv_cut::lemma_facts_ext(a0, *a, f0);
        crate::tv_cut::lemma_facts_ext(a0, *a, r0);
        assert(hole_has(*u, c, n));
        assert forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.lay.rsp % 16 == 8 && b.q.vars.len() >= V_CUT && facts_ok(a.ns@, b.q, f0) implies facts_ok(a.ns@, b.q, r@) by {
            assert(facts_ok(a0.ns@, b.q, f0));
            assert(facts_ok(a0.ns@, b.q, r0));
            assert(facts_ok(a.ns@, b.q, r0));
            lemma_held(t, we, f, a0.ns@, b, p, c, n);
            lemma_ext_val(a0, a1, b.q, p);
            lemma_ext_val(a1, *a, b.q, p);
            lemma_ext_val(a1, *a, b.q, k);
            assert(val(a.ns@, b.q, z) == 1);
            assert forall|j: int| 0 <= j < r@.len() implies val(a.ns@, b.q, (#[trigger] r@[j]).t) == r@[j].v by { if j < r0.len() { assert(r@[j] == r0[j]); } }
        }
    }
}

/// Two more facts: the bytes of the hole `h` may be read, and are held. What is allocated next lies elsewhere, whatever the function will keep there.
fn hole1(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, u: &Fun, a: &mut Arena, Ghost(f0): Ghost<Seq<Fact>>, r: &mut Vec<Fact>, i: usize)
    requires old(a).wf(), f < t.funs.len(), t.funs[f as int] == *u, i < u.hs@.len(), facts_in(old(a).ns@, f0), facts_in(old(a).ns@, old(r)@), wider(t, f, old(a).ns@, f0, old(r)@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, final(r)@), wider(t, f, final(a).ns@, f0, final(r)@),
{
    let ghost (a0, r0) = (*a, r@);
    proof { lemma_ext_refl(*a); }
    let (c, n) = (u.hs[i].off, u.hs[i].n);
    if n == 0 || n > c || c > u.g.stk || c == 0 { return; }
    let s = intern(a, Node::Var(crate::tv_sym::V_RSP));
    let ghost a1 = *a;
    let p = bin_c(a, Op::Add, s, 0u64.wrapping_sub(c), 8);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); }
    if !matches!(down_x(a, p), Some(d) if d == c) { proof { still(t, f, a0, *a, f0, r0); } return; }
    let k = konst(a, n);
    let ghost a3 = *a;
    let y = intern(a, Node::Can(false, p, k));
    let ghost a4 = *a;
    let z = intern(a, Node::Live(p, k));
    proof {
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a0, a3, a4);
        lemma_ext_trans(a0, a4, *a);
        lemma_ext_trans(a2, a3, a4);
        lemma_ext_trans(a3, a4, *a);
        lemma_ext_trans(a2, a3, *a);
        still(t, f, a0, *a, f0, r0);
        assert(hole_has(*u, c, n)) by { assert(c <= u.hs@[i as int].off); }
    }
    if crate::ef_wide::there_x(r, z) { return; }
    r.push(Fact { t: y, v: 1 });
    r.push(Fact { t: z, v: 1 });
    proof {
        assert forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.lay.rsp % 16 == 8 && b.q.vars.len() >= V_CUT && facts_ok(a.ns@, b.q, f0) implies facts_ok(a.ns@, b.q, r@) by {
            assert(facts_ok(a.ns@, b.q, r0)) by { reveal(wider); }
            lemma_held(t, we, f, a2.ns@, b, p, c, n);
            lemma_ext_val(a2, a3, b.q, p);
            lemma_ext_val(a2, *a, b.q, p);
            lemma_ext_val(a3, *a, b.q, k);
            lemma_ext_val(a4, *a, b.q, y);
            lemma_ext_val(a3, a4, b.q, k);
            lemma_ext_val(a2, a4, b.q, p);
            assert(val(a4.ns@, b.q, y) == 1);
            assert(val(a.ns@, b.q, z) == 1);
            assert forall|j: int| 0 <= j < r@.len() implies val(a.ns@, b.q, (#[trigger] r@[j]).t) == r@[j].v by { if j < r0.len() { assert(r@[j] == r0[j]); } }
        }
        reveal(wider);
    }
}

/// The facts say in a larger arena what they said.
proof fn still(t: Tab, f: nat, a: Arena, b: Arena, f0: Seq<Fact>, r: Seq<Fact>)
    requires ext(a, b), facts_in(a.ns@, f0), facts_in(a.ns@, r), wider(t, f, a.ns@, f0, r),
    ensures facts_in(b.ns@, r), wider(t, f, b.ns@, f0, r),
{
    reveal(wider);
    crate::tv_cut::lemma_facts_ext(a, b, f0);
    crate::tv_cut::lemma_facts_ext(a, b, r);
}

/// **The facts of the function's own frame**, with those of `ef_wide`. `log`: the writes after which a cut may come, which says of what they wrote that it is held.
pub fn frame_x(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, u: &Fun, a: &mut Arena, facts: Vec<Fact>, log: Option<&Vec<Wr>>) -> (r: Vec<Fact>)
    requires old(a).wf(), f < t.funs.len(), t.funs[f as int] == *u, facts_in(old(a).ns@, facts@), log matches Some(l) ==> log_in(old(a).ns@, l@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), wider(t, f, final(a).ns@, facts@, r@),
{
    let ghost (a0, f0) = (*a, facts@);
    let f1 = wide_x(Ghost(t), Ghost(f), u, a, facts);
    let ghost g1 = f1@;
    let mut r = outright(Ghost(t), Ghost(f), u, a, f1);
    proof { crate::tv_cut::lemma_facts_ext(a0, *a, f0); reveal(wider); }
    if let Some(log) = log {
        let mut i: usize = 0;
        while i < log.len()
            invariant a.wf(), ext(a0, *a), f < t.funs.len(), t.funs[f as int] == *u, facts_in(a0.ns@, f0), facts_in(a.ns@, f0), facts_in(a.ns@, r@), wider(t, f, a.ns@, f0, r@), log_in(a0.ns@, log@),
            decreases log.len() - i,
        {
            let ghost a1 = *a;
            proof { assert(wr_in(a0.ns@, log@[i as int])); lemma_ext(a0, a1); }
            live1(Ghost(t), Ghost(f), u, a, Ghost(f0), &mut r, log[i]);
            proof { lemma_ext_trans(a0, a1, *a); crate::tv_cut::lemma_facts_ext(a0, *a, f0); }
            i += 1;
        }
        let mut i: usize = 0;
        while i < u.hs.len()
            invariant a.wf(), ext(a0, *a), f < t.funs.len(), t.funs[f as int] == *u, facts_in(a0.ns@, f0), facts_in(a.ns@, f0), facts_in(a.ns@, r@), wider(t, f, a.ns@, f0, r@),
            decreases u.hs.len() - i,
        {
            let ghost a1 = *a;
            hole1(Ghost(t), Ghost(f), u, a, Ghost(f0), &mut r, i);
            proof { lemma_ext_trans(a0, a1, *a); crate::tv_cut::lemma_facts_ext(a0, *a, f0); }
            i += 1;
        }
    }
    r
}

} // verus!
