//! **What a function that writes nothing leaves of the memory its callers know** (docs/x86/calls.md §2.4). A site may say what is in a place that may be read (`Rd::w`), as long as the bytes are
//! none of the allocator's (`ef_ours`). A callee that is `still` writes to its own frame alone, and frees blocks but makes none; so a byte that is not the allocator's at its end was not at its beginning,
//! and has not changed. All that is called above such a site is still (`act_ok`).
#[cfg(verus_keep_ghost)]
use crate::ef_act::*;
#[cfg(verus_keep_ghost)]
use crate::ef_cans::{flows, lemma_old_to, off_at, rd_has, rd_off, rds_off};
#[cfg(verus_keep_ghost)]
use crate::ef_cut::*;
#[cfg(verus_keep_ghost)]
use crate::ef_ours::{lasting, ours, ours_same};
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::{Pt, Side};
#[cfg(verus_keep_ghost)]
use crate::ef_state::SSt;
#[cfg(verus_keep_ghost)]
use crate::ef_stir::stirs;
#[cfg(verus_keep_ghost)]
use crate::ef_val::Vw;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::Known;
#[cfg(verus_keep_ghost)]
use crate::rt_re::frame;
#[cfg(verus_keep_ghost)]
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::*;
use crate::ef_act::Rd;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::*;
#[cfg(verus_keep_ghost)]
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::EFr;
use vstd::prelude::*;

verus! {

pub fn has_old_x(es: &Vec<Rd>) -> (r: bool)
    ensures r == has_old(es@),
{
    let mut i: usize = 0;
    while i < es.len()
        invariant i <= es@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] es@[j]).w is None,
        decreases es@.len() - i,
    {
        if es[i].w.is_some() { proof { assert(es@[i as int].w is Some); } return true; }
        i += 1;
    }
    false
}

pub fn has_held_x(es: &Vec<Rd>) -> (r: bool)
    ensures r == has_held(es@),
{
    let mut i: usize = 0;
    while i < es.len()
        invariant i <= es@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] es@[j]).h == 0,
        decreases es@.len() - i,
    {
        if es[i].h > 0 { proof { assert(es@[i as int].h > 0); } return true; }
        i += 1;
    }
    false
}

pub fn backed_x(es: &Vec<Rd>) -> (r: bool)
    ensures r == backed(es@),
{
    let mut i: usize = 0;
    while i < es.len()
        invariant i <= es@.len(), forall|j: int| 0 <= j < i ==> ((#[trigger] es@[j]).w matches Some(o) ==> o.n <= es@[j].h),
        decreases es@.len() - i,
    {
        if let Some(o) = es[i].w { if o.n as u64 > es[i].h { proof { assert(!(es@[i as int].w->0.n <= es@[i as int].h)); } return false; } }
        i += 1;
    }
    true
}

/// **What a still piece leaves**: off the stack below its return address, what is none of the allocator's was so with the same bytes, and the frames above are as they were.
#[verifier::opaque]
pub open spec fn idle(b: Bk, mm: Map<u64, u8>) -> bool {
    &&& forall|x: u64| #[trigger] ours(b.kn, b.l0.heap, mm, x) && b.s0.mem.dom().contains(x) && !(b.floor <= x < b.lay.rsp) ==> ours(b.kn, b.l0.heap, b.s0.mem, x) && mm[x] == b.s0.mem[x]
    &&& forall|x: u64| #[trigger] higher(b, x) ==> mm[x] == b.s0.mem[x]
}

/// **What a piece leaves that gives no block back**: what is none of the allocator's stays so.
#[verifier::opaque]
pub open spec fn stock(b: Bk, mm: Map<u64, u8>) -> bool {
    forall|x: u64| #[trigger] ours(b.kn, b.l0.heap, b.s0.mem, x) && b.s0.mem.dom().contains(x) && !(b.floor <= x < b.lay.rsp) ==> ours(b.kn, b.l0.heap, mm, x)
}

/// Above a site whose callee gives no block back nothing does.
proof fn lemma_keeps(t: Tab, acts: Seq<Act>, u: Up, i: int)
    requires chain(t, acts, u), 0 <= i < acts.len(), t.funs[site(t, acts[i]).to as int].keeps,
    ensures t.funs[u.f as int].keeps,
    decreases acts.len() - i,
{
    assert(act_ok(t, acts[i]) && link(t, acts[i], above(t, acts, u, i))) by { reveal(chain); assert(act_ok(t, acts[i])); }
    assert(site(t, acts[i]).to == above(t, acts, u, i).f) by { reveal(link); }
    if i + 1 < acts.len() {
        assert(act_ok(t, acts[i + 1])) by { reveal(chain); }
        assert(t.funs[site(t, acts[i + 1]).to as int].keeps) by { reveal(act_ok); }
        lemma_keeps(t, acts, u, i + 1);
    }
}

/// Above a site whose callee is still everything is.
proof fn lemma_still(t: Tab, acts: Seq<Act>, u: Up, i: int)
    requires chain(t, acts, u), 0 <= i < acts.len(), t.funs[site(t, acts[i]).to as int].still,
    ensures t.funs[u.f as int].still,
    decreases acts.len() - i,
{
    assert(act_ok(t, acts[i]) && link(t, acts[i], above(t, acts, u, i))) by { reveal(chain); assert(act_ok(t, acts[i])); }
    assert(site(t, acts[i]).to == above(t, acts, u, i).f) by { reveal(link); }
    if i + 1 < acts.len() {
        assert(act_ok(t, acts[i + 1])) by { reveal(chain); }
        assert(t.funs[site(t, acts[i + 1]).to as int].still) by { reveal(act_ok); }
        lemma_still(t, acts, u, i + 1);
    }
}

/// A byte of a place of the site of `a` that may be alive after the piece.
proof fn lemma_byte(t: Tab, we: We, acts: Seq<Act>, u: Up, hs: Seq<Hole>, b: Bk, stk: Seq<EFr>, mm: Map<u64, u8>, i: int, j: int, y: u64)
    requires
        starts(t, acts, u, hs, b, stk), all_stood(t, we, acts), b.floor == we.floor, idle(b, mm), 0 <= i < acts.len(), 0 <= j < site(t, acts[i]).cans@.len(), rd_has(t, acts[i], j, y),
        lv_of(t, acts[i], b.kn, b.l0.heap, mm).contains(y),
    ensures lv_of(t, acts[i], b.kn, b.l0.heap, b.s0.mem).contains(y), mm[y] == b.s0.mem[y],
{
    let (a, hh) = (acts[i], fun(t, acts[i]).hs@);
    lemma_zones(t, acts, u, i);
    assert(stood(t, we, acts, i));
    assert(rd_off(t, we, a, j, y)) by { reveal(crate::ef_cans::rds_off); }
    assert(off_at(we, hh, a.lay, y));
    assert(in_hole(hh, a.lay, y) ==> sp_of(t, a) <= y < a.lay.rsp) by { reveal(act_ok); }
    assert(a.lay.rsp + 8 <= b.z.rsp0 + 8 && (a.given.contains(y) ==> a.lay.rsp + 8 <= y < b.z.rsp0 + 8));
    assert(b.s0.mem.dom().contains(y)) by { reveal(waits); reveal(act_mem); assert(act_mem(t, acts[i], b.s0.mem)); assert(mapped(b.s0.mem, tv(t, a, site(t, a).cans@[j].t), site(t, a).cans@[j].n)); }
    reveal(idle);
    if in_hole(hh, a.lay, y) || a.given.contains(y) { assert(higher(b, y)); } else { assert(ours(b.kn, b.l0.heap, mm, y)); }
}

/// A byte that a site says is held is so after the piece.
proof fn lemma_held_byte(t: Tab, we: We, acts: Seq<Act>, u: Up, hs: Seq<Hole>, b: Bk, stk: Seq<EFr>, mm: Map<u64, u8>, i: int, j: int, y: u64)
    requires
        starts(t, acts, u, hs, b, stk), all_stood(t, we, acts), b.floor == we.floor, stock(b, mm), 0 <= i < acts.len(), 0 <= j < site(t, acts[i]).cans@.len(), rd_has(t, acts[i], j, y),
        lv_of(t, acts[i], b.kn, b.l0.heap, b.s0.mem).contains(y),
    ensures lv_of(t, acts[i], b.kn, b.l0.heap, mm).contains(y),
{
    let (a, hh) = (acts[i], fun(t, acts[i]).hs@);
    lemma_zones(t, acts, u, i);
    assert(stood(t, we, acts, i));
    assert(rd_off(t, we, a, j, y)) by { reveal(crate::ef_cans::rds_off); }
    assert(off_at(we, hh, a.lay, y));
    assert(a.lay.rsp + 8 <= b.z.rsp0 + 8);
    assert(b.s0.mem.dom().contains(y)) by { reveal(waits); reveal(act_mem); assert(act_mem(t, acts[i], b.s0.mem)); assert(mapped(b.s0.mem, tv(t, a, site(t, a).cans@[j].t), site(t, a).cans@[j].n)); }
    reveal(stock);
    if !in_hole(hh, a.lay, y) && !a.given.contains(y) { assert(ours(b.kn, b.l0.heap, b.s0.mem, y)); }
}

/// **A piece leaves what the sites say of the memory**, if it is still or none says anything, and what they hold, if it gives no block back or none holds anything.
pub proof fn thm_olds(t: Tab, we: We, acts: Seq<Act>, u: Up, hs: Seq<Hole>, b: Bk, stk: Seq<EFr>, mm: Map<u64, u8>)
    requires starts(t, acts, u, hs, b, stk), all_stood(t, we, acts), b.floor == we.floor, t.funs[u.f as int].still ==> idle(b, mm),
        t.funs[u.f as int].keeps && !ours_same(b.kn, b.l0.heap, b.s0.mem, mm) ==> stock(b, mm),
    ensures olds_wait(t, acts, b.kn, b.l0.heap, mm),
{
    reveal(olds_wait);
    assert forall|i: int, j: int| 0 <= i < acts.len() && 0 <= j < site(t, acts[i]).cans@.len() implies old_waits(t, acts[i], #[trigger] site(t, #[trigger] acts[i]).cans@[j], lv_of(t, acts[i], b.kn, b.l0.heap, mm), mm) by {
        let (a, e) = (acts[i], site(t, acts[i]).cans@[j]);
        assert(old_waits(t, a, e, lv_of(t, a, b.kn, b.l0.heap, b.s0.mem), b.s0.mem));
        if e.h > 0 {
            assert(act_ok(t, a)) by { reveal(chain); }
            assert(t.funs[site(t, a).to as int].keeps) by { reveal(act_ok); assert(has_held(site(t, a).cans@)); }
            lemma_keeps(t, acts, u, i);
            if ours_same(b.kn, b.l0.heap, b.s0.mem, mm) { reveal(stock); }
            let at = tv(t, a, e.t);
            assert forall|y: u64| at <= y < at + e.h implies #[trigger] lv_of(t, a, b.kn, b.l0.heap, mm).contains(y) by {
                assert(lv_of(t, a, b.kn, b.l0.heap, b.s0.mem).contains(y));
                assert(rd_has(t, a, j, y));
                lemma_held_byte(t, we, acts, u, hs, b, stk, mm, i, j, y);
            }
        }
        if let Some(o) = e.w {
            assert(act_ok(t, a)) by { reveal(chain); }
            assert(t.funs[site(t, a).to as int].still) by { reveal(act_ok); assert(has_old(site(t, a).cans@)); }
            lemma_still(t, acts, u, i);
            let (la, lb) = (lv_of(t, a, b.kn, b.l0.heap, b.s0.mem), lv_of(t, a, b.kn, b.l0.heap, mm));
            let at = tv(t, a, e.t);
            assert forall|y: u64| at <= y < at + o.n && #[trigger] lb.contains(y) implies la.contains(y) && mm[y] == b.s0.mem[y] by {
                assert(rd_has(t, a, j, y));
                lemma_byte(t, we, acts, u, hs, b, stk, mm, i, j, y);
            }
            lemma_old_to(la, b.s0.mem, lb, mm, at, o.n, tv(t, a, o.t));
        }
    }
}

/// **A piece of a still function is idle.**
pub proof fn lemma_idle(t: Tab, we: We, w: Side, f: nat, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires ended(t, we, w, f, ns, facts, m, st, b, v, p), t.funs[f as int].still,
    ensures idle(b, p.s.mem),
{
    reveal(idle);
    assert(footing(t, we, f, b)) by { reveal(begun); }
    let hs = t.funs[f as int].hs@;
    assert(mem_now(ns, b.q, b.lay, b.s0, m.log@, p.s) && m.log@.len() == 0);
    assert(lmem(ns, b.q, m.log@) == b.s0.mem);
    assert(b.lay.stk <= b.lay.rsp && we.floor + b.lay.stk <= b.lay.rsp && (forall|x: u64| !#[trigger] b.lent.contains(x)) && forall|j: int| 0 <= j < hs.len() ==> (#[trigger] hs[j]).n <= hs[j].off <= b.lay.stk) by { reveal(stands); }
    assert forall|x: u64| !(b.floor <= x < b.lay.rsp) implies #[trigger] p.s.mem[x] == b.s0.mem[x] by { assert(!priv_at(b.q.may, b.lay, x)); }
    crate::ef_cut::lemma_mem_next(t, we, w, f, ns, facts, m, st, b, v, p, p.s);
    assert forall|x: u64| #[trigger] ours(b.kn, b.l0.heap, p.s.mem, x) && !(b.floor <= x < b.lay.rsp) implies ours(b.kn, b.l0.heap, b.s0.mem, x) && p.s.mem[x] == b.s0.mem[x] by { assert(!priv_at(b.q.may, b.lay, x)); }
    assert forall|x: u64| #[trigger] higher(b, x) implies p.s.mem[x] == b.s0.mem[x] by { assert(!(b.floor <= x < b.lay.rsp)); }
}

/// The bytes of `lv` are those that are none of the allocator's, less an area that the function does not see: the stack is none of its.
pub proof fn lemma_lv_ours(t: Tab, we: We, f: nat, b: Bk)
    requires footing(t, we, f, b),
    ensures forall|x: u64| #[trigger] b.q.lv.contains(x) == (ours(b.kn, b.l0.heap, b.s0.mem, x) && !hid(b, x)),
{
    let hs = t.funs[f as int].hs@;
    assert forall|x: u64| #[trigger] b.q.lv.contains(x) == (ours(b.kn, b.l0.heap, b.s0.mem, x) && !hid(b, x)) by {
        if b.q.lv.contains(x) { assert(lv_in(b, hs)); }
        if b.q.lv.contains(x) && !ours(b.kn, b.l0.heap, b.s0.mem, x) {
            assert(on_stack(we, x)) by { reveal(stands); let _ = b.lent.contains(x); }
            crate::ef_ours::lemma_ours_off(b.kn, b.l0.heap, b.s0, x);
        }
        if ours(b.kn, b.l0.heap, b.s0.mem, x) && !hid(b, x) { assert(lv_has(b)); }
    }
}

/// From `b.q`, the writes made, to the valuation of a piece of the same memory in which no more is ours but bytes that might not be read.
pub proof fn lemma_flows(t: Tab, we: We, f: nat, ns: Seq<Node>, b: Bk, log: Seq<Wr>, s: MState, q2: Rho)
    requires
        footing(t, we, f, b), mem_now(ns, b.q, b.lay, b.s0, log, s), ours_same(b.kn, b.l0.heap, b.s0.mem, s.mem), q2.mem == s.mem,
        forall|x: u64| #[trigger] q2.lv.contains(x) && b.q.may.contains((x, false)) ==> !hid(b, x) && (b.q.lv.contains(x) || ours(b.kn, b.l0.heap, s.mem, x)),
    ensures flows(crate::ef_cans::now(ns, b.q, log), q2),
{
    let q = crate::ef_cans::now(ns, b.q, log);
    assert forall|x: u64| #[trigger] q2.lv.contains(x) && q.may.contains((x, false)) implies q.lv.contains(x) && q2.mem[x] == q.mem[x] by {
        assert(!priv_at(b.q.may, b.lay, x));
        assert(s.mem[x] == lmem(ns, b.q, log)[x]);
        if !b.q.lv.contains(x) { assert(ours(b.kn, b.l0.heap, b.s0.mem, x)); assert(lv_has(b)); }
    }
}

/// What is none of the allocator's stays so over a piece.
pub proof fn lemma_lasts(t: Tab, we: We, f: nat, ns: Seq<Node>, b: Bk, log: Seq<Wr>, q2: Rho)
    requires footing(t, we, f, b), forall|x: u64| #[trigger] ours(b.kn, b.l0.heap, b.s0.mem, x) && !hid(b, x) && b.q.may.contains((x, false)) ==> q2.lv.contains(x),
    ensures crate::ef_cans::lasts(crate::ef_cans::now(ns, b.q, log), q2),
{
    lemma_lv_ours(t, we, f, b);
}

/// The same with the bytes, for a piece of the same memory.
pub proof fn lemma_keeps_on(t: Tab, we: We, f: nat, ns: Seq<Node>, b: Bk, log: Seq<Wr>, s: MState, q2: Rho)
    requires
        footing(t, we, f, b), mem_now(ns, b.q, b.lay, b.s0, log, s), q2.mem == s.mem,
        forall|x: u64| #[trigger] ours(b.kn, b.l0.heap, b.s0.mem, x) && !hid(b, x) && b.q.may.contains((x, false)) ==> q2.lv.contains(x),
    ensures crate::ef_cans::keeps(crate::ef_cans::now(ns, b.q, log), q2),
{
    let q = crate::ef_cans::now(ns, b.q, log);
    lemma_lv_ours(t, we, f, b);
    assert forall|x: u64| #[trigger] q.lv.contains(x) && q.may.contains((x, false)) implies q2.lv.contains(x) && q2.mem[x] == q.mem[x] by {
        assert(!priv_at(b.q.may, b.lay, x));
        assert(s.mem[x] == lmem(ns, b.q, log)[x]);
    }
}

pub fn olds_held_x(es: &Vec<Rd>) -> (r: bool)
    ensures r ==> crate::ef_act::olds_held(es@),
{
    let mut i: usize = 0;
    while i < es.len()
        invariant i <= es@.len(), forall|j: int| 0 <= j < i ==> crate::ef_act::old_held(#[trigger] es@[j]),
        decreases es@.len() - i,
    {
        if let Some(o) = es[i].w { if o.n as u64 > es[i].h { return false; } }
        i += 1;
    }
    true
}

// ---- a block given back ----

/// What the routine for that leaves, besides: `ef_left::left`.
#[verifier::opaque]
pub open spec fn gentle(kn: Known, need: u64, p: Pt, p1: Pt) -> bool { lasting(kn, p.s.mem, p1.s.mem, frame(p.s.gpr[4], need)) && stirs(kn.recs, true, frame(p.s.gpr[4], need), p.s, p1.s) }

/// What `__rust_alloc` and `__rust_alloc_zeroed` leave, which use `need` bytes of stack.
#[verifier::opaque]
pub open spec fn gains(kn: Known, need: u64, p: Pt, p1: Pt) -> bool { crate::ef_ours::grown(kn, p.s.mem, p1.s.mem, frame(p.s.gpr[4], need), p1.s.gpr[0], p.s.gpr[7]) }

/// It is idle.
pub proof fn lemma_gentle_idle(t: Tab, we: We, f: nat, b: Bk, k: u64, need: u64, p: Pt, p1: Pt)
    requires
        footing(t, we, f, b), gentle(b.kn, need, p, p1), b.s0.mem == p.s.mem, b.l0.heap, b.floor == we.floor, p.s.gpr[4] == b.lay.rsp - k, k + need <= t.funs[f as int].need,
        forall|x: u64| #[trigger] on_stack(we, x) ==> !crate::ef_stir::heaps(p.s, b.kn.recs, x as int),
    ensures idle(b, p1.s.mem),
{
    reveal(gentle);
    reveal(idle);
    reveal(stands);
    assert forall|x: u64| #[trigger] higher(b, x) implies p1.s.mem[x] == b.s0.mem[x] by {
        reveal(stirs);
        assert(on_stack(we, x));
        assert(b.s0.wr.contains(x));
        assert(p.s.mem.dom().contains(x));
        assert(!frame(p.s.gpr[4], need)(x as int));
    }
    assert forall|x: u64| !(b.floor <= x < b.lay.rsp) implies !#[trigger] frame(p.s.gpr[4], need)(x as int) by {}
}

} // verus!
