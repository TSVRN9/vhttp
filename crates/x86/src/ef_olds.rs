//! **What a function that writes nothing leaves of the memory its callers know** (docs/x86/calls.md §2.4). A site may say what is in a place that may be read (`Rd::w`), as long as the bytes are
//! of living objects. A callee that is `still` writes to its own frame alone, and frees blocks but makes none; so a byte that is of a living object at its end was of one at its beginning, and
//! has not changed. All that is called above such a site is still (`act_ok`).
#[cfg(verus_keep_ghost)]
use crate::ef_act::*;
#[cfg(verus_keep_ghost)]
use crate::ef_cans::{flows, lemma_old_to, off_at, rd_has, rd_off, rds_off};
#[cfg(verus_keep_ghost)]
use crate::ef_cut::*;
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::{heap_call, lemma_bytes_same};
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
use crate::eff_abi::{mem_rep, seen, Known, Lie};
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
use ctmir::sem_eff::{kill, EFr, Mem};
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

/// What is alive after a step was before, with the same bytes.
pub open spec fn lasting(kn: Known, mem: Mem, l: Lie, m0: Map<u64, u8>, mem2: Mem, l2: Lie, m1: Map<u64, u8>) -> bool {
    forall|x: u64| #[trigger] alive(kn, mem2, l2, x) ==> alive(kn, mem, l, x) && m1[x] == m0[x]
}

/// **What a still piece leaves**: off the stack below its return address, what is alive was so with the same bytes, and the frames above are as they were.
#[verifier::opaque]
pub open spec fn idle(b: Bk, v: Vw, mm: Map<u64, u8>) -> bool {
    &&& forall|x: u64| #[trigger] alive(b.kn, v.mem, v.l, x) && !(b.floor <= x < b.lay.rsp) ==> alive(b.kn, b.mem0, b.l0, x) && mm[x] == b.s0.mem[x]
    &&& forall|x: u64| #[trigger] higher(b, x) ==> mm[x] == b.s0.mem[x]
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
proof fn lemma_byte(t: Tab, we: We, acts: Seq<Act>, u: Up, hs: Seq<Hole>, b: Bk, stk: Seq<EFr>, v: Vw, mm: Map<u64, u8>, i: int, j: int, y: u64)
    requires
        starts(t, acts, u, hs, b, stk), all_stood(t, we, acts), b.floor == we.floor, idle(b, v, mm), 0 <= i < acts.len(), 0 <= j < site(t, acts[i]).cans@.len(), rd_has(t, acts[i], j, y),
        lv_of(t, acts[i], b.kn, v.mem, v.l).contains(y),
    ensures lv_of(t, acts[i], b.kn, b.mem0, b.l0).contains(y), mm[y] == b.s0.mem[y],
{
    let (a, hh) = (acts[i], fun(t, acts[i]).hs@);
    lemma_zones(t, acts, u, i);
    assert(stood(t, we, acts, i));
    assert(rd_off(t, we, a, j, y)) by { reveal(crate::ef_cans::rds_off); }
    assert(off_at(we, hh, a.lay, y));
    assert(in_hole(hh, a.lay, y) ==> sp_of(t, a) <= y < a.lay.rsp) by { reveal(act_ok); }
    assert(a.lay.rsp + 8 <= b.z.rsp0 + 8 && (a.given.contains(y) ==> a.lay.rsp + 8 <= y < b.z.rsp0 + 8));
    reveal(idle);
    if in_hole(hh, a.lay, y) || a.given.contains(y) { assert(higher(b, y)); } else { assert(alive(b.kn, v.mem, v.l, y)); }
}

/// **A piece leaves what the sites say of the memory**, if it is still or none says anything.
pub proof fn thm_olds(t: Tab, we: We, acts: Seq<Act>, u: Up, hs: Seq<Hole>, b: Bk, stk: Seq<EFr>, v: Vw, mm: Map<u64, u8>)
    requires starts(t, acts, u, hs, b, stk), all_stood(t, we, acts), b.floor == we.floor, t.funs[u.f as int].still ==> idle(b, v, mm),
    ensures olds_wait(t, acts, b.kn, v.mem, v.l, mm),
{
    reveal(olds_wait);
    assert forall|i: int, j: int| 0 <= i < acts.len() && 0 <= j < site(t, acts[i]).cans@.len() implies old_waits(t, acts[i], #[trigger] site(t, #[trigger] acts[i]).cans@[j], lv_of(t, acts[i], b.kn, v.mem, v.l), mm) by {
        let (a, e) = (acts[i], site(t, acts[i]).cans@[j]);
        assert(old_waits(t, a, e, lv_of(t, a, b.kn, b.mem0, b.l0), b.s0.mem));
        if let Some(o) = e.w {
            assert(act_ok(t, a)) by { reveal(chain); }
            assert(t.funs[site(t, a).to as int].still) by { reveal(act_ok); assert(has_old(site(t, a).cans@)); }
            lemma_still(t, acts, u, i);
            let (la, lb) = (lv_of(t, a, b.kn, b.mem0, b.l0), lv_of(t, a, b.kn, v.mem, v.l));
            let at = tv(t, a, e.t);
            assert forall|y: u64| at <= y < at + o.n && #[trigger] lb.contains(y) implies la.contains(y) && mm[y] == b.s0.mem[y] by {
                assert(rd_has(t, a, j, y));
                lemma_byte(t, we, acts, u, hs, b, stk, v, mm, i, j, y);
            }
            lemma_old_to(la, b.s0.mem, lb, mm, at, o.n, tv(t, a, o.t));
        }
    }
}

/// A byte that is alive at the end of a piece, off the holes and the area lent, was so at its beginning.
pub proof fn lemma_was_alive(t: Tab, we: We, f: nat, b: Bk, v: Vw, x: u64)
    requires footing(t, we, f, b), calm(b, v), reach(b, v), v.kn == b.kn, alive(b.kn, v.mem, v.l, x),
    ensures b.q.lv.contains(x) || alive(b.kn, b.mem0, b.l0, x),
{
    if exists|k: nat| #[trigger] on_obj(v.mem, v.l, k, x) {
        let k = choose|k: nat| #[trigger] on_obj(v.mem, v.l, k, x);
        if seen(b.mem0, b.l0, k) {
            assert(same_place(b.mem0.objs[k as int], (b.l0.at)(k), v.mem.objs[k as int], (v.l.at)(k)));
            assert(on_obj(b.mem0, b.l0, k, x));
        }
    } else {
        let (k, a) = choose|k: nat, a: nat| #[trigger] on_copy(b.kn, v.mem, k, a, x);
        crate::ef_cut::lemma_anchored(b, v, we.glob);
        assert(k < b.mem0.objs.len());
        assert(same_place(b.mem0.objs[k as int], (b.l0.at)(k), v.mem.objs[k as int], (v.l.at)(k)));
        assert(on_copy(b.kn, b.mem0, k, a, x));
    }
}

/// **A piece of a still function is idle.**
pub proof fn lemma_idle(t: Tab, we: We, w: Side, f: nat, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires ended(t, we, w, f, ns, facts, m, st, b, v, p), t.funs[f as int].still,
    ensures idle(b, v, p.s.mem),
{
    reveal(idle);
    assert(footing(t, we, f, b)) by { reveal(begun); }
    let hs = t.funs[f as int].hs@;
    assert(mem_now(ns, b.q, b.lay, b.s0, m.log@, p.s) && m.log@.len() == 0);
    assert(lmem(ns, b.q, m.log@) == b.s0.mem);
    assert(b.lay.stk <= b.lay.rsp && we.floor + b.lay.stk <= b.lay.rsp && (forall|x: u64| !#[trigger] b.lent.contains(x)) && forall|j: int| 0 <= j < hs.len() ==> (#[trigger] hs[j]).n <= hs[j].off <= b.lay.stk) by { reveal(stands); }
    assert forall|x: u64| !(b.floor <= x < b.lay.rsp) implies #[trigger] p.s.mem[x] == b.s0.mem[x] by { assert(!priv_at(b.q.may, b.lay, x)); }
    assert forall|x: u64| #[trigger] alive(b.kn, v.mem, v.l, x) && !(b.floor <= x < b.lay.rsp) implies alive(b.kn, b.mem0, b.l0, x) && p.s.mem[x] == b.s0.mem[x] by {
        lemma_was_alive(t, we, f, b, v, x);
        if b.q.lv.contains(x) { assert(lv_in(b, hs)); assert(!in_hole(hs, b.lay, x)); }
        assert(p.s.mem[x] == b.s0.mem[x]);
    }
    assert forall|x: u64| #[trigger] higher(b, x) implies p.s.mem[x] == b.s0.mem[x] by { assert(!(b.floor <= x < b.lay.rsp)); }
}

/// From `b.q`, the writes made, to the valuation of a piece of the same memory that knows no more alive but bytes that might not be read.
pub proof fn lemma_flows(t: Tab, we: We, f: nat, ns: Seq<Node>, b: Bk, v: Vw, log: Seq<Wr>, s: MState, q2: Rho)
    requires
        footing(t, we, f, b), mem_now(ns, b.q, b.lay, b.s0, log, s), calm(b, v), reach(b, v), v.kn == b.kn, q2.mem == s.mem,
        forall|x: u64| #[trigger] q2.lv.contains(x) && b.q.may.contains((x, false)) ==> b.q.lv.contains(x) || alive(b.kn, v.mem, v.l, x),
    ensures flows(crate::ef_cans::now(ns, b.q, log), q2),
{
    let q = crate::ef_cans::now(ns, b.q, log);
    assert forall|x: u64| #[trigger] q2.lv.contains(x) && q.may.contains((x, false)) implies q.lv.contains(x) && q2.mem[x] == q.mem[x] by {
        assert(!priv_at(b.q.may, b.lay, x));
        assert(s.mem[x] == lmem(ns, b.q, log)[x]);
        if !b.q.lv.contains(x) { lemma_was_alive(t, we, f, b, v, x); assert(lv_has(b)); }
    }
}

// ---- a block given back ----

/// What is alive after a block is given back.
pub proof fn lemma_lasting_free(kn: Known, mem: Mem, l: Lie, s: MState, g: MState, r: heap::model::Req, id: nat)
    requires mem_rep(kn, mem, l, s), l.heap, heap_call(s, g, kn.recs, r), id < mem.objs.len(),
    ensures lasting(kn, mem, l, s.mem, kill(mem, id), l, g.mem),
{
    let m2 = kill(mem, id);
    lemma_bytes_same(kn, mem, l, s, g, r);
    assert forall|x: u64| #[trigger] alive(kn, m2, l, x) implies alive(kn, mem, l, x) && g.mem[x] == s.mem[x] by {
        if exists|k: nat| #[trigger] on_obj(m2, l, k, x) {
            let k = choose|k: nat| #[trigger] on_obj(m2, l, k, x);
            assert(seen(mem, l, k));
            assert(on_obj(mem, l, k, x));
        } else {
            let (k, a) = choose|k: nat, a: nat| #[trigger] on_copy(kn, m2, k, a, x);
            assert(on_copy(kn, mem, k, a, x));
        }
    }
}

/// What the routine for that leaves, besides: `ef_left::left`.
#[verifier::opaque]
pub open spec fn gentle(kn: Known, l: Lie, p: Pt, l1: Lie, p1: Pt) -> bool {
    lasting(kn, p.c.mem, l, p.s.mem, p1.c.mem, l1, p1.s.mem) && stirs(kn.recs, true, frame(p.s.gpr[4], 0), p.s, p1.s)
}

/// It is idle.
pub proof fn lemma_gentle_idle(t: Tab, we: We, f: nat, b: Bk, v: Vw, p: Pt, l: Lie, l1: Lie, p1: Pt)
    requires
        footing(t, we, f, b), gentle(b.kn, l, p, l1, p1), v.mem == p1.c.mem, v.l == l1, b.mem0 == p.c.mem, b.l0 == l, b.s0.mem == p.s.mem, b.l0.heap,
        forall|x: u64| #[trigger] on_stack(we, x) ==> !crate::ef_stir::heaps(p.s, b.kn.recs, x as int),
    ensures idle(b, v, p1.s.mem),
{
    reveal(gentle);
    reveal(idle);
    reveal(stands);
    assert forall|x: u64| #[trigger] higher(b, x) implies p1.s.mem[x] == b.s0.mem[x] by {
        reveal(stirs);
        assert(on_stack(we, x));
        assert(b.s0.wr.contains(x));
        assert(p.s.mem.dom().contains(x));
        assert(!frame(p.s.gpr[4], 0)(x as int));
    }
}

} // verus!
