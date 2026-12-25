//! **At the first instruction of a leaf** (docs/x86/calls.md §2.5, stage E7): what the cut `c0` there and the check of the return (`ef_left::comes_back`) give
//! the rows of the runtime's routines, whichever it is. `rsp` is aligned as the psABI wants it, the bytes that the routine may use are mapped, writable and
//! no part of an object that is seen or of the allocator's, and the two memories are related.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi::ctx_of;
use crate::ef_act::Tab;
use crate::ef_cut::*;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::{laid, lemma_laid_low, locs_of};
use crate::ef_val::Vw;
#[cfg(verus_keep_ghost)]
use crate::ef_left::{comes_back, fresh, lemma_turns, shapes, turns};
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::whole_objs;
#[cfg(verus_keep_ghost)]
use crate::ef_one::{lone, thm_lone};
use crate::ef_piece::Mid;
#[cfg(verus_keep_ghost)]
use crate::ef_piece_heap::{tally, tied};
#[cfg(verus_keep_ghost)]
use crate::ef_re::frame_ra;
#[cfg(verus_keep_ghost)]
use crate::ef_realloc::clear;
use crate::ef_seg::*;
use crate::ef_sim::{Pt, Side};
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{extent, heap_base, loose, low, mem_rep, seen, within};
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, state_ok, wrap};
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// The call as the routine sees it, of which it uses `need` bytes of stack.
pub open spec fn lay_leaf(we: We, need: u64, b: Bk, p: Pt) -> Layout {
    Layout { base: we.base, fs: b.lay.fs, ret: le_bytes(p.s.mem, p.s.gpr[4], 8) as u64, rsp: p.s.gpr[4], stk: need, ptrs: seq![], args: seq![] }
}

pub open spec fn mid_of(p: Pt) -> Mid { Mid { ch: p.ch, mem: p.c.mem, io: p.c.io, s: p.s, k: p.k } }

/// **What is so there.**
pub open spec fn enters_leaf(we: We, w: Side, need: u64, b: Bk, v: Vw, p: Pt) -> bool {
    let r = p.s.gpr[4];
    &&& need <= r && r + 8 <= u64::MAX && r % 16 == 8 && r <= w.z.rsp0 && w.z.rsp0 + 8 <= u64::MAX
    &&& loaded(we.img, we.base, p.s) && state_ok(p.s) && !p.s.df && w.z.ctx == ctx_of(we.img, lay_leaf(we, need, b, p))
    &&& forall|x: u64| r - need <= x < r + 8 ==> #[trigger] p.s.mem.dom().contains(x) && p.s.wr.contains(x)
    &&& mem_rep(we.kn, p.c.mem, v.l, p.s) && whole_objs(p.c.mem) && low(p.c.mem, v.l, heap_base()) && lone(p.c.mem) && tally(p.ch, p.c.mem)
    &&& clear(we.kn, p.c.mem, v.l, p.s, frame_ra(r, need)) && v.l.heap == we.heap && v.kn == we.kn && v.mem == p.c.mem
}

/// What is used of the cut.
pub open spec fn bare(t: Tab, we: We, w: Side, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt) -> bool {
    let u = t.funs[c0.f as int];
    &&& deep(we, b) && we.top == b.z.rsp0 + 8 && loaded(we.img, b.lay.base, b.s0) && b.z.ctx == ctx_of(we.img, b.lay) && b.lay.base == we.base && b.l0.heap == we.heap
    &&& forall|x: u64| we.floor <= x < we.top ==> #[trigger] b.s0.wr.contains(x) && b.s0.mem.dom().contains(x)
    &&& mem_rep(b.kn, b.mem0, b.l0, b.s0) && crate::ef_one::lone_below(b.mem0, b.f) && b.kn == we.kn && v.kn == b.kn
    &&& b.l0.heap ==> forall|x: u64| #[trigger] on_stack(we, x) ==> !crate::alloc_rep::own(b.s0, b.kn.recs, x as int) && !areas(b.s0, b.kn.recs, x as int)
    &&& reach(b, v) && holes_ok(u.hs@, b.q.may, b.lay) && v.mem == p.c.mem && laid(p.c.mem, v.l, b.f, locs_of(p.c.stk)) && tally(p.ch, p.c.mem) && whole_objs(p.c.mem)
    &&& c0.m.pc != OUT && k <= b.lay.stk <= b.lay.rsp && we.floor + k + need <= b.lay.rsp && b.lay.rsp + 8 <= we.top && b.lay.rsp % 16 == 8 && p.s.gpr[4] == b.lay.rsp - k
    &&& state_ok(p.s) && !p.s.df && w.z.ctx == b.z.ctx && w.z.rsp0 == b.z.rsp0 && p.s.rip == wrap(we.base + c0.m.pc)
}

#[verifier::spinoff_prover]
proof fn lemma_bare(t: Tab, we: We, w: Side, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt)
    requires at(t, we, w, c0, b, v, p), fresh(b, v, p), comes_back(t, c0, c1, k, need),
    ensures bare(t, we, w, c0, c1, k, need, b, v, p), shapes(t.funs[c0.f as int], c0, c1, k, need),
{
    hide(crate::ef_state::loc_ok);
    crate::ef_left::lemma_lit_at(t, we, w, c0, b, v, p);
    lemma_turns(t, c0, c1, k, need, b.q, Seq::new(9, |i: int| 0u64));
    assert(footing(t, we, c0.f as nat, b)) by { reveal(begun); }
    assert(k <= b.lay.stk <= b.lay.rsp && we.floor + k + need <= b.lay.rsp && b.lay.rsp + 8 <= we.top) by { reveal(stands); }
    assert(b.q.vars[V_RSP as int] == b.lay.rsp);
    assert(p.s.gpr[4] == val(c0.a.ns@, b.q, c0.m.g@[4]));
}

/// No byte of the routine's stack is a seen object's.
proof fn lemma_none(t: Tab, we: We, w: Side, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, j: nat, y: u64)
    requires
        bare(t, we, w, c0, c1, k, need, b, v, p), fresh(b, v, p), on_obj(v.mem, v.l, j, y), p.s.gpr[4] - need <= y < p.s.gpr[4] + 8,
        forall|j: int| 0 <= j < t.funs[c0.f as int].hs@.len() ==> (#[trigger] t.funs[c0.f as int].hs@[j]).off + 8 <= k,
    ensures false,
{
    hide(mem_rep);
    hide(laid);
    hide(loaded);
    assert(on_obj(b.mem0, b.l0, j, y));
    assert(b.q.may.contains((y, false)));
    assert(own(b.lay, y));
    assert(in_hole(t.funs[c0.f as int].hs@, b.lay, y));
}

/// Nor the allocator's.
#[verifier::spinoff_prover]
proof fn lemma_clear(t: Tab, we: We, w: Side, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt)
    requires
        bare(t, we, w, c0, c1, k, need, b, v, p), fresh(b, v, p), mem_rep(we.kn, p.c.mem, v.l, p.s),
        v.l.heap ==> forall|x: u64| #[trigger] on_stack(we, x) ==> !crate::alloc_rep::own(p.s, we.kn.recs, x as int) && !areas(p.s, we.kn.recs, x as int),
        forall|j: int| 0 <= j < t.funs[c0.f as int].hs@.len() ==> (#[trigger] t.funs[c0.f as int].hs@[j]).off + 8 <= k,
    ensures clear(we.kn, p.c.mem, v.l, p.s, frame_ra(p.s.gpr[4], need)),
{
    hide(mem_rep);
    hide(laid);
    hide(loaded);
    hide(crate::alloc_rep::own);
    let r = p.s.gpr[4];
    assert forall|x: int| #[trigger] frame_ra(r, need)(x) implies (v.l.heap ==> !loose(p.s, we.kn.recs, x)) && forall|j: nat| #[trigger] seen(p.c.mem, v.l, j) ==> !within(extent(p.c.mem, v.l, j), x) by {
        let y = x as u64;
        assert(on_stack(we, y));
        assert forall|j: nat| #[trigger] seen(p.c.mem, v.l, j) implies !within(extent(p.c.mem, v.l, j), x) by {
            if within(extent(p.c.mem, v.l, j), x) {
                if p.c.mem.objs[j as int].kind is Heap { lemma_in_area(we.kn, p.c.mem, v.l, p.s, j, x); } else {
                    assert(on_obj(v.mem, v.l, j, y));
                    lemma_none(t, we, w, c0, c1, k, need, b, v, p, j, y);
                }
            }
        }
    }
}

/// The allocator's bytes are where they were when the memory is.
proof fn lemma_same_mem(we: We, b: Bk, v: Vw, p: Pt)
    requires
        fresh(b, v, p), mem_rep(we.kn, b.mem0, b.l0, b.s0), state_ok(p.s), whole_objs(b.mem0),
        b.l0.heap ==> forall|x: u64| #[trigger] on_stack(we, x) ==> !crate::alloc_rep::own(b.s0, we.kn.recs, x as int) && !areas(b.s0, we.kn.recs, x as int),
    ensures
        mem_rep(we.kn, p.c.mem, v.l, p.s),
        v.l.heap ==> forall|x: u64| #[trigger] on_stack(we, x) ==> !crate::alloc_rep::own(p.s, we.kn.recs, x as int) && !areas(p.s, we.kn.recs, x as int),
{
    crate::ef_sys::lemma_more(we.kn, b.mem0, b.l0, b.s0, p.s);
    if b.l0.heap {
        assert(crate::alloc_rep::heap_ok(b.s0, we.kn.recs)) by { reveal(mem_rep); }
        crate::ef_wrote::lemma_own_same(b.s0, p.s, we.kn.recs);
    }
}

/// **The hypotheses of a routine's row.**
#[verifier::spinoff_prover]
pub proof fn thm_stand(t: Tab, we: We, w: Side, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt)
    requires at(t, we, w, c0, b, v, p), fresh(b, v, p), comes_back(t, c0, c1, k, need), k % 16 == 0,
    ensures enters_leaf(we, w, need, b, v, p), p.s.rip == wrap(we.base + c0.m.pc), p.s.gpr[4] == b.lay.rsp - k, shapes(t.funs[c0.f as int], c0, c1, k, need),
        k >= 16 ==> p.s.gpr[4] + 16 <= u64::MAX && crate::state::mapped(p.s, p.s.gpr[4], 16),
{
    hide(at);
    hide(mem_rep);
    hide(laid);
    hide(loaded);
    lemma_bare(t, we, w, c0, c1, k, need, b, v, p);
    lemma_same_mem(we, b, v, p);
    lemma_clear(t, we, w, c0, c1, k, need, b, v, p);
    lemma_laid_low(p.c.mem, v.l, b.f, locs_of(p.c.stk));
    thm_lone(we.kn, p.c.mem, v.l, p.s, b.f, locs_of(p.c.stk));
    crate::tv_callee::lemma_loaded_same(we.img, we.base, b.s0, p.s);
    let r = p.s.gpr[4];
    assert forall|x: u64| r - need <= x < r + 8 implies #[trigger] p.s.mem.dom().contains(x) && p.s.wr.contains(x) by { assert(b.s0.wr.contains(x)); }
    if k >= 16 {
        assert forall|i: int| 0 <= i < 16 implies p.s.mem.dom().contains(#[trigger] wrap(r + i)) by { let x = wrap(r + i); assert(x == r + i); assert(b.s0.wr.contains(x)); }
    }
}

} // verus!
