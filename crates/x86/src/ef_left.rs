//! **A cut after a leaf** (docs/x86/calls.md §2.5): the pair is at a cut right after the CALL of an allocator or system routine (`Stop` `c0`, at the routine's entry), the routine and
//! MIR's leaf have run, and the pair is at the cut `c1`, right after the return: MIR's activations are as they were, the machine's registers those that a callee preserves and nine
//! words nothing is known of, and the memories are what the leaf left. What waits is as it was. `Left` says what a leaf must leave; `ef_leafcall` shows it of each.
#[cfg(verus_keep_ghost)]
use crate::ef_place::{lemma_owned, lemma_owned_in, owned};
#[cfg(verus_keep_ghost)]
use crate::abi::{high, sysv_ret};
#[cfg(verus_keep_ghost)]
use crate::eff_abi::ptr_rep;
use crate::ef_act::*;
#[cfg(verus_keep_ghost)]
use crate::ef_call::{inside, lemma_copy_ro, lemma_may_made};
use crate::ef_cut::*;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::*;
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::{ptrs_kept, whole_objs};
#[cfg(verus_keep_ghost)]
use crate::ef_mem::private;
#[cfg(verus_keep_ghost)]
use crate::ef_older::*;
#[cfg(verus_keep_ghost)]
use crate::ef_past::lemma_new;
use crate::ef_seg::*;
use crate::ef_sim::{Ch, Pt, Side};
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_stir::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{is_block, mem_rep, seen};
use crate::eff_abi::Lie;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
#[cfg(verus_keep_ghost)]
use crate::mem_run::{code_in, lemma_le_same};
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, state_ok, wrap};
#[cfg(verus_keep_ghost)]
use crate::tv_glue::put;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use ctmir::sem_eff::{Cfg, EFr, Mem, AB};
#[cfg(verus_keep_ghost)]
use crate::ef_bare::*;
#[cfg(verus_keep_ghost)]
use crate::ef_wrote::lemma_own_same;
use vstd::prelude::*;

verus! {

// ---- what the check shows ----

/// The registers that a callee may leave with anything, in the order of their variables: rax, rcx, rdx, rsi, rdi, r8 to r11.
pub open spec fn spilt(r: int) -> int { if r <= 2 { r } else if r <= 7 { r - 3 } else { r - 3 } }

/// What is said of the values.
pub open spec fn turns(u: Fun, c0: Stop, c1: Stop, k: u64, q: Rho, q1: Rho) -> bool {
    let (n0, n1) = (c0.a.ns@, c1.a.ns@);
    &&& facts_ok(n1, q1, c1.facts@)
    &&& val(n0, q, c0.m.g@[4]) == wrap(q.vars[V_RSP as int] - k) && val(n1, q1, c1.m.g@[4]) == wrap(q.vars[V_RSP as int] - k + 8)
    &&& forall|r: int| 0 <= r < 16 && saved(r) ==> val(n1, q1, #[trigger] c1.m.g@[r]) == val(n0, q, c0.m.g@[r])
    &&& forall|r: int| 0 <= r < 16 && !saved(r) && r != 4 ==> val(n1, q1, #[trigger] c1.m.g@[r]) == q1.vars[V_CUT + c0.nv + spilt(r)]
    &&& forall|i: int| 0 <= i < c1.m.stk@.len() ==> #[trigger] slot_same(n1, q1, c1.m.stk@[i], n0, q, c0.m.stk@)
    &&& k > 0 ==> exists|j: int| 0 <= j < c0.m.stk@.len() && (#[trigger] c0.m.stk@[j]).off == k && c0.m.stk@[j].n == 8 && val(n0, q, c0.m.stk@[j].t) == wrap(q.vars[V_BASE as int] + c1.m.pc)
    &&& st_same(n1, q1, c1.st, n0, q, c0.st, same_ids(c0.st.obs@.len()))
    &&& forall|i: int| 0 <= i < c1.cans@.len() ==> crate::ef_cans::rd_from(n1, q1, #[trigger] c1.cans@[i], n0, q, c0.cans@)
    &&& crate::ef_area::log_there(u, n1, q1, c1.m.log@, q.vars[V_GPR + 7], lmem(n0, q, c0.m.log@))
}

pub open spec fn same_ids(n: nat) -> Seq<usize> { Seq::new(n, |i: int| i as usize) }

/// The part of the check about numbers. `k` is 0 at a tail jump: the routine then returns for the function. `need`: the bytes of stack below its return address that the routine uses.
pub open spec fn shapes(u: Fun, c0: Stop, c1: Stop, k: u64, need: u64) -> bool {
    &&& c1.f == c0.f && plain(c0.a.ns@) && plain(c1.a.ns@) && c1.nv == c0.nv + 9 && fun_ok(u) && c0.m.hs@ == u.hs@ && c1.m.hs@ == u.hs@
    &&& c0.st.log@.len() == 0 && c0.m.g@.len() == 16 && c1.m.g@.len() == 16
    &&& c1.m.fl == (SFl { cf: None, zf: None, sf: None, of: None, lt: None }) && c1.m.x@.len() == 0
    &&& (if c1.m.pc == OUT { k == 0 } else { 8 <= k }) && k <= u.g.stk && k + need <= u.need && c0.m.pc != OUT && forall|j: int| 0 <= j < u.hs@.len() ==> (#[trigger] u.hs@[j]).off + 8 <= k
    &&& forall|i: int| 0 <= i < c1.m.stk@.len() ==> n_ok((#[trigger] c1.m.stk@[i]).n) && inside(u, k, c1.m.stk@[i].off, c1.m.stk@[i].n as u64)
}

/// The variables after the return: those before, and the nine words.
pub open spec fn q_after(q: Rho, ws: Seq<u64>) -> Rho { q_of(q.vars + ws) }

/// **What the check of a return from a leaf shows.**
#[verifier::opaque]
pub open spec fn comes_back(t: Tab, c0: Stop, c1: Stop, k: u64, need: u64) -> bool {
    let u = t.funs[c0.f as int];
    &&& c0.f < t.funs.len() && shapes(u, c0, c1, k, need)
    &&& forall|q: Rho, ws: Seq<u64>| q.vars.len() == V_CUT + c0.nv && ws.len() == 9 && crate::ef_logs::lit(q, None) && (has_held(c1.cans@) ==> set_apart(c0, q, ws[0])) && #[trigger] facts_ok(c0.a.ns@, q, c0.facts@) ==> turns(u, c0, c1, k, q, #[trigger] q_after(q, ws))
}

// ---- what a leaf leaves ----

/// The bytes below the return address that the routine uses.
pub open spec fn below(sp: u64, need: u64) -> spec_fn(int) -> bool { |x: int| sp - need <= x < sp }

pub open spec fn may_stir(sp: u64, need: u64, mem: Mem, l: Lie) -> spec_fn(int) -> bool { |x: int| below(sp, need)(x) || writables(mem, l)(x) }

/// `p` was at the leaf's entry, and `p1` is after its return, MIR's place for the result not yet written. `l1`: where the machine has the objects now.
#[verifier::opaque]
pub open spec fn left(we: We, need: u64, l: Lie, p: Pt, l1: Lie, p1: Pt) -> bool {
    let (kn, m0, m1) = (we.kn, p.c.mem, p1.c.mem);
    &&& stirs(kn.recs, l.heap, may_stir(p.s.gpr[4], need, m0, l), p.s, p1.s) && (l.heap || later(m0.maps, m1.maps, p.s.mem.dom())) && stays(m0, l, m1, l1) && (!l.heap ==> m1.objs.len() == m0.objs.len()) && (m1 == m0 ==> p1.s.mem == p.s.mem)
    &&& mem_rep(kn, m1, l1, p1.s) && whole_objs(m1) && ptrs_kept(kn, m0, l, m1, l1) && state_ok(p1.s) && sysv_ret(p.s, p1.s)
    &&& p1.c == (Cfg { mem: m1, io: p1.c.io, ..p.c }) && p1.ch.nu == p.ch.nu && p1.ch.ob.len() == m1.objs.len() && p1.ch.mp.len() == m1.maps.len()
}

// ---- the new pair ----

/// The nine words.
pub open spec fn words(s: MState) -> Seq<u64> { Seq::new(9, |i: int| s.gpr[if i <= 2 { i } else { i + 3 }]) }

pub open spec fn v_left(v: Vw, l1: Lie, p1: Pt) -> Vw { Vw { mem: p1.c.mem, l: l1, ..v } }

pub open spec fn b_left(t: Tab, c0: Stop, b: Bk, v: Vw, l1: Lie, p1: Pt) -> Bk {
    Bk { k: p1.k, io: p1.c.io, ..b_next(b, t.funs[c0.f as int].hs@, b.q.vars + words(p1.s), v_left(v, l1, p1), p1) }
}

/// The piece begins at the pair `p`, as after `ef_cut::thm_arrive`.
pub open spec fn fresh(b: Bk, v: Vw, p: Pt) -> bool { b.mem0 == p.c.mem && b.l0 == v.l && b.s0.mem == p.s.mem && b.s0.wr == p.s.wr }

/// Everything known.
pub open spec fn turned(t: Tab, we: We, w: Side, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt) -> bool {
    at(t, we, w, c0, b, v, p) && fresh(b, v, p) && comes_back(t, c0, c1, k, need) && left(we, need, v.l, p, l1, p1) && kindly(t, we, c0, c1, need, p, p1)
}

/// The leaf must leave what is in memory if the function is still. The cut after it may say what is in places, and that they are held, as the leaf leaves them: nothing is held on over a block given
/// back; over an allocation what was held stays, with what is in it.
pub open spec fn kindly(t: Tab, we: We, c0: Stop, c1: Stop, need: u64, p: Pt, p1: Pt) -> bool {
    &&& t.funs[c0.f as int].still ==> we.heap && crate::ef_olds::gentle(we.kn, need, p, p1)
    &&& t.funs[c0.f as int].keeps ==> we.heap && crate::ef_olds::gains(we.kn, need, p, p1)
    &&& we.heap && crate::ef_olds::gentle(we.kn, need, p, p1) && !has_held(c1.cans@) || we.heap && crate::ef_olds::gains(we.kn, need, p, p1) && backed(c1.cans@) || !has_old(c1.cans@) && !has_held(c1.cans@)
}

/// Bytes `p..p + n` and `r..r + z` have none in common.
pub open spec fn clear_of(p: u64, n: u64, r: u64, z: u64) -> bool { r + z <= u64::MAX && p + n <= 0x1_0000_0000_0000_0000 && (n == 0 || z == 0 || p + n <= r || r + z <= p) }

/// The block at `r`, as many bytes as were asked for (0: there is none), meets no place that the cut before the call says is held.
pub open spec fn set_apart(c0: Stop, q: Rho, r: u64) -> bool {
    r != 0 ==> forall|i: int| 0 <= i < c0.cans@.len() ==> clear_of(val(c0.a.ns@, q, (#[trigger] c0.cans@[i]).t), c0.cans@[i].h, r, val(c0.a.ns@, q, c0.m.g@[7]))
}

/// The same, unfolded.
pub open spec fn known(t: Tab, we: We, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt) -> bool {
    let u = t.funs[c0.f as int];
    &&& shapes(u, c0, c1, k, need) && turns(u, c0, c1, k, b.q, q_after(b.q, words(p1.s))) && footing(t, we, c0.f as nat, b) && fresh(b, v, p)
    &&& v.mem == b.mem0 && v.l == b.l0 && v.kn == b.kn && p.s.gpr[4] == b.lay.rsp - k && b.q.vars.len() == V_CUT + c0.nv && pinv(b.q, b.lay, b.s0)
    &&& stirs(b.kn.recs, b.l0.heap, may_stir((b.lay.rsp - k) as u64, need, b.mem0, b.l0), b.s0, b_left(t, c0, b, v, l1, p1).s0) && stays(b.mem0, b.l0, p1.c.mem, l1) && (b.l0.heap || later(b.mem0.maps, p1.c.mem.maps, b.s0.mem.dom()))
    &&& args_in(b.lay, b.s0) && reach(b, v) && calm(b, v) && may_ok(b.q.may, b.lay, b.s0) && holes_ok(u.hs@, b.q.may, b.lay) && le_bytes(p.s.mem, b.lay.rsp, 8) == b.lay.ret
}

pub proof fn lemma_turns(t: Tab, c0: Stop, c1: Stop, k: u64, need: u64, q: Rho, ws: Seq<u64>)
    requires comes_back(t, c0, c1, k, need), q.vars.len() == V_CUT + c0.nv, ws.len() == 9, facts_ok(c0.a.ns@, q, c0.facts@), crate::ef_logs::lit(q, None), has_held(c1.cans@) ==> set_apart(c0, q, ws[0]),
    ensures shapes(t.funs[c0.f as int], c0, c1, k, need), turns(t.funs[c0.f as int], c0, c1, k, q, q_after(q, ws)),
{
    hide(turns);
    hide(shapes);
    reveal(comes_back);
    let _ = q_after(q, ws);
}

/// The valuation at a cut is one of a machine state.
pub proof fn lemma_lit_at(t: Tab, we: We, w: Side, c: Stop, b: Bk, v: Vw, p: Pt)
    requires at(t, we, w, c, b, v, p),
    ensures crate::ef_logs::lit(b.q, None),
{
    hide(mir_ok);
    hide(begun);
    hide(mac_ok);
    crate::ef_cut::lemma_sane(t, we, w, c.f as nat, c.a.ns@, c.m, b, p);
    let (lay, s0) = choose|lay: crate::abi::Layout, s0: MState| #[trigger] pin(b.q, lay, s0);
    assert(pin(b.q, lay, s0));
}

/// `rsp` at the routine's entry, and what the pair there gives.
proof fn lemma_known_at(t: Tab, we: We, w: Side, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt)
    requires at(t, we, w, c0, b, v, p), fresh(b, v, p), shapes(t.funs[c0.f as int], c0, c1, k, need), val(c0.a.ns@, b.q, c0.m.g@[4]) == wrap(b.q.vars[V_RSP as int] - k),
    ensures
        footing(t, we, c0.f as nat, b), p.s.gpr[4] == b.lay.rsp - k, pinv(b.q, b.lay, b.s0), may_ok(b.q.may, b.lay, b.s0), holes_ok(t.funs[c0.f as int].hs@, b.q.may, b.lay),
        le_bytes(p.s.mem, b.lay.rsp, 8) == b.lay.ret, p.s.mem == b.s0.mem, p.s.wr == b.s0.wr,
{
    assert(footing(t, we, c0.f as nat, b)) by { reveal(begun); }
    assert(k <= b.lay.stk <= b.lay.rsp) by { reveal(stands); }
    assert(b.q.vars[V_RSP as int] == b.lay.rsp);
    assert(p.s.gpr[4] == val(c0.a.ns@, b.q, c0.m.g@[4]));
}

proof fn lemma_known_mir(t: Tab, we: We, w: Side, c0: Stop, b: Bk, v: Vw, p: Pt)
    requires at(t, we, w, c0, b, v, p), fresh(b, v, p),
    ensures v.mem == b.mem0, v.l == b.l0, v.kn == b.kn, b.q.vars.len() == V_CUT + c0.nv, reach(b, v), calm(b, v), facts_ok(c0.a.ns@, b.q, c0.facts@),
{
}

proof fn lemma_known_stir(we: We, need: u64, l: Lie, p: Pt, l1: Lie, p1: Pt, s: MState, s1: MState, kn: crate::eff_abi::Known, mem: Mem)
    requires left(we, need, l, p, l1, p1), mem_rep(kn, mem, l, s), kn == we.kn, p.s.mem == s.mem, p.s.wr == s.wr, s1.mem == p1.s.mem, s1.wr == p1.s.wr,
    ensures stirs(kn.recs, l.heap, may_stir(p.s.gpr[4], need, p.c.mem, l), s, s1), stays(p.c.mem, l, p1.c.mem, l1), l.heap || later(p.c.mem.maps, p1.c.mem.maps, s.mem.dom()),
{
    reveal(left);
    let (hp, d) = (kn.recs, may_stir(p.s.gpr[4], need, p.c.mem, l));
    assert(l.heap ==> crate::alloc_rep::heap_ok(p1.s, hp)) by { reveal(stirs); }
    lemma_stir_between(hp, l.heap, d, s, p.s, p1.s, s1);
}

/// The new block meets nothing held.
proof fn lemma_set_apart(t: Tab, we: We, w: Side, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, p1: Pt)
    requires at(t, we, w, c0, b, v, p), fresh(b, v, p), kindly(t, we, c0, c1, need, p, p1), has_held(c1.cans@), v.l.heap, shapes(t.funs[c0.f as int], c0, c1, k, need), p.s.gpr[4] == b.lay.rsp - k, footing(t, we, c0.f as nat, b),
    ensures set_apart(c0, b.q, words(p1.s)[0]),
{
    let (r, z, n0) = (p1.s.gpr[0], p.s.gpr[7], c0.a.ns@);
    reveal(crate::ef_olds::gains);
    assert(val(n0, b.q, c0.m.g@[7]) == z);
    crate::ef_olds::lemma_lv_ours(t, we, c0.f as nat, b);
    if r != 0 {
        assert forall|i: int| 0 <= i < c0.cans@.len() implies clear_of(val(n0, b.q, (#[trigger] c0.cans@[i]).t), c0.cans@[i].h, r, z) by {
            let e = c0.cans@[i];
            let at = val(n0, b.q, e.t);
            assert(crate::ef_cans::rd_ok(n0, b.q, e, b.q));
            assert forall|x: u64| at <= x < at + e.h implies !(r <= #[trigger] at1(x) < r + z) by { lemma_held_off(t, we, c0.f as nat, b, k, need, p, p1, x); }
            assert(r + z <= u64::MAX);
            assert(at + e.h <= 0x1_0000_0000_0000_0000);
            if e.h > 0 && z > 0 && !(at + e.h <= r || r + z <= at) { let x = if at >= r { at } else { r }; assert(at <= x < at + e.h); assert(!(r <= at1(x) < r + z)); }
        }
    }
}

spec fn at1(x: u64) -> u64 { x }

/// A byte that may be read and is none of the allocator's, over an allocation.
proof fn lemma_held_off(t: Tab, we: We, f: nat, b: Bk, k: u64, need: u64, p: Pt, p1: Pt, x: u64)
    requires footing(t, we, f, b), b.q.lv.contains(x), b.q.may.contains((x, false)), b.s0.mem == p.s.mem, b.l0.heap, crate::ef_olds::gains(b.kn, need, p, p1), p.s.gpr[4] == b.lay.rsp - k, k + need <= t.funs[f as int].need,
        forall|j: int| 0 <= j < t.funs[f as int].hs@.len() ==> (#[trigger] t.funs[f as int].hs@[j]).off + 8 <= k,
    ensures crate::ef_ours::ours(b.kn, true, p1.s.mem, x), p1.s.mem[x] == p.s.mem[x], p1.s.gpr[0] != 0 ==> !(p1.s.gpr[0] <= x < p1.s.gpr[0] + p.s.gpr[7]),
{
    crate::ef_olds::lemma_lv_ours(t, we, f, b);
    crate::ef_cut::lemma_reads(t, we, f, b, x);
    reveal(crate::ef_olds::gains);
    assert(we.floor + k + need <= b.lay.rsp) by { reveal(stands); }
    assert(!crate::rt_re::frame(p.s.gpr[4], need)(x as int)) by { assert(free(b, x) || in_hole(t.funs[f as int].hs@, b.lay, x)); }
}

proof fn lemma_known(t: Tab, we: We, w: Side, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt)
    requires turned(t, we, w, c0, c1, k, need, b, v, p, l1, p1),
    ensures known(t, we, c0, c1, k, need, b, v, p, l1, p1),
{
    hide(at);
    hide(turns);
    hide(shapes);
    hide(footing);
    hide(reach);
    hide(calm);
    hide(mem_rep);
    lemma_known_mir(t, we, w, c0, b, v, p);
    lemma_lit_at(t, we, w, c0, b, v, p);
    lemma_turns(t, c0, c1, k, need, b.q, Seq::new(9, |i: int| 0u64));
    assert(val(c0.a.ns@, b.q, c0.m.g@[4]) == wrap(b.q.vars[V_RSP as int] - k)) by { reveal(turns); }
    lemma_known_at(t, we, w, c0, c1, k, need, b, v, p);
    assert(begun(t, we, c0.f as nat, b)) by { reveal(at); }
    lemma_args_begun(t, we, c0.f as nat, b);
    assert(v.l.heap == we.heap) by { reveal(footing); }
    if has_held(c1.cans@) { lemma_set_apart(t, we, w, c0, c1, k, need, b, v, p, p1); }
    lemma_turns(t, c0, c1, k, need, b.q, words(p1.s));
    assert(mem_rep(b.kn, b.mem0, b.l0, b.s0) && b.kn == we.kn) by { reveal(footing); }
    lemma_known_stir(we, need, v.l, p, l1, p1, b.s0, b_left(t, c0, b, v, l1, p1).s0, b.kn, b.mem0);
}

/// `stirs` between states with other registers.
proof fn lemma_stir_between(hp: u64, heap: bool, d: spec_fn(int) -> bool, s: MState, c: MState, e: MState, g: MState)
    requires heap ==> crate::alloc_rep::heap_ok(s, hp), heap ==> crate::alloc_rep::heap_ok(e, hp), stirs(hp, heap, d, c, e), c.mem == s.mem, c.wr == s.wr, g.mem == e.mem, g.wr == e.wr,
    ensures stirs(hp, heap, d, s, g),
{
    hide(crate::alloc_rep::heap_ok);
    lemma_stir_regs(hp, heap, d, s, c);
    lemma_stir_trans(hp, heap, d, s, c, e);
    lemma_stir_regs(hp, heap, d, e, g);
    lemma_stir_trans(hp, heap, d, s, e, g);
}

// ---- the machine's memory ----

/// A byte that changed was writable, and is one of the routine's stack, of a seen object that may be written, or not of the stack at all.
proof fn lemma_changed(t: Tab, we: We, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt, x: u64)
    requires known(t, we, c0, c1, k, need, b, v, p, l1, p1), b.s0.mem.dom().contains(x), p1.s.mem[x] != b.s0.mem[x],
    ensures b.s0.wr.contains(x), b.lay.rsp - k - need <= x < b.lay.rsp - k || b.q.may.contains((x, true)) || !on_stack(we, x),
{
    hide(mem_rep);
    hide(shapes);
    hide(turns);
    reveal(stirs);
    if writables(b.mem0, b.l0)(x as int) {
        let j = choose|j: nat| #[trigger] seen(b.mem0, b.l0, j) && b.mem0.objs[j as int].wr && (b.l0.at)(j)->Some_0 <= x < (b.l0.at)(j)->Some_0 + b.mem0.objs[j as int].size;
        assert(on_obj(v.mem, v.l, j, x));
    }
}

/// Bytes of the stack that no one may write, above the routine's, are as they were.
proof fn lemma_stay(t: Tab, we: We, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt, a: u64, n: nat)
    requires
        known(t, we, c0, c1, k, need, b, v, p, l1, p1), b.lay.rsp - k <= a, a + n <= b.z.rsp0 + 8,
        forall|x: u64| a <= x < a + n ==> !#[trigger] b.q.may.contains((x, true)),
    ensures le_bytes(p1.s.mem, a, n) == le_bytes(p.s.mem, a, n),
{
    hide(shapes);
    hide(turns);
    reveal(stands);
    assert(we.floor + k <= b.lay.rsp && b.z.rsp0 + 8 <= u64::MAX) by { reveal(shapes); }
    assert forall|i: int| 0 <= i < n implies p1.s.mem[#[trigger] wrap(a + i)] == p.s.mem[wrap(a + i)] by {
        let x = wrap(a + i);
        assert(x == a + i);
        assert(we.floor <= x < we.top);
        assert(footing(t, we, c0.f as nat, b));
        assert(b.s0.wr.contains(x));
        assert(b.s0.mem.dom().contains(x));
        assert(!b.q.may.contains((x, true)));
        if p1.s.mem[x] != b.s0.mem[x] { lemma_changed(t, we, c0, c1, k, need, b, v, p, l1, p1, x); }
    }
    lemma_le_same(p1.s.mem, p.s.mem, a, n);
}

/// So are the arguments that the function got on the stack.
proof fn lemma_args_left(t: Tab, we: We, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt)
    requires known(t, we, c0, c1, k, need, b, v, p, l1, p1),
    ensures args_in(b.lay, p1.s), args_in(b.lay, b_left(t, c0, b, v, l1, p1).s0), b.lay.args.len() == argc(t.funs[c0.f as int].g.gs@), no_x(b.q.gs),
{
    hide(shapes);
    hide(turns);
    assert(b.lay.args.len() == argc(t.funs[c0.f as int].g.gs@) && high(b.lay) <= we.top) by { reveal(stands); }
    crate::ef_cut::lemma_at_hand(t, we, c0.f as int, b.lay, b.s0);
    assert forall|i: int| 0 <= i < b.lay.args.len() implies #[trigger] arg_ok(i, b.lay, p1.s) by {
        assert(arg_ok(i, b.lay, b.s0));
        let a = (b.lay.rsp + 8 + 8 * i) as u64;
        assert forall|x: u64| a <= x < a + 8 implies !#[trigger] b.q.may.contains((x, true)) by {}
        lemma_stay(t, we, c0, c1, k, need, b, v, p, l1, p1, a, 8);
        lemma_le_same(p.s.mem, b.s0.mem, a, 8);
        assert forall|x: u64| a <= x < b.lay.rsp + 16 + 8 * i implies #[trigger] p1.s.mem.dom().contains(x) by { assert(b.s0.mem.dom().contains(x)); reveal(stirs); }
    }
    lemma_args_mem(b.lay, p1.s, b_left(t, c0, b, v, l1, p1).s0);
}

/// So are those of the area lent, where no object is seen.
proof fn lemma_area_left(t: Tab, we: We, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt)
    requires known(t, we, c0, c1, k, need, b, v, p, l1, p1),
    ensures crate::ef_area::area_same(t.funs[c0.f as int], b.q.vars[V_GPR + 7], p.s.mem, p1.s.mem), crate::ef_area::area_there(t.funs[c0.f as int], b.q.vars[V_GPR + 7], p1.s.mem),
{
    hide(mem_rep);
    hide(shapes);
    hide(turns);
    reveal(stands);
    let (u, r) = (t.funs[c0.f as int], b.q.vars[V_GPR + 7]);
    if !u.sees && u.area is Some {
        assert forall|x: u64| r <= x < r + u.area->Some_0 implies #[trigger] p1.s.mem.dom().contains(x) && p.s.mem[x] == p1.s.mem[x] by {
            assert(b.lent.contains(x));
            assert(on_stack(we, x));
            assert(b.s0.wr.contains(x) && b.s0.mem.dom().contains(x));
            reveal(stirs);
            if p1.s.mem[x] != b.s0.mem[x] && writables(b.mem0, b.l0)(x as int) {
                let j = choose|j: nat| #[trigger] seen(b.mem0, b.l0, j) && b.mem0.objs[j as int].wr && (b.l0.at)(j)->Some_0 <= x < (b.l0.at)(j)->Some_0 + b.mem0.objs[j as int].size;
                assert(on_obj(v.mem, v.l, j, x));
            }
        }
        assert forall|x: u64| r <= x < r + u.area->Some_0 implies #[trigger] p.s.mem[x] == p1.s.mem[x] by { assert(p1.s.mem.dom().contains(x)); }
    }
}

/// The writes that the cut has are there.
proof fn lemma_log_left(t: Tab, we: We, w: Side, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt)
    requires turned(t, we, w, c0, c1, k, need, b, v, p, l1, p1), known(t, we, c0, c1, k, need, b, v, p, l1, p1),
    ensures lmem(c1.a.ns@, b_left(t, c0, b, v, l1, p1).q, c1.m.log@) == p1.s.mem,
{
    hide(mem_rep);
    hide(st_same);
    hide(mir_ok);
    let (u, r, n0, n1, b1, q3) = (t.funs[c0.f as int], b.q.vars[V_GPR + 7], c0.a.ns@, c1.a.ns@, b_left(t, c0, b, v, l1, p1), q_after(b.q, words(p1.s)));
    crate::ef_cut::lemma_lent_same(t, we, c0.f as nat, n0, b, c0.m.log@, p.s);
    lemma_area_left(t, we, c0, c1, k, need, b, v, p, l1, p1);
    assert forall|i: usize| #[trigger] val(n1, b1.q, i) == val(n1, q3, i) by { lemma_plain(n1, b1.q, q3, i); }
    crate::ef_area::lemma_there_too(u, n1, q3, b1.q, c1.m.log@, r, lmem(n0, b.q, c0.m.log@), p1.s.mem);
    crate::ef_area::lemma_log_there(u, n1, b1.q, c1.m.log@, r);
}

/// The code is in place.
proof fn lemma_text(t: Tab, we: We, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt)
    requires known(t, we, c0, c1, k, need, b, v, p, l1, p1),
    ensures
        texts(t, b_left(t, c0, b, v, l1, p1)), loaded(we.img, b.lay.base, b_left(t, c0, b, v, l1, p1).s0),
        code_in(b.z, b.s0.mem, b.s0.wr) ==> code_in(b.z, p1.s.mem, p1.s.wr),
{
    hide(mem_rep);
    hide(shapes);
    hide(turns);
    hide(stays);
    hide(reach);
    hide(calm);
    reveal(stirs);
    let b1 = b_left(t, c0, b, v, l1, p1);
    assert forall|j: int| 0 <= j < t.funs.len() implies #[trigger] text(t, b1, j) by {
        assert(text(t, b, j));
        assert(fix_of(t, b1, j) == fix_of(t, b, j));
    }
}

// ---- the objects ----

/// A byte of an object seen now: of one seen before, in the same place, or of a new block, off the stack.
proof fn lemma_obj_byte(t: Tab, we: We, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt, j: nat, x: u64)
    requires known(t, we, c0, c1, k, need, b, v, p, l1, p1), mem_rep(b.kn, p1.c.mem, l1, p1.s), on_obj(p1.c.mem, l1, j, x),
    ensures
        j < b.mem0.objs.len() ==> on_obj(b.mem0, b.l0, j, x) && b.mem0.objs[j as int].wr == p1.c.mem.objs[j as int].wr,
        j >= b.mem0.objs.len() ==> !on_stack(we, x) && p1.c.mem.objs[j as int].wr && p1.c.mem.objs[j as int].kind is Heap,
{
    hide(shapes);
    hide(turns);
    hide(mem_rep);
    reveal(older);
    if j < b.mem0.objs.len() { assert(aged(b.mem0.objs[j as int], p1.c.mem.objs[j as int], b.mem0.log.len() == p1.c.mem.log.len())); assert((l1.at)(j) == (b.l0.at)(j)); } else {
        assert(is_block(p1.c.mem, l1, j));
        crate::ef_leaf::lemma_extent(b.kn, p1.c.mem, l1, p1.s, j);
        lemma_in_area(b.kn, p1.c.mem, l1, p1.s, j, x as int);
        let s1 = b_left(t, c0, b, v, l1, p1).s0;
        reveal(stirs);
        assert(areas(s1, b.kn.recs, x as int) == areas(b.s0, b.kn.recs, x as int));
        crate::ef_wrote::lemma_own_same(s1, p1.s, b.kn.recs);
    }
}

/// What waits sees the leaf as a piece that keeps to the rules.
proof fn lemma_quiet(t: Tab, we: We, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt)
    requires known(t, we, c0, c1, k, need, b, v, p, l1, p1), mem_rep(b.kn, p1.c.mem, l1, p1.s),
    ensures wrote(b, p1.s.mem), calm(b, v_left(v, l1, p1)), reach_up(b, v_left(v, l1, p1)),
{
    hide(turns);
    hide(mem_rep);
    reveal(stands);
    let (m0, m1) = (b.mem0, p1.c.mem);
    assert(b.s0.mem.dom().subset_of(p1.s.mem.dom())) by { reveal(stirs); }
    assert(wrote(b, p1.s.mem)) by {
        assert forall|x: u64| higher(b, x) && !b.q.may.contains((x, true)) implies #[trigger] p1.s.mem[x] == b.s0.mem[x] by {
            assert(we.floor <= x < we.top);
            assert(footing(t, we, c0.f as nat, b));
            assert(b.s0.wr.contains(x));
            assert(b.s0.mem.dom().contains(x));
            if p1.s.mem[x] != b.s0.mem[x] { lemma_changed(t, we, c0, c1, k, need, b, v, p, l1, p1, x); }
        }
    }
    reveal(older);
    assert forall|j: nat| j < m0.objs.len() implies same_place(#[trigger] m0.objs[j as int], (b.l0.at)(j), m1.objs[j as int], (l1.at)(j)) by {
        assert(aged(m0.objs[j as int], m1.objs[j as int], m0.log.len() == m1.log.len()));
        assert((l1.at)(j) == (b.l0.at)(j));
    }
    crate::ef_seg::lemma_lows_same(b.low, m0, m1);
    assert(owned(v_left(v, l1, p1))) by {
        assert forall|i: int| 0 <= i < v.ob.len() implies (#[trigger] v.ob[i]) < m1.objs.len() && v.ob.contains(v.ob[i]) && v.mem.objs.len() <= m1.objs.len() && m1.objs[v.ob[i] as int].kind == v.mem.objs[v.ob[i] as int].kind by {
            lemma_owned_in(v, i);
            assert(aged(m0.objs[v.ob[i] as int], m1.objs[v.ob[i] as int], m0.log.len() == m1.log.len()));
        }
        lemma_owned(v, v_left(v, l1, p1));
    }
    assert forall|j: nat| #[trigger] b.rest.contains(j) implies m1.objs[j as int] == m0.objs[j as int] && private(m1, l1, j) by { assert((l1.at)(j) == (b.l0.at)(j)); }
    assert forall|j: nat| #[trigger] seen(m1, l1, j) implies (j >= b.since && m1.objs[j as int].wr) || seen(m0, b.l0, j) by {
        if j < m0.objs.len() { assert((l1.at)(j) == (b.l0.at)(j)); assert(m0.objs[j as int].live); } else { assert(m1.objs[j as int].live); }
    }
    assert forall|j: nat, x: u64| #[trigger] on_obj(m1, l1, j, x) && m1.objs[j as int].wr && higher(b, x) && !seen(m0, b.l0, j) implies b.q.may.contains((x, true)) && j >= b.since by {
        lemma_obj_byte(t, we, c0, c1, k, need, b, v, p, l1, p1, j, x);
    }
}

/// No copy of a constant is in the area lent, which may be written.
proof fn lemma_copies_left(t: Tab, we: We, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt)
    requires known(t, we, c0, c1, k, need, b, v, p, l1, p1), mem_rep(b.kn, p1.c.mem, l1, p1.s),
    ensures forall|j: nat, a: nat, y: u64| #[trigger] on_copy(b.kn, p1.c.mem, j, a, y) ==> !b.lent.contains(y),
{
    hide(shapes);
    hide(turns);
    hide(mem_rep);
    assert(b_left(t, c0, b, v, l1, p1).s0.wr == p1.s.wr);
    assert(b.s0.wr.subset_of(p1.s.wr)) by { reveal(stirs); }
    assert forall|j: nat, a: nat, y: u64| #[trigger] on_copy(b.kn, p1.c.mem, j, a, y) implies !b.lent.contains(y) by {
        lemma_copy_ro(b.kn, p1.c.mem, l1, p1.s, j, a, y);
        if b.lent.contains(y) { assert(on_stack(we, y)) by { reveal(stands); } assert(b.s0.wr.contains(y)); }
    }
}

/// What may be reached now.
proof fn lemma_reach_left(t: Tab, we: We, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt)
    requires known(t, we, c0, c1, k, need, b, v, p, l1, p1), mem_rep(b.kn, p1.c.mem, l1, p1.s),
    ensures reach(b_left(t, c0, b, v, l1, p1), v_left(v, l1, p1)), calm(b_left(t, c0, b, v, l1, p1), v_left(v, l1, p1)),
{
    hide(shapes);
    hide(turns);
    hide(mem_rep);
    reveal(stands);
    let (b1, v1) = (b_left(t, c0, b, v, l1, p1), v_left(v, l1, p1));
    lemma_copies_left(t, we, c0, c1, k, need, b, v, p, l1, p1);
    crate::ef_ours::lemma_ours_objs(b.kn, p1.c.mem, l1, p1.s);
    assert forall|j: nat, x: u64| #[trigger] on_obj(v1.mem, v1.l, j, x) implies
        b1.q.may.contains((x, false)) && b1.q.lv.contains(x) && (v1.mem.objs[j as int].wr ==> b1.q.may.contains((x, true))) && (b1.lent.contains(x) ==> j >= b1.since && b1.sees) by {
        lemma_obj_byte(t, we, c0, c1, k, need, b, v, p, l1, p1, j, x);
        if j < b.mem0.objs.len() { assert(on_obj(v.mem, v.l, j, x)); }
    }
    lemma_quiet(t, we, c0, c1, k, need, b, v, p, l1, p1);
    crate::ef_seg::lemma_lows_same(b1.low, b1.mem0, v1.mem);
    assert(calm(b1, v1));
}

/// The function's own stack, and what is lent to it.
proof fn lemma_foot_left(t: Tab, we: We, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt)
    requires known(t, we, c0, c1, k, need, b, v, p, l1, p1), mem_rep(b.kn, p1.c.mem, l1, p1.s), whole_objs(p1.c.mem),
    ensures footing(t, we, c0.f as nat, b_left(t, c0, b, v, l1, p1)), forall|i: int| 0 <= i < V_CUT ==> #[trigger] b_left(t, c0, b, v, l1, p1).q.vars[i] == b.q.vars[i],
{
    hide(turns);
    hide(mem_rep);
    reveal(stands);
    let b1 = b_left(t, c0, b, v, l1, p1);
    lemma_text(t, we, c0, c1, k, need, b, v, p, l1, p1);
    assert(deep(we, b1)) by {
        assert forall|j: nat, x: u64| #[trigger] on_obj(b1.mem0, b1.l0, j, x) && we.floor <= x < b1.lay.rsp + 8 implies j >= b1.since && b1.lay.rsp - b1.lay.stk <= x < b1.lay.rsp by {
            lemma_obj_byte(t, we, c0, c1, k, need, b, v, p, l1, p1, j, x);
        }
    }
    crate::ef_sys::lemma_more(b.kn, p1.c.mem, l1, p1.s, b1.s0);
    if !we.heap { lemma_quiet(t, we, c0, c1, k, need, b, v, p, l1, p1); crate::ef_cut::lemma_cold(we, b, v_left(v, l1, p1)); }
    assert forall|x: u64| we.floor <= x < we.top implies #[trigger] b1.s0.wr.contains(x) && b1.s0.mem.dom().contains(x) by { reveal(stirs); assert(b.s0.wr.contains(x)); }
    assert(b1.l0.heap ==> forall|x: u64| #[trigger] on_stack(we, x) ==> !crate::alloc_rep::own(b1.s0, b1.kn.recs, x as int) && !areas(b1.s0, b1.kn.recs, x as int)) by {
        reveal(stirs);
        if b1.l0.heap { assert forall|x: u64| #[trigger] on_stack(we, x) implies !crate::alloc_rep::own(b1.s0, b1.kn.recs, x as int) && !areas(b1.s0, b1.kn.recs, x as int) by { assert(on_stack(we, x)); } }
    }
    lemma_may_left(t, we, c0, c1, k, need, b, v, p, l1, p1);
    assert(b1.q.may =~= crate::ef_cut::may_next(b1, t.funs[c0.f as int].hs@, v_left(v, l1, p1)));
    crate::ef_cut::lemma_may_free(we, b1, t.funs[c0.f as int].hs@, v_left(v, l1, p1));
    crate::ef_one::lemma_lone_older(b.mem0, p1.c.mem, b.f);
    crate::ef_cut::lemma_anchored_older(b.kn, b.mem0, p1.c.mem, we.glob);
}

// ---- the machine ----

/// The words left and the return address.
proof fn lemma_slots_left(t: Tab, we: We, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt)
    requires
        known(t, we, c0, c1, k, need, b, v, p, l1, p1),
        forall|i: int| 0 <= i < c0.m.stk@.len() ==> le_bytes(p.s.mem, (b.lay.rsp - (#[trigger] c0.m.stk@[i]).off) as u64, c0.m.stk@[i].n as nat) == val(c0.a.ns@, b.q, c0.m.stk@[i].t),
    ensures
        le_bytes(p1.s.mem, b.lay.rsp, 8) == b.lay.ret,
        forall|i: int| 0 <= i < c1.m.stk@.len() ==>
            le_bytes(p1.s.mem, (b.lay.rsp - (#[trigger] c1.m.stk@[i]).off) as u64, c1.m.stk@[i].n as nat) == val(c1.a.ns@, q_after(b.q, words(p1.s)), c1.m.stk@[i].t),
{
    hide(mem_rep);
    hide(st_same);
    reveal(stands);
    lemma_stay(t, we, c0, c1, k, need, b, v, p, l1, p1, b.lay.rsp, 8);
    assert forall|i: int| 0 <= i < c1.m.stk@.len() implies
        le_bytes(p1.s.mem, (b.lay.rsp - (#[trigger] c1.m.stk@[i]).off) as u64, c1.m.stk@[i].n as nat) == val(c1.a.ns@, q_after(b.q, words(p1.s)), c1.m.stk@[i].t) by {
        let (z, u) = (c1.m.stk@[i], t.funs[c0.f as int]);
        assert(slot_same(c1.a.ns@, q_after(b.q, words(p1.s)), z, c0.a.ns@, b.q, c0.m.stk@));
        assert(n_ok(z.n) && inside(u, k, z.off, z.n as u64));
        let a = (b.lay.rsp - z.off) as u64;
        assert forall|x: u64| a <= x < a + z.n implies !#[trigger] b.q.may.contains((x, true)) by {
            if b.q.may.contains((x, true)) { assert(own(b.lay, x) && b.q.may.contains((x, false))); assert(in_hole(u.hs@, b.lay, x)); }
        }
        lemma_stay(t, we, c0, c1, k, need, b, v, p, l1, p1, a, z.n as nat);
    }
}

/// What may be written is there.
proof fn lemma_may_left(t: Tab, we: We, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt)
    requires known(t, we, c0, c1, k, need, b, v, p, l1, p1), mem_rep(b.kn, p1.c.mem, l1, p1.s), whole_objs(p1.c.mem),
    ensures ({
        let b1 = b_left(t, c0, b, v, l1, p1);
        may_ok(b1.q.may, b.lay, b1.s0) && holes_ok(c1.m.hs@, b1.q.may, b.lay)
    }),
{
    hide(turns);
    hide(mem_rep);
    let (b1, v1, hs) = (b_left(t, c0, b, v, l1, p1), v_left(v, l1, p1), t.funs[c0.f as int].hs@);
    assert forall|x: u64, wr: bool| #[trigger] b1.q.may.contains((x, wr)) implies
        b1.s0.mem.dom().contains(x) && b1.q.may.contains((x, false)) && (wr ==> b1.s0.wr.contains(x) && !(b.lay.rsp <= x < high(b.lay))) && (own(b.lay, x) ==> in_hole(hs, b.lay, x)) by {
        lemma_may_one(t, we, c0, c1, k, need, b, v, p, l1, p1, x, wr);
    }
}

proof fn lemma_may_one(t: Tab, we: We, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt, x: u64, wr: bool)
    requires known(t, we, c0, c1, k, need, b, v, p, l1, p1), mem_rep(b.kn, p1.c.mem, l1, p1.s), whole_objs(p1.c.mem), b_left(t, c0, b, v, l1, p1).q.may.contains((x, wr)),
    ensures
        p1.s.mem.dom().contains(x), wr ==> p1.s.wr.contains(x) && !(b.lay.rsp <= x < high(b.lay)), own(b.lay, x) ==> in_hole(t.funs[c0.f as int].hs@, b.lay, x),
        b_left(t, c0, b, v, l1, p1).q.may.contains((x, false)),
{
    hide(turns);
    hide(mem_rep);
    reveal(stands);
    let (m1, hs) = (p1.c.mem, t.funs[c0.f as int].hs@);
    assert(b.s0.mem.dom().contains(x) ==> p1.s.mem.dom().contains(x)) by { reveal(stirs); }
    assert(b.s0.wr.contains(x) ==> p1.s.wr.contains(x)) by { reveal(stirs); }
    if exists|j: nat| #[trigger] on_obj(m1, l1, j, x) && (wr ==> m1.objs[j as int].wr) {
        let j = choose|j: nat| #[trigger] on_obj(m1, l1, j, x) && (wr ==> m1.objs[j as int].wr);
        lemma_obj_byte(t, we, c0, c1, k, need, b, v, p, l1, p1, j, x);
        if j < b.mem0.objs.len() {
            assert(on_obj(v.mem, v.l, j, x));
            assert(b.q.may.contains((x, false)) && (wr ==> b.q.may.contains((x, true))));
        } else {
            assert(p1.s.mem.dom().contains(x) && p1.s.wr.contains(x)) by { lemma_there(b.kn, m1, l1, p1.s, j, x); }
        }
    } else if b.lent.contains(x) || in_hole(hs, b.lay, x) {
        if b.lent.contains(x) { assert(b.q.may.contains((x, true)) && b.q.may.contains((x, false))); } else { assert(in_hole(hs, b.lay, x)); assert(b.q.may.contains((x, true)) && b.q.may.contains((x, false))); }
    } else if !wr && free(b_left(t, c0, b, v, l1, p1), x) {
    } else {
        let (j, a) = choose|j: nat, a: nat| #[trigger] on_copy(b.kn, m1, j, a, x);
        lemma_there_ro(b.kn, m1, l1, p1.s, j, a, x);
        if own(b.lay, x) { lemma_copy_ro(b.kn, m1, l1, p1.s, j, a, x); assert(b.s0.wr.contains(x)); }
    }
}

/// The bytes of a seen object are mapped.
proof fn lemma_there(kn: crate::eff_abi::Known, mem: Mem, l: Lie, s: MState, j: nat, x: u64)
    requires mem_rep(kn, mem, l, s), on_obj(mem, l, j, x), whole_objs(mem),
    ensures s.mem.dom().contains(x), mem.objs[j as int].wr ==> s.wr.contains(x),
{
    let a = (l.at)(j)->Some_0;
    assert(crate::eff_abi::obj_rep(kn, mem, l, mem.objs[j as int], a, s));
    assert(wrap(a as u64 + (x - a)) == x);
}

proof fn lemma_there_ro(kn: crate::eff_abi::Known, mem: Mem, l: Lie, s: MState, j: nat, a: nat, x: u64)
    requires mem_rep(kn, mem, l, s), on_copy(kn, mem, j, a, x), whole_objs(mem),
    ensures s.mem.dom().contains(x),
{
    assert(crate::eff_abi::obj_rep(kn, mem, l, mem.objs[j as int], a, s));
    assert(wrap(a as u64 + (x - a)) == x);
}

/// The machine is at the cut.
proof fn lemma_mac_left(t: Tab, we: We, w: Side, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt)
    requires turned(t, we, w, c0, c1, k, need, b, v, p, l1, p1), known(t, we, c0, c1, k, need, b, v, p, l1, p1),
    ensures mac_ok(w, t.funs[c0.f as int].g, c1.a.ns@, c1.m, b_left(t, c0, b, v, l1, p1), p1),
{
    hide(mem_rep);
    hide(st_same);
    hide(mir_ok);
    reveal(left);
    let (b1, lay, n1, g) = (b_left(t, c0, b, v, l1, p1), b.lay, c1.a.ns@, t.funs[c0.f as int].g);
    let (q3, s1) = (q_after(b.q, words(p1.s)), b1.s0);
    lemma_text(t, we, c0, c1, k, need, b, v, p, l1, p1);
    lemma_slots_left(t, we, c0, c1, k, need, b, v, p, l1, p1);
    lemma_may_left(t, we, c0, c1, k, need, b, v, p, l1, p1);
    lemma_foot_left(t, we, c0, c1, k, need, b, v, p, l1, p1);
    assert forall|i: usize| #[trigger] val(n1, b1.q, i) == val(n1, q3, i) by { lemma_plain(n1, b1.q, q3, i); }
    lemma_args_left(t, we, c0, c1, k, need, b, v, p, l1, p1);
    crate::ef_cut::lemma_at_hand(t, we, c0.f as int, lay, s1);
    assert(put(g, b1.q, b1.z, lay, s1));
    assert(pinv(b1.q, lay, s1)) by { assert forall|i: int| 0 <= i < 16 implies #[trigger] b1.q.vars[V_GPR + i] == s1.gpr[i] by { assert(b1.q.vars[V_GPR + i] == b.q.vars[V_GPR + i]); } }
    assert(mem_rel(lay, s1, p1.s)) by { reveal(stirs); assert(b.s0.mem.dom().subset_of(s1.mem.dom()) && b.s0.wr.subset_of(s1.wr)); }
    lemma_gprs_left(t, we, w, c0, c1, k, need, b, v, p, l1, p1);
    lemma_log_left(t, we, w, c0, c1, k, need, b, v, p, l1, p1);
    assert(mrel(n1, b1.q, lay, s1, c1.m, p1.s));
    assert(p1.s.rip == le_bytes(p.s.mem, (b.lay.rsp - k) as u64, 8));
    if k > 0 {
        let j = choose|j: int| 0 <= j < c0.m.stk@.len() && (#[trigger] c0.m.stk@[j]).off == k && c0.m.stk@[j].n == 8 && val(c0.a.ns@, b.q, c0.m.stk@[j].t) == wrap(b.q.vars[V_BASE as int] + c1.m.pc);
        assert(p1.s.rip == le_bytes(p.s.mem, (b.lay.rsp - c0.m.stk@[j].off) as u64, 8));
    }
}

/// The registers.
proof fn lemma_gprs_left(t: Tab, we: We, w: Side, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt)
    requires turned(t, we, w, c0, c1, k, need, b, v, p, l1, p1), known(t, we, c0, c1, k, need, b, v, p, l1, p1),
    ensures forall|i: int| 0 <= i < 16 ==> p1.s.gpr[i] == val(c1.a.ns@, q_after(b.q, words(p1.s)), #[trigger] c1.m.g@[i]),
{
    hide(mem_rep);
    hide(st_same);
    hide(mir_ok);
    hide(footing);
    reveal(left);
    let (n1, q3) = (c1.a.ns@, q_after(b.q, words(p1.s)));
    assert forall|i: int| 0 <= i < 16 implies p1.s.gpr[i] == val(n1, q3, #[trigger] c1.m.g@[i]) by {
        assert(p.s.gpr[i] == val(c0.a.ns@, b.q, c0.m.g@[i]));
        if saved(i) {} else if i == 4 {} else {
            assert(q3.vars[V_CUT + c0.nv + spilt(i)] == words(p1.s)[spilt(i)]);
        }
    }
}

// ---- MIR ----

/// Every object is where it was, and a private one as it was.
pub open spec fn same_all(v: Vw, v1: Vw) -> bool {
    forall|k: nat| k < v.mem.objs.len() ==> #[trigger] (v1.l.at)(k) == (v.l.at)(k) && still(v.mem.objs[k as int], v1.mem.objs[k as int]) && ((v.l.at)(k) is None ==> v1.mem.objs[k as int] == v.mem.objs[k as int])
}

pub open spec fn still(o: ctmir::sem_eff::Obj, u: ctmir::sem_eff::Obj) -> bool { u.addr == o.addr && u.size == o.size && u.kind == o.kind && (u.live ==> o.live) && (o.kind is Stack && o.live ==> u.live) }

proof fn lemma_all_same(v: Vw, v1: Vw)
    requires stays(v.mem, v.l, v1.mem, v1.l),
    ensures same_all(v, v1),
{
    reveal(older);
    assert forall|k: nat| k < v.mem.objs.len() implies #[trigger] (v1.l.at)(k) == (v.l.at)(k) && still(v.mem.objs[k as int], v1.mem.objs[k as int]) && ((v.l.at)(k) is None ==> v1.mem.objs[k as int] == v.mem.objs[k as int]) by {
        let i = k as int;
        assert((v1.l.at)(k) == (v.l.at)(k));
        assert(v.mem.objs[i] == v.mem.objs[k as int]);
        assert(aged(v.mem.objs[k as int], v1.mem.objs[k as int], v.mem.log.len() == v1.mem.log.len()));
    }
}

/// An activation of MIR in the new memory.
proof fn lemma_fr_view(v: Vw, v1: Vw, ns: Seq<Node>, q: Rho, s: SFr, f: EFr)
    requires
        fr_ok(v, ns, q, s, f), v1.kn == v.kn, v1.ob == v.ob, ptrs_kept(v.kn, v.mem, v.l, v1.mem, v1.l), v.mem.objs.len() <= v1.mem.objs.len(),
        same_all(v, v1),
    ensures fr_ok(v1, ns, q, s, f),
{
    hide(ptr_rep);
    assert forall|i: int| 0 <= i < v.ob.len() && (#[trigger] v.ob[i]) < v.mem.objs.len() implies v.ob[i] < v1.mem.objs.len() && v1.mem.objs[v.ob[i] as int].addr == v.mem.objs[v.ob[i] as int].addr by {
        assert((v1.l.at)(v.ob[i]) == (v.l.at)(v.ob[i]));
    }
    assert forall|n: int| 0 <= n < f.locs.len() implies loc_ok(v1, ns, q, #[trigger] s.locs@[n], f.locs[n]) by {
        assert(loc_ok(v, ns, q, s.locs@[n], f.locs[n]));
        assert((v1.l.at)(f.locs[n]) == (v.l.at)(f.locs[n]));
    }
    if let (Some(d), Some(p)) = (s.dest, f.dest) { if !s.out { lemma_pl_view(v, v1, ns, q, d, p); } }
}

/// The private objects, which the leaf left alone.
proof fn lemma_obs_view(v: Vw, v1: Vw, ns: Seq<Node>, q: Rho, obs: Seq<Ob>)
    requires
        obs_ok(v, ns, q, obs), v1.kn == v.kn, v1.ob == v.ob, ptrs_kept(v.kn, v.mem, v.l, v1.mem, v1.l), v.mem.objs.len() <= v1.mem.objs.len(),
        forall|k: nat| k < v.mem.objs.len() ==> #[trigger] (v1.l.at)(k) == (v.l.at)(k) && ((v.l.at)(k) is None ==> v1.mem.objs[k as int] == v.mem.objs[k as int]),
    ensures obs_ok(v1, ns, q, obs),
{
    hide(ptr_rep);
    assert forall|i: int| 0 <= i < v.ob.len() implies (#[trigger] v.ob[i]) < v1.mem.objs.len() && v1.mem.objs[v.ob[i] as int] == v.mem.objs[v.ob[i] as int] && (v1.l.at)(v.ob[i]) is None by {
        assert(private(v.mem, v.l, v.ob[i]));
        assert((v1.l.at)(v.ob[i]) == (v.l.at)(v.ob[i]));
    }
    assert forall|i: int| 0 <= i < obs.len() implies private(v1.mem, v1.l, #[trigger] v1.ob[i]) && (obs[i].live ==> v1.mem.objs[v1.ob[i] as int].live) && v1.mem.objs[v1.ob[i] as int].align == obs[i].al
        && (obs[i].live ==> cks_ok(v1, ns, q, obs[i].cs@, v1.mem.objs[v1.ob[i] as int].bytes)) by {
        assert(private(v.mem, v.l, v.ob[i]));
        if obs[i].live { lemma_cks_view(v, v1, ns, q, obs[i].cs@, v.mem.objs[v.ob[i] as int].bytes); }
    }
}

/// The numbers settled, and the layout.
proof fn lemma_told_left(we: We, need: u64, l: Lie, p: Pt, l1: Lie, p1: Pt, v: Vw, v1: Vw, f: nat, s: MState)
    requires
        mem_rep(v.kn, v.mem, v.l, s), s.mem == p.s.mem, s.wr == p.s.wr, v1.kn == v.kn,
        left(we, need, l, p, l1, p1), v.l == l, v.mem == p.c.mem, v1.l == l1, v1.mem == p1.c.mem, told(v, p.ch.nu, p.s.mem), settled(f, v, p.ch, p.c),
    ensures told(v1, p1.ch.nu, p1.s.mem), settled(f, v1, p1.ch, p1.c),
{
    hide(mem_rep);
    reveal(left);
    lemma_older_new(v.mem, v1.mem);
    if v1.mem != v.mem { lemma_new(p.ch.nu, v.mem, v1.mem); }
    assert(twins(v1.kn, v1.mem, p1.s.mem)) by {
        reveal(older);
        assert forall|k: int| 0 <= k < v.mem.objs.len() && k < v1.mem.objs.len() implies (#[trigger] v1.mem.objs[k]).size == v.mem.objs[k].size by { assert(aged(v.mem.objs[k], v1.mem.objs[k], v.mem.log.len() == v1.mem.log.len())); }
        assert forall|y: u64| p.s.mem.dom().contains(y) && #[trigger] p1.s.mem[y] != p.s.mem[y] implies p.s.wr.contains(y) by { reveal(stirs); }
        crate::ef_told::lemma_twins(v.kn, v.mem, v.l, s, v1.mem, p1.s);
    }
    if v1.mem == v.mem {
        assert forall|x: ctmir::sem_eff::PV| #[trigger] p1.ch.nu.contains_key((v1.mem, x)) implies (ctmir::sem_eff::target(v1.mem, x, 0) matches Some((id, d)) && shows_at(v1, id, d, p1.ch.nu[(v1.mem, x)], p1.s.mem)) by {
            assert(p.ch.nu.contains_key((v.mem, x)));
            let (id, d) = ctmir::sem_eff::target(v.mem, x, 0)->Some_0;
            assert((l1.at)(id) == (l.at)(id));
        }
    }
    let (m0, m1, all) = (p.c.mem, p1.c.mem, locs_of(p.c.stk));
    assert(laid(m1, l1, f, all)) by {
        reveal(older);
        assert forall|k: int| 0 <= k < m0.objs.len() implies { let (o, u) = (m0.objs[k], #[trigger] m1.objs[k]); u.addr == o.addr && u.size == o.size && u.kind == o.kind && (u.live ==> o.live) } by {
            assert(aged(m0.objs[k], m1.objs[k], m0.log.len() == m1.log.len()));
        }
        assert forall|k: nat| k < m0.objs.len() && #[trigger] is_block(m0, l, k) && m1.objs[k as int].live implies is_block(m1, l1, k) by { assert((l1.at)(k) == (l.at)(k)); }
        assert forall|k: nat| #[trigger] is_block(m1, l1, k) implies l1.heap by {
            if !l1.heap { assert((l1.at)(k) == (l.at)(k)); assert((l1.block)(k) == (l.block)(k)); assert(aged(m0.objs[k as int], m1.objs[k as int], m0.log.len() == m1.log.len())); assert(is_block(m0, l, k)); }
        }
        thm_laid(m0, l, f, all, m1, l1);
    }
}

/// MIR is at the cut.
proof fn lemma_mir_left(t: Tab, we: We, w: Side, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt)
    requires turned(t, we, w, c0, c1, k, need, b, v, p, l1, p1), known(t, we, c0, c1, k, need, b, v, p, l1, p1), pinned(b_left(t, c0, b, v, l1, p1)),
    ensures mir_ok(c1.a.ns@, c1.st, b_left(t, c0, b, v, l1, p1), v_left(v, l1, p1), p1), facts_ok(c1.a.ns@, b_left(t, c0, b, v, l1, p1).q, c1.facts@),
{
    hide(mem_rep);
    hide(mac_ok);
    hide(shapes);
    hide(footing);
    hide(ptrs_kept);
    let (b1, v1, n0, n1, q3) = (b_left(t, c0, b, v, l1, p1), v_left(v, l1, p1), c0.a.ns@, c1.a.ns@, q_after(b.q, words(p1.s)));
    assert(c0.st.log@.len() == 0 && plain(n1)) by { reveal(shapes); }
    assert(we.kn == b.kn) by { reveal(footing); }
    assert(b.f == we.f) by { reveal(footing); }
    assert(mem_rep(b.kn, p1.c.mem, l1, p1.s) && whole_objs(p1.c.mem) && ptrs_kept(v.kn, v.mem, v.l, v1.mem, v1.l)) by { reveal(left); }
    assert(lmem(n0, b.q, c0.st.log@) == b.q.mem && b.q.mem == p.s.mem) by { reveal(footing); }
    assert(p1.c == (Cfg { mem: p1.c.mem, io: p1.c.io, ..p.c })) by { reveal(left); }
    lemma_reach_left(t, we, c0, c1, k, need, b, v, p, l1, p1);
    let sv = virt(cx_of(b, v), n0, b.q, c0.st.log@);
    lemma_told_left(we, need, v.l, p, l1, p1, v, v1, b.f, sv);
    let ps = same_ids(c0.st.obs@.len());
    assert(vals_same(n1, b1.q, q3)) by { assert forall|i: usize| #[trigger] val(n1, b1.q, i) == val(n1, q3, i) by { lemma_plain(n1, b1.q, q3, i); } }
    assert(v_next(v1, ps) == v1) by { assert(v_next(v1, ps).ob =~= v1.ob) by { assert(v.ob.len() == c0.st.obs@.len()); assert(forall|i: int| 0 <= i < ps.len() ==> #[trigger] ps[i] < c0.st.obs@.len()); } }
    lemma_all_same(v, v1);
    lemma_obs_view(v, v1, n0, b.q, c0.st.obs@);
    lemma_obs_next(v1, ps, n1, b1.q, q3, c1.st, n0, b.q, c0.st);
    assert(told_own(v1, p1.ch.nu, n0, b.q, c0.st.obs@)) by {
        assert(p1.ch.nu == p.ch.nu) by { reveal(left); }
        if v1.mem != v.mem { reveal(left); lemma_older_new(v.mem, v1.mem); lemma_new(p.ch.nu, v.mem, v1.mem); crate::ef_told::lemma_own_new(v1, p1.ch.nu, n0, b.q, c0.st.obs@); } else { crate::ef_told::lemma_own_less(v, v1, p.ch.nu, n0, b.q, c0.st.obs@, c0.st.obs@); }
    }
    crate::ef_told::lemma_own_next(v1, ps, n1, b1.q, q3, c1.st, n0, b.q, c0.st, p1.ch.nu);
    assert forall|i: int| 0 <= i < c1.st.frs@.len() implies fr_ok(v1, n1, b1.q, #[trigger] c1.st.frs@[i], p1.c.stk[b.low.len() + i]) by {
        assert(fr_ok(v, n0, b.q, c0.st.frs@[i], p.c.stk[b.low.len() + i]) && fr_same(n1, q3, c1.st.frs@[i], n0, b.q, c0.st.frs@[i], ps));
        lemma_fr_view(v, v1, n0, b.q, c0.st.frs@[i], p.c.stk[b.low.len() + i]);
        lemma_fr_next(v1, ps, n1, b1.q, q3, c1.st.frs@[i], n0, b.q, c0.st.frs@[i], p.c.stk[b.low.len() + i]);
    }
    assert(virt(cx_of(b1, v1), n1, b1.q, c1.st.log@) == b1.s0);
    crate::ef_sys::lemma_more(b.kn, p1.c.mem, l1, p1.s, b1.s0);
    assert(st_ok(cx_of(b1, v1), n1, b1.q, c1.st, p1.c));
    assert(facts_ok(n1, b1.q, c1.facts@));
}

/// What was alive before a gentle leaf has the same bytes after it.
proof fn lemma_flows_left(t: Tab, we: We, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt)
    requires we.heap, known(t, we, c0, c1, k, need, b, v, p, l1, p1), crate::ef_olds::gentle(b.kn, need, p, p1),
    ensures crate::ef_cans::flows(b.q, b_left(t, c0, b, v, l1, p1).q),
{
    let b1 = b_left(t, c0, b, v, l1, p1);
    let hs = t.funs[c0.f as int].hs@;
    reveal(crate::ef_olds::gentle);
    reveal(stands);
    assert forall|x: u64| #[trigger] b1.q.lv.contains(x) && b.q.may.contains((x, false)) implies b.q.lv.contains(x) && b1.q.mem[x] == b.q.mem[x] by {
        let _ = b.lent.contains(x);
        assert(b.q.mem == p.s.mem && b1.q.mem == p1.s.mem);
        crate::ef_cut::lemma_reads(t, we, c0.f as nat, b, x);
        assert(!crate::rt_re::frame(p.s.gpr[4], need)(x as int)) by { assert(crate::ef_seg::free(b, x) || in_hole(hs, b.lay, x)); }
        if crate::ef_ours::ours(b.kn, l1.heap, p1.s.mem, x) { assert(crate::ef_ours::ours(b.kn, b.l0.heap, b.s0.mem, x)); assert(b.q.lv.contains(x)); assert(p1.s.mem[x] == p.s.mem[x]); } else {
            assert(b.lent.contains(x) || in_hole(hs, b.lay, x));
            assert(on_stack(we, x));
            assert(b.s0.wr.contains(x));
            reveal(stirs);
            assert(p.s.mem.dom().contains(x));
            assert(!crate::rt_re::frame(p.s.gpr[4], need)(x as int));
            assert(!crate::ef_stir::heaps(p.s, b.kn.recs, x as int)) by { lemma_no_heap(we, b, p, x); }
        }
    }
}

/// What was held before an allocation is held after it, with the same bytes.
proof fn lemma_keeps_left(t: Tab, we: We, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt)
    requires we.heap, known(t, we, c0, c1, k, need, b, v, p, l1, p1), crate::ef_olds::gains(b.kn, need, p, p1),
    ensures crate::ef_cans::keeps(b.q, b_left(t, c0, b, v, l1, p1).q),
{
    let b1 = b_left(t, c0, b, v, l1, p1);
    assert(l1.heap) by { reveal(footing); }
    assert(b1.q.mem == p1.s.mem && b.q.mem == p.s.mem);
    assert forall|x: u64| #[trigger] b.q.lv.contains(x) && b.q.may.contains((x, false)) implies b1.q.lv.contains(x) && b1.q.mem[x] == b.q.mem[x] by {
        lemma_held_off(t, we, c0.f as nat, b, k, need, p, p1, x);
    }
}

/// The stack is none of the allocator's.
proof fn lemma_no_heap(we: We, b: Bk, p: Pt, x: u64)
    requires
        b.l0.heap, on_stack(we, x), p.s.mem == b.s0.mem, p.s.wr == b.s0.wr, crate::alloc_rep::heap_ok(b.s0, b.kn.recs),
        forall|x: u64| #[trigger] on_stack(we, x) ==> !crate::alloc_rep::own(b.s0, b.kn.recs, x as int) && !crate::ef_cut::areas(b.s0, b.kn.recs, x as int),
    ensures !crate::ef_stir::heaps(p.s, b.kn.recs, x as int),
{
    lemma_own_same(b.s0, p.s, b.kn.recs);
}

/// What is held off the frame is held after an allocation.
proof fn lemma_stock_left(t: Tab, we: We, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt)
    requires we.heap, known(t, we, c0, c1, k, need, b, v, p, l1, p1), footing(t, we, c0.f as nat, b), crate::ef_olds::gains(b.kn, need, p, p1), b.floor == we.floor,
    ensures crate::ef_olds::stock(b, p1.s.mem),
{
    reveal(crate::ef_olds::gains);
    reveal(crate::ef_olds::stock);
    assert(we.floor + k + need <= b.lay.rsp) by { reveal(stands); }
    assert forall|x: u64| !(b.floor <= x < b.lay.rsp) implies !#[trigger] crate::rt_re::frame(p.s.gpr[4], need)(x as int) by {}
}

/// The sites of those that wait hold after the leaf.
proof fn lemma_olds_left(t: Tab, we: We, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt, acts: Seq<Act>, stk: Seq<EFr>)
    requires
        known(t, we, c0, c1, k, need, b, v, p, l1, p1), t.funs[c0.f as int].still ==> we.heap && crate::ef_olds::gentle(we.kn, need, p, p1), t.funs[c0.f as int].keeps ==> we.heap && crate::ef_olds::gains(b.kn, need, p, p1), footing(t, we, c0.f as nat, b),
        starts(t, acts, me(c0.f as nat, b), t.funs[c0.f as int].hs@, b, stk), all_stood(t, we, acts),
    ensures olds_wait(t, acts, b.kn, l1.heap, p1.s.mem),
{
    let v1 = v_left(v, l1, p1);
    if t.funs[c0.f as int].still {
        assert(crate::alloc_rep::heap_ok(b.s0, b.kn.recs));
        assert forall|x: u64| #[trigger] on_stack(we, x) implies !crate::ef_stir::heaps(p.s, b.kn.recs, x as int) by { lemma_no_heap(we, b, p, x); }
        crate::ef_olds::lemma_gentle_idle(t, we, c0.f as nat, b, k, need, p, p1);
    }
    if t.funs[c0.f as int].keeps { lemma_stock_left(t, we, c0, c1, k, need, b, v, p, l1, p1); }
    crate::ef_olds::thm_olds(t, we, acts, me(c0.f as nat, b), t.funs[c0.f as int].hs@, b, stk, p1.s.mem);
}

/// The places of `c1` may be read.
proof fn lemma_cans_left(t: Tab, we: We, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt)
    requires known(t, we, c0, c1, k, need, b, v, p, l1, p1), crate::ef_cans::rds_ok(c0.a.ns@, b.q, c0.cans@, b.q), kindly(t, we, c0, c1, need, p, p1), footing(t, we, c0.f as nat, b_left(t, c0, b, v, l1, p1)),
    ensures crate::ef_cans::rds_ok(c1.a.ns@, b_left(t, c0, b, v, l1, p1).q, c1.cans@, b_left(t, c0, b, v, l1, p1).q),
{
    let (b1, q1, n0, n1) = (b_left(t, c0, b, v, l1, p1), q_after(b.q, words(p1.s)), c0.a.ns@, c1.a.ns@);
    assert(b.s0.mem.dom().subset_of(b1.s0.mem.dom())) by { reveal(stirs); }
    assert forall|i: int| 0 <= i < c1.cans@.len() implies crate::ef_cans::rd_ok(n1, b1.q, #[trigger] c1.cans@[i], b1.q) by {
        let e = c1.cans@[i];
        assert(crate::ef_cans::rd_from(n1, q1, e, n0, b.q, c0.cans@));
        let j = choose|j: int| #[trigger] crate::ef_cans::rd_as(n1, q1, e, n0, b.q, c0.cans@, j);
        assert(crate::ef_cans::rd_ok(n0, b.q, c0.cans@[j], b.q));
        crate::ef_cut::lemma_plain(n1, q1, b1.q, e.t);
        if let Some(o) = e.w { crate::ef_cut::lemma_plain(n1, q1, b1.q, o.t); assert(has_old(c1.cans@)); }
        if e.h > 0 { assert(has_held(c1.cans@)); }
        crate::ef_cans::lemma_rd_next(t, we, c0.f as nat, b, b1, val(n1, q1, e.t), e.n);
        if we.heap && crate::ef_olds::gains(b.kn, need, p, p1) && backed(c1.cans@) {
            lemma_keeps_left(t, we, c0, c1, k, need, b, v, p, l1, p1);
            crate::ef_cans::lemma_rd_kept(n0, b.q, c0.cans@[j], b.q, n1, b1.q, e, b1.q);
        } else {
            if e.w is Some { lemma_flows_left(t, we, c0, c1, k, need, b, v, p, l1, p1); }
            crate::ef_cans::lemma_rd_to(n0, b.q, c0.cans@[j], b.q, n1, b1.q, e, b1.q);
        }
    }
}

/// **Where the check holds, the pair after a leaf is at the cut `c1`.**
pub proof fn thm_left(t: Tab, we: We, w: Side, c0: Stop, c1: Stop, k: u64, need: u64, b: Bk, v: Vw, p: Pt, l1: Lie, p1: Pt)
    requires turned(t, we, w, c0, c1, k, need, b, v, p, l1, p1),
    ensures at(t, we, w, c1, b_left(t, c0, b, v, l1, p1), v_left(v, l1, p1), p1), fresh(b_left(t, c0, b, v, l1, p1), v_left(v, l1, p1), p1),
{
    hide(mem_rep);
    hide(mir_ok);
    hide(mac_ok);
    hide(may_next);
    hide(may_is);
    hide(footing);
    let (f, hs, b1, v1) = (c0.f as nat, t.funs[c0.f as int].hs@, b_left(t, c0, b, v, l1, p1), v_left(v, l1, p1));
    lemma_known(t, we, w, c0, c1, k, need, b, v, p, l1, p1);
    assert(mem_rep(b.kn, p1.c.mem, l1, p1.s) && whole_objs(p1.c.mem) && p1.c.stk == p.c.stk) by { reveal(left); reveal(footing); }
    lemma_mac_left(t, we, w, c0, c1, k, need, b, v, p, l1, p1);
    lemma_foot_left(t, we, c0, c1, k, need, b, v, p, l1, p1);
    lemma_args_left(t, we, c0, c1, k, need, b, v, p, l1, p1);
    lemma_pinned(w, t.funs[c0.f as int].g, c1.a.ns@, c1.m, b1, p1);
    lemma_mir_left(t, we, w, c0, c1, k, need, b, v, p, l1, p1);
    lemma_quiet(t, we, c0, c1, k, need, b, v, p, l1, p1);
    let (acts, stk) = choose|acts: Seq<Act>, stk: Seq<EFr>| #[trigger] starts(t, acts, me(f, b), hs, b, stk) && all_stood(t, we, acts);
    assert(starts(t, acts, me(f, b), hs, b, stk) && all_stood(t, we, acts)) by { reveal(begun); }
    let s1 = p1.c.stk;
    assert(b.low.len() < s1.len() && s1.take(b.low.len() as int) == b.low && back_of(s1, b.low.len()) == b.back) by { reveal(mir_ok); }
    thm_chain(t, acts, me(f, b), hs, b, stk, v1, s1, p1.s.mem);
    assert(b.kn == we.kn) by { reveal(footing); }
    assert(footing(t, we, f, b)) by { reveal(at); reveal(begun); }
    lemma_olds_left(t, we, c0, c1, k, need, b, v, p, l1, p1, acts, stk);
    lemma_same_up(t, acts, me(f, b), me(f, b1), b.kn, v1.mem, v1.l, s1, p1.s.mem);
    lemma_may_made(Bk { s0: MState { gpr: b.s0.gpr, ..p1.s }, mem0: v1.mem, l0: v1.l, ..b }, hs, v1);
    assert(starts(t, acts, me(f, b1), hs, b1, s1));
    assert(begun(t, we, f, b1)) by { reveal(begun); }
    lemma_cans_left(t, we, c0, c1, k, need, b, v, p, l1, p1);
}

} // verus!
