//! **`__rust_realloc` and `__rust_alloc_zeroed`, MIR's step and the machine's run in one theorem** (docs/x86/calls.md E7): `rt_re` says what the image's code
//! does to memory, `ef_realloc` what that is in MIR.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::ef_realloc::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
use crate::eff_abi::{Known, Lie};
use crate::elf::Image;
use crate::mem_run::Fix;
#[cfg(verus_keep_ghost)]
use crate::rt_mid::reaches;
use crate::rt_re::{ReTab, Went};
#[cfg(verus_keep_ghost)]
use crate::rt_re::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{state_ok, wrap};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{kill, obj_pv, word};
use ctmir::sem_eff::{EEnv, Er, Mem, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::{block_of, heap_alloc, realloc, refused};
#[cfg(verus_keep_ghost)]
use heap::model::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
#[cfg(verus_keep_ghost)]
use crate::ef_stir::*;
use vstd::prelude::*;

verus! {

/// The frame, and the return address above it.
pub open spec fn frame_ra(r: u64, stk: u64) -> spec_fn(int) -> bool { |x: int| r - stk <= x < r + 8 }

/// What both functions are entered with: the memories related, the stack no part of an object or of the heap.
pub open spec fn enters_ef(img: Image, tab: ReTab, z: Fix, lay: Layout, stk: u64, s: MState, sym: u64, kn: Known, mem: Mem, l: Lie, top: int) -> bool {
    &&& enters_at(img, z, lay, stk, s, sym) && kn.recs == wrap(lay.base + tab.recs)
    &&& mem_rep(kn, mem, l, s) && l.heap && whole_objs(mem) && low(mem, l, top) && top <= heap_base() && clear(kn, mem, l, s, frame_ra(lay.rsp, stk))
}

pub proof fn lemma_enters(img: Image, tab: ReTab, z: Fix, lay: Layout, stk: u64, s: MState, sym: u64, kn: Known, mem: Mem, l: Lie, top: int)
    requires enters_ef(img, tab, z, lay, stk, s, sym, kn, mem, l, top),
    ensures calm(s, kn.recs, lay.rsp, stk), clear(kn, mem, l, s, frame(lay.rsp, stk)),
{
    hide(loose);
    hide(bytes_rep);
    let (d, e) = (frame(lay.rsp, stk), frame_ra(lay.rsp, stk));
    assert forall|x: int| lay.rsp - stk <= x < lay.rsp + 8 implies !#[trigger] loose(s, kn.recs, x) by { assert(e(x)); }
    assert forall|x: int| #[trigger] d(x) implies !loose(s, kn.recs, x) && forall|k: nat| #[trigger] seen(mem, l, k) ==> !within(extent(mem, l, k), x) by { assert(e(x)); }
}

/// The code came back to its caller with the address or 0 in rax, and MIR's memory is `mem2`.
pub open spec fn back_ef(z: Fix, lay: Layout, s: MState, g: MState, kn: Known, mem: Mem, l: Lie, mem2: Mem, l2: Lie, top: int, x: nat) -> bool {
    &&& restored(lay, s, g) && state_ok(g) && reaches(z, s, g)
    &&& if g.gpr[0] == 0 {
        mem2 == refused(mem) && l2 == l && mem_rep(kn, mem2, l, g) && whole_objs(mem2) && low(mem2, l, top)
            && forall|p: PV, y: nat| #[trigger] ptr_rep(kn, mem, l, p, y) ==> ptr_rep(kn, mem2, l, p, y)
    } else { given(kn, mem, l, mem2, l2, g, top, x, mem.objs.len(), g.gpr[0]) }
}

/// The answer of the environment that goes with it.
pub open spec fn answered(g: MState, x: nat) -> Option<nat> { if g.gpr[0] == 0 { None } else { Some(x) } }

pub open spec fn result(g: MState, mem: Mem, x: nat) -> PV { if g.gpr[0] == 0 { word(0) } else { obj_pv(x, mem.objs.len()) } }

/// The frame is none of the allocator's.
proof fn lemma_calm_own(s: MState, hp: u64, r: u64, stk: u64)
    requires calm(s, hp, r, stk),
    ensures crate::alloc_rep::heap_ok(s, hp), no_own(s, hp, frame(r, stk)),
{
    assert forall|x: int| #[trigger] frame(r, stk)(x) implies !crate::alloc_rep::own(s, hp, x) by { assert(!loose(s, hp, x)); }
}

/// **`__rust_alloc_zeroed`.**
#[verifier::spinoff_prover]
pub proof fn thm_zeroed_run(img: Image, tab: ReTab, z: Fix, lay: Layout, s: MState, sym: u64, b: u64, kn: Known, mem: Mem, l: Lie, top: int, k: nat) -> (r: (MState, nat, Mem, Lie))
    requires ze_row(img, tab, sym, b), enters_ef(img, tab, z, lay, 16, s, sym, kn, mem, l, top), s.gpr[7] >= 1, s.gpr[6] == pow2(k), k <= 40,
    ensures ({
        let (g, x, mem2, l2) = r;
        let (n, al) = (s.gpr[7] as nat, s.gpr[6] as nat);
        &&& back_ef(z, lay, s, g, kn, mem, l, mem2, l2, top, x) && stirs(kn.recs, true, frame(lay.rsp, 16), s, g) && stays(mem, l, mem2, l2) && mem2 != mem && crate::ef_ours::grown(kn, s.mem, g.mem, frame(lay.rsp, 16), g.gpr[0], s.gpr[7])
        &&& forall|e: EEnv| (#[trigger] e.heap)(ctmir::sem_eff::mshape(mem), n, al) == answered(g, x) ==>
                heap_alloc(e, mem, n, al, zeros(n)) == Ok::<(Mem, PV), Er>((mem2, result(g, mem, x)))
    }),
{
    hide(ze_row);
    hide(enters_at);
    hide(mem_rep);
    hide(low);
    hide(clear);
    hide(calm);
    hide(heap_call);
    hide(got_block);
    hide(ptr_rep);
    let (n, al, hp, d) = (s.gpr[7], s.gpr[6], kn.recs, frame(lay.rsp, 16));
    vstd::arithmetic::power2::lemma_pow2_pos(k);
    lemma_enters(img, tab, z, lay, 16, s, sym, kn, mem, l, top);
    let w = thm_ze(img, tab, z, lay, s, sym, b, hp);
    lemma_calm_own(s, hp, lay.rsp, 16);
    if w.a == 0 {
        thm_stir_down(hp, d, s, w.u, w.t, w.g, Req::Alloc { size: n, align: al });
        crate::ef_ours::lemma_grown_down(kn, s, w.u, w.t, w.g, d, n, al);
        thm_down(kn, mem, l, s, w.u, w.t, w.g, top, n, al, d);
        lemma_stays_refused(mem, l);
        (w.g, 0, refused(mem), l)
    } else {
        thm_stir_got(hp, d, s, w.u, w.t, w.v, w.g, n, al, w.a);
        crate::ef_ours::lemma_grown_zero(kn, s, w.u, w.t, w.v, w.g, d, n, al, w.a);
        let (x, mem2, l2) = thm_zeroed(kn, mem, l, s, w.u, w.t, w.v, w.g, top, n, al, k, w.a, d);
        (w.g, x, mem2, l2)
    }
}

/// **`__rust_realloc`** of the live block `id`.
#[verifier::spinoff_prover]
pub proof fn thm_realloc_run(img: Image, tab: ReTab, z: Fix, lay: Layout, s: MState, sym: u64, b: (u64, u64, u64), kn: Known, mem: Mem, l: Lie, top: int, k: nat, q: PV, id: nat)
    -> (r: (MState, nat, Mem, Lie))
    requires
        re_row(img, tab, sym, b), enters_ef(img, tab, z, lay, 48, s, sym, kn, mem, l, top), s.gpr[1] >= 1, s.gpr[2] == pow2(k), k <= 40,
        is_block(mem, l, id), (l.at)(id) == Some(s.gpr[7] as nat), (l.block)(id) == Some(s.gpr[7]), mem.objs[id as int].size == s.gpr[6], mem.objs[id as int].align == s.gpr[2],
    ensures ({
        let (g, x, mem2, l2) = r;
        let (n, al, n2) = (s.gpr[6] as nat, s.gpr[2] as nat, s.gpr[1] as nat);
        &&& back_ef(z, lay, s, g, kn, mem, l, mem2, l2, top, x) && stirs(kn.recs, true, frame(lay.rsp, 48), s, g) && stays(mem, l, mem2, l2) && mem2 != mem
        &&& forall|e: EEnv| block_of(e, mem, q, n, al) == Ok::<nat, Er>(id) && (#[trigger] e.heap)(ctmir::sem_eff::mshape(kill(mem, id)), n2, al) == answered(g, x) ==>
                realloc(e, mem, q, n, al, n2) == Ok::<(Mem, PV), Er>((mem2, result(g, mem, x)))
    }),
{
    hide(re_row);
    hide(enters_at);
    hide(mem_rep);
    hide(low);
    hide(clear);
    hide(calm);
    hide(heap_call);
    hide(moved_block);
    hide(ptr_rep);
    hide(realloc);
    hide(block_of);
    let (p, n, al, n2, hp, d) = (s.gpr[7], s.gpr[6], s.gpr[2], s.gpr[1], kn.recs, frame(lay.rsp, 48));
    vstd::arithmetic::power2::lemma_pow2_pos(k);
    lemma_enters(img, tab, z, lay, 48, s, sym, kn, mem, l, top);
    lemma_block_live(kn, mem, l, s, id);
    let w = thm_re(img, tab, z, lay, s, sym, b, hp);
    lemma_calm_own(s, hp, lay.rsp, 48);
    if w.a == 0 {
        thm_stir_down(hp, d, s, w.u, w.t, w.g, Req::Alloc { size: n2, align: al });
        thm_down(kn, mem, l, s, w.u, w.t, w.g, top, n2, al, d);
        assert forall|e: EEnv| block_of(e, mem, q, n as nat, al as nat) == Ok::<nat, Er>(id) && (#[trigger] e.heap)(ctmir::sem_eff::mshape(kill(mem, id)), n2 as nat, al as nat) is None
            implies realloc(e, mem, q, n as nat, al as nat, n2 as nat) == Ok::<(Mem, PV), Er>((refused(mem), word(0))) by {
            lemma_mir_refused(e, mem, q, n as nat, al as nat, n2 as nat, id);
        }
        lemma_stays_refused(mem, l);
        (w.g, 0, refused(mem), l)
    } else {
        thm_stir_moved(hp, d, s, w.u, w.t, w.v, w.w, w.y, w.f, w.g, p, n, al, n2, w.a);
        let (x, mem2, l2) = thm_realloc(kn, mem, l, s, w.u, w.t, w.v, w.w, w.y, w.f, top, q, p, n, al, n2, k, w.a, id, d);
        thm_aside(kn, mem2, l2, w.f, w.g, d);
        (w.g, x, mem2, l2)
    }
}

} // verus!
