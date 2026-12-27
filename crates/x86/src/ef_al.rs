//! **`__rust_alloc` and `__rust_dealloc`, MIR's step and the machine's run in one theorem** (docs/x86/calls.md E7), as `ef_re` for the other two.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::alloc::req_ok;
#[cfg(verus_keep_ghost)]
use crate::alloc_rep::view;
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::ef_re::*;
#[cfg(verus_keep_ghost)]
use crate::ef_realloc::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
use crate::eff_abi::{Known, Lie};
use crate::elf::Image;
use crate::mem_run::Fix;
#[cfg(verus_keep_ghost)]
use crate::rt_al::*;
#[cfg(verus_keep_ghost)]
use crate::rt_mid::reaches;
use crate::rt_re::ReTab;
#[cfg(verus_keep_ghost)]
use crate::ef_stir::*;
#[cfg(verus_keep_ghost)]
use crate::rt_re::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{state_ok, wrap};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{blank, kill, mshape, obj_pv, word};
use ctmir::sem_eff::{EEnv, Er, Mem, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::{block_of, dealloc, heap_alloc, refused};
#[cfg(verus_keep_ghost)]
use heap::model::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// **`__rust_alloc`.**
#[verifier::spinoff_prover]
pub proof fn thm_alloc_run(img: Image, tab: ReTab, z: Fix, lay: Layout, s: MState, sym: u64, kn: Known, mem: Mem, l: Lie, top: int, k: nat) -> (r: (MState, nat, Mem, Lie))
    requires al_row(img, tab, sym), enters_ef(img, tab, z, lay, 16, s, sym, kn, mem, l, top), s.gpr[7] >= 1, s.gpr[6] == pow2(k),
    ensures ({
        let (g, x, mem2, l2) = r;
        let (n, al) = (s.gpr[7] as nat, s.gpr[6] as nat);
        &&& back_ef(z, lay, s, g, kn, mem, l, mem2, l2, top, x) && stirs(kn.recs, true, frame(lay.rsp, 16), s, g) && stays(mem, l, mem2, l2) && mem2 != mem && crate::ef_ours::grown(kn, s.mem, g.mem, frame(lay.rsp, 16), g.gpr[0], s.gpr[7])
        &&& forall|e: EEnv| (#[trigger] e.heap)(mshape(mem), n, al) == answered(g, x) ==> heap_alloc(e, mem, n, al, blank(n)) == Ok::<(Mem, PV), Er>((mem2, result(g, mem, x)))
    }),
{
    hide(al_row);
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
    let w = thm_al(img, tab, z, lay, s, sym, hp);
    let a = w.g.gpr[0];
    lemma_calm_own(s, hp, lay.rsp, 16);
    if a == 0 {
        thm_stir_down(hp, d, s, w.u, w.t, w.g, Req::Alloc { size: n, align: al });
        crate::ef_ours::lemma_grown_down(kn, s, w.u, w.t, w.g, d, n, al);
        thm_down(kn, mem, l, s, w.u, w.t, w.g, top, n, al, d);
        lemma_stays_refused(mem, l);
        (w.g, 0, refused(mem), l)
    } else {
        assert(got_block(hp, s, w.u, w.t, w.g, w.g, n, al, a, d)) by { reveal(got_block); }
        thm_stir_got(hp, d, s, w.u, w.t, w.g, w.g, n, al, a);
        crate::ef_ours::lemma_grown_zero(kn, s, w.u, w.t, w.g, w.g, d, n, al, a);
        let (x, mem2, l2) = thm_plain(kn, mem, l, s, w.u, w.t, w.g, top, n, al, k, a, d);
        (w.g, x, mem2, l2)
    }
}

/// **`__rust_dealloc`** of the live block `id`, or `rt_free` (`d`).
#[verifier::spinoff_prover]
pub proof fn thm_dealloc_run(img: Image, tab: ReTab, z: Fix, lay: Layout, s: MState, sym: u64, d: bool, kn: Known, mem: Mem, l: Lie, top: int, id: nat) -> (g: MState)
    requires
        fr_row(img, tab, sym, d), enters_ef(img, tab, z, lay, 16, s, sym, kn, mem, l, top), d ==> s.gpr[7] == kn.recs, is_block(mem, l, id), (l.at)(id) == Some(fr_p(d, s) as nat), (l.block)(id) == Some(fr_p(d, s)),
        mem.objs[id as int].size == fr_n(d, s), mem.objs[id as int].align == fr_a(d, s),
    ensures
        restored(lay, s, g) && state_ok(g) && reaches(z, s, g), stirs(kn.recs, true, frame(lay.rsp, 16), s, g), stays(mem, l, kill(mem, id), l), kill(mem, id) != mem, mem_rep(kn, kill(mem, id), l, g), whole_objs(kill(mem, id)), low(kill(mem, id), l, top),
        forall|p: PV, y: nat| #[trigger] ptr_rep(kn, mem, l, p, y) ==> ptr_rep(kn, kill(mem, id), l, p, y), crate::ef_ours::lasting(kn, s.mem, g.mem, frame(lay.rsp, 16)),
{
    hide(fr_row);
    hide(enters_at);
    hide(calm);
    hide(clear);
    hide(heap_call);
    let (hp, d2) = (kn.recs, frame(lay.rsp, 16));
    let q = Req::Free { ptr: fr_p(d, s), size: fr_n(d, s), align: fr_a(d, s) };
    lemma_enters(img, tab, z, lay, 16, s, sym, kn, mem, l, top);
    lemma_block_live(kn, mem, l, s, id);
    let w = thm_de(img, tab, z, lay, s, sym, hp, d);
    lemma_calm_own(s, hp, lay.rsp, 16);
    thm_stir_down(hp, d2, s, w.u, w.t, w.g, q);
    lemma_still_none(hp, d2, s, w.u, w.t, q);
    thm_gone(kn, mem, l, s, w.u, w.t, w.g, top, id, d2);
    lemma_stays_killed(mem, l, id);
    crate::ef_ours::lemma_lasting_free(kn, s, w.u, w.t, w.g, fr_p(d, s), fr_n(d, s), fr_a(d, s), d2);
    w.g
}

} // verus!
