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
    requires al_row(img, tab, sym), enters_ef(img, tab, z, lay, 0, s, sym, kn, mem, l, top), s.gpr[7] >= 1, s.gpr[6] == pow2(k), k <= 40,
    ensures ({
        let (g, x, mem2, l2) = r;
        let (n, al) = (s.gpr[7] as nat, s.gpr[6] as nat);
        &&& back_ef(z, lay, s, g, kn, mem, l, mem2, l2, top, x) && stirs(kn.recs, true, frame(lay.rsp, 0), s, g) && stays(mem, l, mem2, l2) && mem2 != mem && crate::ef_ours::grown(kn, s.mem, g.mem, frame(lay.rsp, 0), g.gpr[0], s.gpr[7])
        &&& forall|e: EEnv| (#[trigger] e.heap)(mshape(mem), n, al) == answered(g, x) ==> heap_alloc(e, mem, n, al, blank(n)) == Ok::<(Mem, PV), Er>((mem2, result(g, mem, x)))
    }),
{
    let (n, al, hp) = (s.gpr[7], s.gpr[6], kn.recs);
    vstd::arithmetic::power2::lemma_pow2_pos(k);
    lemma_enters(img, tab, z, lay, 0, s, sym, kn, mem, l, top);
    let t = thm_al(img, tab, z, lay, s, sym, hp);
    thm_stir_one(hp, frame(lay.rsp, 0), s, t, Req::Alloc { size: n, align: al });
    crate::ef_ours::lemma_grown_one(kn, s, t, frame(lay.rsp, 0), n, al);
    if t.gpr[0] == 0 {
        thm_refused(kn, mem, l, s, t, top, n, al);
        lemma_stays_refused(mem, l);
        (t, 0, refused(mem), l)
    } else {
        thm_alloc(kn, mem, l, s, t, top, n, al, k, blank(n as nat));
        let x = mir_at(view(t, hp), cls_of(n, al), t.gpr[0]) as nat;
        lemma_stays_made(mem, l, x, n as nat, al as nat, blank(n as nat), t.gpr[0]);
        (t, x, with_obj(mem, x, n as nat, al as nat, blank(n as nat)), lie_with(l, mem.objs.len(), t.gpr[0]))
    }
}

/// **`__rust_dealloc`** of the live block `id`, or `rt_free` (`d`).
#[verifier::spinoff_prover]
pub proof fn thm_dealloc_run(img: Image, tab: ReTab, z: Fix, lay: Layout, s: MState, sym: u64, d: bool, kn: Known, mem: Mem, l: Lie, top: int, id: nat) -> (g: MState)
    requires
        fr_row(img, tab, sym, d), enters_ef(img, tab, z, lay, 0, s, sym, kn, mem, l, top), d ==> s.gpr[7] == kn.recs, is_block(mem, l, id), (l.at)(id) == Some(fr_p(d, s) as nat), (l.block)(id) == Some(fr_p(d, s)),
        mem.objs[id as int].size == fr_n(d, s), mem.objs[id as int].align == fr_a(d, s),
    ensures
        restored(lay, s, g) && state_ok(g) && reaches(z, s, g), stirs(kn.recs, true, frame(lay.rsp, 0), s, g), stays(mem, l, kill(mem, id), l), kill(mem, id) != mem, mem_rep(kn, kill(mem, id), l, g), whole_objs(kill(mem, id)), low(kill(mem, id), l, top),
        forall|p: PV, y: nat| #[trigger] ptr_rep(kn, mem, l, p, y) ==> ptr_rep(kn, kill(mem, id), l, p, y), crate::ef_ours::lasting(kn, s.mem, g.mem),
{
    lemma_enters(img, tab, z, lay, 0, s, sym, kn, mem, l, top);
    assert(req_ok(view(s, kn.recs), Req::Free { ptr: fr_p(d, s), size: fr_n(d, s), align: fr_a(d, s) })) by { lemma_block_live(kn, mem, l, s, id); }
    let t = thm_de(img, tab, z, lay, s, sym, kn.recs, d);
    thm_stir_one(kn.recs, frame(lay.rsp, 0), s, t, Req::Free { ptr: fr_p(d, s), size: fr_n(d, s), align: fr_a(d, s) });
    thm_free(kn, mem, l, s, t, top, id);
    lemma_stays_killed(mem, l, id);
    lemma_block_live(kn, mem, l, s, id);
    crate::ef_ours::lemma_lasting_free(kn, s, t, fr_p(d, s), fr_n(d, s), fr_a(d, s));
    t
}

} // verus!
