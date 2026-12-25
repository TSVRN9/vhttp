//! **What `memcpy` leaves** (docs/x86/calls.md §3): the runtime's routine, entered as a leaf is (`ef_stand::enters_leaf`), against a copy that MIR makes. The pair after its return is as after a
//! leaf's (`ef_left::left`), so `ef_left::thm_left` puts it at the cut there.
#[cfg(verus_keep_ghost)]
use crate::ef_bulk::*;
#[cfg(verus_keep_ghost)]
use crate::ef_copy::lemma_go;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::*;
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::ef_left::*;
#[cfg(verus_keep_ghost)]
use crate::ef_mem::lemma_target;
#[cfg(verus_keep_ghost)]
use crate::ef_older::*;
#[cfg(verus_keep_ghost)]
use crate::ef_piece_heap::tally;
#[cfg(verus_keep_ghost)]
use crate::ef_re::frame_ra;
#[cfg(verus_keep_ghost)]
use crate::ef_realloc::clear;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_sim::{Pt, Side};
#[cfg(verus_keep_ghost)]
use crate::ef_stand::*;
#[cfg(verus_keep_ghost)]
use crate::ef_stir::*;
use crate::ef_val::Vw;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
use crate::eff_abi::{Known, Lie};
use crate::mem::MemFn;
#[cfg(verus_keep_ghost)]
use crate::mem::{mem_code, mem_post, mem_pre};
#[cfg(verus_keep_ghost)]
use crate::rt_more::{leads, lemma_leads_goes};
use crate::state::{Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::state::{mapped, state_ok, wrap, writable};
#[cfg(verus_keep_ghost)]
use crate::mem_img::holds;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{load, put_bytes, store, target};
use ctmir::sem_eff::{Mem, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::Cfg;
use vstd::prelude::*;

verus! {

/// MIR copies `n` bytes from `p` to `q`, which gives `m2`, and cuts no pointer.
pub open spec fn makes(mem: Mem, p: PV, q: PV, n: nat, al: nat, m2: Mem) -> bool {
    if n == 0 { m2 == mem } else { load(false, mem, p, n, al) matches Ok(bs) && !torn(bs, p, q) && store(false, mem, q, bs, al) == Ok::<Mem, ctmir::sem_eff::Er>(m2) }
}

/// The routine's registers are the machine's words for the two pointers and the length. Of no bytes the pointers may be any.
pub open spec fn told(we: We, v: Vw, s: MState, p: PV, q: PV, n: nat) -> bool {
    s.gpr[2] == n && (n > 0 ==> ptr_rep(we.kn, v.mem, v.l, p, s.gpr[6] as nat) && ptr_rep(we.kn, v.mem, v.l, q, s.gpr[7] as nat))
}

/// Everything that is known at the routine's entry.
pub open spec fn poised(w: Side, we: We, f: MemFn, b: Bk, v: Vw, pm: Pt, p: PV, q: PV, n: nat, al: nat, m2: Mem) -> bool {
    &&& enters_leaf(we, w, 0, b, v, pm) && we.heap && we.base == 0 && (f is Memcpy || f is Memmove) && holds(we.img, pm.s.rip, mem_code(f))
    &&& makes(v.mem, p, q, n, al, m2) && told(we, v, pm.s, p, q, n)
}

/// No byte of a seen object is of the return address.
proof fn lemma_not_ra(kn: Known, mem: Mem, l: Lie, s: MState, id: nat, x: int)
    requires mem_rep(kn, mem, l, s), seen(mem, l, id), clear(kn, mem, l, s, frame_ra(s.gpr[4], 0)), (l.at)(id)->Some_0 <= x < (l.at)(id)->Some_0 + mem.objs[id as int].size,
    ensures !(s.gpr[4] <= x < s.gpr[4] + 8),
{
    hide(mem_rep);
    lemma_extent(kn, mem, l, s, id);
    if s.gpr[4] <= x < s.gpr[4] + 8 { assert(frame_ra(s.gpr[4], 0)(x)); assert(within(extent(mem, l, id), x)); }
}

/// **The routine may run.**
#[verifier::spinoff_prover]
proof fn lemma_pre(w: Side, we: We, f: MemFn, b: Bk, v: Vw, pm: Pt, p: PV, q: PV, n: nat, al: nat, m2: Mem)
    requires poised(w, we, f, b, v, pm, p, q, n, al, m2),
    ensures mem_pre(f, pm.s),
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(obj_rep);
    hide(crate::elf::loaded);
    hide(clear);
    let (s, r) = (pm.s, pm.s.gpr[4]);
    assert(mapped(s, r, 8)) by { assert forall|k: int| 0 <= k < 8 implies s.mem.dom().contains(#[trigger] wrap(r + k)) by { let x = wrap(r + k); assert(x == r + k); assert(s.mem.dom().contains(x)); } }
    if n > 0 {
        lemma_target(we.kn, v.mem, v.l, s, p, n, s.gpr[6] as nat);
        lemma_target(we.kn, v.mem, v.l, s, q, n, s.gpr[7] as nat);
        let (id, off) = target(v.mem, q, n)->Some_0;
        let a = (v.l.at)(id)->Some_0;
        assert(seen(v.mem, v.l, id));
        assert forall|k: int| 0 <= k < 8 implies !crate::mem::within(#[trigger] wrap(r + k) as int, s.gpr[7], n as u64) by {
            let x = wrap(r + k);
            assert(x == r + k);
            if crate::mem::within(x as int, s.gpr[7], n as u64) { lemma_not_ra(we.kn, v.mem, v.l, s, id, x as int); }
        }
    }
}

/// What it wrote, as `ef_bulk` says it.
proof fn lemma_copied(f: MemFn, s: MState, t: MState, n: nat)
    requires f is Memcpy || f is Memmove, mem_post(f, s, t), s.gpr[2] == n, n > 0 ==> s.gpr[6] + n <= u64::MAX,
    ensures copied(s, t, s.gpr[6] as nat, s.gpr[7] as nat, n),
{
    hide(crate::abi::sysv_ret);
}

/// The memory after it.
#[verifier::spinoff_prover]
proof fn lemma_after(w: Side, we: We, f: MemFn, b: Bk, v: Vw, pm: Pt, p: PV, q: PV, n: nat, al: nat, m2: Mem, t: MState)
    requires poised(w, we, f, b, v, pm, p, q, n, al, m2), mem_post(f, pm.s, t),
    ensures mem_rep(we.kn, m2, v.l, t), whole_objs(m2), ptrs_kept(we.kn, v.mem, v.l, m2, v.l), t.wr == pm.s.wr, t.mem.dom() == pm.s.mem.dom(), m2 == v.mem ==> t.mem == pm.s.mem,
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(obj_rep);
    hide(crate::elf::loaded);
    hide(clear);
    hide(crate::abi::sysv_ret);
    let s = pm.s;
    if n == 0 {
        assert(t.mem =~= s.mem);
        crate::ef_sys::lemma_more(we.kn, v.mem, v.l, s, t);
    } else {
        lemma_target(we.kn, v.mem, v.l, s, p, n, s.gpr[6] as nat);
        lemma_copied(f, s, t, n);
        thm_copied(we.kn, v.mem, v.l, s, t, p, q, n, al, al, s.gpr[6] as nat, s.gpr[7] as nat);
        let (id, off) = target(v.mem, q, n)->Some_0;
        lemma_older_put(v.mem, id, off, load(false, v.mem, p, n, al)->Ok_0);
    }
}

/// A byte in the object that takes the copy.
#[verifier::spinoff_prover]
proof fn lemma_in_dst(we: We, v: Vw, s: MState, q: PV, n: nat, x: u64)
    requires
        mem_rep(we.kn, v.mem, v.l, s), v.l.heap, n > 0, ptr_rep(we.kn, v.mem, v.l, q, s.gpr[7] as nat), target(v.mem, q, n) matches Some((id, _)) && v.mem.objs[id as int].wr,
        s.gpr[7] <= x < s.gpr[7] + n,
    ensures s.wr.contains(x), !crate::alloc_rep::own(s, we.kn.recs, x as int), writables(v.mem, v.l)(x as int),
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(obj_rep);
    hide(crate::alloc_rep::own);
    lemma_target(we.kn, v.mem, v.l, s, q, n, s.gpr[7] as nat);
    let (id, off) = target(v.mem, q, n)->Some_0;
    assert(seen(v.mem, v.l, id));
    lemma_extent(we.kn, v.mem, v.l, s, id);
    let k = x - s.gpr[7];
    assert(wrap(s.gpr[7] + k) == x);
    assert(s.wr.contains(wrap(s.gpr[7] + k)));
    lemma_seen_tight(we.kn, v.mem, v.l, s, id, x as int);
}

/// Only what may be written was.
proof fn lemma_stirs(w: Side, we: We, f: MemFn, b: Bk, v: Vw, pm: Pt, p: PV, q: PV, n: nat, al: nat, m2: Mem, t: MState)
    requires poised(w, we, f, b, v, pm, p, q, n, al, m2), mem_post(f, pm.s, t),
    ensures stirs(we.kn.recs, true, may_stir(pm.s.gpr[4], 0, v.mem, v.l), pm.s, t),
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(crate::elf::loaded);
    hide(clear);
    hide(crate::abi::sysv_ret);
    hide(crate::alloc_rep::own);
    hide(writables);
    let (s, d) = (pm.s, may_stir(pm.s.gpr[4], 0, v.mem, v.l));
    assert(crate::alloc_rep::heap_ok(s, we.kn.recs)) by { reveal(mem_rep); }
    assert forall|x: u64| s.mem.dom().contains(x) && #[trigger] t.mem[x] != s.mem[x] implies s.wr.contains(x) && !crate::alloc_rep::own(s, we.kn.recs, x as int) && d(x as int) by {
        assert(crate::mem::within(x as int, s.gpr[7], s.gpr[2]));
        lemma_in_dst(we, v, s, q, n, x);
    }
    lemma_stir_wrote(we.kn.recs, d, s, t);
}

/// MIR's objects are where they were.
#[verifier::spinoff_prover]
proof fn lemma_stays(w: Side, we: We, f: MemFn, b: Bk, v: Vw, pm: Pt, p: PV, q: PV, n: nat, al: nat, m2: Mem)
    requires poised(w, we, f, b, v, pm, p, q, n, al, m2),
    ensures stays(v.mem, v.l, m2, v.l), m2.objs.len() == v.mem.objs.len(), m2.maps.len() == v.mem.maps.len(),
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(obj_rep);
    hide(crate::elf::loaded);
    hide(clear);
    if n == 0 { lemma_older_refl(v.mem); } else {
        lemma_target(we.kn, v.mem, v.l, pm.s, q, n, pm.s.gpr[7] as nat);
        let (id, off) = target(v.mem, q, n)->Some_0;
        lemma_older_put(v.mem, id, off, load(false, v.mem, p, n, al)->Ok_0);
    }
}

/// The pair after both.
pub open spec fn past(pm: Pt, m2: Mem, t: MState) -> Pt { Pt { c: Cfg { mem: m2, ..pm.c }, s: t, ..pm } }

/// **`memcpy` ran, and MIR's copy is made.**
pub proof fn thm_moved(w: Side, we: We, f: MemFn, b: Bk, v: Vw, pm: Pt, p: PV, q: PV, n: nat, al: nat, m2: Mem) -> (r: (MState, nat, Seq<Leak>))
    requires poised(w, we, f, b, v, pm, p, q, n, al, m2),
    ensures leads(w.z, pm.s, pm.k, r.0, r.2, seq![], r.1), r.1 >= 1, left(we, 0, v.l, pm, v.l, past(pm, m2, r.0)),
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(crate::elf::loaded);
    hide(clear);
    hide(mem_pre);
    hide(mem_code);
    hide(holds);
    hide(stays);
    hide(whole_objs);
    hide(makes);
    lemma_pre(w, we, f, b, v, pm, p, q, n, al, m2);
    let (k, t, tr) = lemma_go(we.img, w.z, pm.s, f);
    lemma_leads_goes(w.z, w.z, pm.s, pm.k, t, tr, k);
    lemma_after(w, we, f, b, v, pm, p, q, n, al, m2, t);
    lemma_stirs(w, we, f, b, v, pm, p, q, n, al, m2, t);
    lemma_stays(w, we, f, b, v, pm, p, q, n, al, m2);
    reveal(left);
    (t, k, tr)
}

} // verus!
