//! **A piece on terms** (docs/x86/calls.md §2.3): the machine's symbolic state (`tv_sym::MS`) and MIR's (`ef_state::SSt`) over one arena and one valuation, and
//! what `ef_go::goal` is for all pairs that they describe, `seg`. Its rules go backwards, as `ef_go`'s: `seg` of a node follows from `seg` of the nodes that a step of the
//! machine (`tv_glue::steps`) or a step of MIR (`mir_goes`) leads to. Nothing here runs: a checker walks forwards and has the rules applied as it comes back.
#[cfg(verus_keep_ghost)]
use crate::ef_place::owned;
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::ef_begin::MOST;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::{laid, locs_of};
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{extent, frozen, seen, within};
use crate::eff_abi::{Known, Lie};
#[cfg(verus_keep_ghost)]
use crate::ef_mem::private;
#[cfg(verus_keep_ghost)]
use crate::ef_past::all_past;
#[cfg(verus_keep_ghost)]
use crate::mem_run::goes;
use crate::mem_run::Fix;
#[cfg(verus_keep_ghost)]
use crate::rt_more::{lemma_leads_goes, same_run};
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::{lemma_facts_ext, lemma_mrel_ext, lemma_ms_ext};
use crate::tv_glue::Gl;
#[cfg(verus_keep_ghost)]
use crate::tv_glue::{lemma_view, ms_view, put, steps};
#[cfg(verus_keep_ghost)]
use crate::tv_mem::{lemma_lmem_ext, lmem};
use crate::tv_step::Go;
#[cfg(verus_keep_ghost)]
use crate::tv_step::stepped;
use crate::tv_sym::*;
use crate::tv_term::*;
use ctmir::sem_eff::{Cfg, EFr, EOut, Er, Io, Mem, Obj, Pl, St, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::target;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::step;
#[cfg(verus_keep_ghost)]
use crate::ef_bare::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::has_prov;
use vstd::prelude::*;

verus! {

/// What stays the same through a piece: the machine's activation (its code `z`, its frame `lay`, the state `s0` it was entered in), the valuation, the number of the
/// next system call, MIR's activations below, the exchanges, the image's constants, and how many objects MIR began with. `mem0`, `l0`: MIR's memory at the cut and
/// where the machine had it; `rest`: the private objects of the activations below. The machine's activation was called when there were `since` objects; `lent`: the bytes of the
/// result area that it was given, where it may have objects that others see only if `sees`; `back`: where its result goes, and to which block MIR returns.
pub struct Bk {
    pub z: Fix, pub lay: Layout, pub q: Rho, pub s0: MState, pub k: nat, pub low: Seq<EFr>, pub io: Io, pub kn: Known, pub f: nat, pub mem0: Mem, pub l0: Lie, pub rest: ISet<nat>,
    pub since: nat, pub lent: ISet<u64>, pub sees: bool, pub back: (Option<Pl>, Option<nat>),
    pub floor: u64,
}

pub open spec fn cx_of(b: Bk, v: Vw) -> Cx { Cx { v, s0: b.s0, low: b.low, io: b.io } }

/// Byte `x` is one of the seen object `k`.
pub open spec fn on_obj(mem: Mem, l: Lie, k: nat, x: u64) -> bool { seen(mem, l, k) && within(((l.at)(k)->Some_0 as int, mem.objs[k as int].size as int), x as int) }

/// Byte `x` is one of a copy of the read-only global `k`.
pub open spec fn on_copy(kn: Known, mem: Mem, k: nat, a: nat, x: u64) -> bool { frozen(mem, k) && kn.copy.contains((k, a)) && within((a as int, mem.objs[k as int].size as int), x as int) }

/// Byte `x` is mapped, and off the stack below the activation and its own frame. Such a byte stays so as long as the activation, whatever MIR does with the object there: a machine may read it
/// before MIR does, and beside what MIR reads.
pub open spec fn free(b: Bk, x: u64) -> bool { b.s0.mem.dom().contains(x) && crate::eff_abi::full(b.s0.mem.dom(), x) && !(b.floor <= x < b.lay.rsp) }

/// Byte `x` is in the area lent for the result, and the function has no object there (`Fun::sees`): no object has it at all.
pub open spec fn hid(b: Bk, x: u64) -> bool { !b.sees && b.lent.contains(x) }

/// The run may read the bytes of every seen object, and write those of one that may be written; they are the living ones (`Rho::lv`). One that lies in the area lent for the result is this activation's own.
pub open spec fn reach(b: Bk, v: Vw) -> bool {
    &&& forall|k: nat, x: u64| #[trigger] on_obj(v.mem, v.l, k, x) ==> b.q.may.contains((x, false)) && b.q.lv.contains(x) && (v.mem.objs[k as int].wr ==> b.q.may.contains((x, true))) && (b.lent.contains(x) ==> k >= b.since && b.sees)
    &&& forall|k: nat, a: nat, x: u64| #[trigger] on_copy(v.kn, v.mem, k, a, x) ==> b.q.may.contains((x, false)) && b.q.lv.contains(x) && !b.lent.contains(x)
}

/// Object `u` is what is left of `o`: only its bytes and its life may have changed, and if it lives and the machine had a place for it, that is still its place.
pub open spec fn same_place(o: Obj, a: Option<nat>, u: Obj, c: Option<nat>) -> bool {
    u.addr == o.addr && u.size == o.size && u.align == o.align && u.kind == o.kind && u.wr == o.wr && (u.live ==> o.live && (a is Some ==> c == a))
}

/// The locals of the activations below live on.
#[verifier::opaque]
pub open spec fn lows_live(low: Seq<EFr>, m0: Mem, m: Mem) -> bool {
    forall|i: int, n: int| 0 <= i < low.len() && 0 <= n < low[i].locs.len() && (#[trigger] low[i].locs[n]) < m0.objs.len() && m0.objs[low[i].locs[n] as int].kind is Stack && m0.objs[low[i].locs[n] as int].live ==> m.objs[low[i].locs[n] as int].live
}

/// So they do where nothing dies but locals of the last activation.
pub proof fn lemma_lows(low: Seq<EFr>, stk: Seq<EFr>, m: Mem, m2: Mem)
    requires
        crate::ef_frame::once(crate::ef_frame::locs_of(stk)), low.len() < stk.len(), stk.take(low.len() as int) == low,
        forall|k: nat| k < m.objs.len() && m.objs[k as int].live && !stk.last().locs.contains(k) ==> (#[trigger] m2.objs[k as int]).live,
    ensures lows_live(low, m, m2),
{
    reveal(lows_live);
    assert forall|i: int, n: int| 0 <= i < low.len() && 0 <= n < low[i].locs.len() && (#[trigger] low[i].locs[n]) < m.objs.len() && m.objs[low[i].locs[n] as int].kind is Stack && m.objs[low[i].locs[n] as int].live implies m2.objs[low[i].locs[n] as int].live by {
        let (id, z) = (low[i].locs[n], stk.len() - 1);
        assert(stk.take(low.len() as int)[i] == stk[i]);
        if stk.last().locs.contains(id) {
            let k = choose|k: int| 0 <= k < stk.last().locs.len() && stk.last().locs[k] == id;
            crate::ef_frame::lemma_locals_two(stk, i, n, z, k);
        }
    }
}

/// Or where nothing dies.
pub proof fn lemma_lows_same(low: Seq<EFr>, m: Mem, m2: Mem)
    requires forall|k: nat| k < m.objs.len() && m.objs[k as int].kind is Stack && m.objs[k as int].live ==> (#[trigger] m2.objs[k as int]).live,
    ensures lows_live(low, m, m2),
{
    reveal(lows_live);
}

pub proof fn lemma_lows_trans(low: Seq<EFr>, m0: Mem, m: Mem, m2: Mem)
    requires lows_live(low, m0, m), lows_live(low, m, m2), m0.objs.len() <= m.objs.len(), forall|k: nat| k < m0.objs.len() ==> (#[trigger] m.objs[k as int]).kind == m0.objs[k as int].kind,
    ensures lows_live(low, m0, m2),
{
    reveal(lows_live);
}

/// Byte `x` is of a mapping that the program made.
pub open spec fn in_maps(maps: Seq<(nat, nat)>, x: int) -> bool { exists|k: int| 0 <= k < maps.len() && !ctmir::sem_eff_sys::is_err((#[trigger] maps[k]).1) && maps[k].1 <= x < maps[k].1 + ctmir::sem_eff_sys::page_up(maps[k].0) }

/// What was mapped since was not there before.
pub open spec fn later(old: Seq<(nat, nat)>, new: Seq<(nat, nat)>, dom: Set<u64>) -> bool { forall|x: u64| #[trigger] in_maps(new, x as int) ==> in_maps(old, x as int) || !dom.contains(x) }

/// What the piece leaves to the activations below: every object of the cut is where it was, and theirs that are private are as they were. Objects that become seen, and
/// the private ones of this activation, are its own; the latter are locals.
pub open spec fn calm(b: Bk, v: Vw) -> bool {
    &&& b.mem0.objs.len() <= v.mem.objs.len() && v.l.heap == b.l0.heap && (b.l0.heap || later(b.mem0.maps, v.mem.maps, b.s0.mem.dom())) && lows_live(b.low, b.mem0, v.mem)
    &&& forall|k: nat| k < b.mem0.objs.len() ==> same_place(#[trigger] b.mem0.objs[k as int], (b.l0.at)(k), v.mem.objs[k as int], (v.l.at)(k))
    &&& forall|k: nat| #[trigger] b.rest.contains(k) ==> k < b.mem0.objs.len() && v.mem.objs[k as int] == b.mem0.objs[k as int] && private(v.mem, v.l, k) && !v.ob.contains(k)
    &&& owned(v) && b.since <= b.mem0.objs.len() && forall|i: int| 0 <= i < v.ob.len() ==> #[trigger] v.ob[i] >= b.since
    &&& forall|k: nat| #[trigger] seen(v.mem, v.l, k) ==> (k >= b.since && v.mem.objs[k as int].wr) || seen(b.mem0, b.l0, k)
}

/// The choices are those made for the objects and mappings that there are, and the objects lie where the counting puts them.
pub open spec fn settled(f: nat, v: Vw, ch: Ch, c: Cfg) -> bool { ch.ob.len() == c.mem.objs.len() && ch.mp.len() == c.mem.maps.len() && laid(c.mem, v.l, f, locs_of(c.stk)) }

/// The `pc` of a machine that has returned: it is at the return address of the piece's activation, wherever that is (a tail jump leads there, `ef_out`).
pub const OUT: u64 = 0xffff_ffff_ffff_ffff;

pub open spec fn pc_is(lay: crate::abi::Layout, pc: u64, s: MState) -> bool { if pc == OUT { s.rip == lay.ret } else { at_pc(lay, pc, s) } }

/// The address that a callee returns to when its caller goes on at `pc`: after a tail jump the caller's own return address.
pub open spec fn ret_to(lay: crate::abi::Layout, pc: u64) -> u64 { if pc == OUT { lay.ret } else { wrap(lay.base + pc) } }

/// The machine is in the state `m`.
pub open spec fn mac_ok(w: Side, g: Gl, ns: Seq<Node>, m: MS, b: Bk, p: Pt) -> bool {
    same_run(w.z, b.z) && put(g, b.q, b.z, b.lay, b.s0) && mrel(ns, b.q, b.lay, b.s0, m, p.s) && pc_is(b.lay, m.pc, p.s) && p.k == b.k
}

/// Where the machine is at a cut, `pinned` holds.
pub proof fn lemma_pinned(w: Side, g: Gl, ns: Seq<Node>, m: MS, b: Bk, p: Pt)
    requires mac_ok(w, g, ns, m, b, p), no_x(b.q.gs),
    ensures pinned(b),
{
    reveal(pinned);
}

/// MIR's writes to seen objects were to bytes that the machine has, and to none of the allocator's own.
pub open spec fn kept(ns: Seq<Node>, st: SSt, b: Bk) -> bool {
    &&& lmem(ns, b.q, st.log@).dom() == b.s0.mem.dom()
    &&& b.l0.heap ==> forall|x: u64| #[trigger] crate::alloc_rep::own(b.s0, b.kn.recs, x as int) ==> lmem(ns, b.q, st.log@)[x] == b.s0.mem[x]
}

/// The numbers settled for reads (`Ch::nu`) were settled in memories that there were, and those for the present one are the machine's bytes from the place read to the end of
/// the object: of a seen one, or of any copy of a read-only global. `told_own` is for the private ones.
pub open spec fn told(v: Vw, nu: Map<(Mem, PV), Seq<u8>>, mm: Map<u64, u8>) -> bool {
    &&& all_past(nu, v.mem) && twins(v.kn, v.mem, mm)
    &&& forall|p: PV| #[trigger] nu.contains_key((v.mem, p)) ==> (target(v.mem, p, 0) matches Some((id, d)) && shows_at(v, id, d, nu[(v.mem, p)], mm))
}

/// `h` is what `mm` has from `a` on, where byte `d` of `o` lies, as far as bytes of pointers are there: for no other does a read take a number.
pub open spec fn shown(o: Obj, d: nat, h: Seq<u8>, mm: Map<u64, u8>, a: int) -> bool {
    forall|i: int| 0 <= i < o.size - d && d + i < o.bytes.len() && has_prov(o.bytes[d + i]) ==> #[trigger] h[i] == mm[wrap(a + i)]
}

/// `h` is what the machine has from byte `d` of object `id` on, if it has the object.
pub open spec fn shows_at(v: Vw, id: nat, d: nat, h: Seq<u8>, mm: Map<u64, u8>) -> bool {
    let o = v.mem.objs[id as int];
    &&& seen(v.mem, v.l, id) ==> shown(o, d, h, mm, (v.l.at)(id)->Some_0 as int + d)
    &&& forall|a: nat| #[trigger] v.kn.copy.contains((id, a)) ==> shown(o, d, h, mm, a as int + d)
}

/// All copies of a read-only global have the same bytes. A read may take the provenance of a pointer in one, and MIR has one number for it, whichever copy the machine reads.
pub open spec fn twins(kn: Known, mem: Mem, mm: Map<u64, u8>) -> bool {
    forall|k: nat, a: nat, b: nat, i: int| #![trigger kn.copy.contains((k, a)), kn.copy.contains((k, b)), wrap(a + i)]
        kn.copy.contains((k, a)) && kn.copy.contains((k, b)) && k < mem.objs.len() && 0 <= i < mem.objs[k as int].size ==> mm[wrap(a + i)] == mm[wrap(b + i)]
}

/// The numbers settled for the present memory at a private object are those of its words.
#[verifier::opaque]
pub open spec fn told_own(v: Vw, nu: Map<(Mem, PV), Seq<u8>>, ns: Seq<Node>, q: Rho, obs: Seq<Ob>) -> bool {
    forall|p: PV, i: int| #![trigger nu.contains_key((v.mem, p)), v.ob[i]] nu.contains_key((v.mem, p)) && 0 <= i < obs.len() && obs[i].live
        ==> (target(v.mem, p, 0) matches Some((id, d)) ==> (id == v.ob[i] ==> tells(ns, q, obs[i].cs@, mask(v.mem.objs[id as int].bytes, nu[(v.mem, p)], d, spots_of(q, obs)), 0)))
}



/// The bytes that the machine's code may read and write are those that its caller lets it: `tv_sym::pin`, which a term for a load asks for.
#[verifier::opaque]
pub open spec fn pinned(b: Bk) -> bool { pin(b.q, b.lay, b.s0) && no_x(b.q.gs) }

/// MIR is in the state `st`.
pub open spec fn mir_ok(ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt) -> bool {
    pinned(b) && kept(ns, st, b) && told(v, p.ch.nu, lmem(ns, b.q, st.log@)) && told_own(v, p.ch.nu, ns, b.q, st.obs@) && st_ok(cx_of(b, v), ns, b.q, st, p.c) && v.kn == b.kn && calm(b, v) && reach(b, v) && settled(b.f, v, p.ch, p.c)
        && b.low.len() < p.c.stk.len() && (p.c.stk[b.low.len() as int].dest, p.c.stk[b.low.len() as int].next) == b.back
}

/// **From every pair that `facts`, `m` and `st` describe, in a piece of which `hy` holds, the runs come to a related pair or to a common end.** `hy` is what is known of
/// how the piece began; no step changes it.
#[verifier::opaque]
pub open spec fn seg(w: Side, inv: spec_fn(Pt) -> bool, hy: spec_fn(Bk) -> bool, g: Gl, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, go: Went) -> bool {
    forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, ns, m, b, p) && #[trigger] mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, facts) && hy(b) ==> goal(w, inv, p, go)
}

// ---- a larger arena ----

/// The symbolic MIR state keeps its meaning.
#[verifier::spinoff_prover]
pub proof fn lemma_st_ext(a: Arena, b: Arena, x: crate::ef_state::Cx, q: Rho, st: SSt, c: Cfg)
    requires ext(a, b), st_in(a.ns@, st),
    ensures st_in(b.ns@, st), st_ok(x, b.ns@, q, st, c) == st_ok(x, a.ns@, q, st, c), lmem(b.ns@, q, st.log@) == lmem(a.ns@, q, st.log@),
{
    lemma_lmem_ext(a, b, q, st.log@);
    assert forall|i: int| 0 <= i < st.frs@.len() implies fr_in(b.ns@, #[trigger] st.frs@[i]) by { lemma_fr_ext(a, b, x.v, q, st.frs@[i], arbitrary()); }
    assert forall|i: int, f: EFr| 0 <= i < st.frs@.len() implies fr_ok(x.v, b.ns@, q, #[trigger] st.frs@[i], f) == #[trigger] fr_ok(x.v, a.ns@, q, st.frs@[i], f) by { lemma_fr_ext(a, b, x.v, q, st.frs@[i], f); }
    assert forall|i: int| 0 <= i < st.obs@.len() implies cks_in(b.ns@, (#[trigger] st.obs@[i]).cs@) by { lemma_cks_ext(a, b, x.v, q, st.obs@[i].cs@, seq![]); }
    assert forall|i: int, bs: Seq<ctmir::sem_eff::AB>| 0 <= i < st.obs@.len() implies cks_ok(x.v, b.ns@, q, (#[trigger] st.obs@[i]).cs@, bs) == #[trigger] cks_ok(x.v, a.ns@, q, st.obs@[i].cs@, bs) by {
        lemma_cks_ext(a, b, x.v, q, st.obs@[i].cs@, bs);
    }
    if st_ok(x, a.ns@, q, st, c) {
        assert forall|i: int| 0 <= i < st.frs@.len() implies fr_ok(x.v, b.ns@, q, #[trigger] st.frs@[i], c.stk[x.low.len() + i]) by { assert(fr_ok(x.v, a.ns@, q, st.frs@[i], c.stk[x.low.len() + i])); }
        assert(obs_ok(x.v, b.ns@, q, st.obs@));
    }
    if st_ok(x, b.ns@, q, st, c) {
        assert forall|i: int| 0 <= i < st.frs@.len() implies fr_ok(x.v, a.ns@, q, #[trigger] st.frs@[i], c.stk[x.low.len() + i]) by { assert(fr_ok(x.v, b.ns@, q, st.frs@[i], c.stk[x.low.len() + i])); }
        assert(obs_ok(x.v, a.ns@, q, st.obs@));
    }
}

pub proof fn lemma_pk_ext(a: Arena, b: Arena, v: Vw, q: Rho, k: PK, p: ctmir::sem_eff::PV)
    requires ext(a, b), pk_in(a.ns@, k),
    ensures pk_in(b.ns@, k), pk_ok(v, b.ns@, q, k, p) == pk_ok(v, a.ns@, q, k, p),
{
    match k { PK::Word(t) => lemma_ext_val(a, b, q, t), PK::Own { off, .. } => lemma_ext_val(a, b, q, off) }
}

pub proof fn lemma_fr_ext(a: Arena, b: Arena, v: Vw, q: Rho, s: SFr, f: EFr)
    requires ext(a, b), fr_in(a.ns@, s),
    ensures fr_in(b.ns@, s), fr_ok(v, b.ns@, q, s, f) == fr_ok(v, a.ns@, q, s, f),
{
    assert forall|i: int| 0 <= i < s.locs@.len() implies ((#[trigger] s.locs@[i]) matches LK::Pub(t, _, _) ==> t < b.ns@.len() && val(b.ns@, q, t) == val(a.ns@, q, t)) by {
        if let LK::Pub(t, _, _) = s.locs@[i] { lemma_ext_val(a, b, q, t); }
    }
    assert forall|i: int, id: nat| 0 <= i < s.locs@.len() implies loc_ok(v, b.ns@, q, #[trigger] s.locs@[i], id) == #[trigger] loc_ok(v, a.ns@, q, s.locs@[i], id) by {
        if let LK::Pub(t, _, _) = s.locs@[i] { lemma_ext_val(a, b, q, t); }
    }
    if let Some(d) = s.dest {
        assert(pl_in(a.ns@, d));
        if let Some(p) = f.dest {
            lemma_pk_ext(a, b, v, q, d.p, p.p);
            if let (Some(e), Some(pe)) = (d.meta, p.meta) { lemma_pk_ext(a, b, v, q, e, pe); }
        }
        lemma_pk_ext(a, b, v, q, d.p, arbitrary());
        if let Some(e) = d.meta { lemma_pk_ext(a, b, v, q, e, arbitrary()); }
    }
    if s.locs@.len() == f.locs.len() {
        assert((forall|i: int| 0 <= i < f.locs.len() ==> loc_ok(v, b.ns@, q, #[trigger] s.locs@[i], f.locs[i])) == (forall|i: int| 0 <= i < f.locs.len() ==> loc_ok(v, a.ns@, q, #[trigger] s.locs@[i], f.locs[i]))) by {
            if forall|i: int| 0 <= i < f.locs.len() ==> loc_ok(v, b.ns@, q, #[trigger] s.locs@[i], f.locs[i]) {
                assert forall|i: int| 0 <= i < f.locs.len() implies loc_ok(v, a.ns@, q, #[trigger] s.locs@[i], f.locs[i]) by { assert(loc_ok(v, b.ns@, q, s.locs@[i], f.locs[i])); }
            }
            if forall|i: int| 0 <= i < f.locs.len() ==> loc_ok(v, a.ns@, q, #[trigger] s.locs@[i], f.locs[i]) {
                assert forall|i: int| 0 <= i < f.locs.len() implies loc_ok(v, b.ns@, q, #[trigger] s.locs@[i], f.locs[i]) by { assert(loc_ok(v, a.ns@, q, s.locs@[i], f.locs[i])); }
            }
        }
    }
}

/// Both states in a larger arena.
#[verifier::spinoff_prover]
pub proof fn lemma_mac_ext(w: Side, g: Gl, a0: Arena, a1: Arena, m: MS, b: Bk, p: Pt)
    requires ext(a0, a1), ms_in(a0.ns@, g.stk, m), mac_ok(w, g, a0.ns@, m, b, p),
    ensures mac_ok(w, g, a1.ns@, m, b, p),
{
    lemma_mrel_ext(a0, a1, g.stk, m, b.q, b.lay, b.s0, p.s);
}

#[verifier::spinoff_prover]
pub proof fn lemma_mir_ext(a0: Arena, a1: Arena, st: SSt, b: Bk, v: Vw, p: Pt)
    requires ext(a0, a1), st_in(a0.ns@, st), mir_ok(a0.ns@, st, b, v, p),
    ensures mir_ok(a1.ns@, st, b, v, p),
{
    lemma_st_ext(a0, a1, cx_of(b, v), b.q, st, p.c);
    crate::ef_told::lemma_own_ext(a0, a1, v, p.ch.nu, b.q, st.obs@);
}

// ---- the machine goes on ----

/// **A step of the machine.** `m2` with `f2`, or `m3` with `f3`, is where the run goes on after it (both the same if it does not branch).
#[verifier::spinoff_prover]
pub proof fn thm_seg_mach(
    w: Side, inv: spec_fn(Pt) -> bool, hy: spec_fn(Bk) -> bool, g: Gl, a0: Arena, a1: Arena, f0: Seq<Fact>, m0: MS, st: SSt, m1: MS, go: Go, ls: Seq<SL>, m2: MS, f2: Seq<Fact>, m3: MS, f3: Seq<Fact>, h: Went,
)
    requires
        ext(a0, a1), facts_in(a0.ns@, f0), st_in(a0.ns@, st), steps(g, f0, a0.ns@, m0, a1.ns@, m1, go, ls), !(go is Ret), ms_view(m1, m2), ms_view(m1, m3), m0.pc != OUT, m2.pc != OUT, m3.pc != OUT,
        go is On ==> m2.pc == m1.pc && f2 == f0,
        go matches Go::Br { c, t, f } ==> forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, f0) && val(a1.ns@, q, c) <= 1 ==>
            (m2.pc == (if val(a1.ns@, q, c) == 1 { t } else { f }) && facts_ok(a1.ns@, q, f2))
            || (m3.pc == (if val(a1.ns@, q, c) == 1 { t } else { f }) && facts_ok(a1.ns@, q, f3)),
        seg(w, inv, hy, g, a1.ns@, f2, m2, st, Went { mach: true, ..h }), seg(w, inv, hy, g, a1.ns@, f3, m3, st, Went { mach: true, ..h }),
    ensures seg(w, inv, hy, g, a0.ns@, f0, m0, st, h),
{
    lemma_facts_ext(a0, a1, f0);
    lemma_view(a1.ns@, g.stk, m1, m2);
    lemma_view(a1.ns@, g.stk, m1, m3);
    reveal(seg);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, a0.ns@, m0, b, p) && #[trigger] mir_ok(a0.ns@, st, b, v, p) && facts_ok(a0.ns@, b.q, f0) && hy(b) implies goal(w, inv, p, h) by {
        assert(msim(a0.ns@, b.q, b.lay, b.s0, m0, p.s));
        reveal(steps);
        let s2 = choose|s2: MState| #[trigger] stepped(a1.ns@, b.q, b.lay, b.s0, m1, go, s2) && goes(b.z, p.s, s2, sl_vals(a1.ns@, b.q, ls), 1);
        let p2 = Pt { s: s2, ..p };
        lemma_st_ext(a0, a1, cx_of(b, v), b.q, st, p.c);
        crate::ef_told::lemma_own_ext(a0, a1, v, p.ch.nu, b.q, st.obs@);
        assert(mir_ok(a1.ns@, st, b, v, p2));
        assert(facts_ok(a1.ns@, b.q, f0));
        lemma_leads_goes(w.z, b.z, p.s, p.k, s2, sl_vals(a1.ns@, b.q, ls), 1);
        if go is On || (at_pc(b.lay, m2.pc, s2) && facts_ok(a1.ns@, b.q, f2)) {
            assert(mrel(a1.ns@, b.q, b.lay, b.s0, m2, s2) == mrel(a1.ns@, b.q, b.lay, b.s0, m1, s2));
            assert(mac_ok(w, g, a1.ns@, m2, b, p2));
        } else {
            assert(mrel(a1.ns@, b.q, b.lay, b.s0, m3, s2) == mrel(a1.ns@, b.q, b.lay, b.s0, m1, s2));
            assert(mac_ok(w, g, a1.ns@, m3, b, p2));
        }
        lemma_mach_step(w, inv, p, s2, sl_vals(a1.ns@, b.q, ls), 1, h);
    }
}

// ---- MIR goes on ----

/// A way that MIR may take: what then holds, and the state.
pub struct Mw { pub facts: Vec<Fact>, pub st: SSt }

/// The step of MIR that `ch1` has the objects for took the way `y`.
pub open spec fn took(w: Side, n1: Seq<Node>, y: Mw, b: Bk, p: Pt, ch1: Ch, c1: Cfg, v1: Vw) -> bool { facts_ok(n1, b.q, y.facts@) && mir_ok(n1, y.st, b, v1, Pt { ch: ch1, c: c1, ..p }) }

pub open spec fn took_at(w: Side, n1: Seq<Node>, ws: Seq<Mw>, j: int, b: Bk, p: Pt, ch1: Ch, c1: Cfg, v1: Vw) -> bool { 0 <= j < ws.len() && took(w, n1, ws[j], b, p, ch1, c1, v1) }

/// The end of the step from `p` under the choices `ch1`: one of the ways, undefined behaviour, or, if `die`, a panic.
pub open spec fn mir_end(w: Side, n1: Seq<Node>, ws: Seq<Mw>, die: bool, b: Bk, p: Pt, ch1: Ch) -> bool {
    ends(w, ch1, p.c, end_of(w, ch1, p.c)) && match end_of(w, ch1, p.c) {
        St::Go(c1) => exists|j: int, v1: Vw| #[trigger] took_at(w, n1, ws, j, b, p, ch1, c1, v1),
        St::Halt(EOut::Stop(r, x)) => x == p.c.io && (r is Ub || (r is Panic && die)),
        _ => false,
    }
}

/// The most locals that MIR's activations of one piece may have, all together.
pub spec const PER: nat = 0x1_0000;

/// The activations below leave MIR's locals of one piece room. (Each activation of the machine takes 16 bytes of its stack, so `MOST` has room for `PER` of each.)
pub open spec fn roomy(b: Bk) -> bool { b.f + locs_of(b.low).len() + PER <= MOST }

/// The image has each constant that it has at all, and MIR has it where `at` says. A pointer in the code is a copy's address there and `at`'s here.
pub open spec fn anchored(kn: Known, mem: Mem, at: spec_fn(nat) -> nat) -> bool { forall|k: nat, a: nat| #[trigger] kn.copy.contains((k, a)) ==> k < mem.objs.len() && mem.objs[k as int].addr == at(k) }

/// The piece goes on among the constants that `w` has.
pub open spec fn knows(w: Side, b: Bk) -> bool { b.kn == w.kn && anchored(w.kn, b.mem0, w.fx.glob) }

/// **What a step of MIR on terms claims** (the files of stages E3 and E4 are to give it): from every configuration that `st` describes where the facts `f0` hold, one step, with
/// its new objects at places of its choice and the numbers of its choice for the pointers' bytes that it reads as such, is undefined, or leads to one of the ways `ws`, or, if `die`, panics.
#[verifier::opaque]
pub open spec fn mir_goes(w: Side, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, ws: Seq<Mw>, die: bool) -> bool {
    forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) && roomy(b) ==> exists|ch1: Ch| ch_le(p.ch, ch1) && #[trigger] mir_end(w, n1, ws, die, b, p, ch1)
}

/// The machine at `m`, in a piece that began as `hy` says, can only report a panic.
#[verifier::opaque]
pub open spec fn dead_end(w: Side, hy: spec_fn(Bk) -> bool, g: Gl, ns: Seq<Node>, facts: Seq<Fact>, m: MS) -> bool {
    forall|b: Bk, p: Pt| #[trigger] mac_ok(w, g, ns, m, b, p) && facts_ok(ns, b.q, facts) && hy(b) ==> dies(w, p.s, p.k)
}

/// Every way of MIR leads on.
#[verifier::opaque]
pub open spec fn segs(w: Side, inv: spec_fn(Pt) -> bool, hy: spec_fn(Bk) -> bool, g: Gl, ns: Seq<Node>, ws: Seq<Mw>, m: MS, h: Went) -> bool {
    forall|j: int| 0 <= j < ws.len() ==> #[trigger] seg_way(w, inv, hy, g, ns, ws, j, m, h)
}

pub open spec fn seg_way(w: Side, inv: spec_fn(Pt) -> bool, hy: spec_fn(Bk) -> bool, g: Gl, ns: Seq<Node>, ws: Seq<Mw>, j: int, m: MS, h: Went) -> bool {
    seg(w, inv, hy, g, ns, ws[j].facts@, m, ws[j].st, Went { mir: true, ..h })
}

/// Along one of the ways.
#[verifier::spinoff_prover]
proof fn lemma_took(w: Side, inv: spec_fn(Pt) -> bool, hy: spec_fn(Bk) -> bool, g: Gl, ns: Seq<Node>, y: Mw, m: MS, h: Went, b: Bk, p: Pt, ch1: Ch, c1: Cfg, v1: Vw)
    requires
        hy(b), took(w, ns, y, b, p, ch1, c1, v1), mac_ok(w, g, ns, m, b, p), p.c.io == b.io, ch_le(p.ch, ch1), ends(w, ch1, p.c, St::Go(c1)),
        seg(w, inv, hy, g, ns, y.facts@, m, y.st, Went { mir: true, ..h }),
    ensures goal(w, inv, p, h),
{
    let p1 = Pt { ch: ch1, c: c1, ..p };
    assert(mac_ok(w, g, ns, m, b, p1));
    assert(mir_ok(ns, y.st, b, v1, p1));
    assert(goal(w, inv, p1, Went { mir: true, ..h })) by { reveal(seg); }
    lemma_mir_step(w, inv, p, ch1, c1, h);
}

/// The step at the choices `ch1`.
#[verifier::spinoff_prover]
pub proof fn lemma_mir_at(w: Side, inv: spec_fn(Pt) -> bool, hy: spec_fn(Bk) -> bool, g: Gl, ns: Seq<Node>, ws: Seq<Mw>, die: bool, m: MS, h: Went, b: Bk, p: Pt, ch1: Ch)
    requires
        hy(b), ch_le(p.ch, ch1), mir_end(w, ns, ws, die, b, p, ch1), mac_ok(w, g, ns, m, b, p), p.c.io == b.io, die ==> dies(w, p.s, p.k),
        segs(w, inv, hy, g, ns, ws, m, h),
    ensures goal(w, inv, p, h),
{
    match end_of(w, ch1, p.c) {
        St::Go(c1) => {
            let (j, v1) = choose|j: int, v1: Vw| #[trigger] took_at(w, ns, ws, j, b, p, ch1, c1, v1);
            assert(seg_way(w, inv, hy, g, ns, ws, j, m, h)) by { reveal(segs); }
            lemma_took(w, inv, hy, g, ns, ws[j], m, h, b, p, ch1, c1, v1);
        },
        St::Halt(EOut::Stop(r, x)) => { lemma_mir_stop(w, inv, p, ch1, r, h); },
        _ => {},
    }
}

/// **A step of MIR.**
#[verifier::spinoff_prover]
pub proof fn thm_seg_mir(w: Side, inv: spec_fn(Pt) -> bool, hy: spec_fn(Bk) -> bool, g: Gl, a0: Arena, a1: Arena, f0: Seq<Fact>, m: MS, st: SSt, ws: Seq<Mw>, die: bool, h: Went)
    requires
        ext(a0, a1), ms_in(a0.ns@, g.stk, m), mir_goes(w, a0.ns@, f0, st, a1.ns@, ws, die), die ==> dead_end(w, hy, g, a0.ns@, f0, m),
        segs(w, inv, hy, g, a1.ns@, ws, m, h), forall|b: Bk| #[trigger] hy(b) ==> roomy(b) && knows(w, b),
    ensures seg(w, inv, hy, g, a0.ns@, f0, m, st, h),
{
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, a0.ns@, m, b, p) && #[trigger] mir_ok(a0.ns@, st, b, v, p) && facts_ok(a0.ns@, b.q, f0) && hy(b) implies goal(w, inv, p, h) by {
        assert(exists|ch1: Ch| ch_le(p.ch, ch1) && #[trigger] mir_end(w, a1.ns@, ws, die, b, p, ch1)) by { reveal(mir_goes); }
        let ch1 = choose|ch1: Ch| ch_le(p.ch, ch1) && #[trigger] mir_end(w, a1.ns@, ws, die, b, p, ch1);
        if die { assert(dies(w, p.s, p.k)) by { reveal(dead_end); } }
        lemma_mac_ext(w, g, a0, a1, m, b, p);
        lemma_io(a0.ns@, st, b, v, p);
        lemma_mir_at(w, inv, hy, g, a1.ns@, ws, die, m, h, b, p, ch1);
    }
    assert(seg(w, inv, hy, g, a0.ns@, f0, m, st, h)) by { reveal(seg); }
}

pub proof fn lemma_io(ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt)
    requires mir_ok(ns, st, b, v, p),
    ensures p.c.io == b.io,
{
}

// ---- facts ----

/// No pair satisfies facts that contradict each other.
pub proof fn lemma_seg_none(w: Side, inv: spec_fn(Pt) -> bool, hy: spec_fn(Bk) -> bool, g: Gl, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, h: Went)
    requires forall|q: Rho| !#[trigger] facts_ok(ns, q, facts),
    ensures seg(w, inv, hy, g, ns, facts, m, st, h),
{
    reveal(seg);
}

/// **A case split**: under each valuation one of the two sets of facts holds.
pub proof fn lemma_seg_split(w: Side, inv: spec_fn(Pt) -> bool, hy: spec_fn(Bk) -> bool, g: Gl, a0: Arena, a1: Arena, f0: Seq<Fact>, m: MS, st: SSt, f1: Seq<Fact>, f2: Seq<Fact>, h: Went)
    requires
        ext(a0, a1), ms_in(a0.ns@, g.stk, m), st_in(a0.ns@, st), forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, f0) ==> facts_ok(a1.ns@, q, f1) || facts_ok(a1.ns@, q, f2),
        seg(w, inv, hy, g, a1.ns@, f1, m, st, h), seg(w, inv, hy, g, a1.ns@, f2, m, st, h),
    ensures seg(w, inv, hy, g, a0.ns@, f0, m, st, h),
{
    reveal(seg);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, a0.ns@, m, b, p) && #[trigger] mir_ok(a0.ns@, st, b, v, p) && facts_ok(a0.ns@, b.q, f0) && hy(b) implies goal(w, inv, p, h) by {
        lemma_mir_ext(a0, a1, st, b, v, p);
        lemma_mac_ext(w, g, a0, a1, m, b, p);
    }
}

/// **The end of a piece**: every pair that the node describes is a related one.
pub proof fn lemma_seg_arrive(w: Side, inv: spec_fn(Pt) -> bool, hy: spec_fn(Bk) -> bool, g: Gl, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt)
    requires forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, ns, m, b, p) && #[trigger] mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, facts) && hy(b) ==> inv(p),
    ensures seg(w, inv, hy, g, ns, facts, m, st, Went { mir: true, mach: true }),
{
    reveal(seg);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, ns, m, b, p) && #[trigger] mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, facts) && hy(b) implies goal(w, inv, p, Went { mir: true, mach: true }) by {
        lemma_arrive(w, inv, p);
    }
}

} // verus!
