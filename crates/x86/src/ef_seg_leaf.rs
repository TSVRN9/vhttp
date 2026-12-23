//! **A block of MIR that calls a routine of the runtime, as a step of the walk** (docs/x86/calls.md §2.5, stage E7): `ef_seg::seg` from the block's start, the machine already at the routine's
//! first instruction. `ef_toleaf::thm_to_leaf` brings MIR to the call or shows the block undefined (`ef_ending::thm_end_block`); `ef_routine_x::thm_routine` does the rest.
#[cfg(verus_keep_ghost)]
use crate::ef_act::Tab;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::{begun, ends, joins, Stop, We};
#[cfg(verus_keep_ghost)]
use crate::ef_ending::thm_end_block;
#[cfg(verus_keep_ghost)]
use crate::ef_go::{goal, Went};
#[cfg(verus_keep_ghost)]
use crate::ef_leafcall::{holds_at, way, Way};
#[cfg(verus_keep_ghost)]
use crate::ef_leaves_sys::{nums_of, sent_plain};
#[cfg(verus_keep_ghost)]
use crate::ef_piece::is_leaf_of;
#[cfg(verus_keep_ghost)]
use crate::ef_left::comes_back;
#[cfg(verus_keep_ghost)]
use crate::ef_routine::{near, there};
#[cfg(verus_keep_ghost)]
use crate::ef_routine_x::*;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::{lemma_mac_ext, mac_ok, mir_ok, seg, Bk};
#[cfg(verus_keep_ghost)]
use crate::ef_sim::{Ch, Pt, Side};
#[cfg(verus_keep_ghost)]
use crate::ef_state::SSt;
#[cfg(verus_keep_ghost)]
use crate::ef_toleaf::*;
#[cfg(verus_keep_ghost)]
use crate::ef_val::Vw;
#[cfg(verus_keep_ghost)]
use crate::ef_way::{amid, at_block, stmts_go};
#[cfg(verus_keep_ghost)]
use crate::rt_re::ReTab;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::step::env_ok;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::{ms_in, MS};
#[cfg(verus_keep_ghost)]
use crate::tv_term::{ext, facts_ok, Arena, Fact, Node};
#[cfg(verus_keep_ghost)]
use ctmir::mir::{BasicBlock, Body};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{EFr, Mem, Pl};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::Leaf;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{panics, Tgt};
use vstd::prelude::*;

verus! {

/// **No byte that the block sends to the kernel is part of a pointer**, from whatever pair it starts: what nothing decides yet.
#[verifier::opaque]
pub open spec fn sends_plain(w: Side, r: Rou, c: LCall, ns: Seq<Node>, fs: Seq<Fact>, st: SSt) -> bool {
    r matches Rou::Sys { nr, .. } ==> forall|b: Bk, v: Vw, p: Pt, ch1: Ch, mem: Mem, fr: EFr, tg: Tgt, d: Pl|
        #[trigger] to_leaf(w, Leaf::Syscall, c, ns, fs, st, b, p, ch1, v, Ok((mem, fr, tg, d))) ==> sent_plain(mem, nr as nat, nums_of(tg.vs))
}

/// The instance that MIR calls for `exit` is not one that panics.
#[verifier::opaque]
pub open spec fn exits(w: Side) -> bool { forall|tg: Tgt| #[trigger] is_leaf_of(w, tg, Leaf::Exit) ==> !panics(w.m.insts@[tg.j as int]) }

/// What the checks and the image show of the call, the block's step apart.
pub open spec fn served_by(w: Side, t: Tab, we: We, inv: spec_fn(Pt) -> bool, tab: ReTab, r: Rou, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way) -> bool {
    &&& joins(t, x.c0, ns, fs, m, st, x.ids, x.ps) && comes_back(t, x.c0, x.c1, x.k, x.need) && x.k % 16 == 0 && x.need == need_of(r)
    &&& rou_ok(ns, fs, m, c.args@, x.k, r) && row(we.img, tab, r, x.c0.m.pc) && we.heap && we.kn.recs == wrap(we.base + tab.recs) && env_ok(w.z.e) && sends_plain(w, r, c, ns, fs, st)
    &&& if r is Exit { exits(w) } else { way(w, t, ns, fs, c, x) && holds_at(t, we, w, x.c2, inv) && x.y.cs == res_of(r, x.c1.m.g@[0]) && x.y.n == res_of(r, 0).len() * 8 }
}

proof fn lemma_near(w: Side, t: Tab, we: We, l: Leaf, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way, b: Bk, v: Vw, p: Pt, ch1: Ch, mem: Mem, fr: EFr, tg: Tgt, d: Pl)
    requires
        to_leaf(w, l, c, ns, fs, st, b, p, ch1, v, Ok((mem, fr, tg, d))), begun(t, we, x.c0.f as nat, b), mac_ok(w, t.funs[x.c0.f as int].g, ns, m, b, p), p.c.stk.len() > 0,
        joins(t, x.c0, ns, fs, m, st, x.ids, x.ps), comes_back(t, x.c0, x.c1, x.k, x.need), x.k % 16 == 0,
    ensures near(w, t, we, l, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d), is_leaf_of(w, tg, l),
{
    let pm = amid(p, ch1, mem, fr);
    assert(mac_ok(w, t.funs[x.c0.f as int].g, ns, m, b, pm));
    assert(ends(t, we, w, x.c0, ns, fs, m, st, x.ids, x.ps, b, v, pm));
    reveal(near);
}

proof fn lemma_from(w: Side, t: Tab, we: We, inv: spec_fn(Pt) -> bool, g: Went, tab: ReTab, r: Rou, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way, b: Bk, p: Pt, ch1: Ch, v: Vw,
    o: Result<(Mem, EFr, Tgt, Pl), ctmir::sem_eff::Er>)
    requires
        to_leaf(w, leaf_is(r), c, ns, fs, st, b, p, ch1, v, o), served_by(w, t, we, inv, tab, r, ns, fs, m, st, c, x), begun(t, we, x.c0.f as nat, b),
        mac_ok(w, t.funs[x.c0.f as int].g, ns, m, b, p), p.c.stk.len() > 0,
    ensures goal(w, inv, p, g),
{
    hide(to_leaf);
    match o {
        Err(e) => { thm_end_block(w, inv, g, leaf_is(r), ns, fs, st, c, b, v, p, ch1, e); },
        Ok((mem, fr, tg, d)) => {
            lemma_near(w, t, we, leaf_is(r), ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d);
            reveal(sends_plain);
            reveal(exits);
            reveal(there);
            thm_routine(w, t, we, inv, g, tab, r, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d);
        },
    }
}

/// **From every pair at the start of the block, the machine at the routine, the runs come to the cut after the call or to a common end.**
pub proof fn thm_seg_leaf(w: Side, t: Tab, we: We, inv: spec_fn(Pt) -> bool, g: Went, tab: ReTab, r: Rou, bd: Body, k: BasicBlock, a0: Arena, a2: Arena, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, st1: SSt,
    f2: Seq<Fact>, st2: SSt, m: MS, c: LCall, x: Way)
    requires
        ext(a0, a2), ms_in(a0.ns@, t.funs[x.c0.f as int].g.stk, m), at_block(w, st, bd, k), stmts_go(w, bd, k.statements@, k.statements@.len(), a0.ns@, f0, st, n1, f1, st1),
        leaf_goes(w, bd, k.terminator.kind, leaf_is(r), c, n1, f1, st1, a2.ns@, f2, st2), served_by(w, t, we, inv, tab, r, a2.ns@, f2, m, st2, c, x),
    ensures seg(w, inv, |b: Bk| begun(t, we, x.c0.f as nat, b), t.funs[x.c0.f as int].g, a0.ns@, f0, m, st, g),
{
    let gl = t.funs[x.c0.f as int].g;
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, gl, a0.ns@, m, b, p) && #[trigger] mir_ok(a0.ns@, st, b, v, p) && facts_ok(a0.ns@, b.q, f0) && begun(t, we, x.c0.f as nat, b) implies goal(w, inv, p, g) by {
        let (ch1, v1, o) = thm_to_leaf(w, bd, k, leaf_is(r), c, a0.ns@, f0, st, n1, f1, st1, a2.ns@, f2, st2, b, v, p);
        lemma_mac_ext(w, gl, a0, a2, m, b, p);
        lemma_from(w, t, we, inv, g, tab, r, a2.ns@, f2, m, st2, c, x, b, p, ch1, v1, o);
    }
    reveal(seg);
}

} // verus!
