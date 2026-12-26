//! **A piece goes on under a valuation with more variables** (docs/x86/calls.md §2.4): what the terms so far mean is the same, so the piece began as it did and MIR is
//! where it was. For steps of the machine that leave something nobody knows (`ef_copy`: the registers after `memcpy`, and bytes it read).
#[cfg(verus_keep_ghost)]
use crate::ef_act::*;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::*;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::Pt;
use crate::ef_state::*;
use crate::ef_val::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::lmem;
#[cfg(verus_keep_ghost)]
use crate::tv_same::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use ctmir::sem_eff::{Cfg, EFr, Mem, AB, PV};
#[cfg(verus_keep_ghost)]
use crate::abi::ctx_of;
#[cfg(verus_keep_ghost)]
use crate::ef_one::lone_below;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::mem_rep;
use vstd::prelude::*;

verus! {

// ---- MIR ----

proof fn lemma_cks_same(v: Vw, ns: Seq<Node>, q: Rho, q2: Rho, cs: Seq<Ck>, bs: Seq<AB>)
    requires cks_ok(v, ns, q, cs, bs), forall|i: usize| #[trigger] val(ns, q2, i) == val(ns, q, i),
    ensures cks_ok(v, ns, q2, cs, bs),
    decreases cs.len(),
{
    if cs.len() > 0 {
        assert(ck_ok(v, ns, q2, cs[0], bs.take(cs[0].n as int)));
        lemma_cks_same(v, ns, q, q2, cs.drop_first(), bs.skip(cs[0].n as int));
    }
}

proof fn lemma_tells_same(ns: Seq<Node>, q: Rho, q2: Rho, cs: Seq<Ck>, g: Told, o: int)
    requires tells(ns, q, cs, g, o), forall|i: usize| #[trigger] val(ns, q2, i) == val(ns, q, i),
    ensures tells(ns, q2, cs, g, o),
    decreases cs.len(),
{
    if cs.len() > 0 { lemma_tells_same(ns, q, q2, cs.drop_first(), g, o + cs[0].n); }
}

proof fn lemma_fr_same(v: Vw, ns: Seq<Node>, q: Rho, q2: Rho, s: SFr, f: EFr)
    requires fr_ok(v, ns, q, s, f), forall|i: usize| #[trigger] val(ns, q2, i) == val(ns, q, i),
    ensures fr_ok(v, ns, q2, s, f),
{
    assert forall|i: int| 0 <= i < f.locs.len() implies loc_ok(v, ns, q2, #[trigger] s.locs@[i], f.locs[i]) by { assert(loc_ok(v, ns, q, s.locs@[i], f.locs[i])); }
}

proof fn lemma_st_same(x: Cx, ns: Seq<Node>, q: Rho, q2: Rho, st: SSt, c: Cfg)
    requires st_ok(x, ns, q, st, c), same(ns, q, q2), q.vars.len() >= V_CUT,
    ensures st_ok(x, ns, q2, st, c),
{
    hide(cks_ok);
    lemma_same_vals(ns, q, q2);
    lemma_same_lmem(ns, q, q2, st.log@);
    assert(sp0(q2) == sp0(q)) by { assert(q2.vars[V_RSP as int] == q.vars[V_RSP as int]); }
    assert forall|i: int| 0 <= i < st.frs@.len() implies fr_ok(x.v, ns, q2, #[trigger] st.frs@[i], c.stk[x.low.len() + i]) by { lemma_fr_same(x.v, ns, q, q2, st.frs@[i], c.stk[x.low.len() + i]); }
    assert forall|i: int| 0 <= i < st.obs@.len() && st.obs@[i].live implies cks_ok(x.v, ns, q2, #[trigger] st.obs@[i].cs@, x.v.mem.objs[x.v.ob[i] as int].bytes) by {
        lemma_cks_same(x.v, ns, q, q2, st.obs@[i].cs@, x.v.mem.objs[x.v.ob[i] as int].bytes);
    }
    assert(obs_ok(x.v, ns, q2, st.obs@));
}

proof fn lemma_own_same(v: Vw, nu: Map<(Mem, PV), Seq<u8>>, ns: Seq<Node>, q: Rho, q2: Rho, obs: Seq<Ob>)
    requires told_own(v, nu, ns, q, obs), same(ns, q, q2), q.vars.len() >= V_CUT,
    ensures told_own(v, nu, ns, q2, obs),
{
    hide(tells);
    reveal(told_own);
    lemma_same_vals(ns, q, q2);
    assert(sp0(q2) == sp0(q)) by { assert(q2.vars[V_RSP as int] == q.vars[V_RSP as int]); }
    assert(spots_of(q2, obs) =~= spots_of(q, obs));
    assert forall|p: PV, i: int| #![trigger nu.contains_key((v.mem, p)), v.ob[i]] nu.contains_key((v.mem, p)) && 0 <= i < obs.len() && obs[i].live
        implies (ctmir::sem_eff::target(v.mem, p, 0) matches Some((id, d)) ==> (id == v.ob[i] ==> tells(ns, q2, obs[i].cs@, mask(v.mem.objs[id as int].bytes, nu[(v.mem, p)], d, spots_of(q2, obs)), 0))) by {
        if let Some((id, d)) = ctmir::sem_eff::target(v.mem, p, 0) {
            if id == v.ob[i] { lemma_tells_same(ns, q, q2, obs[i].cs@, mask(v.mem.objs[id as int].bytes, nu[(v.mem, p)], d, spots_of(q, obs)), 0); }
        }
    }
}

/// The piece, under `q2`.
pub open spec fn turned(b: Bk, q2: Rho) -> Bk { Bk { q: q2, ..b } }

/// MIR is where it was.
pub proof fn lemma_mir_same(ns: Seq<Node>, st: SSt, b: Bk, q2: Rho, v: Vw, p: Pt)
    requires mir_ok(ns, st, b, v, p), same(ns, b.q, q2), q2.gs == b.q.gs,
    ensures mir_ok(ns, st, turned(b, q2), v, p),
{
    let b2 = turned(b, q2);
    reveal(pinned);
    lemma_same_lmem(ns, b.q, q2, st.log@);
    lemma_st_same(cx_of(b, v), ns, b.q, q2, st, p.c);
    lemma_own_same(v, p.ch.nu, ns, b.q, q2, st.obs@);
    assert(pinned(b2)) by { assert forall|i: int| 0 <= i < 16 implies #[trigger] q2.vars[V_GPR + i] == b.s0.gpr[i] by { assert(b.q.vars[V_GPR + i] == b.s0.gpr[i]); } }
    assert(calm(b2, v) && reach(b2, v));
    assert(cx_of(b2, v) == cx_of(b, v));
}

// ---- how the piece began ----

pub open spec fn low_same(vs: Seq<u64>, vs2: Seq<u64>) -> bool { vs.len() >= V_CUT && vs2.len() >= V_CUT && forall|k: int| 0 <= k < V_CUT ==> #[trigger] vs2[k] == vs[k] }

proof fn lemma_chain_same(t: Tab, acts: Seq<Act>, u: Up, u2: Up)
    requires chain(t, acts, u), u2 == (Up { vs: u2.vs, ..u }), low_same(u.vs, u2.vs),
    ensures chain(t, acts, u2),
{
    reveal(chain);
    assert(rooted(t, acts, u2)) by { reveal(rooted); }
    assert forall|i: int| 0 <= i < acts.len() implies #[trigger] act_ok(t, acts[i]) && link(t, acts[i], above(t, acts, u2, i)) by {
        assert(act_ok(t, acts[i]));
        assert(link(t, acts[i], above(t, acts, u, i)));
        if i + 1 >= acts.len() {
            reveal(link);
            let c = site(t, acts[i]);
            assert forall|r: int| 0 <= r < 16 && saved(r) implies u2.vs[V_GPR + r] == tv(t, acts[i], #[trigger] c.m.g@[r]) by { assert(u.vs[V_GPR + r] == tv(t, acts[i], c.m.g@[r])); }
        }
    }
}

proof fn lemma_waits_same(t: Tab, acts: Seq<Act>, u: Up, u2: Up, b: Bk, stk: Seq<EFr>)
    requires waits(t, acts, u, b.kn, b.mem0, b.l0, stk, b.s0.mem), u2 == (Up { vs: u2.vs, ..u }),
    ensures waits(t, acts, u2, b.kn, b.mem0, b.l0, stk, b.s0.mem),
{
    reveal(waits);
    assert forall|i: int| 0 <= i < acts.len() implies above(t, acts, u2, i).lo == above(t, acts, u, i).lo by {}
}

proof fn lemma_may_same(b: Bk, q2: Rho, hs: Seq<Hole>)
    requires may_has(b, hs), q2.may == b.q.may, q2.lv == b.q.lv,
    ensures may_has(turned(b, q2), hs),
{
    let b2 = turned(b, q2);
    assert forall|x: u64| in_hole(hs, b2.lay, x) || #[trigger] b2.lent.contains(x) implies b2.q.may.contains((x, false)) && b2.q.may.contains((x, true)) && (crate::ef_seg::hid(b2, x) || b2.q.lv.contains(x)) by { let _ = b.lent.contains(x); }
    assert forall|x: u64| #[trigger] b2.q.may.contains((x, false)) <==> free(b2, x) || in_hole(hs, b2.lay, x) by { assert(b.q.may.contains((x, false)) <==> free(b, x) || in_hole(hs, b.lay, x)); }
}

/// The piece began as it did.
pub proof fn lemma_begun_same(t: Tab, we: We, f: nat, b: Bk, q2: Rho)
    requires begun(t, we, f, b), q2.mem == b.q.mem, q2.may == b.q.may, q2.lv == b.q.lv, q2.gs == b.q.gs, low_same(b.q.vars, q2.vars),
    ensures begun(t, we, f, turned(b, q2)),
{
    reveal(begun);
    let (b2, u, u2) = (turned(b, q2), me(f, b), me(f, turned(b, q2)));
    let (acts, stk) = choose|acts: Seq<Act>, stk: Seq<EFr>| #[trigger] starts(t, acts, u, t.funs[f as int].hs@, b, stk) && all_stood(t, we, acts);
    lemma_chain_same(t, acts, u, u2);
    lemma_waits_same(t, acts, u, u2, b, stk);
    assert(starts(t, acts, u2, t.funs[f as int].hs@, b2, stk));
    assert(footing(t, we, f, b2)) by {
        reveal(stands);
        assert(texts(t, b2)) by { assert forall|g: int| 0 <= g < t.funs.len() implies #[trigger] text(t, b2, g) by { assert(text(t, b, g)); assert(fix_of(t, b2, g) == fix_of(t, b, g)); } }
        assert(deep(we, b2));
        assert(stands(t, we, f, b2.lay, b2.q.vars, b2.lent, b2.since, times(b2.low, t.funs[f as int].inst as nat)));
        assert(b2.z.ctx == ctx_of(we.img, b2.lay) && crate::elf::loaded(we.img, b2.lay.base, b2.s0) && lone_below(b2.mem0, b2.f));
        assert forall|x: u64| we.floor <= x < we.top implies #[trigger] b2.s0.wr.contains(x) && b2.s0.mem.dom().contains(x) by { let _ = b.s0.wr.contains(x); }
        assert forall|i: int, x: int| 0 <= i < b2.low.len() && 0 <= x < b2.low[i].locs.len() implies #[trigger] b2.low[i].locs[x] < b2.since by { let _ = b.low[i].locs[x]; }
        assert(mem_rep(b2.kn, b2.mem0, b2.l0, b2.s0) && anchored(we.kn, b2.mem0, we.glob));
        assert(b2.l0.heap ==> forall|x: u64| #[trigger] on_stack(we, x) ==> !crate::alloc_rep::own(b2.s0, b2.kn.recs, x as int) && !areas(b2.s0, b2.kn.recs, x as int));
        lemma_may_same(b, q2, t.funs[f as int].hs@);
        assert(lv_in(b2, t.funs[f as int].hs@) && lv_has(b2)) by { assert(lv_in(b, t.funs[f as int].hs@) && lv_has(b)); }
    }
}

} // verus!
