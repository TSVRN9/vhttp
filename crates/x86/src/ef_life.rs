//! **`StorageLive` and `StorageDead` on terms** (docs/x86/calls.md §2.3, stage E4), and what every step that makes objects or ends them owes the pieces: `lemma_grown`
//! takes the relation of a piece (`ef_seg::mir_ok`) to the memory after it.
#[cfg(verus_keep_ghost)]
use crate::ef_place::{lemma_owned, lemma_owned_in, owned};
#[cfg(verus_keep_ghost)]
use crate::ef_begin::small;
#[cfg(verus_keep_ghost)]
use crate::ef_callee::*;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::*;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use crate::ef_mem::private;
#[cfg(verus_keep_ghost)]
use crate::ef_older::*;
#[cfg(verus_keep_ghost)]
use crate::ef_past::*;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::{calm, cx_of, knows, mir_ok, on_copy, on_obj, reach, settled, told, Bk};
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_term::*;
#[cfg(verus_keep_ghost)]
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{frozen, seen};
#[cfg(verus_keep_ghost)]
use crate::tv_term::*;
use ctmir::mir::Body;
#[cfg(verus_keep_ghost)]
use ctmir::mir::StatementKind;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{live, stmt};
#[cfg(verus_keep_ghost)]
use ctmir::sem_heap::BShape;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::szal;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_szal, Cx as Dump};
#[cfg(verus_keep_ghost)]
use crate::tv_sym::V_RSP;
use vstd::prelude::*;

verus! {

// ---- a step that makes objects or ends them ----

/// From `v` to `v2` the machine has every object where it had it; one may have died, and one may have other bytes, but none that is private to an activation below; the new
/// ones are private to this activation.
pub open spec fn grown(b: Bk, v: Vw, v2: Vw) -> bool {
    let n = v.mem.objs.len();
    &&& v2.kn == v.kn && v2.l == v.l && n <= v2.mem.objs.len() && v2.mem.maps == v.mem.maps && older(v.mem, v2.mem) && crate::ef_seg::lows_live(b.low, v.mem, v2.mem)
    &&& forall|k: int| 0 <= k < n ==> same_shape(v.mem.objs[k], #[trigger] v2.mem.objs[k]) && (b.rest.contains(k as nat) ==> v2.mem.objs[k] == v.mem.objs[k])
    &&& forall|k: int| n <= k < v2.mem.objs.len() ==> (#[trigger] v2.mem.objs[k]).kind is Stack
    &&& forall|i: int| 0 <= i < v2.ob.len() ==> v.ob.contains(#[trigger] v2.ob[i]) || n <= v2.ob[i] < v2.mem.objs.len()
}

pub open spec fn same_shape(o: Obj, u: Obj) -> bool { u.addr == o.addr && u.size == o.size && u.align == o.align && u.kind == o.kind && u.wr == o.wr && (u.live ==> o.live) }

/// `r` has the live objects of `s` that it has with their chunks.
#[verifier::opaque]
pub open spec fn obs_less(s: Seq<Ob>, r: Seq<Ob>) -> bool { r.len() == s.len() && forall|i: int| 0 <= i < r.len() ==> (#[trigger] r[i]).pos == s[i].pos && (r[i].live ==> s[i].live && r[i].cs@ == s[i].cs@) }

/// **The relation of a piece in the memory after.**
pub proof fn lemma_grown(ns: Seq<Node>, st: SSt, r: SSt, b: Bk, v: Vw, v2: Vw, p: Pt, ch1: Ch, c2: Cfg)
    requires
        mir_ok(ns, st, b, v, p), grown(b, v, v2), r.log@ == st.log@, st_ok(cx_of(b, v2), ns, b.q, r, c2), laid(c2.mem, v2.l, b.f, locs_of(c2.stk)),
        ch1.ob.len() == v2.mem.objs.len(), ch1.mp == p.ch.mp, ch1.nu == p.ch.nu,
        v2.mem == v.mem ==> v2.ob == v.ob && obs_less(st.obs@, r.obs@),
        b.low.len() < c2.stk.len(), (c2.stk[b.low.len() as int].dest, c2.stk[b.low.len() as int].next) == b.back,
    ensures mir_ok(ns, r, b, v2, Pt { ch: ch1, c: c2, ..p }),
{
    hide(fr_ok);
    hide(obs_ok);
    hide(mark_ok);
    hide(laid);
    hide(cks_ok);
    let n = v.mem.objs.len();
    lemma_at_old(cx_of(b, v), ns, b.q, st, p.c);
    assert forall|k: nat| #[trigger] seen(v2.mem, v2.l, k) implies k < n && seen(v.mem, v.l, k) && v2.mem.objs[k as int].wr == v.mem.objs[k as int].wr by { assert((v.l.at)(k) is Some); }
    lemma_older_new(v.mem, v2.mem);
    assert(told(v2, ch1.nu, crate::tv_mem::lmem(ns, b.q, r.log@))) by {
        if v2.mem != v.mem { lemma_new(p.ch.nu, v.mem, v2.mem); }
        assert forall|k: int| 0 <= k < v.mem.objs.len() && k < v2.mem.objs.len() implies (#[trigger] v2.mem.objs[k]).size == v.mem.objs[k].size by { assert(same_shape(v.mem.objs[k], v2.mem.objs[k])); }
        let s1 = virt(cx_of(b, v), ns, b.q, st.log@);
        crate::ef_told::lemma_twins(v.kn, v.mem, v.l, s1, v2.mem, s1);
    }
    if v2.mem != v.mem { lemma_new(p.ch.nu, v.mem, v2.mem); crate::ef_told::lemma_own_new(v2, ch1.nu, ns, b.q, r.obs@); } else { reveal(obs_less); crate::ef_told::lemma_own_less(v, v2, ch1.nu, ns, b.q, st.obs@, r.obs@); }
    assert(calm(b, v2)) by { lemma_grown_calm(b, v, v2); }
    assert(reach(b, v2)) by {
        assert forall|k: nat, x: u64| #[trigger] on_obj(v2.mem, v2.l, k, x) implies
            b.q.may.contains((x, false)) && b.q.lv.contains(x) && (v2.mem.objs[k as int].wr ==> b.q.may.contains((x, true))) && (b.lent.contains(x) ==> k >= b.since && b.sees) by {
            assert(seen(v2.mem, v2.l, k));
            assert(same_shape(v.mem.objs[k as int], v2.mem.objs[k as int]));
            assert(on_obj(v.mem, v.l, k, x));
        }
        assert forall|k: nat, a: nat, x: u64| #[trigger] on_copy(v2.kn, v2.mem, k, a, x) implies b.q.may.contains((x, false)) && b.q.lv.contains(x) && !b.lent.contains(x) by {
            if k >= n { assert(v2.mem.objs[k as int].kind is Stack); }
            assert(same_shape(v.mem.objs[k as int], v2.mem.objs[k as int]));
            assert(on_copy(v.kn, v.mem, k, a, x));
        }
    }
}

/// The machine has a place only for objects that there are.
proof fn lemma_at_old(x: Cx, ns: Seq<Node>, q: Rho, st: SSt, c: Cfg)
    requires st_ok(x, ns, q, st, c),
    ensures forall|k: nat| (#[trigger] (x.v.l.at)(k)) is Some ==> k < x.v.mem.objs.len(), x.v.mem == c.mem,
{
    hide(fr_ok);
    hide(obs_ok);
    hide(mark_ok);
}

proof fn lemma_grown_calm(b: Bk, v: Vw, v2: Vw)
    requires calm(b, v), grown(b, v, v2), forall|k: nat| (#[trigger] (v.l.at)(k)) is Some ==> k < v.mem.objs.len(),
    ensures calm(b, v2),
{
    let n = v.mem.objs.len();
    crate::ef_seg::lemma_lows_trans(b.low, b.mem0, v.mem, v2.mem);
    assert(owned(v2)) by {
        assert forall|i: int| 0 <= i < v2.ob.len() implies (#[trigger] v2.ob[i]) < v2.mem.objs.len()
            && (v2.mem.objs[v2.ob[i] as int].kind is Stack || v.ob.contains(v2.ob[i]) && n <= v2.mem.objs.len() && v2.mem.objs[v2.ob[i] as int].kind == v.mem.objs[v2.ob[i] as int].kind) by {
            if v.ob.contains(v2.ob[i]) {
                let j = choose|j: int| 0 <= j < v.ob.len() && v.ob[j] == v2.ob[i];
                lemma_owned_in(v, j);
                assert(same_shape(v.mem.objs[v2.ob[i] as int], v2.mem.objs[v2.ob[i] as int]));
            } else { assert(v2.mem.objs[v2.ob[i] as int].kind is Stack); }
        }
        lemma_owned(v, v2);
    }
    assert forall|k: nat| k < b.mem0.objs.len() implies crate::ef_seg::same_place(#[trigger] b.mem0.objs[k as int], (b.l0.at)(k), v2.mem.objs[k as int], (v2.l.at)(k)) by {
        assert(same_shape(v.mem.objs[k as int], v2.mem.objs[k as int]));
    }
    assert forall|i: int| 0 <= i < v2.ob.len() implies #[trigger] v2.ob[i] >= b.since by {
        if v.ob.contains(v2.ob[i]) { let j = choose|j: int| 0 <= j < v.ob.len() && v.ob[j] == v2.ob[i]; assert(v.ob[j] >= b.since); }
    }
    assert forall|k: nat| #[trigger] b.rest.contains(k) implies k < b.mem0.objs.len() && v2.mem.objs[k as int] == b.mem0.objs[k as int] && private(v2.mem, v2.l, k) && !v2.ob.contains(k) by {
        assert(private(v.mem, v.l, k) && !v.ob.contains(k));
        assert(same_shape(v.mem.objs[k as int], v2.mem.objs[k as int]));
        if v2.ob.contains(k) { let i = choose|i: int| 0 <= i < v2.ob.len() && v2.ob[i] == k; assert(v2.ob[i] >= n); }
    }
    assert forall|k: nat| #[trigger] seen(v2.mem, v2.l, k) implies (k >= b.since && v2.mem.objs[k as int].wr) || seen(b.mem0, b.l0, k) by {
        assert(same_shape(v.mem.objs[k as int], v2.mem.objs[k as int]));
        assert(seen(v.mem, v.l, k));
    }
}

/// What a step reads off the relation: the state, the layout, the choices, and the lowest activation's end, which a change of the last one's locals leaves as it is.
pub proof fn lemma_have(ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt)
    requires mir_ok(ns, st, b, v, p),
    ensures
        st_ok(cx_of(b, v), ns, b.q, st, p.c), laid(p.c.mem, v.l, b.f, locs_of(p.c.stk)), v.mem == p.c.mem, p.ch.ob.len() == p.c.mem.objs.len(), p.c.stk.len() > 0,
        forall|mem: Mem, fr: EFr| fr.dest == p.c.stk.last().dest && fr.next == p.c.stk.last().next ==> ends_so(b, #[trigger] mid(p.c, mem, fr)),
{
    hide(fr_ok);
    hide(obs_ok);
    hide(mark_ok);
    hide(laid);
}

pub open spec fn ends_so(b: Bk, c2: Cfg) -> bool { b.low.len() < c2.stk.len() && (c2.stk[b.low.len() as int].dest, c2.stk[b.low.len() as int].next) == b.back }

// ---- the object of a local ----

/// The death of a local of the last activation leaves those below alive.
proof fn lemma_kill_lows(ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt, n: int)
    requires mir_ok(ns, st, b, v, p), st.frs@.len() > 0, 0 <= n < p.c.stk.last().locs.len(),
    ensures crate::ef_seg::lows_live(b.low, v.mem, kill(v.mem, p.c.stk.last().locs[n])),
{
    hide(fr_ok);
    hide(obs_ok);
    hide(mark_ok);
    hide(crate::eff_abi::mem_rep);
    crate::ef_seg::lemma_lows(b.low, p.c.stk, v.mem, kill(v.mem, p.c.stk.last().locs[n]));
}

/// A local of the activation that runs is no private object of one below.
pub proof fn lemma_not_rest(ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt, n: int)
    requires mir_ok(ns, st, b, v, p), st.frs@.len() > 0, 0 <= n < st.frs@.last().locs@.len(),
    ensures p.c.stk.len() > 0, n < p.c.stk.last().locs.len(), p.c.stk.last().locs[n] < v.mem.objs.len(), v.mem.objs[p.c.stk.last().locs[n] as int].live ==> !b.rest.contains(p.c.stk.last().locs[n]),
{
    hide(obs_ok);
    hide(mark_ok);
    hide(crate::eff_abi::mem_rep);
    let k = st.frs@.len() - 1;
    let id = p.c.stk.last().locs[n];
    assert(fr_ok(v, ns, b.q, st.frs@[k], p.c.stk[b.low.len() + k]));
    assert(loc_ok(v, ns, b.q, st.frs@[k].locs@[n], id));
    if v.mem.objs[id as int].live && b.rest.contains(id) {
        assert(private(v.mem, v.l, id) && !v.ob.contains(id));
        match st.frs@[k].locs@[n] { LK::Priv(o) => { assert(v.ob[o as int] == id); }, LK::Pub(t, _, _) => { assert((v.l.at)(id) is Some); } }
    }
}

/// Its death.
proof fn lemma_grown_kill(b: Bk, v: Vw, id: nat)
    requires crate::ef_seg::lows_live(b.low, v.mem, kill(v.mem, id)), id < v.mem.objs.len(), v.mem.objs[id as int].live ==> !b.rest.contains(id),
    ensures grown(b, v, Vw { mem: kill(v.mem, id), ..v }),
{
    let v2 = Vw { mem: kill(v.mem, id), ..v };
    lemma_older_kill(v.mem, id);
    assert forall|i: int| 0 <= i < v2.ob.len() implies v.ob.contains(#[trigger] v2.ob[i]) || v2.ob[i] >= v.mem.objs.len() by { assert(v.ob[i] == v2.ob[i]); }
}

/// Its death and the birth of the one that takes its place.
proof fn lemma_grown_live(b: Bk, v: Vw, id: nat, o: Obj)
    requires crate::ef_seg::lows_live(b.low, v.mem, kill(v.mem, id)), id < v.mem.objs.len(), v.mem.objs[id as int].live ==> !b.rest.contains(id), o.kind is Stack,
    ensures grown(b, v, Vw { mem: Mem { objs: kill(v.mem, id).objs.push(o), ..v.mem }, ob: v.ob.push(v.mem.objs.len()), ..v }),
{
    let v2 = Vw { mem: Mem { objs: kill(v.mem, id).objs.push(o), ..v.mem }, ob: v.ob.push(v.mem.objs.len()), ..v };
    let n = v.mem.objs.len();
    lemma_older_kill(v.mem, id);
    lemma_older_more(kill(v.mem, id), v2.mem, o);
    lemma_older_trans(v.mem, kill(v.mem, id), v2.mem);
    crate::ef_seg::lemma_lows_same(b.low, kill(v.mem, id), v2.mem);
    crate::ef_seg::lemma_lows_trans(b.low, v.mem, kill(v.mem, id), v2.mem);
    assert forall|k: int| 0 <= k < n implies same_shape(v.mem.objs[k], #[trigger] v2.mem.objs[k]) && (b.rest.contains(k as nat) ==> v2.mem.objs[k] == v.mem.objs[k]) by {
        assert(v2.mem.objs[k] == kill(v.mem, id).objs[k]);
        if k == id && b.rest.contains(id) { assert(v2.mem.objs[k] == v.mem.objs[k]); }
    }
    assert forall|i: int| 0 <= i < v2.ob.len() implies v.ob.contains(#[trigger] v2.ob[i]) || v2.ob[i] >= n by { if i < v.ob.len() { assert(v.ob[i] == v2.ob[i]); } }
}

// ---- StorageDead ----

/// The terms of a state after a storage statement were there before.
proof fn lemma_died_in(ns: Seq<Node>, st: SSt, r: SSt, n: usize)
    requires died(st, r, n), st_in(ns, st),
    ensures st_in(ns, r),
{
    assert forall|i: int| 0 <= i < r.frs@.len() implies fr_in(ns, #[trigger] r.frs@[i]) by {
        assert(fr_in(ns, st.frs@[i]));
        if i < st.frs@.len() - 1 { assert(r.frs@.drop_last()[i] == st.frs@.drop_last()[i]); } else { assert(crate::ef_term::hushed1(st.frs@[i], n as int, r.frs@[i])); }
    }
    assert forall|i: int| 0 <= i < r.obs@.len() implies cks_in(ns, (#[trigger] r.obs@[i]).cs@) by { assert(cks_in(ns, st.obs@[i].cs@)); }
}

proof fn lemma_anew_in(ns: Seq<Node>, st: SSt, r: SSt, n: usize, z: usize, al: u64)
    requires anew(st, n, z, al, r), st_in(ns, st),
    ensures st_in(ns, r),
{
    let (w, h) = (st.frs@.len() - 1, st.obs@.len() as int);
    assert forall|i: int| 0 <= i < r.frs@.len() implies fr_in(ns, #[trigger] r.frs@[i]) by {
        assert(fr_in(ns, st.frs@[i]));
        if i < w { assert(r.frs@.drop_last()[i] == st.frs@.drop_last()[i]); } else {
            let (a, g) = (st.frs@[w], r.frs@[w]);
            assert forall|l: int| 0 <= l < g.locs@.len() implies ((#[trigger] g.locs@[l]) matches LK::Pub(t, _, _) ==> t < ns.len()) by { if l != n { assert(g.locs@[l] == a.locs@[l]); } }
        }
    }
    assert forall|i: int| 0 <= i < r.obs@.len() implies cks_in(ns, (#[trigger] r.obs@[i]).cs@) by {
        if i < h { assert(cks_in(ns, st.obs@[i].cs@)); assert(r.obs@.take(h)[i] == r.obs@[i]); }
    }
}

/// `StorageDead`.
pub fn st_dead(st: SSt, n: usize) -> (o: Option<SSt>)
    ensures o matches Some(r) ==> forall|w: Side, bd: Body, ns: Seq<Node>, f0: Seq<Fact>| #[trigger] stmt_goes(w, bd, StatementKind::StorageDead(n), ns, f0, st, ns, f0, r),
        o matches Some(r) ==> forall|ns: Seq<Node>| #[trigger] st_in(ns, st) ==> st_in(ns, r),
{
    let ghost s0 = st;
    assert(st.obs@.len() <= usize::MAX) by { let l = st.obs.len(); }
    let r = match dead(st, n) { Some(r) => r, None => return None };
    proof { assert forall|w: Side, bd: Body, ns: Seq<Node>, f0: Seq<Fact>| #[trigger] stmt_goes(w, bd, StatementKind::StorageDead(n), ns, f0, s0, ns, f0, r) by { thm_st_dead(w, bd, ns, f0, s0, r, n); }
        assert forall|ns: Seq<Node>| #[trigger] st_in(ns, s0) implies st_in(ns, r) by { lemma_died_in(ns, s0, r, n); } }
    Some(r)
}

pub open spec fn died(st: SSt, r: SSt, n: usize) -> bool {
    st.obs@.len() <= usize::MAX && st.frs@.len() > 0 && n < st.frs@.last().locs@.len() && hushed(st.frs@, n as int, r.frs@) && r.log == st.log && r.mark == st.mark && unloc(st.frs@.last().locs@[n as int], st.obs@, r.obs@)
}

pub proof fn thm_st_dead(w: Side, bd: Body, ns: Seq<Node>, f0: Seq<Fact>, st: SSt, r: SSt, n: usize)
    requires died(st, r, n),
    ensures stmt_goes(w, bd, StatementKind::StorageDead(n), ns, f0, st, ns, f0, r),
{
    hide(mir_ok);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, f0) && knows(w, b) implies exists|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>|
        #[trigger] comes(w, did(w, bd, p, StatementKind::StorageDead(n)), ns, f0, r, b, p, ch1, v1, o) by { lemma_dead_at(w, bd, ns, f0, st, r, n, b, v, p); }
    reveal(stmt_goes);
}

proof fn lemma_unloc_less(l: LK, obs: Seq<Ob>, obs2: Seq<Ob>)
    requires unloc(l, obs, obs2),
    ensures obs_less(obs, obs2),
{
    reveal(obs_less);
}

#[verifier::spinoff_prover]
proof fn lemma_dead_at(w: Side, bd: Body, ns: Seq<Node>, f0: Seq<Fact>, st: SSt, r: SSt, n: usize, b: Bk, v: Vw, p: Pt)
    requires died(st, r, n), mir_ok(ns, st, b, v, p), facts_ok(ns, b.q, f0),
    ensures exists|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>| #[trigger] comes(w, did(w, bd, p, StatementKind::StorageDead(n)), ns, f0, r, b, p, ch1, v1, o),
{
    hide(mir_ok);
    hide(st_ok);
    hide(laid);
    hide(crate::ef_place::sized);
    hide(crate::ef_term::kept);
    lemma_unloc_less(st.frs@.last().locs@[n as int], st.obs@, r.obs@);
    lemma_not_rest(ns, st, b, v, p, n as int);
    lemma_have(ns, st, b, v, p);
    let (x, fr) = (cx_of(b, v), p.c.stk.last());
    let id = fr.locs[n as int];
    let mem2 = kill(p.c.mem, id);
    let v2 = Vw { mem: mem2, ..v };
    let c2 = Cfg { mem: mem2, ..p.c };
    assert(p.c.stk.update(p.c.stk.len() - 1, fr) =~= p.c.stk);
    assert(mid(p.c, mem2, fr) == c2 && ends_so(b, c2));
    thm_dead_st(x, ns, b.q, st, r, b.f, p.c, n as nat);
    lemma_kill_lows(ns, st, b, v, p, n as int);
    lemma_grown_kill(b, v, id);
    assert(cx_of(b, v2) == (Cx { v: v2, ..x }));
    lemma_ch_refl(p.ch);
    lemma_grown(ns, st, r, b, v, v2, p, p.ch, c2);
    assert(amid(p, p.ch, mem2, fr) == (Pt { ch: p.ch, c: c2, ..p }));
    lemma_dead_did(w, bd, p, n);
    assert(comes(w, did(w, bd, p, StatementKind::StorageDead(n)), ns, f0, r, b, p, p.ch, v2, Ok((mem2, fr))));
}

/// The statement itself.
proof fn lemma_dead_did(w: Side, bd: Body, p: Pt, n: usize)
    requires n < p.c.stk.last().locs.len(),
    ensures ({ let fr = p.c.stk.last(); forall|e: EEnv| #[trigger] (did(w, bd, p, StatementKind::StorageDead(n)))(e) == Ok::<(Mem, EFr), Er>((kill(p.c.mem, fr.locs[n as int]), fr)) }),
{
    hide(ctmir::sem_eff_ev::place);
    hide(ctmir::sem_eff_ev::rval);
    hide(ctmir::sem_eff_ev::oper);
    hide(live);
}

// ---- StorageLive ----

/// `StorageLive`.
pub fn st_live(c: &Dump, bd: &Body, st: SSt, n: usize, pos: u64) -> (o: Option<SSt>)
    requires cx_ok(*c),
    ensures o matches Some(r) ==> forall|w: Side, ns: Seq<Node>, f0: Seq<Fact>| w.m == *c.m ==> #[trigger] stmt_goes(w, *bd, StatementKind::StorageLive(n), ns, f0, st, ns, f0, r),
        o matches Some(r) ==> forall|ns: Seq<Node>| #[trigger] st_in(ns, st) ==> st_in(ns, r),
{
    let ghost s0 = st;
    assert(st.obs@.len() <= usize::MAX) by { let l = st.obs.len(); }
    if n >= bd.locals.len() { return None; }
    let (z, al) = match x_szal(c, bd.locals[n].ty) { Some(p) => p, None => return None };
    if z > 0x8_0000 || al == 0 || 4096 % al != 0 { return None; }
    let r = match alive(st, n, z, al, pos) { Some(r) => r, None => return None };
    proof {
        assert forall|w: Side, ns: Seq<Node>, f0: Seq<Fact>| w.m == *c.m implies #[trigger] stmt_goes(w, *bd, StatementKind::StorageLive(n), ns, f0, s0, ns, f0, r) by {
            thm_st_live(w, *bd, ns, f0, s0, r, n, z, al);
        }
        assert forall|ns: Seq<Node>| #[trigger] st_in(ns, s0) implies st_in(ns, r) by { lemma_anew_in(ns, s0, r, n, z, al); }
    }
    Some(r)
}

pub open spec fn made(w: Side, bd: Body, st: SSt, r: SSt, n: usize, z: usize, al: u64) -> bool {
    st.obs@.len() <= usize::MAX && anew(st, n, z, al, r) && n < bd.locals@.len() && szal(w.m, bd.locals@[n as int].ty) == Some((z as nat, al as nat)) && small(z as nat, al as nat)
}

pub proof fn thm_st_live(w: Side, bd: Body, ns: Seq<Node>, f0: Seq<Fact>, st: SSt, r: SSt, n: usize, z: usize, al: u64)
    requires made(w, bd, st, r, n, z, al),
    ensures stmt_goes(w, bd, StatementKind::StorageLive(n), ns, f0, st, ns, f0, r),
{
    hide(mir_ok);
    hide(made);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, f0) && knows(w, b) implies exists|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>|
        #[trigger] comes(w, did(w, bd, p, StatementKind::StorageLive(n)), ns, f0, r, b, p, ch1, v1, o) by { lemma_live_at(w, bd, ns, f0, st, r, n, z, al, b, v, p); }
    reveal(stmt_goes);
}

/// The next object lies in the stretch of local `n`.
pub open spec fn put_one(b: Bk, p: Pt, n: usize, rr: nat) -> Ch { Ch { ob: p.ch.ob.push(Some(addr_in((b.f + locs_of(p.c.stk.drop_last()).len() + n) as nat, rr))), ..p.ch } }

/// `StorageLive` in MIR with the new object at `a`.
pub open spec fn lives(mem: Mem, fr: EFr, n: usize, a: nat, z: usize, al: nat) -> Result<(Mem, EFr), Er> {
    match new_obj(kill(mem, fr.locs[n as int]), Some(a), z as nat, al, OKind::Stack, blank(z as nat)) {
        Ok((id, m1)) => Ok((m1, EFr { locs: fr.locs.update(n as int, id), ..fr })),
        Err(r) => Err(r),
    }
}

/// An environment places the objects that are settled as they are settled.
pub proof fn lemma_put_at(w: Side, e: EEnv, ch: Ch, i: int)
    requires under(w, e, ch), 0 <= i < ch.ob.len(),
    ensures forall|sh: Seq<BShape>, z: nat, al: nat| sh.len() == i ==> #[trigger] (e.stack)(sh, z, al) == ch.ob[i],
{
    let (c1, f) = choose|c1: Ch, f: Nums| ch_le(ch, c1) && #[trigger] agrees(f, c1) && e == spot(w.fx, c1, f);
    assert(ch.ob[i] == c1.ob[i]);
}

/// Every environment to come runs the statement alike.
proof fn lemma_live_runs(w: Side, bd: Body, b: Bk, p: Pt, n: usize, z: usize, al: u64, rr: nat)
    requires p.ch.ob.len() == p.c.mem.objs.len(), n < p.c.stk.last().locs.len(), n < bd.locals@.len(), szal(w.m, bd.locals@[n as int].ty) == Some((z as nat, al as nat)),
    ensures ({
        let ch1 = put_one(b, p, n, rr);
        &&& ch_le(p.ch, ch1) && under(w, spot(w.fx, ch1, nums_of(ch1)), ch1)
        &&& forall|e: EEnv| #[trigger] under(w, e, ch1) ==> live(w.m, e, bd, p.c.mem, p.c.stk.last(), n as nat) == lives(p.c.mem, p.c.stk.last(), n, ch1.ob.last()->Some_0, z, al as nat)
        &&& forall|e: EEnv, sh: Seq<BShape>, y: nat, x: nat| under(w, e, ch1) && sh.len() == p.c.mem.objs.len() ==> #[trigger] (e.stack)(sh, y, x) == ch1.ob.last()
    }),
{
    hide(live);
    let (fr, ch1) = (p.c.stk.last(), put_one(b, p, n, rr));
    let a = ch1.ob.last()->Some_0;
    lemma_ch_refl(p.ch);
    crate::ef_run::lemma_prefix_push(p.ch.ob, Some(a));
    lemma_ch_refl(ch1);
    assert(agrees(nums_of(ch1), ch1));
    assert forall|e: EEnv, sh: Seq<BShape>, y: nat, x: nat| under(w, e, ch1) && sh.len() == p.c.mem.objs.len() implies #[trigger] (e.stack)(sh, y, x) == ch1.ob.last() by { lemma_put_at(w, e, ch1, p.ch.ob.len() as int); }
    assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies live(w.m, e, bd, p.c.mem, fr, n as nat) == lives(p.c.mem, fr, n, a, z, al as nat) by {
        lemma_live(w.m, e, bd, p.c.mem, fr, n as nat, a, z as nat, al as nat);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_live_at(w: Side, bd: Body, ns: Seq<Node>, f0: Seq<Fact>, st: SSt, r: SSt, n: usize, z: usize, al: u64, b: Bk, v: Vw, p: Pt)
    requires made(w, bd, st, r, n, z, al), mir_ok(ns, st, b, v, p), facts_ok(ns, b.q, f0),
    ensures exists|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>| #[trigger] comes(w, did(w, bd, p, StatementKind::StorageLive(n)), ns, f0, r, b, p, ch1, v1, o),
{
    lemma_not_rest(ns, st, b, v, p, n as int);
    lemma_have(ns, st, b, v, p);
    let rr = page_at(sp0(b.q), al as nat, r.obs@.last().pos);
    lemma_live_runs(w, bd, b, p, n, z, al, rr);
    let (x, fr, ch1) = (cx_of(b, v), p.c.stk.last(), put_one(b, p, n, rr));
    let (id, a) = (fr.locs[n as int], ch1.ob.last()->Some_0);
    let o = lives(p.c.mem, fr, n, a, z, al as nat);
    let run = did(w, bd, p, StatementKind::StorageLive(n));
    let e0 = spot(w.fx, ch1, nums_of(ch1));
    thm_alive(x, ns, b.q, st, r, b.f, w.m, e0, bd, p.c, n, rr, z, al);
    let (mem2, f2) = o->Ok_0;
    let v2 = Vw { mem: mem2, ob: v.ob.push(p.c.mem.objs.len()), ..v };
    let c2 = mid(p.c, mem2, f2);
    let u = Obj { addr: a, size: z as nat, align: al as nat, live: true, kind: OKind::Stack, wr: true, bytes: blank(z as nat) };
    lemma_kill_lows(ns, st, b, v, p, n as int);
    lemma_grown_live(b, v, id, u);
    assert(mem2.objs =~= kill(p.c.mem, id).objs.push(u));
    assert(ends_so(b, c2));
    lemma_grown(ns, st, r, b, v, v2, p, ch1, c2);
    assert(amid(p, ch1, mem2, f2) == (Pt { ch: ch1, c: c2, ..p }));
    assert(comes(w, run, ns, f0, r, b, p, ch1, v2, o));
}

} // verus!
