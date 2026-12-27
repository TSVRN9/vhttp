//! **A block of MIR that ends in the call of a leaf, against the machine's CALL of the routine** (docs/x86/calls.md §2.5, stage E7). The piece is: MIR's statements and the call's
//! evaluation (`ef_toleaf`), the pair at the routine's entry (the cut `c0`), the routine and MIR's leaf (`ef_piece_heap`, `ef_piece_sys`), the pair after the return (the cut `c1`,
//! `ef_left`), and here: MIR writes the result to its place and goes to the next block, which the machine does nothing for, and the pair is at the cut `c2`. An exchange with the kernel
//! may be in the middle, so the piece must end right there (`ef_go::lemma_last`).
use crate::ef_act::Tab;
#[cfg(verus_keep_ghost)]
use crate::ef_act::backed;
#[cfg(verus_keep_ghost)]
use crate::ef_callee::svs_ok;
use crate::ef_cut::*;
#[cfg(verus_keep_ghost)]
use crate::ef_end::{lemma_mir_like, st_like};
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use crate::ef_left::*;
use crate::ef_piece::Mid;
#[cfg(verus_keep_ghost)]
use crate::ef_piece::{is_leaf_of, moves, served, thm_leaf_piece};
#[cfg(verus_keep_ghost)]
use crate::ef_put::*;
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_sim::{How, Pt, Side};
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_term::{jumped, thm_jumped};
#[cfg(verus_keep_ghost)]
use crate::ef_toleaf::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::amid;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::mem_rep;
#[cfg(verus_keep_ghost)]
use crate::rt_more::lemma_leads_goes;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::szal;
use ctmir::sem_eff::{Cfg, EFr, Mem, Pl, AB};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::Leaf;
use ctmir::sem_eff_run::Tgt;
#[cfg(verus_keep_ghost)]
use crate::ef_cans::rds_told;
#[cfg(verus_keep_ghost)]
use crate::ef_act::has_held;
#[cfg(verus_keep_ghost)]
use crate::ef_act::has_old;
use vstd::prelude::*;

verus! {

// ---- MIR goes on after the return ----

/// What MIR makes of the state at `c1`: the chunks `cs` go to `d1` (`r`), and the last activation to block `k` (`r2`).
/// `a1` and `r1` are copies of the cut's terms and MIR state; `fs`, over `a3`, says also that the cut's places may be read.
pub ghost struct Then { pub a1: Arena, pub r1: SSt, pub d1: SPl, pub cs: Seq<Ck>, pub n: usize, pub a2: Arena, pub r: SSt, pub k: usize, pub r2: SSt, pub ids: Seq<usize>, pub ps: Seq<usize>, pub a3: Arena, pub fs: Seq<Fact> }

/// **What the check of the way from `c1` to `c2` shows.**
#[verifier::opaque]
pub open spec fn lands(t: Tab, c1: Stop, c2: Stop, y: Then) -> bool {
    &&& c1.f == c2.f && y.a1.ns@ == c1.a.ns@ && st_like(c1.st, y.r1) && puts(y.a1, y.r1, y.d1, y.cs, y.n, y.a2, y.r) && jumped(y.r, y.k, y.r2) && ext(c1.a, y.a2)
    &&& ms_in(c1.a.ns@, t.funs[c1.f as int].g.stk, c1.m) && facts_in(c1.a.ns@, c1.facts@) && ext(y.a2, y.a3) && st_in(y.a2.ns@, y.r2) && rds_told(c1.a.ns@, c1.cans@, y.a3.ns@, c1.facts@, y.fs)
    &&& joins(t, c2, y.a3.ns@, y.fs, c1.m, y.r2, y.ids, y.ps)
}

pub open spec fn jump(p: Pt, k: nat) -> Pt { Pt { c: Cfg { stk: p.c.stk.update(p.c.stk.len() - 1, EFr { bb: k, ..p.c.stk.last() }), ..p.c }, ..p } }

/// A jump of MIR.
#[verifier::spinoff_prover]
pub proof fn lemma_jump(ns: Seq<Node>, st: SSt, k: usize, r: SSt, b: Bk, v: Vw, p: Pt)
    requires mir_ok(ns, st, b, v, p), jumped(st, k, r),
    ensures mir_ok(ns, r, b, v, jump(p, k as nat)),
{
    hide(st_ok);
    thm_jumped(cx_of(b, v), ns, b.q, st, r, k, p.c);
}

/// The pair when MIR has written the result and jumped.
pub open spec fn p_then(p: Pt, pl: Pl, bs: Seq<AB>, k: usize) -> Pt { jump(p_put(p, pl, bs), k as nat) }

pub open spec fn b_then(t: Tab, c2: Stop, y: Then, b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>) -> Bk { next(t, c2, y.a3.ns@, y.ids, b, v_put(v, pl, bs), p_then(p, pl, bs, y.k)) }

/// **From the cut after the return to the next one.**
#[verifier::spinoff_prover]
pub proof fn thm_then(t: Tab, we: We, w: Side, c1: Stop, c2: Stop, y: Then, b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>)
    requires at(t, we, w, c1, b, v, p), lands(t, c1, c2, y), pl_ok(v, c1.a.ns@, b.q, y.d1, pl), cks_ok(v, c1.a.ns@, b.q, y.cs, bs), bs.len() == y.n,
    ensures at(t, we, w, c2, b_then(t, c2, y, b, v, p, pl, bs), v_next(v_put(v, pl, bs), y.ps), p_then(p, pl, bs, y.k)),
{
    hide(mir_ok);
    hide(pl_ok);
    hide(cks_ok);
    reveal(lands);
    let (g, v2, p2) = (t.funs[c1.f as int].g, v_put(v, pl, bs), p_then(p, pl, bs, y.k));
    lemma_mir_like(c1.a.ns@, c1.st, y.r1, b, v, p);
    thm_put(y.a1, y.r1, y.d1, y.cs, y.n, y.a2, y.r, b, v, p, pl, bs);
    lemma_jump(y.a2.ns@, y.r, y.k, y.r2, b, v2, p_put(p, pl, bs));
    lemma_ext_trans(c1.a, y.a2, y.a3);
    crate::ef_seg::lemma_mir_ext(y.a2, y.a3, y.r2, b, v2, p2);
    lemma_mac_ext(w, g, c1.a, y.a3, c1.m, b, p);
    assert(mac_ok(w, g, y.a3.ns@, c1.m, b, p2));
    lemma_facts_ext(c1.a, y.a3, c1.facts@);
    assert(facts_ok(y.a3.ns@, b.q, c1.facts@));
    thm_arrive(t, we, w, c2, y.a3.ns@, y.fs, c1.m, y.r2, y.ids, y.ps, b, v2, p2);
}

// ---- the piece ----

/// Both sides after the leaf, as a pair in the middle of MIR's block.
pub open spec fn mid_pt(pm: Pt, b: Mid) -> Pt { Pt { ch: b.ch, c: Cfg { mem: b.mem, io: b.io, ..pm.c }, s: b.s, k: b.k } }

/// **The piece ends at `c2`.** `p` was at the routine's entry with MIR before its block, `pm` with MIR at the call; the leaf took both to `m1`.
#[verifier::spinoff_prover]
pub proof fn thm_ends(w: Side, inv: spec_fn(Pt) -> bool, g: Went, l: Leaf, p: Pt, ch1: crate::ef_sim::Ch, mem: Mem, fr: EFr, tg: Tgt, d: Pl, k: usize, m1: Mid, bs: Seq<AB>, h: How)
    requires
        ch_le(p.ch, ch1), p.c.stk.len() > 0, is_leaf_of(w, tg, l), served(w, Mid { ch: ch1, mem, io: p.c.io, s: p.s, k: p.k }, tg, l, d.ty, m1, bs, h), h.b >= 1,
        forall|e: ctmir::sem_eff::EEnv| #[trigger] follows(w.fx, e, ch1, p.c.io) ==> crate::ef_piece::comes_to(w, p, e, mem, fr, tg, d, Some(k as nat)),
        fits(w.m, m1.mem, d), szal(w.m, d.ty) matches Some((n, _)) && bs.len() == n,
        inv(p_then(mid_pt(amid(p, ch1, mem, fr), m1), d, bs, k)),
    ensures goal(w, inv, p, g),
{
    let a = Mid { ch: ch1, mem, io: p.c.io, s: p.s, k: p.k };
    let (q, q2) = (Pt { ch: ch1, ..p }, p_then(mid_pt(amid(p, ch1, mem, fr), m1), d, bs, k));
    let still = How { a: 0, b: 0, tr: seq![], cs: seq![] };
    crate::mem_run::lemma_goes_refl(w.z, p.s);
    crate::mem_run::lemma_goes_refl(w.z, m1.s);
    lemma_leads_goes(w.z, w.z, p.s, p.k, p.s, seq![], 0);
    lemma_leads_goes(w.z, w.z, m1.s, m1.k, m1.s, seq![], 0);
    assert(moves(w, a, m1, h)) by { reveal(served); }
    let m2 = set_to(m1.mem, d, bs);
    assert(q2.c.stk =~= p.c.stk.update(p.c.stk.len() - 1, EFr { bb: k as nat, ..fr }));
    assert forall|e: ctmir::sem_eff::EEnv| #[trigger] follows(w.fx, e, m1.ch, m1.io) implies crate::ef_piece::comes_to(w, q, e, mem, fr, tg, d, Some(k as nat)) && ctmir::sem_eff_ev::set(w.m, e, m1.mem, d, bs) == Ok::<Mem, ctmir::sem_eff::Er>(m2) by {
        lemma_follows_less(w.fx, e, ch1, p.c.io, m1.ch, m1.io);
        assert(!e.strict) by { reveal(follows); }
        lemma_set(w.m, e, m1.mem, d, bs);
    }
    let h2 = thm_leaf_piece(w, q, a, l, tg, m1, bs, fr, d, k as nat, m2, q2, still, h, still);
    assert(part(w, q, q2, h2) && h2.a >= 1 && h2.b >= 1) by { reveal(part); reveal(piece); }
    lemma_last(w, inv, q, q2, h2, g);
    assert(on(w, p, q, 0, 0, seq![])) by { reveal(crate::ef_run::adv); }
    lemma_back(w, inv, p, q, 0, 0, seq![], g);
}

// ---- the whole of it, for whatever leaf ----

/// The place `d`, on the terms of MIR's call, is `d1` on those of the cut after the return. `ids`, `ps`: how the state at the call became that at `c0`.
#[verifier::opaque]
pub open spec fn dest_to(c1: Stop, ns: Seq<Node>, fs: Seq<Fact>, ids: Seq<usize>, ps: Seq<usize>, d: SPl, d1: SPl) -> bool {
    forall|q: Rho, ws: Seq<u64>| q.vars.len() >= V_CUT && ws.len() == 9 && #[trigger] facts_ok(ns, q, fs) ==> pl_same(c1.a.ns@, #[trigger] q_after(vars_at(ns, q, ids), ws), d1, ns, q, d, ps)
}

/// A place in the state of the next cut.
#[verifier::spinoff_prover]
proof fn lemma_pl_next(v: Vw, ps: Seq<usize>, cs: Seq<Node>, q2: Rho, q3: Rho, c: SPl, ns: Seq<Node>, q: Rho, k: SPl, pl: Pl)
    requires pl_ok(v, ns, q, k, pl), pl_same(cs, q3, c, ns, q, k, ps), vals_same(cs, q2, q3), forall|i: int| 0 <= i < ps.len() ==> #[trigger] ps[i] < v.ob.len(),
    ensures pl_ok(v_next(v, ps), cs, q2, c, pl),
{
    hide(crate::eff_abi::ptr_rep);
}

/// The leaf left MIR's private objects alone, and every other where it was.
#[verifier::spinoff_prover]
proof fn lemma_left_objs(we: We, need: u64, l: crate::eff_abi::Lie, p: Pt, l1: crate::eff_abi::Lie, p1: Pt)
    requires left(we, need, l, p, l1, p1),
    ensures ({
        let (m0, m1) = (p.c.mem, p1.c.mem);
        crate::ef_leaf::ptrs_kept(we.kn, m0, l, m1, l1) && m0.objs.len() <= m1.objs.len()
            && forall|j: nat| j < m0.objs.len() ==> (#[trigger] m1.objs[j as int]).addr == m0.objs[j as int].addr && ((l.at)(j) is None ==> m1.objs[j as int] == m0.objs[j as int])
    }),
{
    hide(mem_rep);
    hide(crate::ef_leaf::ptrs_kept);
    reveal(left);
    reveal(crate::ef_older::older);
    let (m0, m1) = (p.c.mem, p1.c.mem);
    assert forall|j: nat| j < m0.objs.len() implies (#[trigger] m1.objs[j as int]).addr == m0.objs[j as int].addr && ((l.at)(j) is None ==> m1.objs[j as int] == m0.objs[j as int]) by {
        assert(crate::ef_older::aged(m0.objs[j as int], m1.objs[j as int], m0.log.len() == m1.log.len()));
        assert((l1.at)(j) == (l.at)(j));
    }
}

/// What is known where MIR makes the call and the machine is at the routine's entry.
pub open spec fn calls(t: Tab, we: We, w: Side, c0: Stop, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, ids: Seq<usize>, ps: Seq<usize>, b: Bk, v: Vw, pm: Pt) -> bool {
    crate::ef_cut::ends(t, we, w, c0, ns, fs, m, st, ids, ps, b, v, pm)
}

/// The pair at the routine's entry.
pub open spec fn b_at(t: Tab, c0: Stop, ns: Seq<Node>, ids: Seq<usize>, b: Bk, v: Vw, pm: Pt) -> Bk { next(t, c0, ns, ids, b, v, pm) }

/// The place of the result after the return.
#[verifier::spinoff_prover]
proof fn lemma_dest(t: Tab, we: We, w: Side, c0: Stop, c1: Stop, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, ids: Seq<usize>, ps: Seq<usize>, need: u64, b: Bk, v: Vw, pm: Pt, l1: crate::eff_abi::Lie, p1: Pt, d: SPl, d1: SPl, pl: Pl)
    requires
        calls(t, we, w, c0, ns, fs, m, st, ids, ps, b, v, pm), left(we, need, v.l, pm, l1, p1), dest_to(c1, ns, fs, ids, ps, d, d1), plain(c1.a.ns@),
        pl_ok(v, ns, b.q, d, pl),
    ensures pl_ok(v_left(v_next(v, ps), l1, p1), c1.a.ns@, b_left(t, c0, b_at(t, c0, ns, ids, b, v, pm), v_next(v, ps), l1, p1).q, d1, pl),
{
    hide(crate::eff_abi::ptr_rep);
    hide(crate::ef_leaf::ptrs_kept);
    hide(mem_rep);
    hide(pl_ok);
    let (v0, b0, n1) = (v_next(v, ps), b_at(t, c0, ns, ids, b, v, pm), c1.a.ns@);
    let (q3, q1, v1) = (q_after(vars_at(ns, b.q, ids), words(p1.s)), b_left(t, c0, b0, v0, l1, p1).q, v_left(v0, l1, p1));
    assert(pl_same(n1, q3, d1, ns, b.q, d, ps)) by { reveal(dest_to); reveal(mir_ok); }
    assert(vals_same(n1, q1, q3)) by { assert forall|i: usize| #[trigger] val(n1, q1, i) == val(n1, q3, i) by { lemma_plain(n1, q1, q3, i); } }
    assert(ps.len() == c0.st.obs@.len() && picks(ps, st.obs@.len())) by { reveal(joins); lemma_sane(t, we, w, c0.f as nat, ns, m, b, pm); }
    lemma_pl_next(v, ps, n1, q1, q3, d1, ns, b.q, d, pl);
    lemma_left_objs(we, need, v.l, pm, l1, p1);
    assert(we.kn == v.kn) by { reveal(begun); }
    crate::ef_act::lemma_pl_view(v0, v1, n1, q1, d1, pl);
}

/// A result may be written where it might before the leaf ran.
#[verifier::spinoff_prover]
proof fn lemma_fits_left(m: ctmir::mir::MirCrate, we: We, need: u64, ns: Seq<Node>, st: SSt, q: Rho, v: Vw, pm: Pt, l1: crate::eff_abi::Lie, p1: Pt, d: SPl, pl: Pl)
    requires
        left(we, need, v.l, pm, l1, p1), v.mem == pm.c.mem, pl_ok(v, ns, q, d, pl), obs_ok(v, ns, q, st.obs@), fits(m, pm.c.mem, pl),
        d.p is Own || (szal(m, d.ty) matches Some((n, _)) && n == 0),
    ensures fits(m, p1.c.mem, pl),
{
    hide(szal);
    hide(crate::eff_abi::ptr_rep);
    hide(cks_ok);
    lemma_left_objs(we, need, v.l, pm, l1, p1);
    if let PK::Own { ob, .. } = d.p {
        let id = v.ob[ob as int];
        assert(crate::ef_mem::private(v.mem, v.l, id));
        assert(p1.c.mem.objs[id as int] == pm.c.mem.objs[id as int]);
    }
}

/// What the leaf did: `m1` is where both sides are after it, `l1` where the machine has the objects then, `bs` the result.
pub open spec fn did(w: Side, we: We, need: u64, l: Leaf, v: Vw, p: Pt, ch1: crate::ef_sim::Ch, mem: Mem, fr: EFr, tg: Tgt, d: Pl, m1: Mid, l1: crate::eff_abi::Lie, bs: Seq<AB>, h: How) -> bool {
    let pm = amid(p, ch1, mem, fr);
    served(w, Mid { ch: ch1, mem, io: p.c.io, s: p.s, k: p.k }, tg, l, d.ty, m1, bs, h) && h.b >= 1 && (l is Syscall || we.heap) && left(we, need, v.l, pm, l1, mid_pt(pm, m1)) && (l is Dealloc ==> crate::ef_olds::gentle(we.kn, need, pm, mid_pt(pm, m1))) && (l is Alloc || l is AllocZ ==> crate::ef_olds::gains(we.kn, need, pm, mid_pt(pm, m1)))
}

/// The three cuts of a leaf's call, and what the checks show of the way between them.
pub ghost struct Way { pub c0: Stop, pub c1: Stop, pub c2: Stop, pub k: u64, pub need: u64, pub ids: Seq<usize>, pub ps: Seq<usize>, pub y: Then }

pub open spec fn way(w: Side, t: Tab, ns: Seq<Node>, fs: Seq<Fact>, c: LCall, x: Way) -> bool {
    &&& comes_back(t, x.c0, x.c1, x.k, x.need) && lands(t, x.c1, x.c2, x.y) && dest_to(x.c1, ns, fs, x.ids, x.ps, c.d, x.y.d1) && c.k == Some(x.y.k)
    &&& szal(w.m, c.d.ty) matches Some((n, _)) && x.y.n == n && (c.d.p is Own || n == 0)
}

/// The view and the piece at the cut after the return.
pub open spec fn v_back(x: Way, v: Vw, l1: crate::eff_abi::Lie, p1: Pt) -> Vw { v_left(v_next(v, x.ps), l1, p1) }

pub open spec fn b_back(t: Tab, x: Way, ns: Seq<Node>, b: Bk, v: Vw, pm: Pt, l1: crate::eff_abi::Lie, p1: Pt) -> Bk { b_left(t, x.c0, b_at(t, x.c0, ns, x.ids, b, v, pm), v_next(v, x.ps), l1, p1) }

/// A leaf from which the caller must find the memory as it was is one that does no more than give a block back; one from which it must find what it holds, a new block.
pub open spec fn soft_ok(t: Tab, x: Way, l: Leaf) -> bool {
    let (u, es) = (t.funs[x.c0.f as int], x.c1.cans@);
    l is Exit || (u.still ==> l is Dealloc) && (u.keeps ==> l is Alloc || l is AllocZ) && if l is Dealloc { !has_held(es) } else if l is Alloc || l is AllocZ { backed(es) } else { !has_old(es) && !has_held(es) }
}

/// The pair at the cut after the return, with the place of the result.
#[verifier::spinoff_prover]
pub proof fn lemma_back_at(t: Tab, we: We, w: Side, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way, b: Bk, v: Vw, pm: Pt, l1: crate::eff_abi::Lie, p1: Pt, d: Pl)
    requires calls(t, we, w, x.c0, ns, fs, m, st, x.ids, x.ps, b, v, pm), way(w, t, ns, fs, c, x), left(we, x.need, v.l, pm, l1, p1), pl_ok(v, ns, b.q, c.d, d), kindly(t, we, x.c0, x.c1, x.need, pm, p1),
    ensures at(t, we, w, x.c1, b_back(t, x, ns, b, v, pm, l1, p1), v_back(x, v, l1, p1), p1), pl_ok(v_back(x, v, l1, p1), x.c1.a.ns@, b_back(t, x, ns, b, v, pm, l1, p1).q, x.y.d1, d),
{
    let (v0, b0) = (v_next(v, x.ps), b_at(t, x.c0, ns, x.ids, b, v, pm));
    thm_arrive(t, we, w, x.c0, ns, fs, m, st, x.ids, x.ps, b, v, pm);
    assert(plain(x.c1.a.ns@)) by { reveal(comes_back); }
    assert(v.mem == pm.c.mem && b0.s0.mem == pm.s.mem && b0.s0.wr == pm.s.wr) by { reveal(mir_ok); }
    thm_left(t, we, w, x.c0, x.c1, x.k, x.need, b0, v0, pm, l1, p1);
    lemma_dest(t, we, w, x.c0, x.c1, ns, fs, m, st, x.ids, x.ps, x.need, b, v, pm, l1, p1, c.d, x.y.d1, d);
}

#[verifier::spinoff_prover]
proof fn lemma_place_left(t: Tab, we: We, w: Side, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way, b: Bk, v: Vw, pm: Pt, l1: crate::eff_abi::Lie, p1: Pt, d: Pl)
    requires calls(t, we, w, x.c0, ns, fs, m, st, x.ids, x.ps, b, v, pm), way(w, t, ns, fs, c, x), left(we, x.need, v.l, pm, l1, p1), pl_ok(v, ns, b.q, c.d, d), fits(w.m, pm.c.mem, d),
    ensures fits(w.m, p1.c.mem, d), d.ty == c.d.ty,
{
    hide(szal);
    hide(fits);
    hide(mac_ok);
    hide(cks_ok);
    assert(v.mem == pm.c.mem && obs_ok(v, ns, b.q, st.obs@));
    lemma_fits_left(w.m, we, x.need, ns, st, b.q, v, pm, l1, p1, c.d, d);
}

/// The pair at the last cut.
#[verifier::spinoff_prover]
proof fn lemma_at_last(t: Tab, we: We, w: Side, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way, b: Bk, v: Vw, pm: Pt, l1: crate::eff_abi::Lie, p1: Pt, d: Pl, bs: Seq<AB>)
    requires
        calls(t, we, w, x.c0, ns, fs, m, st, x.ids, x.ps, b, v, pm), way(w, t, ns, fs, c, x), left(we, x.need, v.l, pm, l1, p1), pl_ok(v, ns, b.q, c.d, d), bs.len() == x.y.n, kindly(t, we, x.c0, x.c1, x.need, pm, p1),
        cks_ok(v_back(x, v, l1, p1), x.c1.a.ns@, b_back(t, x, ns, b, v, pm, l1, p1).q, x.y.cs, bs),
    ensures ends_at(t, we, w, x.c2, p_then(p1, d, bs, x.y.k)),
{
    lemma_back_at(t, we, w, ns, fs, m, st, c, x, b, v, pm, l1, p1, d);
    thm_then(t, we, w, x.c1, x.c2, x.y, b_back(t, x, ns, b, v, pm, l1, p1), v_back(x, v, l1, p1), p1, d, bs);
}

/// The pair `p` is at the cut `c`, of whatever piece.
pub open spec fn ends_at(t: Tab, we: We, w: Side, c: Stop, p: Pt) -> bool { exists|b: Bk, v: Vw| #[trigger] at(t, we, w, c, b, v, p) }

/// `inv` holds of every pair at the cut `c`.
#[verifier::opaque]
pub open spec fn holds_at(t: Tab, we: We, w: Side, c: Stop, inv: spec_fn(Pt) -> bool) -> bool { forall|p: Pt| #[trigger] ends_at(t, we, w, c, p) ==> inv(p) }

#[verifier::spinoff_prover]
pub proof fn lemma_inv(t: Tab, we: We, w: Side, c: Stop, inv: spec_fn(Pt) -> bool, p: Pt)
    requires holds_at(t, we, w, c, inv), ends_at(t, we, w, c, p),
    ensures inv(p),
{
    hide(ends_at);
    reveal(holds_at);
}

/// `thm_ends` for a block that came to the leaf.
#[verifier::spinoff_prover]
proof fn lemma_run_to(t: Tab, we: We, k: usize, c2: Stop, w: Side, inv: spec_fn(Pt) -> bool, g: Went, l: Leaf, c: LCall, ns: Seq<Node>, fs: Seq<Fact>, st: SSt, b: Bk, v: Vw, p: Pt, ch1: crate::ef_sim::Ch, mem: Mem, fr: EFr, tg: Tgt, d: Pl, m1: Mid, bs: Seq<AB>, h: How)
    requires
        to_leaf(w, l, c, ns, fs, st, b, p, ch1, v, Ok((mem, fr, tg, d))), p.c.stk.len() > 0, h.b >= 1, c.k == Some(k),
        served(w, Mid { ch: ch1, mem, io: p.c.io, s: p.s, k: p.k }, tg, l, d.ty, m1, bs, h), fits(w.m, m1.mem, d), d.ty == c.d.ty,
        szal(w.m, c.d.ty) matches Some((n, _)) && bs.len() == n, holds_at(t, we, w, c2, inv), ends_at(t, we, w, c2, p_then(mid_pt(amid(p, ch1, mem, fr), m1), d, bs, k)),
    ensures goal(w, inv, p, g),
{
    assert(is_leaf_of(w, tg, l)) by { reveal(calls_leaf); }
    lemma_inv(t, we, w, c2, inv, p_then(mid_pt(amid(p, ch1, mem, fr), m1), d, bs, k));
    thm_ends(w, inv, g, l, p, ch1, mem, fr, tg, d, k, m1, bs, h);
}

/// What the hypotheses of `thm_leaf` say, one by one.
#[verifier::spinoff_prover]
proof fn lemma_open(w: Side, t: Tab, we: We, ns: Seq<Node>, fs: Seq<Fact>, st: SSt, c: LCall, x: Way, l: Leaf, b: Bk, v: Vw, p: Pt, ch1: crate::ef_sim::Ch, mem: Mem, fr: EFr, tg: Tgt, d: Pl, m1: Mid, l1: crate::eff_abi::Lie, bs: Seq<AB>, h: How)
    requires way(w, t, ns, fs, c, x), to_leaf(w, l, c, ns, fs, st, b, p, ch1, v, Ok((mem, fr, tg, d))), did(w, we, x.need, l, v, p, ch1, mem, fr, tg, d, m1, l1, bs, h), bs.len() == x.y.n,
    ensures
        pl_ok(v, ns, b.q, c.d, d), fits(w.m, amid(p, ch1, mem, fr).c.mem, d), left(we, x.need, v.l, amid(p, ch1, mem, fr), l1, mid_pt(amid(p, ch1, mem, fr), m1)), h.b >= 1,
        served(w, Mid { ch: ch1, mem, io: p.c.io, s: p.s, k: p.k }, tg, l, d.ty, m1, bs, h), szal(w.m, c.d.ty) matches Some((n, _)) && bs.len() == n,
{
    hide(mir_ok);
}

/// **A block of MIR whose terminator calls a leaf, and the machine at the routine's entry: the runs come to the cut `c2`**, if the leaf is defined and the routine did it (`did`).
/// `inv` holds of every pair at that cut. The result must be the chunks `y.cs` at the cut after the return.
#[verifier::spinoff_prover]
pub proof fn thm_leaf(t: Tab, we: We, w: Side, inv: spec_fn(Pt) -> bool, g: Went, l: Leaf, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way, b: Bk, v: Vw, p: Pt,
    ch1: crate::ef_sim::Ch, mem: Mem, fr: EFr, tg: Tgt, d: Pl, m1: Mid, l1: crate::eff_abi::Lie, bs: Seq<AB>, h: How)
    requires
        way(w, t, ns, fs, c, x), calls(t, we, w, x.c0, ns, fs, m, st, x.ids, x.ps, b, v, amid(p, ch1, mem, fr)), p.c.stk.len() > 0,
        to_leaf(w, l, c, ns, fs, st, b, p, ch1, v, Ok((mem, fr, tg, d))), did(w, we, x.need, l, v, p, ch1, mem, fr, tg, d, m1, l1, bs, h), bs.len() == x.y.n,
        cks_ok(v_back(x, v, l1, mid_pt(amid(p, ch1, mem, fr), m1)), x.c1.a.ns@, b_back(t, x, ns, b, v, amid(p, ch1, mem, fr), l1, mid_pt(amid(p, ch1, mem, fr), m1)).q, x.y.cs, bs),
        holds_at(t, we, w, x.c2, inv), soft_ok(t, x, l), !(l is Exit),
    ensures goal(w, inv, p, g),
{
    let pm = amid(p, ch1, mem, fr);
    let p1 = mid_pt(pm, m1);
    lemma_open(w, t, we, ns, fs, st, c, x, l, b, v, p, ch1, mem, fr, tg, d, m1, l1, bs, h);
    lemma_place_left(t, we, w, ns, fs, m, st, c, x, b, v, pm, l1, p1, d);
    lemma_at_last(t, we, w, ns, fs, m, st, c, x, b, v, pm, l1, p1, d, bs);
    lemma_run_to(t, we, x.y.k, x.c2, w, inv, g, l, c, ns, fs, st, b, v, p, ch1, mem, fr, tg, d, m1, bs, h);
}

} // verus!
