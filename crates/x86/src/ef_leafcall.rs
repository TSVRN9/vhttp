//! **A block of MIR that ends in the call of a leaf, against the machine's CALL of the routine** (docs/x86/calls.md §2.5, stage E7). The piece is: MIR's statements and the call's
//! evaluation (`ef_toleaf`), the pair at the routine's entry (the cut `c0`), the routine and MIR's leaf (`ef_piece_heap`, `ef_piece_sys`), the pair after the return (the cut `c1`,
//! `ef_left`), and here: MIR writes the result to its place and goes to the next block, which the machine does nothing for, and the pair is at the cut `c2`. An exchange with the kernel
//! may be in the middle, so the piece must end right there (`ef_go::lemma_last`).
use crate::ef_act::Tab;
use crate::ef_cut::*;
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
use vstd::prelude::*;

verus! {

// ---- MIR goes on after the return ----

/// What MIR makes of the state at `c1`: the chunks `cs` go to `d1` (`r`), and the last activation to block `k` (`r2`).
pub ghost struct Then { pub d1: SPl, pub cs: Seq<Ck>, pub n: usize, pub a2: Arena, pub r: SSt, pub k: usize, pub r2: SSt, pub ids: Seq<usize>, pub ps: Seq<usize> }

/// **What the check of the way from `c1` to `c2` shows.**
#[verifier::opaque]
pub open spec fn lands(t: Tab, c1: Stop, c2: Stop, y: Then) -> bool {
    &&& c1.f == c2.f && puts(c1.a, c1.st, y.d1, y.cs, y.n, y.a2, y.r) && jumped(y.r, y.k, y.r2) && ext(c1.a, y.a2)
    &&& ms_in(c1.a.ns@, t.funs[c1.f as int].g.stk, c1.m) && facts_in(c1.a.ns@, c1.facts@) && joins(t, c2, y.a2.ns@, c1.facts@, c1.m, y.r2, y.ids, y.ps)
}

pub open spec fn jump(p: Pt, k: nat) -> Pt { Pt { c: Cfg { stk: p.c.stk.update(p.c.stk.len() - 1, EFr { bb: k, ..p.c.stk.last() }), ..p.c }, ..p } }

/// A jump of MIR.
pub proof fn lemma_jump(ns: Seq<Node>, st: SSt, k: usize, r: SSt, b: Bk, v: Vw, p: Pt)
    requires mir_ok(ns, st, b, v, p), jumped(st, k, r),
    ensures mir_ok(ns, r, b, v, jump(p, k as nat)),
{
    hide(st_ok);
    thm_jumped(cx_of(b, v), ns, b.q, st, r, k, p.c);
}

/// The pair when MIR has written the result and jumped.
pub open spec fn p_then(p: Pt, pl: Pl, bs: Seq<AB>, k: usize) -> Pt { jump(p_put(p, pl, bs), k as nat) }

pub open spec fn b_then(t: Tab, c2: Stop, y: Then, b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>) -> Bk { next(t, c2, y.a2.ns@, y.ids, b, v_put(v, pl, bs), p_then(p, pl, bs, y.k)) }

/// **From the cut after the return to the next one.**
pub proof fn thm_then(t: Tab, we: We, w: Side, c1: Stop, c2: Stop, y: Then, b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>)
    requires at(t, we, w, c1, b, v, p), lands(t, c1, c2, y), pl_ok(v, c1.a.ns@, b.q, y.d1, pl), cks_ok(v, c1.a.ns@, b.q, y.cs, bs), bs.len() == y.n,
    ensures at(t, we, w, c2, b_then(t, c2, y, b, v, p, pl, bs), v_next(v_put(v, pl, bs), y.ps), p_then(p, pl, bs, y.k)),
{
    hide(mir_ok);
    hide(pl_ok);
    hide(cks_ok);
    reveal(lands);
    let (g, v2, p2) = (t.funs[c1.f as int].g, v_put(v, pl, bs), p_then(p, pl, bs, y.k));
    thm_put(c1.a, c1.st, y.d1, y.cs, y.n, y.a2, y.r, b, v, p, pl, bs);
    lemma_jump(y.a2.ns@, y.r, y.k, y.r2, b, v2, p_put(p, pl, bs));
    lemma_mac_ext(w, g, c1.a, y.a2, c1.m, b, p);
    assert(mac_ok(w, g, y.a2.ns@, c1.m, b, p2));
    lemma_facts_ext(c1.a, y.a2, c1.facts@);
    assert(facts_ok(y.a2.ns@, b.q, c1.facts@));
    thm_arrive(t, we, w, c2, y.a2.ns@, c1.facts@, c1.m, y.r2, y.ids, y.ps, b, v2, p2);
}

// ---- the piece ----

/// Both sides after the leaf, as a pair in the middle of MIR's block.
pub open spec fn mid_pt(pm: Pt, b: Mid) -> Pt { Pt { ch: b.ch, c: Cfg { mem: b.mem, io: b.io, ..pm.c }, s: b.s, k: b.k } }

/// **The piece ends at `c2`.** `p` was at the routine's entry with MIR before its block, `pm` with MIR at the call; the leaf took both to `m1`.
pub proof fn thm_ends(w: Side, inv: spec_fn(Pt) -> bool, g: Went, l: Leaf, p: Pt, ch1: crate::ef_sim::Ch, mem: Mem, fr: EFr, tg: Tgt, d: Pl, k: usize, m1: Mid, bs: Seq<AB>, h: How)
    requires
        ch_le(p.ch, ch1), p.c.stk.len() > 0, is_leaf_of(w, tg, l), served(w, Mid { ch: ch1, mem, io: p.c.io, s: p.s, k: p.k }, tg, l, d.ty, m1, bs, h), h.b >= 1,
        forall|e: ctmir::sem_eff::EEnv| #[trigger] follows(w.fx, e, ch1, p.c.io) ==> crate::ef_piece::comes_to(w, p, e, mem, fr, tg, d, Some(k as nat)),
        fits(w.m, m1.mem, d), szal(w.m, d.ty) matches Some((n, _)) && bs.len() == n,
        inv(p_then(mid_pt(amid(p, ch1, mem, fr), m1), d, bs, k)),
    ensures goal(w, inv, p, g),
{
    hide(szal);
    hide(is_leaf_of);
    hide(follows);
    hide(fits);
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

} // verus!
