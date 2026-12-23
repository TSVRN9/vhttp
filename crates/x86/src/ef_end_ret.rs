//! **`Return` of an activation that was unfolded in place** (docs/x86/calls.md §2.3, stage E4): the result is read, the locals die, the result goes where the caller wants it, and the
//! caller goes on. The return of the activation that the machine's own began with ends the piece, and is `ef_back`'s.
use crate::ef_branch::Br;
#[cfg(verus_keep_ghost)]
use crate::ef_branch::open_to;
use crate::ef_callee::SV;
use crate::ef_end::*;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::{laid, left, locs_at, locs_of};
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
use crate::ef_into::*;
#[cfg(verus_keep_ghost)]
use crate::ef_life::*;
#[cfg(verus_keep_ghost)]
use crate::ef_older::{lemma_older_kill, lemma_older_refl, lemma_older_trans, older};
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_term::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::mir::{Body, MirCrate, Operand, TerminatorKind};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::oper;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_jump::{back, hand, is_res, lemma_return, set0};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{at, stop, term};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::Cx as Dump;
use vstd::prelude::*;

verus! {

// ---- the locals die ----

proof fn lemma_older_all(mem: Mem, ids: Seq<nat>, n: nat)
    ensures older(mem, kill_all(mem, ids, n)),
    decreases n,
{
    if n == 0 || n > ids.len() { lemma_older_refl(mem); } else {
        lemma_older_all(mem, ids, (n - 1) as nat);
        let m1 = kill_all(mem, ids, (n - 1) as nat);
        lemma_older_kill(m1, ids[n - 1]);
        lemma_older_trans(mem, m1, kill(m1, ids[n - 1]));
    }
}

/// `p` once the last activation is gone.
pub open spec fn p_gone(p: Pt) -> Pt { Pt { c: Cfg { mem: left(p.c.mem, p.c.stk.last()), stk: p.c.stk.drop_last(), io: p.c.io }, ..p } }

pub open spec fn v_gone(v: Vw, p: Pt) -> Vw { Vw { mem: left(p.c.mem, p.c.stk.last()), ..v } }

/// The state `r` is `st` without its last activation `f`.
pub open spec fn popped(st: SSt, r: SSt, f: SFr) -> bool { st.frs@.len() > 0 && f == st.frs@.last() && r.frs@ == st.frs@.drop_last() && r.log == st.log && r.mark == st.mark && without(f, st.obs@, r.obs@) }

/// The locals of the last activation, and no others, are dead: none is private to an activation below.
proof fn lemma_gone_grown(ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt)
    requires mir_ok(ns, st, b, v, p), st.frs@.len() > 0,
    ensures grown(b, v, v_gone(v, p)),
{
    hide(mir_ok);
    lemma_have(ns, st, b, v, p);
    let (fr, n) = (p.c.stk.last(), v.mem.objs.len());
    let m1 = left(v.mem, fr);
    lemma_older_all(v.mem, fr.locs, fr.locs.len());
    lemma_who_dies(v.mem, fr.locs, fr.locs.len());
    assert(fr.locs.take(fr.locs.len() as int) =~= fr.locs);
    let g = |k: nat| fr.locs.take(fr.locs.len() as int).contains(k);
    assert(less(v.mem, m1, g));
    assert(fr.locs.len() == st.frs@.last().locs@.len()) by { lemma_last_frame(ns, st, b, v, p); }
    assert forall|k: int| 0 <= k < n implies same_shape(v.mem.objs[k], #[trigger] m1.objs[k]) && (b.rest.contains(k as nat) ==> m1.objs[k] == v.mem.objs[k]) by {
        assert(m1.objs[k] == (Obj { live: v.mem.objs[k].live && !g(k as nat), ..v.mem.objs[k] }));
        if b.rest.contains(k as nat) && g(k as nat) {
            let i = choose|i: int| 0 <= i < fr.locs.len() && fr.locs[i] == k;
            lemma_not_rest(ns, st, b, v, p, i);
        }
    }
    assert forall|i: int| 0 <= i < v.ob.len() implies v.ob.contains(#[trigger] v.ob[i]) by {}
}

proof fn lemma_last_frame(ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt)
    requires mir_ok(ns, st, b, v, p), st.frs@.len() > 0,
    ensures p.c.stk.last().locs.len() == st.frs@.last().locs@.len(), p.c.stk.len() == b.low.len() + st.frs@.len(),
{
    hide(obs_ok);
    hide(mark_ok);
    let k = st.frs@.len() - 1;
    assert(fr_ok(v, ns, b.q, st.frs@[k], p.c.stk[b.low.len() + k]));
}

/// **The relation once the last activation is gone**, and where its result goes.
proof fn lemma_gone_ok(ns: Seq<Node>, st: SSt, r: SSt, f: SFr, b: Bk, v: Vw, p: Pt)
    requires mir_ok(ns, st, b, v, p), popped(st, r, f), st.frs@.len() > 1, st.obs@.len() <= usize::MAX,
    ensures mir_ok(ns, r, b, v_gone(v, p), p_gone(p)), crate::ef_term::kept(v, v_gone(v, p)), fr_ok(v_gone(v, p), ns, b.q, f, p.c.stk.last()),
{
    hide(mir_ok);
    hide(st_ok);
    hide(laid);
    hide(crate::ef_place::sized);
    hide(crate::ef_term::kept);
    hide(grown);
    hide(fr_ok);
    let (x, fr, v2, p2) = (cx_of(b, v), p.c.stk.last(), v_gone(v, p), p_gone(p));
    lemma_have(ns, st, b, v, p);
    lemma_last_frame(ns, st, b, v, p);
    assert(p.c.stk.update(p.c.stk.len() - 1, fr) =~= p.c.stk);
    assert(mid(p.c, v.mem, fr) == p.c);
    assert(locs_at(p.c.stk, fr) == locs_of(p.c.stk));
    thm_popped(x, ns, b.q, st, r, b.f, p.c, fr);
    lemma_gone_grown(ns, st, b, v, p);
    assert(cx_of(b, v2) == (Cx { v: v2, ..x }));
    assert(ends_so(b, mid(p.c, p.c.mem, fr)));
    assert(p2.c.stk[b.low.len() as int] == p.c.stk[b.low.len() as int]);
    assert(p2.c.mem.objs.len() == p.c.mem.objs.len()) by { reveal(grown); lemma_who_dies(v.mem, fr.locs, fr.locs.len()); }
    assert(obs_less(st.obs@, r.obs@)) by { reveal(obs_less); }
    lemma_grown(ns, st, r, b, v, v2, p, p.ch, p2.c);
    assert((Pt { ch: p.ch, c: p2.c, ..p }) == p2);
}

// ---- the end ----

/// The caller goes on at block `to` in `y`, one of `ws`: the locals of `st` are dead (`r`), the result `sv` is where it goes (`z`).
pub open spec fn ret_ways(m: MirCrate, n1: Seq<Node>, fs: Seq<Fact>, st: SSt, r: SSt, f: SFr, sv: SV, n2: Seq<Node>, z: SSt, to: usize, rs: Seq<Br>, ws: Seq<Mw>) -> bool {
    &&& popped(st, r, f) && st.frs@.len() > 1 && st.obs@.len() <= usize::MAX && !f.out && f.next == Some(to)
    &&& match f.dest { Some(d) => d.ty == sv.ty && writes(m, n1, r, d, sv.cs@, n2, z), None => n2 == n1 && z == r }
    &&& ways_are(fs, z, rs, ws) && forall|q: Rho| #[trigger] open_to(n2, q, rs, to as nat)
}

/// **`Return`** to a caller that MIR has in this piece.
pub proof fn thm_end_ret(w: Side, bd: Body, d: Operand, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, sv: SV, r: SSt, f: SFr, a2: Arena, z: SSt, to: usize, rs: Seq<Br>, ws: Seq<Mw>)
    requires ext(a1, a2), facts_in(a1.ns@, f1), is_res(d), oper_goes(w, bd, d, n0, f0, st, a1.ns@, f1, sv), ret_ways(w.m, a1.ns@, f1, st, r, f, sv, a2.ns@, z, to, rs, ws),
    ensures term_goes(w, bd, TerminatorKind::Return, n0, f0, st, a2.ns@, ws, false),
{
    hide(mir_ok);
    hide(ret_ways);
    let k = TerminatorKind::Return;
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && roomy(b) implies exists|ch1: Ch, o: St| #[trigger] leaves(w, bd, k, a2.ns@, ws, false, b, p, ch1, o) by {
        reveal(oper_goes);
        let (ch1, o) = choose|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, d, a1.ns@, f1, st, sv, b, v, p, ch1, o);
        assert(p.c.stk.len() == b.low.len() + st.frs@.len()) by { reveal(ret_ways); lemma_last_frame(n0, st, b, v, p); }
        lemma_ret_from(w, bd, d, st, a1, f1, sv, r, f, a2, z, to, rs, ws, b, v, p, ch1, o);
    }
    reveal(term_goes);
}

proof fn lemma_ret_from(w: Side, bd: Body, d: Operand, st: SSt, a1: Arena, f1: Seq<Fact>, sv: SV, r: SSt, f: SFr, a2: Arena, z: SSt, to: usize, rs: Seq<Br>, ws: Seq<Mw>, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<EV, Er>)
    requires
        ext(a1, a2), facts_in(a1.ns@, f1), is_res(d), oper_at(w, bd, d, a1.ns@, f1, st, sv, b, v, p, ch1, o), ret_ways(w.m, a1.ns@, f1, st, r, f, sv, a2.ns@, z, to, rs, ws),
        p.c.stk.len() == b.low.len() + st.frs@.len(),
    ensures exists|c: Ch, t: St| #[trigger] leaves(w, bd, TerminatorKind::Return, a2.ns@, ws, false, b, p, c, t),
{
    hide(mir_ok);
    hide(term);
    hide(oper);
    hide(under);
    hide(hand);
    hide(ret_ways);
    hide(is_res);
    hide(ch_le);
    let (k, fr) = (TerminatorKind::Return, p.c.stk.last());
    let t = match o { Ok(x) => hand(w.m, p.c, fr, left(p.c.mem, fr), x), Err(x) => stop(p.c, x) };
    assert(st.frs@.len() > 1) by { reveal(ret_ways); }
    assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies term(w.m, e, p.c, bd, p.c.mem, fr, k) == t by { assert(!e.strict) by { reveal(under); } lemma_return(w.m, e, p.c, bd, p.c.mem, fr, d); }
    if let Ok(x) = o { lemma_handed(w, st, a1, f1, sv, r, f, a2, z, to, rs, ws, b, v, p, ch1, x); }
    assert(leaves(w, bd, k, a2.ns@, ws, false, b, p, ch1, t));
}

/// The result is where the caller wants it, and the caller at its next block; or that is undefined.
proof fn lemma_handed(w: Side, st: SSt, a1: Arena, f1: Seq<Fact>, sv: SV, r: SSt, f: SFr, a2: Arena, z: SSt, to: usize, rs: Seq<Br>, ws: Seq<Mw>, b: Bk, v: Vw, p: Pt, ch1: Ch, x: EV)
    requires
        ext(a1, a2), facts_in(a1.ns@, f1), facts_ok(a1.ns@, b.q, f1), mir_ok(a1.ns@, st, b, v, Pt { ch: ch1, ..p }), crate::ef_callee::sv_ok(v, a1.ns@, b.q, sv, x), ret_ways(w.m, a1.ns@, f1, st, r, f, sv, a2.ns@, z, to, rs, ws),
    ensures
        match hand(w.m, p.c, p.c.stk.last(), left(p.c.mem, p.c.stk.last()), x) {
            St::Go(c1) => exists|j: int, v1: Vw| #[trigger] took_at(w, a2.ns@, ws, j, b, p, ch1, c1, v1),
            St::Halt(EOut::Stop(e, y)) => y == p.c.io && e is Ub,
            _ => false,
        },
{
    hide(mir_ok);
    hide(set0);
    hide(cks_ok);
    hide(crate::ef_term::kept);
    hide(ways_are);
    hide(popped);
    let (p1, fr) = (Pt { ch: ch1, ..p }, p.c.stk.last());
    let (v2, p2) = (v_gone(v, p1), p_gone(p1));
    lemma_gone_ok(a1.ns@, st, r, f, b, v, p1);
    lemma_facts_ext(a1, a2, f1);
    assert(facts_ok(a2.ns@, b.q, f1));
    assert(open_to(a2.ns@, b.q, rs, to as nat));
    match (f.dest, fr.dest) {
        (Some(d), Some(pl)) => {
            lemma_cks_kept(v, v2, a1.ns@, b.q, sv.cs@, x.bs);
            assert(put_end(w.m, a2.ns@, z, b, p2, pl, x.bs)) by { reveal(writes); }
            if let Ok(m2) = set0(w.m, p2.c.mem, pl, x.bs) {
                let v3 = choose|v3: Vw| #[trigger] mir_ok(a2.ns@, z, b, v3, amid(p2, p2.ch, m2, p2.c.stk.last()));
                lemma_on(w, a2.ns@, f1, z, rs, ws, b, v3, p, ch1, m2, to);
            }
        },
        (None, None) => { lemma_on(w, a2.ns@, f1, z, rs, ws, b, v2, p, ch1, p2.c.mem, to); },
        _ => {},
    }
}

/// The caller goes on.
proof fn lemma_on(w: Side, n: Seq<Node>, f1: Seq<Fact>, z: SSt, rs: Seq<Br>, ws: Seq<Mw>, b: Bk, v: Vw, p: Pt, ch1: Ch, m2: Mem, to: usize)
    requires
        ways_are(f1, z, rs, ws), facts_ok(n, b.q, f1), open_to(n, b.q, rs, to as nat), p.c.stk.last().next == Some(to as nat), p.c.stk.len() > 1,
        ({ let c = Cfg { mem: m2, stk: p.c.stk.drop_last(), io: p.c.io }; mir_ok(n, z, b, v, Pt { ch: ch1, c: mid(c, m2, c.stk.last()), ..p }) }),
    ensures back(p.c, p.c.stk.last(), m2) matches St::Go(c1) && exists|j: int, v1: Vw| #[trigger] took_at(w, n, ws, j, b, p, ch1, c1, v1),
{
    hide(mir_ok);
    hide(ways_are);
    let c = Cfg { mem: m2, stk: p.c.stk.drop_last(), io: p.c.io };
    assert(c.stk.update(c.stk.len() - 1, c.stk.last()) =~= c.stk);
    let q = Pt { c, ..p };
    lemma_way(w, n, f1, z, rs, ws, b, v, q, ch1, to as nat);
    let c1 = back(p.c, p.c.stk.last(), m2)->Go_0;
    let (j, v1) = choose|j: int, v1: Vw| #[trigger] took_at(w, n, ws, j, b, q, ch1, c1, v1);
    assert(took_at(w, n, ws, j, b, p, ch1, c1, v1));
}

/// **The way of a `Return`** whose result, the value of local 0, is `sv`. Refused: the activation that the piece began with, and what `ef_into::write_to` refuses.
pub fn end_ret(a: &mut Arena, c: &Dump, fs: &Vec<Fact>, st: &SSt, sv: &SV) -> (o: Option<Vec<Mw>>)
    requires old(a).wf(), cx_ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), cks_in(old(a).ns@, sv.cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        o matches Some(ws) ==> mws_in(final(a).ns@, ws@) && forall|w: Side, bd: Body, d: Operand, n0: Seq<Node>, f0: Seq<Fact>|
            w.m == *c.m && is_res(d) && #[trigger] oper_goes(w, bd, d, n0, f0, *st, old(a).ns@, fs@, *sv) ==> term_goes(w, bd, TerminatorKind::Return, n0, f0, *st, final(a).ns@, ws@, false),
{
    hide(cks_in);
    hide(is_res);
    if st.frs.len() < 2 { return None; }
    let ghost a0 = *a;
    let (r, f) = one_less(st)?;
    let to = f.next?;
    if f.out { return None; }
    let ghost (r0, f0) = (r, f);
    proof { lemma_popped_in(a.ns@, *st, r, f); }
    let z = match &f.dest { Some(d) => if d.ty != sv.ty { return None; } else { write_to(a, c, r, d, &sv.cs)? }, None => r };
    let rs = straight(to);
    proof { lemma_facts_ext(a0, *a, fs@); }
    let ws = ways(a, fs, &z, &rs)?;
    proof {
        assert(ret_ways(*c.m, a0.ns@, fs@, *st, r0, f0, *sv, a.ns@, z, to, rs@, ws@));
        assert forall|w: Side, bd: Body, d: Operand, n0: Seq<Node>, g0: Seq<Fact>|
            w.m == *c.m && is_res(d) && #[trigger] oper_goes(w, bd, d, n0, g0, *st, a0.ns@, fs@, *sv) implies term_goes(w, bd, TerminatorKind::Return, n0, g0, *st, a.ns@, ws@, false) by {
            thm_end_ret(w, bd, d, n0, g0, *st, a0, fs@, *sv, r0, f0, *a, z, to, rs@, ws@);
        }
    }
    Some(ws)
}

/// The state without its last activation, whose locals are dead.
fn one_less(st: &SSt) -> (o: Option<(SSt, SFr)>)
    ensures o matches Some((r, f)) ==> popped(*st, r, f) && st.obs@.len() <= usize::MAX,
{
    let _n = st.obs.len();
    let z = st_copy(st);
    let _k = z.obs.len();
    let ghost z0 = z;
    let (r, f) = pop_fr(z)?;
    proof { lemma_like_popped(*st, z0, r, f); }
    Some((r, f))
}

} // verus!
