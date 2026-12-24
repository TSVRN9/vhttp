//! **`Return` of an activation that was unfolded in place** (docs/x86/calls.md §2.3, stage E4): the result is read, the locals die, the result goes where the caller wants it, and the
//! caller goes on. The return of the activation that the machine's own began with ends the piece, and is `ef_back`'s.
use crate::ef_assign::set_st;
#[cfg(verus_keep_ghost)]
use crate::ef_assign::{write_at, writes};
use crate::ef_branch::{straight, Br};
#[cfg(verus_keep_ghost)]
use crate::ef_branch::open_to;
use crate::ef_callee::SV;
use crate::ef_end::*;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::{laid, left, locs_at, locs_of};
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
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
use ctmir::sem_eff_ev::{oper, set};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_jump::{back, hand, is_res, lemma_return, lemma_set0, set0};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{at, stop, term};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::Cx as Dump;
use vstd::prelude::*;

verus! {

// ---- the locals die ----

proof fn lemma_older_all(mem: Mem, ids: Seq<nat>, n: nat)
    ensures older(mem, kill_all(mem, ids, n)), kill_all(mem, ids, n).maps == mem.maps,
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

/// The state `r` is `st`, or a copy of it, without its last activation `f`.
pub open spec fn popped(st: SSt, r: SSt, f: SFr) -> bool { exists|z: SSt| #[trigger] st_like(st, z) && gone(z, r, f) }

pub open spec fn gone(st: SSt, r: SSt, f: SFr) -> bool { st.frs@.len() > 0 && f == st.frs@.last() && r.frs@ == st.frs@.drop_last() && r.log == st.log && r.mark == st.mark && without(f, st.obs@, r.obs@) }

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

/// The state once the last activation is gone, and where its result goes.
proof fn lemma_gone_st(ns: Seq<Node>, st: SSt, r: SSt, f: SFr, b: Bk, v: Vw, p: Pt)
    requires mir_ok(ns, st, b, v, p), gone(st, r, f), st.frs@.len() > 1, st.obs@.len() <= usize::MAX,
    ensures
        st_ok(cx_of(b, v_gone(v, p)), ns, b.q, r, p_gone(p).c), laid(p_gone(p).c.mem, v.l, b.f, locs_of(p_gone(p).c.stk)), crate::ef_term::kept(v, v_gone(v, p)),
        fr_ok(v_gone(v, p), ns, b.q, f, p.c.stk.last()), v.mem == p.c.mem, p.ch.ob.len() == v.mem.objs.len(), ends_so(b, p.c), p.c.stk.len() == b.low.len() + st.frs@.len(),
{
    hide(mir_ok);
    hide(st_ok);
    hide(laid);
    hide(crate::ef_place::sized);
    hide(crate::ef_term::kept);
    hide(fr_ok);
    hide(left);
    hide(without);
    let (x, fr) = (cx_of(b, v), p.c.stk.last());
    lemma_have(ns, st, b, v, p);
    lemma_last_frame(ns, st, b, v, p);
    assert(p.c.stk.update(p.c.stk.len() - 1, fr) =~= p.c.stk);
    assert(mid(p.c, v.mem, fr) == p.c);
    assert(locs_at(p.c.stk, fr) == locs_of(p.c.stk)) by { lemma_locs_at(p.c.stk); }
    thm_popped(x, ns, b.q, st, r, b.f, p.c, fr);
    assert(cx_of(b, v_gone(v, p)) == (Cx { v: v_gone(v, p), ..x }));
}

proof fn lemma_locs_at(stk: Seq<EFr>)
    requires stk.len() > 0,
    ensures locs_at(stk, stk.last()) == locs_of(stk),
{
    assert(stk.update(stk.len() - 1, stk.last()) =~= stk);
}

/// **The relation once the last activation is gone.**
proof fn lemma_gone_ok(ns: Seq<Node>, st: SSt, r: SSt, f: SFr, b: Bk, v: Vw, p: Pt)
    requires mir_ok(ns, st, b, v, p), gone(st, r, f), st.frs@.len() > 1, st.obs@.len() <= usize::MAX,
    ensures mir_ok(ns, r, b, v_gone(v, p), p_gone(p)), crate::ef_term::kept(v, v_gone(v, p)), fr_ok(v_gone(v, p), ns, b.q, f, p.c.stk.last()),
{
    hide(mir_ok);
    hide(st_ok);
    hide(laid);
    hide(crate::ef_term::kept);
    hide(grown);
    hide(fr_ok);
    hide(left);
    let (v2, p2) = (v_gone(v, p), p_gone(p));
    lemma_gone_st(ns, st, r, f, b, v, p);
    lemma_gone_grown(ns, st, b, v, p);
    assert(p2.c.stk[b.low.len() as int] == p.c.stk[b.low.len() as int]);
    assert(p2.c.mem.objs.len() == p.c.mem.objs.len()) by { reveal(left); lemma_who_dies(p.c.mem, p.c.stk.last().locs, p.c.stk.last().locs.len()); }
    assert(obs_less(st.obs@, r.obs@)) by { reveal(obs_less); }
    lemma_grown(ns, st, r, b, v, v2, p, p.ch, p2.c);
    assert((Pt { ch: p.ch, c: p2.c, ..p }) == p2);
}

// ---- the end ----

/// `s` is one of the ways, or undefined.
#[verifier::opaque]
spec fn got(w: Side, n: Seq<Node>, ws: Seq<Mw>, b: Bk, p: Pt, ch1: Ch, s: St) -> bool {
    match s {
        St::Go(c1) => exists|j: int, v1: Vw| #[trigger] took_at(w, n, ws, j, b, p, ch1, c1, v1),
        St::Halt(EOut::Stop(e, y)) => y == p.c.io && e is Ub,
        _ => false,
    }
}

proof fn lemma_got_ub(w: Side, n: Seq<Node>, ws: Seq<Mw>, b: Bk, p: Pt, ch1: Ch, x: Er)
    requires x is Ub,
    ensures got(w, n, ws, b, p, ch1, stop(p.c, x)),
{
    reveal(got);
}

/// The caller goes on at block `to` in `y`, one of `ws`: the locals of `st` are dead (`r`), the result `sv` is where it goes (`z`).
pub open spec fn ret_ways(m: MirCrate, n1: Seq<Node>, fs: Seq<Fact>, st: SSt, r: SSt, f: SFr, sv: SV, n2: Seq<Node>, z: SSt, to: usize, rs: Seq<Br>, ws: Seq<Mw>) -> bool {
    &&& popped(st, r, f) && st.frs@.len() > 1 && st.obs@.len() <= usize::MAX && !f.out && f.next == Some(to)
    &&& match f.dest { Some(d) => d.ty == sv.ty && writes(m, n1, r, d, sv.cs@, n2, z), None => n2 == n1 && z == r }
    &&& ways_are(fs, z, rs, ws) && forall|q: Rho| #[trigger] open_to(n2, q, rs, to as nat)
}

proof fn lemma_ret_ways(m: MirCrate, n1: Seq<Node>, fs: Seq<Fact>, st: SSt, r: SSt, f: SFr, sv: SV, n2: Seq<Node>, z: SSt, to: usize, rs: Seq<Br>, ws: Seq<Mw>)
    requires ret_ways(m, n1, fs, st, r, f, sv, n2, z, to, rs, ws),
    ensures
        popped(st, r, f), st.frs@.len() > 1, st.obs@.len() <= usize::MAX, !f.out, f.next == Some(to), ways_are(fs, z, rs, ws), forall|q: Rho| #[trigger] open_to(n2, q, rs, to as nat),
        match f.dest { Some(d) => d.ty == sv.ty && writes(m, n1, r, d, sv.cs@, n2, z), None => n2 == n1 && z == r },
{
    hide(popped);
    hide(ways_are);
    hide(open_to);
}

/// **`Return`** to a caller that MIR has in this piece.
pub proof fn thm_end_ret(w: Side, bd: Body, d: Operand, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, sv: SV, r: SSt, f: SFr, a2: Arena, z: SSt, to: usize, rs: Seq<Br>, ws: Seq<Mw>)
    requires ext(a1, a2), facts_in(a1.ns@, f1), is_res(d), oper_goes(w, bd, d, n0, f0, st, a1.ns@, f1, sv), ret_ways(w.m, a1.ns@, f1, st, r, f, sv, a2.ns@, z, to, rs, ws),
    ensures term_goes(w, bd, TerminatorKind::Return, n0, f0, st, a2.ns@, ws, false),
{
    hide(mir_ok);
    hide(ret_ways);
    let k = TerminatorKind::Return;
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) && roomy(b) implies exists|ch1: Ch, o: St| #[trigger] leaves(w, bd, k, a2.ns@, ws, false, b, p, ch1, o) by {
        reveal(oper_goes);
        let (ch1, o) = choose|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, d, a1.ns@, f1, st, sv, b, v, p, ch1, o);
        assert(p.c.stk.len() == b.low.len() + st.frs@.len()) by { reveal(ret_ways); lemma_last_frame(n0, st, b, v, p); }
        lemma_ret_from(w, bd, d, st, a1, f1, sv, r, f, a2, z, to, rs, ws, b, v, p, ch1, o);
    }
    reveal(term_goes);
}

/// How it ends, from the result.
spec fn ends_at(m: MirCrate, p: Pt, o: Result<EV, Er>) -> St { match o { Ok(x) => hand(m, p.c, p.c.stk.last(), left(p.c.mem, p.c.stk.last()), x), Err(x) => stop(p.c, x) } }

proof fn lemma_ret_term(w: Side, bd: Body, d: Operand, p: Pt, ch1: Ch, o: Result<EV, Er>)
    requires is_res(d), p.c.stk.len() > 1, forall|e: EEnv| #[trigger] under(w, e, ch1) ==> oper(w.m, e, bd, p.c.mem, p.c.stk.last(), d) == o,
    ensures forall|e: EEnv| #[trigger] under(w, e, ch1) ==> term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), TerminatorKind::Return) == ends_at(w.m, p, o),
{
    hide(term);
    hide(oper);
    hide(under);
    hide(hand);
    hide(is_res);
    assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), TerminatorKind::Return) == ends_at(w.m, p, o) by {
        assert(!e.strict) by { reveal(under); }
        lemma_return(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), d);
    }
}

proof fn lemma_leaves(w: Side, bd: Body, n: Seq<Node>, ws: Seq<Mw>, b: Bk, p: Pt, ch1: Ch, o: St)
    requires ch_le(p.ch, ch1), got(w, n, ws, b, p, ch1, o), forall|e: EEnv| #[trigger] under(w, e, ch1) ==> term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), TerminatorKind::Return) == o,
    ensures leaves(w, bd, TerminatorKind::Return, n, ws, false, b, p, ch1, o),
{
    hide(term);
    hide(under);
    hide(ch_le);
    reveal(got);
}

proof fn lemma_ret_from(w: Side, bd: Body, d: Operand, st: SSt, a1: Arena, f1: Seq<Fact>, sv: SV, r: SSt, f: SFr, a2: Arena, z: SSt, to: usize, rs: Seq<Br>, ws: Seq<Mw>, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<EV, Er>)
    requires
        ext(a1, a2), facts_in(a1.ns@, f1), is_res(d), oper_at(w, bd, d, a1.ns@, f1, st, sv, b, v, p, ch1, o), ret_ways(w.m, a1.ns@, f1, st, r, f, sv, a2.ns@, z, to, rs, ws),
        p.c.stk.len() == b.low.len() + st.frs@.len(),
    ensures exists|c: Ch, t: St| #[trigger] leaves(w, bd, TerminatorKind::Return, a2.ns@, ws, false, b, p, c, t),
{
    hide(mir_ok);
    hide(facts_ok);
    hide(term);
    hide(oper);
    hide(under);
    hide(hand);
    hide(ret_ways);
    hide(is_res);
    hide(ch_le);
    hide(crate::ef_callee::sv_ok);
    hide(leaves);
    hide(ends_at);
    hide(ext);
    hide(facts_in);
    assert(st.frs@.len() > 1) by { lemma_ret_ways(w.m, a1.ns@, f1, st, r, f, sv, a2.ns@, z, to, rs, ws); }
    lemma_ret_term(w, bd, d, p, ch1, o);
    match o { Ok(x) => { lemma_handed(w, st, a1, f1, sv, r, f, a2, z, to, rs, ws, b, v, p, ch1, x); }, Err(x) => { lemma_got_ub(w, a2.ns@, ws, b, p, ch1, x); } }
    assert(got(w, a2.ns@, ws, b, p, ch1, ends_at(w.m, p, o))) by { reveal(ends_at); }
    lemma_leaves(w, bd, a2.ns@, ws, b, p, ch1, ends_at(w.m, p, o));
    assert(leaves(w, bd, TerminatorKind::Return, a2.ns@, ws, false, b, p, ch1, ends_at(w.m, p, o)));
}

/// `fr` returns where `f` says.
#[verifier::opaque]
spec fn goes_back(v: Vw, ns: Seq<Node>, q: Rho, f: SFr, fr: EFr) -> bool {
    &&& (fr.dest is Some) == (f.dest is Some) && (f.dest matches Some(d) ==> pl_ok(v, ns, q, d, fr.dest->Some_0) && fr.dest->Some_0.ty == d.ty)
    &&& (fr.next is Some) == (f.next is Some) && (f.next matches Some(k) ==> fr.next == Some(k as nat))
}

proof fn lemma_goes_back(v: Vw, ns: Seq<Node>, q: Rho, f: SFr, fr: EFr)
    requires fr_ok(v, ns, q, f, fr), !f.out,
    ensures goes_back(v, ns, q, f, fr),
{
    reveal(goes_back);
}

/// The pair once the locals are dead: the result reads as before, and goes where `f` says.
proof fn lemma_let_go(ns: Seq<Node>, st: SSt, r: SSt, f: SFr, b: Bk, v: Vw, p: Pt, cs: Seq<Ck>, bs: Seq<AB>)
    requires mir_ok(ns, st, b, v, p), popped(st, r, f), st.frs@.len() > 1, st.obs@.len() <= usize::MAX, !f.out, cks_ok(v, ns, b.q, cs, bs),
    ensures
        mir_ok(ns, r, b, v_gone(v, p), p_gone(p)), cks_ok(v_gone(v, p), ns, b.q, cs, bs), p.c.stk.len() > 1,
        goes_back(v_gone(v, p), ns, b.q, f, p.c.stk.last()),
{
    hide(mir_ok);
    hide(cks_ok);
    hide(pl_ok);
    hide(crate::ef_term::kept);
    hide(without);
    hide(fr_ok);
    hide(left);
    hide(st_like);
    let s = choose|s: SSt| #[trigger] st_like(st, s) && gone(s, r, f);
    assert(s.frs@.len() == st.frs@.len() && s.obs@.len() == st.obs@.len()) by { reveal(st_like); }
    lemma_mir_like(ns, st, s, b, v, p);
    lemma_gone_ok(ns, s, r, f, b, v, p);
    lemma_last_frame(ns, st, b, v, p);
    lemma_cks_kept(v, v_gone(v, p), ns, b.q, cs, bs);
    lemma_goes_back(v_gone(v, p), ns, b.q, f, p.c.stk.last());
}

proof fn lemma_mid_self(c: Cfg)
    requires c.stk.len() > 0,
    ensures mid(c, c.mem, c.stk.last()) == c,
{
    assert(c.stk.update(c.stk.len() - 1, c.stk.last()) =~= c.stk);
}

/// The result is where the caller wants it, and the caller at its next block; or that is undefined.
proof fn lemma_handed(w: Side, st: SSt, a1: Arena, f1: Seq<Fact>, sv: SV, r: SSt, f: SFr, a2: Arena, z: SSt, to: usize, rs: Seq<Br>, ws: Seq<Mw>, b: Bk, v: Vw, p: Pt, ch1: Ch, x: EV)
    requires
        ext(a1, a2), facts_in(a1.ns@, f1), facts_ok(a1.ns@, b.q, f1), mir_ok(a1.ns@, st, b, v, Pt { ch: ch1, ..p }), crate::ef_callee::sv_ok(v, a1.ns@, b.q, sv, x), ret_ways(w.m, a1.ns@, f1, st, r, f, sv, a2.ns@, z, to, rs, ws),
    ensures
        got(w, a2.ns@, ws, b, p, ch1, hand(w.m, p.c, p.c.stk.last(), left(p.c.mem, p.c.stk.last()), x)),
{
    hide(mir_ok);
    hide(set0);
    hide(cks_ok);
    hide(pl_ok);
    hide(facts_ok);
    hide(ways_are);
    hide(popped);
    hide(back);
    hide(writes);
    hide(left);
    hide(open_to);
    hide(ret_ways);
    hide(hand);
    lemma_ret_ways(w.m, a1.ns@, f1, st, r, f, sv, a2.ns@, z, to, rs, ws);
    let (p1, fr) = (Pt { ch: ch1, ..p }, p.c.stk.last());
    let (v2, p2) = (v_gone(v, p1), p_gone(p1));
    lemma_let_go(a1.ns@, st, r, f, b, v, p1, sv.cs@, x.bs);
    lemma_facts_ext(a1, a2, f1);
    assert(facts_ok(a2.ns@, b.q, f1)) by { reveal(facts_ok); }
    assert(open_to(a2.ns@, b.q, rs, to as nat));
    reveal(goes_back);
    reveal(hand);
    if let Some(d) = f.dest {
        let pl = fr.dest->Some_0;
        lemma_put_on(w, a1.ns@, r, d, sv.cs@, a2.ns@, f1, z, rs, ws, b, v2, p, ch1, p2.c.mem, pl, x.bs, to);
    } else {
        assert(mid(p2.c, p2.c.mem, p2.c.stk.last()) == p2.c) by { lemma_mid_self(p2.c); }
        lemma_on(w, a2.ns@, f1, z, rs, ws, b, v2, p, ch1, p2.c.mem, to);
    }
}

/// The write of `bs` to `pl` from `p` is undefined, or `r` describes the pair after it.
spec fn put_end(m: MirCrate, n1: Seq<Node>, r: SSt, b: Bk, p: Pt, pl: Pl, bs: Seq<AB>) -> bool {
    match set0(m, p.c.mem, pl, bs) { Ok(m2) => exists|v2: Vw| #[trigger] mir_ok(n1, r, b, v2, amid(p, p.ch, m2, p.c.stk.last())), Err(x) => x is Ub }
}

/// An environment in which no reference is watched.
spec fn plain_env() -> EEnv { EEnv { strict: false, ..arbitrary() } }

proof fn lemma_put_end(m: MirCrate, n1: Seq<Node>, r: SSt, d: SPl, cs: Seq<Ck>, n2: Seq<Node>, z: SSt, b: Bk, v2: Vw, p: Pt, pl: Pl, bs: Seq<AB>)
    requires writes(m, n1, r, d, cs, n2, z), mir_ok(n1, r, b, v2, p), pl_ok(v2, n1, b.q, d, pl), cks_ok(v2, n1, b.q, cs, bs),
    ensures put_end(m, n2, z, b, p, pl, bs),
{
    hide(mir_ok);
    hide(set0);
    hide(cks_ok);
    hide(pl_ok);
    hide(set);
    reveal(writes);
    let e = plain_env();
    lemma_have(n1, r, b, v2, p);
    lemma_set0(m, e, p.c.mem, pl, bs);
    assert(set(m, e, v2.mem, pl, bs) == set0(m, p.c.mem, pl, bs));
    assert(write_at(m, e, n2, z, b, v2, p, pl, bs));
    if let Ok(m2) = set0(m, p.c.mem, pl, bs) {
        lemma_mid_self(p.c);
        assert(p.c.stk.update(p.c.stk.len() - 1, p.c.stk.last()) =~= p.c.stk);
        assert(mir_ok(n2, z, b, Vw { mem: m2, ..v2 }, amid(p, p.ch, m2, p.c.stk.last())));
    }
}

/// The result is written, and the caller goes on.
proof fn lemma_put_on(w: Side, n1: Seq<Node>, r: SSt, d: SPl, cs: Seq<Ck>, n2: Seq<Node>, f1: Seq<Fact>, z: SSt, rs: Seq<Br>, ws: Seq<Mw>, b: Bk, v2: Vw, p: Pt, ch1: Ch, m1: Mem, pl: Pl, bs: Seq<AB>, to: usize)
    requires
        writes(w.m, n1, r, d, cs, n2, z), ways_are(f1, z, rs, ws), facts_ok(n2, b.q, f1), open_to(n2, b.q, rs, to as nat), p.c.stk.last().next == Some(to as nat), p.c.stk.len() > 1,
        mir_ok(n1, r, b, v2, Pt { ch: ch1, c: Cfg { mem: m1, stk: p.c.stk.drop_last(), io: p.c.io }, ..p }), pl_ok(v2, n1, b.q, d, pl), cks_ok(v2, n1, b.q, cs, bs),
    ensures
        got(w, n2, ws, b, p, ch1, match set0(w.m, m1, pl, bs) { Ok(m2) => back(p.c, p.c.stk.last(), m2), Err(e) => stop(p.c, e) }),
{
    hide(mir_ok);
    hide(set0);
    hide(cks_ok);
    hide(pl_ok);
    hide(facts_ok);
    hide(ways_are);
    hide(back);
    hide(open_to);
    hide(writes);
    let p2 = Pt { ch: ch1, c: Cfg { mem: m1, stk: p.c.stk.drop_last(), io: p.c.io }, ..p };
    lemma_put_end(w.m, n1, r, d, cs, n2, z, b, v2, p2, pl, bs);
    if let Ok(m2) = set0(w.m, m1, pl, bs) {
        let v3 = choose|v3: Vw| #[trigger] mir_ok(n2, z, b, v3, amid(p2, p2.ch, m2, p2.c.stk.last()));
        lemma_on(w, n2, f1, z, rs, ws, b, v3, p, ch1, m2, to);
    } else {
        lemma_got_ub(w, n2, ws, b, p, ch1, set0(w.m, m1, pl, bs)->Err_0);
    }
}

/// The caller goes on.
proof fn lemma_on(w: Side, n: Seq<Node>, f1: Seq<Fact>, z: SSt, rs: Seq<Br>, ws: Seq<Mw>, b: Bk, v: Vw, p: Pt, ch1: Ch, m2: Mem, to: usize)
    requires
        ways_are(f1, z, rs, ws), facts_ok(n, b.q, f1), open_to(n, b.q, rs, to as nat), p.c.stk.last().next == Some(to as nat), p.c.stk.len() > 1,
        ({ let c = Cfg { mem: m2, stk: p.c.stk.drop_last(), io: p.c.io }; mir_ok(n, z, b, v, Pt { ch: ch1, c: mid(c, m2, c.stk.last()), ..p }) }),
    ensures got(w, n, ws, b, p, ch1, back(p.c, p.c.stk.last(), m2)),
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
    reveal(got);
}

/// **The way of a `Return`** whose result, the value of local 0, is `sv`. Refused: the activation that the piece began with, and what `ef_assign::set_st` refuses.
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
    proof {
        let s = choose|s: SSt| #[trigger] st_like(*st, s) && gone(s, r, f);
        lemma_like_in(a.ns@, *st, s);
        lemma_in_popped(a.ns@, s, r);
    }
    let z = match &f.dest { Some(d) => if d.ty != sv.ty { return None; } else { set_st(a, c, r, d, &sv.cs)? }, None => r };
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
    proof { assert(st_like(*st, z0) && gone(z0, r, f)); }
    Some((r, f))
}

} // verus!
