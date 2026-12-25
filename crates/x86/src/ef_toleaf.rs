//! **A block of MIR up to the leaf it calls, on terms** (docs/x86/calls.md §2.5). `leaf_goes` is the claim of a terminator that calls the leaf `l`: its arguments are the values `args`, its
//! result goes to `d`, a place that takes one (`ef_put::fits`), and MIR to block `k`. The stages E3 and E4 are to show it. `thm_to_leaf` puts it after the block's statements and says what
//! that is for the environments that the run may have (`ef_sim::follows`), as `ef_piece::comes_to` asks.
use crate::ef_callee::*;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use crate::ef_piece::{comes_to, is_leaf_of};
#[cfg(verus_keep_ghost)]
use crate::ef_put::fits;
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_sim::{Ch, Pt, Side};
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_spill::{calls_at, made_at, made_by};
#[cfg(verus_keep_ghost)]
use crate::ef_val::one_prov;
use crate::ef_val::Vw;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
use crate::tv_term::*;
use ctmir::mir::{BasicBlock, Body, TerminatorKind};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
use ctmir::sem_eff::{Cfg, EEnv, EFr, Er, Mem, Pl};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_blank::up;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::Leaf;
use ctmir::sem_eff_run::Tgt;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{call, step, stmts};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_upto::*;
use vstd::prelude::*;

verus! {

/// The call of a leaf on terms: its arguments, the place of its result, and the block after it, if it returns.
pub struct LCall { pub args: Vec<SV>, pub d: SPl, pub k: Option<usize> }

pub open spec fn after(c: LCall) -> Option<nat> { match c.k { Some(k) => Some(k as nat), None => None } }

/// An argument of eight bytes is one number or one pointer: it is normal at its type (`ctmir::sem_eff_idem::tidy`), and that is a scalar.
pub open spec fn whole_args(vs: Seq<EV>) -> bool { forall|i: int| 0 <= i < vs.len() && (#[trigger] vs[i]).bs.len() == 8 ==> one_prov(vs[i].bs) }

/// The leaf is called with these values and this place, in the state `st` where `fs` holds.
pub open spec fn calls_leaf(w: Side, l: Leaf, c: LCall, ns: Seq<Node>, fs: Seq<Fact>, st: SSt, b: Bk, v: Vw, p: Pt, t: Tgt, d: Pl) -> bool {
    &&& facts_ok(ns, b.q, fs) && mir_ok(ns, st, b, v, p) && is_leaf_of(w, t, l)
    &&& svs_ok(v, ns, b.q, c.args@, t.vs) && pl_ok(v, ns, b.q, c.d, d) && fits(w.m, p.c.mem, d) && whole_args(t.vs)
}

/// What the terminator comes to from `p` under the choices `ch1`: undefined, or the call.
pub open spec fn leafs(w: Side, bd: Body, t: TerminatorKind, l: Leaf, c: LCall, n1: Seq<Node>, f1: Seq<Fact>, st1: SSt, b: Bk, p: Pt, ch1: Ch, v1: Vw, o: Result<(Tgt, Pl, Option<nat>), Er>) -> bool {
    &&& ch_le(p.ch, ch1) && forall|e: EEnv| #[trigger] under(w, e, ch1) ==> calls_to(w.m, e, bd, p.c.mem, p.c.stk.last(), t) == o
    &&& match o { Ok((g, d, k)) => k == after(c) && calls_leaf(w, l, c, n1, f1, st1, b, v1, Pt { ch: ch1, ..p }, g, d), Err(x) => x is Ub }
}

/// **The call of a leaf on terms**, from every pair that `st` describes where `f0` holds.
#[verifier::opaque]
pub open spec fn leaf_goes(w: Side, bd: Body, t: TerminatorKind, l: Leaf, c: LCall, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, st1: SSt) -> bool {
    t is Call && forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) ==> exists|ch1: Ch, v1: Vw, o: Result<(Tgt, Pl, Option<nat>), Er>|
        #[trigger] leafs(w, bd, t, l, c, n1, f1, st1, b, p, ch1, v1, o)
}

/// The block from `p`, under the choices `ch1`: undefined, or the memory and the activation at the call, and the call.
pub open spec fn to_leaf(w: Side, l: Leaf, c: LCall, n1: Seq<Node>, f1: Seq<Fact>, st1: SSt, b: Bk, p: Pt, ch1: Ch, v1: Vw, o: Result<(Mem, EFr, Tgt, Pl), Er>) -> bool {
    &&& ch_le(p.ch, ch1)
    &&& match o {
        Ok((mem, fr, t, d)) => calls_leaf(w, l, c, n1, f1, st1, b, v1, amid(p, ch1, mem, fr), t, d) && made_at(w, p, ch1, mem, fr, t) && forall|e: EEnv| #[trigger] follows(w.fx, e, ch1, p.c.io) ==> comes_to(w, p, e, mem, fr, t, d, after(c)),
        Err(x) => x is Ub && forall|e: EEnv| #[trigger] follows(w.fx, e, ch1, p.c.io) ==> step(w.m, e, p.c) == St::Halt(EOut::Stop(x, p.c.io)),
    }
}

/// An environment that the run may have, and the one that a step is looked at under.
proof fn lemma_seen_as(w: Side, e: EEnv, ch: Ch, io: Io) -> (u: EEnv)
    requires follows(w.fx, e, ch, io),
    ensures under(w, u, ch), up(e, u, ch.ob.len()), u.strict == e.strict, u.num == e.num, u.glob == e.glob, u.func == e.func, u.cmp == e.cmp,
{
    let f = e.num->Some_0;
    assert(agrees(f, ch));
    lemma_ch_refl(ch);
    let u = spot(w.fx, ch, f);
    assert(up(e, u, ch.ob.len())) by { reveal(up); }
    u
}

/// The step where the statements and the call are settled under `ch2`.
proof fn lemma_called(w: Side, bd: Body, k: BasicBlock, p: Pt, ch1: Ch, mem: Mem, fr: EFr, ch2: Ch, o: Result<(Tgt, Pl, Option<nat>), Er>, e: EEnv)
    requires
        at_code(w.m, p.c, bd, k), k.terminator.kind is Call, ch_le(ch1, ch2), follows(w.fx, e, ch2, p.c.io),
        forall|u: EEnv| #[trigger] under(w, u, ch1) ==> stmts(w.m, u, bd, p.c.mem, p.c.stk.last(), k.statements@, k.statements@.len()) == Ok::<(Mem, EFr), Er>((mem, fr)),
        forall|u: EEnv| #[trigger] under(w, u, ch2) ==> calls_to(w.m, u, bd, mem, fr, k.terminator.kind) == o,
    ensures step(w.m, e, p.c) == called(w.m, e, p.c, mem, fr, o), o matches Ok(x) ==> calls_at(w.m, e, p.c, bd, k, mem, fr, x.0),
{
    hide(stmts);
    hide(calls_to);
    hide(call);
    hide(step);
    let u = lemma_seen_as(w, e, ch2, p.c.io);
    lemma_under(w, u, ch1, ch2);
    thm_upto(w.m, e, u, ch2.ob.len(), bd, p.c.mem, p.c.stk.last(), k.statements@);
    assert(calls_to(w.m, e, bd, mem, fr, k.terminator.kind) == calls_to(w.m, u, bd, mem, fr, k.terminator.kind));
    lemma_step_call(w.m, e, p.c, bd, k, Ok((mem, fr)));
}

/// The step where a statement is undefined.
proof fn lemma_stmts_ub(w: Side, bd: Body, k: BasicBlock, p: Pt, ch1: Ch, x: Er)
    requires
        at_code(w.m, p.c, bd, k), k.terminator.kind is Call, x is Ub,
        forall|u: EEnv| #[trigger] under(w, u, ch1) ==> stmts(w.m, u, bd, p.c.mem, p.c.stk.last(), k.statements@, k.statements@.len()) == Err::<(Mem, EFr), Er>(x),
    ensures forall|e: EEnv| #[trigger] follows(w.fx, e, ch1, p.c.io) ==> step(w.m, e, p.c) == St::Halt(EOut::Stop(x, p.c.io)),
{
    hide(stmts);
    hide(calls_to);
    hide(call);
    hide(step);
    assert forall|e: EEnv| #[trigger] follows(w.fx, e, ch1, p.c.io) implies step(w.m, e, p.c) == St::Halt(EOut::Stop(x, p.c.io)) by {
        let u = lemma_seen_as(w, e, ch1, p.c.io);
        thm_upto(w.m, e, u, ch1.ob.len(), bd, p.c.mem, p.c.stk.last(), k.statements@);
        lemma_step_call(w.m, e, p.c, bd, k, Err(x));
    }
}

/// The statements, and then the call.
proof fn lemma_then(w: Side, bd: Body, k: BasicBlock, l: Leaf, c: LCall, n2: Seq<Node>, f2: Seq<Fact>, st2: SSt, b: Bk, p: Pt, ch1: Ch, mem: Mem, fr: EFr, ch2: Ch, v2: Vw, o2: Result<(Tgt, Pl, Option<nat>), Er>)
    -> (r: (Ch, Vw, Result<(Mem, EFr, Tgt, Pl), Er>))
    requires
        at_code(w.m, p.c, bd, k), k.terminator.kind is Call, ch_le(p.ch, ch1), leafs(w, bd, k.terminator.kind, l, c, n2, f2, st2, b, amid(p, ch1, mem, fr), ch2, v2, o2),
        forall|u: EEnv| #[trigger] under(w, u, ch1) ==> stmts(w.m, u, bd, p.c.mem, p.c.stk.last(), k.statements@, k.statements@.len()) == Ok::<(Mem, EFr), Er>((mem, fr)),
    ensures to_leaf(w, l, c, n2, f2, st2, b, p, r.0, r.1, r.2),
{
    hide(mir_ok);
    hide(stmts);
    hide(calls_to);
    hide(call);
    hide(step);
    hide(svs_ok);
    hide(pl_ok);
    hide(fits);
    let p1 = amid(p, ch1, mem, fr);
    assert(p1.c.stk.last() == fr && p1.c.mem == mem);
    lemma_ch_trans(p.ch, ch1, ch2);
    assert forall|e: EEnv| #[trigger] follows(w.fx, e, ch2, p.c.io) implies step(w.m, e, p.c) == called(w.m, e, p.c, mem, fr, o2) by { lemma_called(w, bd, k, p, ch1, mem, fr, ch2, o2, e); }
    assert(Pt { ch: ch2, ..p1 } == amid(p, ch2, mem, fr));
    match o2 {
        Ok((g, d, _)) => {
            assert forall|e: EEnv| #[trigger] follows(w.fx, e, ch2, p.c.io) implies calls_at(w.m, e, p.c, bd, k, mem, fr, g) by { lemma_called(w, bd, k, p, ch1, mem, fr, ch2, o2, e); }
            assert(made_by(w, p, ch2, bd, k, mem, fr, g));
            assert(made_at(w, p, ch2, mem, fr, g)) by { reveal(made_at); }
            (ch2, v2, Ok((mem, fr, g, d)))
        },
        Err(x) => (ch2, v2, Err(x)),
    }
}

/// The block from one pair, given what its statements come to.
proof fn lemma_to_leaf(w: Side, bd: Body, k: BasicBlock, l: Leaf, c: LCall, n1: Seq<Node>, f1: Seq<Fact>, st1: SSt, n2: Seq<Node>, f2: Seq<Fact>, st2: SSt, b: Bk, p: Pt, ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>)
    -> (r: (Ch, Vw, Result<(Mem, EFr, Tgt, Pl), Er>))
    requires
        at_code(w.m, p.c, bd, k), comes(w, ran(w, bd, p, k.statements@, k.statements@.len()), n1, f1, st1, b, p, ch1, v1, o),
        leaf_goes(w, bd, k.terminator.kind, l, c, n1, f1, st1, n2, f2, st2), knows(w, b),
    ensures to_leaf(w, l, c, n2, f2, st2, b, p, r.0, r.1, r.2),
{
    hide(mir_ok);
    hide(stmts);
    hide(calls_to);
    hide(call);
    hide(step);
    hide(svs_ok);
    hide(leafs);
    hide(follows);
    hide(pl_ok);
    hide(fits);
    let (ss, t, fr0) = (k.statements@, k.terminator.kind, p.c.stk.last());
    let r0 = ran(w, bd, p, ss, ss.len());
    assert(t is Call) by { reveal(leaf_goes); }
    match o {
        Err(x) => {
            assert forall|u: EEnv| #[trigger] under(w, u, ch1) implies stmts(w.m, u, bd, p.c.mem, fr0, ss, ss.len()) == Err::<(Mem, EFr), Er>(x) by { assert(r0(u) == o); }
            lemma_stmts_ub(w, bd, k, p, ch1, x);
            (ch1, v1, Err(x))
        },
        Ok((mem, fr)) => {
            let p1 = amid(p, ch1, mem, fr);
            assert(p1.c.stk.last() == fr && p1.c.mem == mem);
            assert(exists|ch2: Ch, v2: Vw, o2: Result<(Tgt, Pl, Option<nat>), Er>| #[trigger] leafs(w, bd, t, l, c, n2, f2, st2, b, p1, ch2, v2, o2)) by { reveal(leaf_goes); }
            let (ch2, v2, o2) = choose|ch2: Ch, v2: Vw, o2: Result<(Tgt, Pl, Option<nat>), Er>| #[trigger] leafs(w, bd, t, l, c, n2, f2, st2, b, p1, ch2, v2, o2);
            assert forall|u: EEnv| #[trigger] under(w, u, ch1) implies stmts(w.m, u, bd, p.c.mem, fr0, ss, ss.len()) == Ok::<(Mem, EFr), Er>((mem, fr)) by { assert(r0(u) == o); }
            lemma_then(w, bd, k, l, c, n2, f2, st2, b, p, ch1, mem, fr, ch2, v2, o2)
        },
    }
}

/// **A block that ends in the call of a leaf**: from every pair that `st` describes it is undefined, or it comes to the call.
pub proof fn thm_to_leaf(w: Side, bd: Body, k: BasicBlock, l: Leaf, c: LCall, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, st1: SSt, n2: Seq<Node>, f2: Seq<Fact>, st2: SSt, b: Bk, v: Vw, p: Pt)
    -> (r: (Ch, Vw, Result<(Mem, EFr, Tgt, Pl), Er>))
    requires
        at_block(w, st, bd, k), stmts_go(w, bd, k.statements@, k.statements@.len(), n0, f0, st, n1, f1, st1), leaf_goes(w, bd, k.terminator.kind, l, c, n1, f1, st1, n2, f2, st2),
        mir_ok(n0, st, b, v, p), facts_ok(n0, b.q, f0), knows(w, b),
    ensures to_leaf(w, l, c, n2, f2, st2, b, p, r.0, r.1, r.2),
{
    hide(to_leaf);
    let ss = k.statements@;
    assert(exists|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>| #[trigger] comes(w, ran(w, bd, p, ss, ss.len()), n1, f1, st1, b, p, ch1, v1, o)) by { reveal(stmts_go); }
    let (ch1, v1, o) = choose|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>| #[trigger] comes(w, ran(w, bd, p, ss, ss.len()), n1, f1, st1, b, p, ch1, v1, o);
    assert(fr_ok(v, n0, b.q, st.frs@[st.frs@.len() - 1], p.c.stk[b.low.len() + (st.frs@.len() - 1)]));
    lemma_to_leaf(w, bd, k, l, c, n1, f1, st1, n2, f2, st2, b, p, ch1, v1, o)
}

} // verus!
