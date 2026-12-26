//! **A basic block of MIR on terms** (docs/x86/calls.md §2.3): one step of `sem_eff_run::step` is the statements of a block and its terminator. Each piece has a claim of
//! its own on the symbolic state, `stmt_goes` and `term_goes`, over the same pairs as `ef_seg::mir_goes`, and `thm_block` puts them together to that. The configuration
//! between two statements is that of the block with the memory and the activation as they are then (`amid`), and the choices of `Ch` grow with each piece. So
//! a piece is looked at under every environment that a later choice may lead to (`under`).
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
#[cfg(verus_keep_ghost)]
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_term::mid;
#[cfg(verus_keep_ghost)]
use crate::ef_val::Vw;
#[cfg(verus_keep_ghost)]
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::mir::{BasicBlock, Body, Statement, StatementKind, TerminatorKind};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{step, stmt, stmts, term};
use vstd::prelude::*;

verus! {

/// The environments that a step is looked at under once `ch` is settled: those of any choices that go on from `ch`.
pub open spec fn under(w: Side, e: EEnv, ch: Ch) -> bool { exists|c1: Ch, f: Nums| ch_le(ch, c1) && #[trigger] agrees(f, c1) && e == spot(w.fx, c1, f) }

pub proof fn lemma_under(w: Side, e: EEnv, a: Ch, b: Ch)
    requires ch_le(a, b), under(w, e, b),
    ensures under(w, e, a),
{
    let (c1, f) = choose|c1: Ch, f: Nums| ch_le(b, c1) && #[trigger] agrees(f, c1) && e == spot(w.fx, c1, f);
    lemma_ch_trans(a, b, c1);
    assert(ch_le(a, c1) && agrees(f, c1));
}

/// `p` with the choices `ch`, where the last activation runs as `fr` on the memory `mem`.
pub open spec fn amid(p: Pt, ch: Ch, mem: Mem, fr: EFr) -> Pt { Pt { ch, c: mid(p.c, mem, fr), ..p } }

/// What a piece of a block comes to from `p`, under the choices `ch1`: undefined behaviour, or `fr1` and `mem1`, which `st1` describes where `f1` holds.
pub open spec fn comes(w: Side, r: spec_fn(EEnv) -> Result<(Mem, EFr), Er>, n1: Seq<Node>, f1: Seq<Fact>, st1: SSt, b: Bk, p: Pt, ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>) -> bool {
    &&& ch_le(p.ch, ch1) && forall|e: EEnv| #[trigger] under(w, e, ch1) ==> r(e) == o
    &&& match o { Ok((mem1, fr1)) => facts_ok(n1, b.q, f1) && mir_ok(n1, st1, b, v1, amid(p, ch1, mem1, fr1)), Err(x) => x is Ub }
}

/// The first `n` statements `ss` from `p`, by the environment.
pub open spec fn ran(w: Side, bd: Body, p: Pt, ss: Seq<Statement>, n: nat) -> spec_fn(EEnv) -> Result<(Mem, EFr), Er> { |e: EEnv| stmts(w.m, e, bd, p.c.mem, p.c.stk.last(), ss, n) }

pub open spec fn did(w: Side, bd: Body, p: Pt, s: StatementKind) -> spec_fn(EEnv) -> Result<(Mem, EFr), Er> { |e: EEnv| stmt(w.m, e, bd, p.c.mem, p.c.stk.last(), s) }

/// The first `n` statements `ss`, from every pair that `st` describes where `f0` holds.
#[verifier::opaque]
pub open spec fn stmts_go(w: Side, bd: Body, ss: Seq<Statement>, n: nat, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, st1: SSt) -> bool {
    forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) ==> exists|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>|
        #[trigger] comes(w, ran(w, bd, p, ss, n), n1, f1, st1, b, p, ch1, v1, o)
}

/// **One statement on terms.**
#[verifier::opaque]
pub open spec fn stmt_goes(w: Side, bd: Body, s: StatementKind, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, st1: SSt) -> bool {
    forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) ==> exists|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>|
        #[trigger] comes(w, did(w, bd, p, s), n1, f1, st1, b, p, ch1, v1, o)
}

/// The end of a block from `p` under the choices `ch1`.
pub open spec fn leaves(w: Side, bd: Body, t: TerminatorKind, n1: Seq<Node>, ws: Seq<Mw>, die: bool, b: Bk, p: Pt, ch1: Ch, o: St) -> bool {
    &&& ch_le(p.ch, ch1) && forall|e: EEnv| #[trigger] under(w, e, ch1) ==> term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), t) == o
    &&& match o {
        St::Go(c1) => exists|j: int, v1: Vw| #[trigger] took_at(w, n1, ws, j, b, p, ch1, c1, v1),
        St::Halt(EOut::Stop(r, x)) => x == p.c.io && (r is Ub || (r is Panic && die)),
        _ => false,
    }
}

/// **The terminator on terms**: undefined, one of the ways `ws`, or, if `die`, a panic.
#[verifier::opaque]
pub open spec fn term_goes(w: Side, bd: Body, t: TerminatorKind, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, ws: Seq<Mw>, die: bool) -> bool {
    forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) && roomy(b) ==> exists|ch1: Ch, o: St| #[trigger] leaves(w, bd, t, n1, ws, die, b, p, ch1, o)
}

// ---- the statements ----

/// The activation that runs goes on as it is.
proof fn lemma_amid_id(p: Pt)
    requires p.c.stk.len() > 0,
    ensures amid(p, p.ch, p.c.mem, p.c.stk.last()) == p,
{
    assert(p.c.stk.update(p.c.stk.len() - 1, p.c.stk.last()) =~= p.c.stk);
}

proof fn lemma_amid_two(p: Pt, c1: Ch, m1: Mem, f1: EFr, c2: Ch, m2: Mem, f2: EFr)
    requires p.c.stk.len() > 0,
    ensures amid(amid(p, c1, m1, f1), c2, m2, f2) == amid(p, c2, m2, f2), amid(p, c1, m1, f1).c.stk.last() == f1, amid(p, c1, m1, f1).c.stk.len() == p.c.stk.len(),
{
    let i = p.c.stk.len() - 1;
    assert(p.c.stk.update(i, f1).update(i, f2) =~= p.c.stk.update(i, f2));
}

pub proof fn lemma_none(w: Side, bd: Body, ss: Seq<Statement>, n0: Seq<Node>, f0: Seq<Fact>, st: SSt)
    ensures stmts_go(w, bd, ss, 0, n0, f0, st, n0, f0, st),
{
    reveal(stmts_go);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>|
        #[trigger] comes(w, ran(w, bd, p, ss, 0), n0, f0, st, b, p, ch1, v1, o) by {
        lemma_ch_refl(p.ch);
        lemma_amid_id(p);
        assert(comes(w, ran(w, bd, p, ss, 0), n0, f0, st, b, p, p.ch, v, Ok((p.c.mem, p.c.stk.last()))));
    }
}

/// One statement more, from one pair.
proof fn lemma_more_at(w: Side, bd: Body, ss: Seq<Statement>, n: nat, n1: Seq<Node>, f1: Seq<Fact>, st1: SSt, n2: Seq<Node>, f2: Seq<Fact>, st2: SSt, b: Bk, p: Pt, ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>)
    requires
        knows(w, b),
        p.c.stk.len() > 0, n < ss.len(), stmt_goes(w, bd, ss[n as int].kind, n1, f1, st1, n2, f2, st2),
        comes(w, ran(w, bd, p, ss, n), n1, f1, st1, b, p, ch1, v1, o),
    ensures exists|ch2: Ch, v2: Vw, o2: Result<(Mem, EFr), Er>| #[trigger] comes(w, ran(w, bd, p, ss, n + 1), n2, f2, st2, b, p, ch2, v2, o2),
{
    let r0 = ran(w, bd, p, ss, n);
    let r2 = ran(w, bd, p, ss, n + 1);
    match o {
        Ok((mem1, fr1)) => {
            let p1 = amid(p, ch1, mem1, fr1);
            lemma_amid_two(p, ch1, mem1, fr1, ch1, mem1, fr1);
            let r1 = did(w, bd, p1, ss[n as int].kind);
            assert(exists|ch2: Ch, v2: Vw, o2: Result<(Mem, EFr), Er>| #[trigger] comes(w, r1, n2, f2, st2, b, p1, ch2, v2, o2)) by { reveal(stmt_goes); }
            let (ch2, v2, o2) = choose|ch2: Ch, v2: Vw, o2: Result<(Mem, EFr), Er>| #[trigger] comes(w, r1, n2, f2, st2, b, p1, ch2, v2, o2);
            lemma_ch_trans(p.ch, ch1, ch2);
            assert forall|e: EEnv| #[trigger] under(w, e, ch2) implies r2(e) == o2 by {
                lemma_under(w, e, ch1, ch2);
                assert(r0(e) == o);
                assert(r1(e) == o2);
            }
            if let Ok((m2, fr2)) = o2 { lemma_amid_two(p, ch1, mem1, fr1, ch2, m2, fr2); }
            assert(comes(w, r2, n2, f2, st2, b, p, ch2, v2, o2));
        },
        Err(x) => {
            assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies r2(e) == o by { assert(r0(e) == o); }
            assert(comes(w, r2, n2, f2, st2, b, p, ch1, v1, o));
        },
    }
}

/// **One statement more.**
pub proof fn lemma_more(w: Side, bd: Body, ss: Seq<Statement>, n: nat, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, st1: SSt, n2: Seq<Node>, f2: Seq<Fact>, st2: SSt)
    requires n < ss.len(), stmts_go(w, bd, ss, n, n0, f0, st, n1, f1, st1), stmt_goes(w, bd, ss[n as int].kind, n1, f1, st1, n2, f2, st2),
    ensures stmts_go(w, bd, ss, n + 1, n0, f0, st, n2, f2, st2),
{
    reveal(stmts_go);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>|
        #[trigger] comes(w, ran(w, bd, p, ss, n + 1), n2, f2, st2, b, p, ch1, v1, o) by {
        let (ch1, v1, o) = choose|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>| #[trigger] comes(w, ran(w, bd, p, ss, n), n1, f1, st1, b, p, ch1, v1, o);
        lemma_more_at(w, bd, ss, n, n1, f1, st1, n2, f2, st2, b, p, ch1, v1, o);
    }
}

// ---- the block ----

/// The terminator reads the activation and the memory it is given, not those that the block began with.
pub proof fn lemma_term_mid(m: ctmir::mir::MirCrate, e: EEnv, c: Cfg, bd: Body, mem: Mem, fr: EFr, t: TerminatorKind)
    requires c.stk.len() > 0,
    ensures term(m, e, mid(c, mem, fr), bd, mem, fr, t) == term(m, e, c, bd, mem, fr, t),
{
    hide(term);
    assert(c.stk.update(c.stk.len() - 1, fr).drop_last() =~= c.stk.drop_last());
    ctmir::sem_eff_jump::lemma_term_top(m, e, c, mid(c, mem, fr), bd, mem, fr, t);
}

/// The code of the block that `st` is at.
pub open spec fn at_block(w: Side, st: SSt, bd: Body, k: BasicBlock) -> bool {
    st.frs@.len() > 0 && ({ let f = st.frs@.last(); f.inst < w.m.insts@.len() && w.m.insts@[f.inst as int].body == Some(bd) && f.bb < bd.blocks@.len() && bd.blocks@[f.bb as int] == k })
}

pub proof fn lemma_block_at(w: Side, bd: Body, k: BasicBlock, n1: Seq<Node>, f1: Seq<Fact>, st1: SSt, n2: Seq<Node>, ws: Seq<Mw>, die: bool, b: Bk, p: Pt, ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>)
    requires
        knows(w, b),
        p.c.stk.len() > 0, ({ let f = p.c.stk.last(); f.inst < w.m.insts@.len() && w.m.insts@[f.inst as int].body == Some(bd) && f.bb < bd.blocks@.len() && bd.blocks@[f.bb as int] == k }),
        comes(w, ran(w, bd, p, k.statements@, k.statements@.len()), n1, f1, st1, b, p, ch1, v1, o),
        term_goes(w, bd, k.terminator.kind, n1, f1, st1, n2, ws, die), roomy(b),
    ensures exists|ch2: Ch| ch_le(p.ch, ch2) && #[trigger] mir_end(w, n2, ws, die, b, p, ch2),
{
    let r0 = ran(w, bd, p, k.statements@, k.statements@.len());
    match o {
        Ok((mem1, fr1)) => {
            let p1 = amid(p, ch1, mem1, fr1);
            lemma_amid_two(p, ch1, mem1, fr1, ch1, mem1, fr1);
            assert(exists|ch2: Ch, o2: St| #[trigger] leaves(w, bd, k.terminator.kind, n2, ws, die, b, p1, ch2, o2)) by { reveal(term_goes); }
            let (ch2, o2) = choose|ch2: Ch, o2: St| #[trigger] leaves(w, bd, k.terminator.kind, n2, ws, die, b, p1, ch2, o2);
            lemma_ch_trans(p.ch, ch1, ch2);
            assert forall|f: Nums| #[trigger] agrees(f, ch2) implies step(w.m, spot(w.fx, ch2, f), p.c) == o2 by {
                let e = spot(w.fx, ch2, f);
                lemma_ch_refl(ch2);
                assert(under(w, e, ch2));
                lemma_under(w, e, ch1, ch2);
                assert(r0(e) == o);
                lemma_term_mid(w.m, e, p.c, bd, mem1, fr1, k.terminator.kind);
                ctmir::sem_eff_jump::lemma_step(w.m, e, p.c, bd);
            }
            assert(agrees(nums_of(ch2), ch2));
            if let St::Go(c1) = o2 {
                let (j, v2) = choose|j: int, v2: Vw| #[trigger] took_at(w, n2, ws, j, b, p1, ch2, c1, v2);
                assert(took_at(w, n2, ws, j, b, p, ch2, c1, v2));
            }
            assert(mir_end(w, n2, ws, die, b, p, ch2));
        },
        Err(x) => {
            let o2 = St::Halt(EOut::Stop(x, p.c.io));
            assert forall|f: Nums| #[trigger] agrees(f, ch1) implies step(w.m, spot(w.fx, ch1, f), p.c) == o2 by {
                let e = spot(w.fx, ch1, f);
                lemma_ch_refl(ch1);
                assert(under(w, e, ch1));
                assert(r0(e) == o);
                ctmir::sem_eff_jump::lemma_step(w.m, e, p.c, bd);
            }
            assert(agrees(nums_of(ch1), ch1));
            assert(mir_end(w, n2, ws, die, b, p, ch1));
        },
    }
}

/// **A block on terms**: its statements and its terminator are one step of MIR.
pub proof fn thm_block(w: Side, bd: Body, k: BasicBlock, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, st1: SSt, n2: Seq<Node>, ws: Seq<Mw>, die: bool)
    requires at_block(w, st, bd, k), stmts_go(w, bd, k.statements@, k.statements@.len(), n0, f0, st, n1, f1, st1), term_goes(w, bd, k.terminator.kind, n1, f1, st1, n2, ws, die),
    ensures mir_goes(w, n0, f0, st, n2, ws, die),
{
    reveal(mir_goes);
    reveal(stmts_go);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) && roomy(b) implies exists|ch1: Ch| ch_le(p.ch, ch1) && #[trigger] mir_end(w, n2, ws, die, b, p, ch1) by {
        let (ch1, v1, o) = choose|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>|
            #[trigger] comes(w, ran(w, bd, p, k.statements@, k.statements@.len()), n1, f1, st1, b, p, ch1, v1, o);
        assert(fr_ok(v, n0, b.q, st.frs@[st.frs@.len() - 1], p.c.stk[b.low.len() + (st.frs@.len() - 1)]));
        lemma_block_at(w, bd, k, n1, f1, st1, n2, ws, die, b, p, ch1, v1, o);
    }
}

} // verus!
