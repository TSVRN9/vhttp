//! **A block that ends in the `Return` of the activation that the machine's own began with** (docs/x86/calls.md §2.4, stage E4): `ef_back::mir_rets`, from the block's statements and the
//! read of local 0. `end_rets` gives the state and the result, `thm_rets` puts the block together.
#[cfg(verus_keep_ghost)]
use crate::ef_back::{mir_rets, p_end, ret_end, ret_to, went_back};
use crate::ef_callee::SV;
use crate::ef_rv::copied;
#[cfg(verus_keep_ghost)]
use crate::ef_callee::sv_ok;
use crate::ef_end::*;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::left;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_term::{less, lemma_who_dies, mid};
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::mir::{BasicBlock, Body, Operand, TerminatorKind, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{get, loc_pl, oper, set};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_jump::{is_res, lemma_get_ty, lemma_oper_res, lemma_set0, lemma_step};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{ret, step, stmts, stop, term};
use vstd::prelude::*;

verus! {

/// A local of the activation that runs lives.
#[verifier::opaque]
pub open spec fn lives(st: SSt) -> bool {
    st.frs@.len() > 0 && exists|i: int, k: usize| 0 <= i < st.frs@.last().locs@.len() && #[trigger] st.frs@.last().locs@[i] == LK::Priv(k) && k < st.obs@.len() && (#[trigger] st.obs@[k as int]).live
}

fn x_lives(st: &SSt) -> (r: bool)
    ensures r ==> lives(*st),
{
    if st.frs.len() == 0 { return false; }
    let f = &st.frs[st.frs.len() - 1];
    let mut i: usize = 0;
    while i < f.locs.len()
        invariant i <= f.locs@.len(), st.frs@.len() > 0, *f == st.frs@.last(),
        decreases f.locs@.len() - i,
    {
        if let LK::Priv(k) = f.locs[i] {
            if k < st.obs.len() && st.obs[k].live {
                proof {
                    reveal(lives);
                    assert(st.frs@.last().locs@[i as int] == LK::Priv(k) && st.obs@[k as int].live);
                }
                return true;
            }
        }
        i += 1;
    }
    false
}

/// So the return changes the memory.
proof fn lemma_left_new(ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt)
    requires lives(st), mir_ok(ns, st, b, v, p),
    ensures left(p.c.mem, p.c.stk.last()) != p.c.mem,
{
    reveal(lives);
    let fr = p.c.stk.last();
    let f = st.frs@.last();
    let (i, k) = choose|i: int, k: usize| 0 <= i < f.locs@.len() && #[trigger] f.locs@[i] == LK::Priv(k) && k < st.obs@.len() && (#[trigger] st.obs@[k as int]).live;
    assert(fr_ok(v, ns, b.q, st.frs@[st.frs@.len() - 1], p.c.stk[b.low.len() + (st.frs@.len() - 1)]));
    let id = fr.locs[i];
    assert(loc_ok(v, ns, b.q, f.locs@[i], id));
    assert(v.ob[k as int] == id && v.mem.objs[id as int].live);
    lemma_who_dies(p.c.mem, fr.locs, fr.locs.len());
    assert(fr.locs.take(fr.locs.len() as int) =~= fr.locs);
    assert(fr.locs.contains(id));
    assert(!left(p.c.mem, fr).objs[id as int].live);
}

/// The write of the result asks nothing of the environment.
proof fn lemma_ret_env(w: Side, e: EEnv, u: EEnv, c: Cfg, mem: Mem, fr: EFr, rt: Ty, bs: Seq<AB>)
    requires !e.strict, !u.strict,
    ensures ret_to(w.m, e, c, mem, fr, rt, bs) == ret_to(w.m, u, c, mem, fr, rt, bs),
{
    hide(set);
    if let Some(d) = fr.dest { lemma_set0(w.m, e, mem, d, bs); lemma_set0(w.m, u, mem, d, bs); }
}

/// `Return` with the result `x`.
proof fn lemma_ret_is(w: Side, e: EEnv, c: Cfg, bd: Body, mem: Mem, fr: EFr, d: Operand, x: EV)
    requires is_res(d), !e.strict, oper(w.m, e, bd, mem, fr, d) == Ok::<EV, Er>(x),
    ensures term(w.m, e, c, bd, mem, fr, TerminatorKind::Return) == ret_to(w.m, e, c, left(mem, fr), fr, x.ty, x.bs),
{
    hide(oper);
    hide(get);
    hide(ret);
    hide(ret_to);
    lemma_oper_res(w.m, e, bd, mem, fr, d);
    let p0 = loc_pl(bd, mem, fr, 0)->Ok_0;
    lemma_get_ty(w.m, e, mem, p0);
    crate::ef_back::lemma_ret_to(w.m, e, c, bd, mem, fr);
}

/// `Return` with the read of the result undefined.
proof fn lemma_ret_ub(w: Side, e: EEnv, c: Cfg, bd: Body, mem: Mem, fr: EFr, d: Operand, r: Er)
    requires is_res(d), !e.strict, oper(w.m, e, bd, mem, fr, d) == Err::<EV, Er>(r),
    ensures term(w.m, e, c, bd, mem, fr, TerminatorKind::Return) == stop(c, r),
{
    hide(oper);
    hide(get);
    lemma_oper_res(w.m, e, bd, mem, fr, d);
}

/// The step ends in `o` for all numbers.
proof fn lemma_ends(w: Side, bd: Body, k: BasicBlock, p: Pt, ch1: Ch, o: St)
    requires p.c.stk.len() > 0, in_block(w, p, bd, k), forall|e: EEnv| #[trigger] under(w, e, ch1) ==> ended(w, bd, k, p, e) == o,
    ensures ends(w, ch1, p.c, end_of(w, ch1, p.c)), end_of(w, ch1, p.c) == o,
{
    hide(ended);
    assert forall|f: Nums| #[trigger] agrees(f, ch1) implies step(w.m, spot(w.fx, ch1, f), p.c) == o by {
        let e = spot(w.fx, ch1, f);
        lemma_ch_refl(ch1);
        assert(under(w, e, ch1));
        reveal(ended);
        lemma_step(w.m, e, p.c, bd);
    }
    assert(agrees(nums_of(ch1), ch1));
}

/// MIR is at the block `k` of the body `bd`.
spec fn in_block(w: Side, p: Pt, bd: Body, k: BasicBlock) -> bool {
    let f = p.c.stk.last();
    f.inst < w.m.insts@.len() && w.m.insts@[f.inst as int].body == Some(bd) && f.bb < bd.blocks@.len() && bd.blocks@[f.bb as int] == k
}

/// The end of the block `k` from `p`.
spec fn ended(w: Side, bd: Body, k: BasicBlock, p: Pt, e: EEnv) -> St {
    match stmts(w.m, e, bd, p.c.mem, p.c.stk.last(), k.statements@, k.statements@.len()) { Ok((m1, f1)) => term(w.m, e, p.c, bd, m1, f1, k.terminator.kind), Err(r) => stop(p.c, r) }
}

/// `y` and `cs` are the state and the result of a return from `st1`, whose local 0 reads as `sv`.
pub open spec fn rets_as(st1: SSt, f2: Seq<Fact>, sv: SV, y: Mw, cs: Seq<Ck>, rt: Ty) -> bool { st_like(st1, y.st) && y.facts@ == f2 && cs == sv.cs@ && rt == sv.ty && lives(st1) }

/// **A block that ends in `Return`.**
pub proof fn thm_rets(w: Side, bd: Body, k: BasicBlock, d: Operand, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, st1: SSt, n2: Seq<Node>, f2: Seq<Fact>, sv: SV, y: Mw, cs: Seq<Ck>, rt: Ty)
    requires
        at_block(w, st, bd, k), k.terminator.kind is Return, is_res(d), stmts_go(w, bd, k.statements@, k.statements@.len(), n0, f0, st, n1, f1, st1), oper_goes(w, bd, d, n1, f1, st1, n2, f2, sv),
        rets_as(st1, f2, sv, y, cs, rt),
    ensures mir_rets(w, n0, f0, st, n2, y, cs, rt),
{
    hide(mir_ok);
    hide(rets_as);
    hide(is_res);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch| ch_le(p.ch, ch1) && #[trigger] ret_end(w, n2, y, cs, rt, b, p, ch1) by {
        reveal(stmts_go);
        let (ch1, v1, o) = choose|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>| #[trigger] comes(w, ran(w, bd, p, k.statements@, k.statements@.len()), n1, f1, st1, b, p, ch1, v1, o);
        lemma_in_block(w, bd, k, n0, st, b, v, p);
        match o {
            Ok((mem, fr)) => { lemma_rets_at(w, bd, k, d, n1, f1, st1, n2, f2, sv, y, cs, rt, b, p, ch1, v1, mem, fr); },
            Err(r) => {
                assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies ended(w, bd, k, p, e) == stop(p.c, r) by { assert(ran(w, bd, p, k.statements@, k.statements@.len())(e) == o); }
                lemma_ends(w, bd, k, p, ch1, stop(p.c, r));
                assert(ret_end(w, n2, y, cs, rt, b, p, ch1));
            },
        }
    }
    reveal(mir_rets);
}

proof fn lemma_in_block(w: Side, bd: Body, k: BasicBlock, ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt)
    requires at_block(w, st, bd, k), mir_ok(ns, st, b, v, p),
    ensures p.c.stk.len() > 0, in_block(w, p, bd, k),
{
    assert(fr_ok(v, ns, b.q, st.frs@[st.frs@.len() - 1], p.c.stk[b.low.len() + (st.frs@.len() - 1)]));
}

/// From the end of the statements.
proof fn lemma_rets_at(w: Side, bd: Body, k: BasicBlock, d: Operand, n1: Seq<Node>, f1: Seq<Fact>, st1: SSt, n2: Seq<Node>, f2: Seq<Fact>, sv: SV, y: Mw, cs: Seq<Ck>, rt: Ty, b: Bk, p: Pt, ch1: Ch, v1: Vw, mem: Mem, fr: EFr)
    requires
        knows(w, b),
        p.c.stk.len() > 0, in_block(w, p, bd, k), k.terminator.kind is Return, is_res(d), oper_goes(w, bd, d, n1, f1, st1, n2, f2, sv), rets_as(st1, f2, sv, y, cs, rt),
        comes(w, ran(w, bd, p, k.statements@, k.statements@.len()), n1, f1, st1, b, p, ch1, v1, Ok((mem, fr))),
    ensures exists|c: Ch| ch_le(p.ch, c) && #[trigger] ret_end(w, n2, y, cs, rt, b, p, c),
{
    hide(mir_ok);
    hide(in_block);
    hide(is_res);
    hide(oper);
    hide(under);
    hide(rets_as);
    hide(ret_end);
    hide(facts_ok);
    let p1 = amid(p, ch1, mem, fr);
    assert(p1.c.stk.last() == fr && p1.c.mem == mem);
    let (ch2, o) = choose|c: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, d, n2, f2, st1, sv, b, v1, p1, c, o);
    assert(oper_at(w, bd, d, n2, f2, st1, sv, b, v1, p1, ch2, o)) by { reveal(oper_goes); }
    lemma_ch_trans(p.ch, ch1, ch2);
    lemma_res_end(w, bd, k, d, p, ch1, ch2, mem, fr, o);
    match o {
        Ok(x) => { lemma_back(w, n2, f2, st1, sv, y, cs, rt, b, p, ch2, v1, mem, fr, x); },
        Err(r) => { assert(ret_end(w, n2, y, cs, rt, b, p, ch2)) by { reveal(ret_end); } },
    }
}

spec fn res_to(w: Side, p: Pt, ch2: Ch, mem: Mem, fr: EFr, o: Result<EV, Er>) -> St {
    match o { Ok(x) => ret_to(w.m, spot(w.fx, ch2, nums_of(ch2)), p.c, left(mem, fr), fr, x.ty, x.bs), Err(r) => stop(p.c, r) }
}

/// The block's end, from the result's read.
proof fn lemma_res_end(w: Side, bd: Body, k: BasicBlock, d: Operand, p: Pt, ch1: Ch, ch2: Ch, mem: Mem, fr: EFr, o: Result<EV, Er>)
    requires
        p.c.stk.len() > 0, in_block(w, p, bd, k), k.terminator.kind is Return, is_res(d), ch_le(ch1, ch2),
        forall|e: EEnv| #[trigger] under(w, e, ch1) ==> ran(w, bd, p, k.statements@, k.statements@.len())(e) == Ok::<(Mem, EFr), Er>((mem, fr)),
        forall|e: EEnv| #[trigger] under(w, e, ch2) ==> oper(w.m, e, bd, mem, fr, d) == o,
    ensures ends(w, ch2, p.c, end_of(w, ch2, p.c)), end_of(w, ch2, p.c) == res_to(w, p, ch2, mem, fr, o),
{
    hide(in_block);
    hide(is_res);
    hide(oper);
    hide(term);
    hide(ret_to);
    hide(stmts);
    hide(under);
    let u = spot(w.fx, ch2, nums_of(ch2));
    assert forall|e: EEnv| #[trigger] under(w, e, ch2) implies ended(w, bd, k, p, e) == res_to(w, p, ch2, mem, fr, o) by {
        lemma_under(w, e, ch1, ch2);
        assert(ran(w, bd, p, k.statements@, k.statements@.len())(e) == Ok::<(Mem, EFr), Er>((mem, fr)));
        assert(!e.strict) by { reveal(under); }
        match o { Ok(x) => { lemma_ret_is(w, e, p.c, bd, mem, fr, d, x); lemma_ret_env(w, e, u, p.c, left(mem, fr), fr, x.ty, x.bs); }, Err(r) => { lemma_ret_ub(w, e, p.c, bd, mem, fr, d, r); } }
    }
    lemma_ends(w, bd, k, p, ch2, res_to(w, p, ch2, mem, fr, o));
}

/// The pair at the return.
proof fn lemma_back(w: Side, n2: Seq<Node>, f2: Seq<Fact>, st1: SSt, sv: SV, y: Mw, cs: Seq<Ck>, rt: Ty, b: Bk, p: Pt, ch2: Ch, v1: Vw, mem: Mem, fr: EFr, x: EV)
    requires
        p.c.stk.len() > 0, rets_as(st1, f2, sv, y, cs, rt), facts_ok(n2, b.q, f2), mir_ok(n2, st1, b, v1, p_end(p, ch2, mem, fr)), sv_ok(v1, n2, b.q, sv, x), ends(w, ch2, p.c, end_of(w, ch2, p.c)),
        end_of(w, ch2, p.c) == res_to(w, p, ch2, mem, fr, Ok(x)),
    ensures ret_end(w, n2, y, cs, rt, b, p, ch2),
{
    hide(mir_ok);
    hide(st_like);
    hide(cks_ok);
    hide(ret_to);
    hide(left);
    hide(ends);
    hide(end_of);
    let q = p_end(p, ch2, mem, fr);
    lemma_mir_like(n2, st1, y.st, b, v1, q);
    lemma_left_new(n2, st1, b, v1, q);
    assert(q.c.stk.last() == fr && q.c.mem == mem);
    assert(went_back(w, n2, y, cs, rt, b, p, ch2, v1, mem, fr, x.bs));
}

/// **The state and the result of the `Return`** that ends the piece, after its block's statements; `sv`: local 0. Refused: an activation of which no private local is known to live.
pub fn end_rets(a: &Arena, fs: &Vec<Fact>, st: &SSt, sv: &SV) -> (o: Option<(Mw, Vec<Ck>)>)
    requires facts_in(a.ns@, fs@), st_in(a.ns@, *st), cks_in(a.ns@, sv.cs@),
    ensures o matches Some((y, cs)) ==> st_in(a.ns@, y.st) && facts_in(a.ns@, y.facts@) && cks_in(a.ns@, cs@) && rets_as(*st, fs@, *sv, y, cs@, sv.ty),
{
    if !x_lives(st) { return None; }
    let z = st_copy(st);
    proof { lemma_like_in(a.ns@, *st, z); }
    Some((Mw { facts: crate::tv_seg::facts_clone(fs), st: z }, copied(&sv.cs)))
}

} // verus!
