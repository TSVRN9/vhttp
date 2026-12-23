//! **A block of MIR that ends in `Return`, on terms** (docs/x86/calls.md §2.4): its statements, then the read of the result. What comes out has the claim that a return owes the
//! piece, `ef_back::mir_rets`. A return to an activation of the same piece is a step like others (`ef_end_ret`).
use crate::ef_back::*;
use crate::ef_block::*;
use crate::ef_callee::*;
#[cfg(verus_keep_ghost)]
use crate::ef_end::{oper_at, oper_goes};
#[cfg(verus_keep_ghost)]
use crate::ef_frame::left;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use crate::ef_life::lemma_have;
use crate::ef_rv::bytes_of;
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_term::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::mir::{BasicBlock, TerminatorKind};
use ctmir::mir::{Body, Operand, Place};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{get, loc_pl, oper, set};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_jump::{is_res, lemma_res, lemma_set0, set0};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{ret, step, stmts, stop, term};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::Cx as Dump;
use vstd::prelude::*;

verus! {

/// A local of the last activation is surely alive at the return: a private one, or the result's, which has bytes.
pub open spec fn some_alive(st: SSt, sv: SV) -> bool {
    st.frs@.len() > 0 && ((exists|i: int| 0 <= i < st.frs@.last().locs@.len() && #[trigger] alive_at(st, i))
        || forall|v: Vw, ns: Seq<Node>, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, ns, q, sv.cs@, bs) ==> bs.len() > 0)
}

pub open spec fn alive_at(st: SSt, i: int) -> bool { st.frs@.last().locs@[i] matches LK::Priv(ob) && ob < st.obs@.len() && st.obs@[ob as int].live }

fn x_alive(st: &SSt, sv: &SV) -> (r: bool)
    ensures r ==> some_alive(*st, *sv),
{
    if st.frs.len() == 0 { return false; }
    if let Some(n) = bytes_of(&sv.cs) { if n > 0 { return true; } }
    let f = &st.frs[st.frs.len() - 1];
    let mut i: usize = 0;
    while i < f.locs.len()
        invariant i <= f.locs@.len(), st.frs@.len() > 0, *f == st.frs@.last(),
        decreases f.locs.len() - i,
    {
        if let LK::Priv(ob) = f.locs[i] { if ob < st.obs.len() && st.obs[ob].live { assert(alive_at(*st, i as int)); return true; } }
        i += 1;
    }
    false
}

/// The death of a live local is a change of the memory.
proof fn lemma_dies(mem: Mem, fr: EFr, i: int)
    requires 0 <= i < fr.locs.len(), fr.locs[i] < mem.objs.len(), mem.objs[fr.locs[i] as int].live,
    ensures left(mem, fr) != mem,
{
    let n = fr.locs.len();
    lemma_who_dies(mem, fr.locs, n);
    assert(fr.locs.take(n as int)[i] == fr.locs[i]);
    assert(fr.locs.take(n as int).contains(fr.locs[i]));
    assert(left(mem, fr).objs[fr.locs[i] as int] == (Obj { live: false, ..mem.objs[fr.locs[i] as int] }));
}

proof fn lemma_left(ns: Seq<Node>, st: SSt, sv: SV, b: Bk, v: Vw, p: Pt, bs: Seq<AB>)
    requires
        mir_ok(ns, st, b, v, p), some_alive(st, sv), cks_ok(v, ns, b.q, sv.cs@, bs),
        ({ let fr = p.c.stk.last(); bs.len() > 0 ==> fr.locs.len() > 0 && fr.locs[0] < p.c.mem.objs.len() && p.c.mem.objs[fr.locs[0] as int].live }),
    ensures left(p.c.mem, p.c.stk.last()) != p.c.mem,
{
    hide(mir_ok);
    hide(cks_ok);
    hide(left);
    hide(mark_ok);
    let fr = p.c.stk.last();
    lemma_have(ns, st, b, v, p);
    let k = st.frs@.len() - 1;
    assert(fr_ok(v, ns, b.q, st.frs@[k], p.c.stk[b.low.len() + k]));
    if bs.len() > 0 { lemma_dies(p.c.mem, fr, 0); } else {
        let i = choose|i: int| 0 <= i < st.frs@.last().locs@.len() && #[trigger] alive_at(st, i);
        assert(loc_ok(v, ns, b.q, st.frs@[k].locs@[i], fr.locs[i]));
        let ob = st.frs@.last().locs@[i]->Priv_0;
        assert(st.obs@[ob as int].live == v.mem.objs[v.ob[ob as int] as int].live);
        lemma_dies(p.c.mem, fr, i);
    }
}

/// Without watched references a return does not depend on the environment.
proof fn lemma_ret_same(m: ctmir::mir::MirCrate, e: EEnv, e2: EEnv, c: Cfg, mem: Mem, fr: EFr, rt: ctmir::mir::Ty, bs: Seq<AB>)
    requires !e.strict, !e2.strict,
    ensures ret_to(m, e, c, mem, fr, rt, bs) == ret_to(m, e2, c, mem, fr, rt, bs),
{
    hide(set);
    hide(set0);
    if let Some(d) = fr.dest { lemma_set0(m, e, mem, d, bs); lemma_set0(m, e2, mem, d, bs); }
}

/// The step of the block, from what its statements did.
proof fn lemma_step_ret(w: Side, bd: Body, k: BasicBlock, d: Operand, p: Pt, ch1: Ch, mem: Mem, fr: EFr, ch2: Ch, o: Result<EV, Er>, e: EEnv)
    requires
        p.c.stk.len() > 0, ({ let f = p.c.stk.last(); f.inst < w.m.insts@.len() && w.m.insts@[f.inst as int].body == Some(bd) && f.bb < bd.blocks@.len() && bd.blocks@[f.bb as int] == k }),
        k.terminator.kind is Return, is_res(d), under(w, e, ch2), ch_le(ch1, ch2),
        forall|e: EEnv| #[trigger] under(w, e, ch1) ==> stmts(w.m, e, bd, p.c.mem, p.c.stk.last(), k.statements@, k.statements@.len()) == Ok::<(Mem, EFr), Er>((mem, fr)),
        forall|e: EEnv| #[trigger] under(w, e, ch2) ==> oper(w.m, e, bd, mem, fr, d) == o,
    ensures
        step(w.m, e, p.c) == match o { Ok(x) => ret_to(w.m, e, p.c, left(mem, fr), fr, x.ty, x.bs), Err(r) => stop(p.c, r) },
        o matches Ok(x) ==> (x.bs.len() > 0 ==> fr.locs.len() > 0 && fr.locs[0] < mem.objs.len() && mem.objs[fr.locs[0] as int].live),
{
    hide(stmts);
    hide(term);
    hide(oper);
    hide(ret);
    hide(ret_to);
    hide(get);
    hide(loc_pl);
    assert(!e.strict) by { reveal(under); }
    lemma_under(w, e, ch1, ch2);
    ctmir::sem_eff_jump::lemma_step(w.m, e, p.c, bd);
    lemma_res(w.m, e, p.c, bd, mem, fr, d);
    if o is Ok { lemma_ret_to(w.m, e, p.c, bd, mem, fr); }
}

proof fn lemma_rets_at(
    w: Side, bd: Body, k: BasicBlock, d: Operand, n1: Seq<Node>, f1: Seq<Fact>, st1: SSt, n2: Seq<Node>, y: Mw, sv: SV, b: Bk, p: Pt, ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>,
)
    requires
        p.c.stk.len() > 0, ({ let f = p.c.stk.last(); f.inst < w.m.insts@.len() && w.m.insts@[f.inst as int].body == Some(bd) && f.bb < bd.blocks@.len() && bd.blocks@[f.bb as int] == k }),
        k.terminator.kind is Return, is_res(d), y.st == st1, some_alive(st1, sv),
        comes(w, ran(w, bd, p, k.statements@, k.statements@.len()), n1, f1, st1, b, p, ch1, v1, o), oper_goes(w, bd, d, n1, f1, st1, n2, y.facts@, sv),
    ensures exists|ch: Ch| ch_le(p.ch, ch) && #[trigger] ret_end(w, n2, y, sv.cs@, sv.ty, b, p, ch),
{
    hide(mir_ok);
    hide(stmts);
    hide(oper);
    hide(under);
    hide(step);
    hide(some_alive);
    hide(ch_le);
    let r0 = ran(w, bd, p, k.statements@, k.statements@.len());
    match o {
        Ok((mem1, fr1)) => {
            assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies stmts(w.m, e, bd, p.c.mem, p.c.stk.last(), k.statements@, k.statements@.len()) == o by { assert(r0(e) == o); }
            let p1 = amid(p, ch1, mem1, fr1);
            assert(p1.c.stk.last() == fr1 && p1.c.mem == mem1);
            assert(exists|ch2: Ch, o2: Result<EV, Er>| #[trigger] oper_at(w, bd, d, n2, y.facts@, st1, sv, b, v1, p1, ch2, o2)) by { reveal(oper_goes); }
            let (ch2, o2) = choose|ch2: Ch, o2: Result<EV, Er>| #[trigger] oper_at(w, bd, d, n2, y.facts@, st1, sv, b, v1, p1, ch2, o2);
            lemma_ch_trans(p.ch, ch1, ch2);
            lemma_ended(w, bd, k, d, p, ch1, mem1, fr1, ch2, o2);
            if let Ok(x) = o2 {
                assert(p_end(p, ch2, mem1, fr1) == (Pt { ch: ch2, ..p1 }));
                lemma_left(n2, st1, sv, b, v1, p_end(p, ch2, mem1, fr1), x.bs);
                assert(went_back(w, n2, y, sv.cs@, sv.ty, b, p, ch2, v1, mem1, fr1, x.bs));
            }
            assert(ret_end(w, n2, y, sv.cs@, sv.ty, b, p, ch2));
        },
        Err(x) => {
            assert forall|f: Nums| #[trigger] agrees(f, ch1) implies step(w.m, spot(w.fx, ch1, f), p.c) == stop(p.c, x) by {
                let e = spot(w.fx, ch1, f);
                assert(under(w, e, ch1)) by { reveal(under); lemma_ch_refl(ch1); }
                assert(r0(e) == o);
                ctmir::sem_eff_jump::lemma_step(w.m, e, p.c, bd);
            }
            assert(agrees(nums_of(ch1), ch1));
            assert(ret_end(w, n2, y, sv.cs@, sv.ty, b, p, ch1));
        },
    }
}

/// Every number that agrees with the choices gives the same end.
proof fn lemma_ended(w: Side, bd: Body, k: BasicBlock, d: Operand, p: Pt, ch1: Ch, mem: Mem, fr: EFr, ch2: Ch, o: Result<EV, Er>)
    requires
        p.c.stk.len() > 0, ({ let f = p.c.stk.last(); f.inst < w.m.insts@.len() && w.m.insts@[f.inst as int].body == Some(bd) && f.bb < bd.blocks@.len() && bd.blocks@[f.bb as int] == k }),
        k.terminator.kind is Return, is_res(d), ch_le(ch1, ch2),
        forall|e: EEnv| #[trigger] under(w, e, ch1) ==> stmts(w.m, e, bd, p.c.mem, p.c.stk.last(), k.statements@, k.statements@.len()) == Ok::<(Mem, EFr), Er>((mem, fr)),
        forall|e: EEnv| #[trigger] under(w, e, ch2) ==> oper(w.m, e, bd, mem, fr, d) == o,
    ensures
        ends(w, ch2, p.c, end_of(w, ch2, p.c)),
        end_of(w, ch2, p.c) == match o { Ok(x) => ret_to(w.m, spot(w.fx, ch2, nums_of(ch2)), p.c, left(mem, fr), fr, x.ty, x.bs), Err(r) => stop(p.c, r) },
        o matches Ok(x) ==> (x.bs.len() > 0 ==> fr.locs.len() > 0 && fr.locs[0] < mem.objs.len() && mem.objs[fr.locs[0] as int].live),
{
    hide(stmts);
    hide(oper);
    hide(step);
    hide(ch_le);
    hide(ret_to);
    let e0 = spot(w.fx, ch2, nums_of(ch2));
    assert forall|f: Nums| #[trigger] agrees(f, ch2) implies under(w, spot(w.fx, ch2, f), ch2) by { lemma_ch_refl(ch2); }
    assert(agrees(nums_of(ch2), ch2));
    lemma_step_ret(w, bd, k, d, p, ch1, mem, fr, ch2, o, e0);
    assert forall|f: Nums| #[trigger] agrees(f, ch2) implies step(w.m, spot(w.fx, ch2, f), p.c) == end_of(w, ch2, p.c) by {
        let e = spot(w.fx, ch2, f);
        lemma_step_ret(w, bd, k, d, p, ch1, mem, fr, ch2, o, e);
        if let Ok(x) = o { lemma_ret_same(w.m, e, e0, p.c, left(mem, fr), fr, x.ty, x.bs); }
    }
}

/// **A block that ends in a return to a caller outside of the piece.**
pub proof fn thm_block_ret(
    w: Side, bd: Body, k: BasicBlock, d: Operand, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, st1: SSt, n2: Seq<Node>, y: Mw, sv: SV,
)
    requires
        at_block(w, st, bd, k), k.terminator.kind is Return, is_res(d), y.st == st1, some_alive(st1, sv),
        stmts_go(w, bd, k.statements@, k.statements@.len(), n0, f0, st, n1, f1, st1), oper_goes(w, bd, d, n1, f1, st1, n2, y.facts@, sv),
    ensures mir_rets(w, n0, f0, st, n2, y, sv.cs@, sv.ty),
{
    hide(mir_ok);
    hide(stmts);
    hide(ret_end);
    hide(some_alive);
    hide(comes);
    hide(is_res);
    reveal(mir_rets);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) implies exists|ch1: Ch| ch_le(p.ch, ch1) && #[trigger] ret_end(w, n2, y, sv.cs@, sv.ty, b, p, ch1) by {
        reveal(stmts_go);
        let (ch1, v1, o) = choose|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>|
            #[trigger] comes(w, ran(w, bd, p, k.statements@, k.statements@.len()), n1, f1, st1, b, p, ch1, v1, o);
        lemma_have(n0, st, b, v, p);
        assert(fr_ok(v, n0, b.q, st.frs@[st.frs@.len() - 1], p.c.stk[b.low.len() + (st.frs@.len() - 1)]));
        lemma_rets_at(w, bd, k, d, n1, f1, st1, n2, y, sv, b, p, ch1, v1, o);
    }
}

/// **The state at the return and the bytes of the result**, with their type: `ef_ret::gives` and `ef_back::thm_seg_ret` take them.
pub fn block_ret_x<R: Reads>(a: &mut Arena, c: &Dump, fs: &Vec<Fact>, st: SSt) -> (r: Option<(Mw, SV)>)
    requires old(a).wf(), cx_ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((y, sv)) ==> facts_in(final(a).ns@, y.facts@) && st_in(final(a).ns@, y.st) && cks_in(final(a).ns@, sv.cs@)
            && forall|w: Side| w.m == *c.m ==> #[trigger] mir_rets(w, old(a).ns@, fs@, st, final(a).ns@, y, sv.cs@, sv.ty),
{
    let ghost (a0, s0) = (*a, st);
    proof { crate::tv_mt::lemma_ext_refl(*a); }
    if st.frs.len() == 0 { return None; }
    let (i, bb) = { let f = &st.frs[st.frs.len() - 1]; (f.inst, f.bb) };
    if i >= c.m.insts.len() { return None; }
    let bd = match &c.m.insts[i].body { Some(b) => b, None => return None };
    if bb >= bd.blocks.len() { return None; }
    let k = &bd.blocks[bb];
    if !matches!(k.terminator.kind, ctmir::mir::TerminatorKind::Return) { return None; }
    let (f1, s1) = stmts_x::<R>(a, c, bd, fs, st, &k.statements)?;
    let ghost a1 = *a;
    let d = Operand::Copy(Place { local: 0, projection: Vec::new() });
    let r = R::oper_x(a, c, bd, &f1, &s1, &d);
    proof { lemma_ext_trans(a0, a1, *a); lemma_st_in(a1, *a, s1); }
    let (f2, sv) = r?;
    if !x_alive(&s1, &sv) { return None; }
    let y = Mw { facts: f2, st: s1 };
    proof {
        assert forall|w: Side| w.m == *c.m implies #[trigger] mir_rets(w, a0.ns@, fs@, s0, a.ns@, y, sv.cs@, sv.ty) by {
            assert(stmts_go(w, *bd, k.statements@, k.statements@.len(), a0.ns@, fs@, s0, a1.ns@, f1@, s1));
            assert(oper_goes(w, *bd, d, a1.ns@, f1@, s1, a.ns@, f2@, sv));
            thm_block_ret(w, *bd, *k, d, a0.ns@, fs@, s0, a1.ns@, f1@, s1, a.ns@, y, sv);
        }
    }
    Some((y, sv))
}

} // verus!
