//! One block of an activation, for the proof of `sem_eff_agree`: its statements, then a return or a terminator.
#[allow(unused_imports)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::json::Json;
#[allow(unused_imports)]
use crate::sem::PRes;
#[cfg(verus_keep_ghost)]
use crate::sem::{
    args_ok, block_ok, body_call, body_in, call_slots, callee_of, callees_in, closed, drop_row, eval_op, eval_ops, eval_place, exec_stmts, find, glue_of, inst_body, inst_idx, is_leaf,
    is_mut_ref, mir_entry, mir_run, op_ty, place_ty, return_to, rigid, run_block, stmt_ok, store as vstore, succs_in, term_ok, vec_int,
};
#[cfg(verus_keep_ghost)]
use crate::sem::step_term;
#[allow(unused_imports)]
use crate::sem::{CallPolicy, Out, Step};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[allow(unused_imports)]
use crate::sem_eff_agree::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_f::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_g::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_i::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_j::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_k::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_o::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_r::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_s::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_t::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_u::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_w::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_z::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[allow(unused_imports)]
use ctcore::sem::{Frame, Loc, Root, Val};
#[allow(unused_imports)]
use crate::sem_eff_agree_h::*;
use vstd::prelude::*;

verus! {

/// The state after a block's statements.
pub ghost struct Bs { pub m1: Mem, pub f1: EFr, pub a1: AMap, pub fr1: Frame, pub t: TerminatorKind, pub k2: nat, pub fr2: Frame }

/// `sem` jumps from here to block `x.k2` in `x.fr2`.
#[verifier::opaque]
pub open spec fn mid(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, j: nat, b: Body, am: AMap, fr: Frame, lo: nat, fuel: nat, x: Bs) -> bool {
    let st = step_term(m, pol, b, x.t, x.fr1, fuel);
    let r = run_block(m, pol, b, x.k2, x.fr2, (fuel - 1) as nat);
    &&& fuel > 0 && term_rq(m, e, pol, s, rs, c, x.m1, b, x.f1, x.a1, x.fr1, lo, x.t, fuel) && step(m, e, c) == term(m, e, c, b, x.m1, x.f1, x.t)
    &&& st->Jump_0 == x.k2 && st->Jump_1 == x.fr2 && r is Done && r->Done_0 == run_block(m, pol, b, c.stk.last().bb, fr, fuel)->Done_0
    &&& foot(m, c.mem, x.m1, am.slots, lo) && x.a1.slots == am.slots && same_act(c.stk.last(), x.f1) && rs(j).contains(x.k2)
}

/// What the block says, in both.
pub proof fn lemma_run_facts(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, j: nat, b: Body, am: AMap, fr: Frame, lo: nat, fuel: nat)
    requires run_rq(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel),
    ensures
        ({
            let bb = c.stk.last().bb;
            let k = b.blocks@[bb as int];
            let (ss, t) = (k.statements@, k.terminator.kind);
            let o = run_block(m, pol, b, bb, fr, fuel)->Done_0;
            &&& fuel > 0 && term_ok(m, pol, b, t) && plain_term(m, pol, b, t) && callees_in(m, pol, b, t, s) && stmts_kinds(ss)
            &&& forall|i: int| 0 <= i < ss.len() ==> stmt_ok(m, b, #[trigger] ss[i]) && plain_stmt(m, b, ss[i])
            &&& exec_stmts(m, b, fr, ss, ss.len()) matches Some((f1, _, _)) && if t is Return { o == f1 } else {
                step_term(m, pol, b, t, f1, fuel) matches Step::Jump(k2, f2, _, _) && rs(j).contains(k2) && run_block(m, pol, b, k2, f2, (fuel - 1) as nat) is Done
                    && run_block(m, pol, b, k2, f2, (fuel - 1) as nat)->Done_0 == o
            }
            &&& step(m, e, c) == match stmts(m, e, b, c.mem, c.stk.last(), ss, ss.len()) { Ok((m1, f1)) => term(m, e, c, b, m1, f1, t), Err(r) => stop(c, r) }
        }),
{
    hide(run_block); hide(exec_stmts); hide(stmts); hide(term); hide(step_term); hide(step); hide(plain); hide(term_ok); hide(plain_term); hide(callees_in); hide(succs_in); hide(stmt_ok);
    hide(plain_stmt); hide(ctx);
    reveal(run_rq); reveal(world);
    let bb = c.stk.last().bb;
    let k = b.blocks@[bb as int];
    let t = k.terminator.kind;
    lemma_old_block(m, pol, b, bb, fr, fuel);
    lemma_block_ok(m, pol, s, rs, j, b, bb);
    lemma_new_block(m, e, c, b);
    let (f1, _, _) = exec_stmts(m, b, fr, k.statements@, k.statements@.len())->Some_0;
    if !(t is Return) { lemma_succ(m, pol, b, t, f1, fuel, rs(j)); }
}

pub proof fn lemma_fin_bad(m: MirCrate, e: EEnv, c: Cfg, b: Body, am: AMap, fr: Frame, lo: nat, g: Got)
    requires bad(step(m, e, c)), g.k == 1,
    ensures fin(m, e, c, b, am, fr, lo, g),
{
    hide(step);
    reveal(fin);
    lemma_iter_one(m, e, c);
}

pub proof fn lemma_fin_ret(m: MirCrate, e: EEnv, c: Cfg, b: Body, am: AMap, fr: Frame, lo: nat, g: Got)
    requires
        g.k == 0, g.c == c, c.stk.len() > 0, step(m, e, c) == ret(m, e, c, b, g.mem, g.f), ctx(m, e, g.mem, b, g.f, g.am, fr, lo), foot(m, c.mem, g.mem, am.slots, lo), g.am.slots == am.slots,
        same_act(c.stk.last(), g.f),
    ensures fin(m, e, c, b, am, fr, lo, g),
{
    hide(step); hide(ret); hide(ctx); hide(foot);
    reveal(fin);
}

pub proof fn lemma_mid(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, j: nat, b: Body, am: AMap, fr: Frame, lo: nat, fuel: nat, m1: Mem, f1: EFr, a1: AMap) -> (x: Bs)
    requires
        run_rq(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel), !(b.blocks@[c.stk.last().bb as int].terminator.kind is Return),
        ({
            let ss = b.blocks@[c.stk.last().bb as int].statements@;
            stmts(m, e, b, c.mem, c.stk.last(), ss, ss.len()) == Ok::<(Mem, EFr), Er>((m1, f1)) && ctx(m, e, m1, b, f1, a1, exec_stmts(m, b, fr, ss, ss.len())->Some_0.0, lo)
                && foot(m, c.mem, m1, am.slots, lo) && a1.slots == am.slots && same_act(c.stk.last(), f1)
        }),
    ensures mid(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel, x),
{
    hide(run_block); hide(exec_stmts); hide(stmts); hide(term); hide(step_term); hide(ctx); hide(foot);
    let blk = b.blocks@[c.stk.last().bb as int];
    let t = blk.terminator.kind;
    lemma_run_facts(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel);
    let fr1 = exec_stmts(m, b, fr, blk.statements@, blk.statements@.len())->Some_0.0;
    let st = step_term(m, pol, b, t, fr1, fuel);
    let x = Bs { m1, f1, a1, fr1, t, k2: st->Jump_0, fr2: st->Jump_1 };
    assert(lo <= m1.objs.len()) by { reveal(foot); }
    assert(world(m, pol, s, rs) && c.stk.len() > 0) by { reveal(run_rq); }
    assert(term_rq(m, e, pol, s, rs, c, m1, b, f1, a1, fr1, lo, t, fuel)) by { reveal(term_rq); }
    reveal(mid);
    x
}

/// What a block that returns says, in both.
proof fn lemma_run_ret(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, j: nat, b: Body, am: AMap, fr: Frame, lo: nat, fuel: nat)
    requires run_rq(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel), b.blocks@[c.stk.last().bb as int].terminator.kind is Return,
    ensures
        ({
            let k = b.blocks@[c.stk.last().bb as int];
            let ss = k.statements@;
            &&& c.stk.len() > 0 && run_block(m, pol, b, c.stk.last().bb, fr, fuel)->Done_0 == exec_stmts(m, b, fr, ss, ss.len())->Some_0.0
            &&& step(m, e, c) == match stmts(m, e, b, c.mem, c.stk.last(), ss, ss.len()) { Ok((m1, f1)) => term(m, e, c, b, m1, f1, k.terminator.kind), Err(r) => stop(c, r) }
        }),
{
    hide(run_block); hide(exec_stmts); hide(stmts); hide(term); hide(step_term); hide(step); hide(plain); hide(term_ok); hide(plain_term); hide(callees_in); hide(stmt_ok);
    hide(plain_stmt); hide(ctx);
    reveal(run_rq);
    lemma_old_block(m, pol, b, c.stk.last().bb, fr, fuel);
    lemma_new_block(m, e, c, b);
}

/// The step at a `Return`.
proof fn lemma_ret_step(m: MirCrate, e: EEnv, c: Cfg, b: Body, r: Result<(Mem, EFr), Er>, t: TerminatorKind, m1: Mem, f1: EFr)
    requires step(m, e, c) == match r { Ok((m2, f2)) => term(m, e, c, b, m2, f2, t), Err(x) => stop(c, x) }, t is Return, r == Ok::<(Mem, EFr), Er>((m1, f1)),
    ensures step(m, e, c) == ret(m, e, c, b, m1, f1),
{
    hide(step); hide(ret); hide(term); hide(stop);
    lemma_term_return(m, e, c, b, m1, f1);
}

pub proof fn lemma_ret_facts(
    m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, j: nat, b: Body, am: AMap, fr: Frame, lo: nat, fuel: nat, m1: Mem, f1: EFr,
)
    requires
        run_rq(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel), b.blocks@[c.stk.last().bb as int].terminator.kind is Return,
        ({
            let ss = b.blocks@[c.stk.last().bb as int].statements@;
            stmts(m, e, b, c.mem, c.stk.last(), ss, ss.len()) == Ok::<(Mem, EFr), Er>((m1, f1))
        }),
    ensures
        ({
            let ss = b.blocks@[c.stk.last().bb as int].statements@;
            c.stk.len() > 0 && step(m, e, c) == ret(m, e, c, b, m1, f1) && run_block(m, pol, b, c.stk.last().bb, fr, fuel)->Done_0 == exec_stmts(m, b, fr, ss, ss.len())->Some_0.0
        }),
{
    hide(run_block); hide(exec_stmts); hide(stmts); hide(step_term); hide(ctx); hide(stmt_ok); hide(plain_stmt); hide(step); hide(ret); hide(term_ok); hide(plain_term);
    hide(callees_in); hide(stmts_kinds); hide(term); hide(stop);
    lemma_run_ret(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel);
    let k = b.blocks@[c.stk.last().bb as int];
    lemma_ret_step(m, e, c, b, stmts(m, e, b, c.mem, c.stk.last(), k.statements@, k.statements@.len()), k.terminator.kind, m1, f1);
}

/// After a block's statements, at a `Return`.
pub proof fn lemma_exec_ret(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, j: nat, b: Body, am: AMap, fr: Frame, lo: nat, fuel: nat, m1: Mem, f1: EFr, a1: AMap) -> (g: Got)
    requires
        run_rq(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel),
        ({
            let ss = b.blocks@[c.stk.last().bb as int].statements@;
            stmts(m, e, b, c.mem, c.stk.last(), ss, ss.len()) == Ok::<(Mem, EFr), Er>((m1, f1)) && ctx(m, e, m1, b, f1, a1, exec_stmts(m, b, fr, ss, ss.len())->Some_0.0, lo)
                && foot(m, c.mem, m1, am.slots, lo) && a1.slots == am.slots && same_act(c.stk.last(), f1)
        }),
        b.blocks@[c.stk.last().bb as int].terminator.kind is Return,
    ensures fin(m, e, c, b, am, run_block(m, pol, b, c.stk.last().bb, fr, fuel)->Done_0, lo, g),
{
    hide(run_block); hide(exec_stmts); hide(stmts); hide(term); hide(ctx); hide(foot); hide(step); hide(ret);
    let ss = b.blocks@[c.stk.last().bb as int].statements@;
    lemma_ret_facts(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel, m1, f1);
    let g = Got { k: 0, c, mem: m1, f: f1, am: a1 };
    lemma_fin_ret(m, e, c, b, am, exec_stmts(m, b, fr, ss, ss.len())->Some_0.0, lo, g);
    g
}

/// After a block's statements: it returns, or its terminator is next.
pub proof fn lemma_exec_done(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, j: nat, b: Body, am: AMap, fr: Frame, lo: nat, fuel: nat, m1: Mem, f1: EFr, a1: AMap) -> (h: Result<Got, Bs>)
    requires
        run_rq(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel),
        ({
            let ss = b.blocks@[c.stk.last().bb as int].statements@;
            stmts(m, e, b, c.mem, c.stk.last(), ss, ss.len()) == Ok::<(Mem, EFr), Er>((m1, f1)) && ctx(m, e, m1, b, f1, a1, exec_stmts(m, b, fr, ss, ss.len())->Some_0.0, lo)
                && foot(m, c.mem, m1, am.slots, lo) && a1.slots == am.slots && same_act(c.stk.last(), f1)
        }),
    ensures
        match h {
            Ok(g) => fin(m, e, c, b, am, run_block(m, pol, b, c.stk.last().bb, fr, fuel)->Done_0, lo, g),
            Err(x) => mid(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel, x),
        },
{
    hide(run_block); hide(exec_stmts); hide(stmts); hide(ctx); hide(foot);
    if b.blocks@[c.stk.last().bb as int].terminator.kind is Return {
        Ok(lemma_exec_ret(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel, m1, f1, a1))
    } else {
        Err(lemma_mid(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel, m1, f1, a1))
    }
}

pub proof fn lemma_run_head(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, j: nat, b: Body, am: AMap, fr: Frame, lo: nat, fuel: nat) -> (h: Result<Got, Bs>)
    requires run_rq(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel),
    ensures
        match h {
            Ok(g) => fin(m, e, c, b, am, run_block(m, pol, b, c.stk.last().bb, fr, fuel)->Done_0, lo, g),
            Err(x) => mid(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel, x),
        },
{
    hide(run_block); hide(exec_stmts); hide(stmts); hide(term); hide(step_term); hide(ctx); hide(foot); hide(stmt_ok); hide(plain_stmt);
    reveal(run_rq);
    let f = c.stk.last();
    let blk = b.blocks@[f.bb as int];
    let ss = blk.statements@;
    let t = blk.terminator.kind;
    lemma_run_facts(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel);
    let (fr1, _, _) = exec_stmts(m, b, fr, ss, ss.len())->Some_0;
    if stmts(m, e, b, c.mem, f, ss, ss.len()) is Err {
        lemma_np_stmts(m, e, b, c.mem, f, ss, ss.len());
        let g = Got { k: 1, c, mem: c.mem, f, am };
        lemma_fin_bad(m, e, c, b, am, run_block(m, pol, b, f.bb, fr, fuel)->Done_0, lo, g);
        return Ok(g);
    }
    let (m1, f1) = stmts(m, e, b, c.mem, f, ss, ss.len())->Ok_0;
    let a1 = lemma_stmts(m, e, c.mem, b, f, am, fr, lo, ss, ss.len());
    lemma_exec_done(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel, m1, f1, a1)
}

/// After the jump, the run goes on from the next block.
pub proof fn lemma_run_next(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, j: nat, b: Body, am: AMap, fr: Frame, lo: nat, fuel: nat, x: Bs, g1: Got)
    requires
        run_rq(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel), mid(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel, x),
        jumped(m, e, step(m, e, c), c, x.m1, x.f1, b, x.a1, x.k2, x.fr2, lo, g1), !bad(iter(m, e, c, 1 + g1.k)),
    ensures run_rq(m, e, pol, s, rs, g1.c, j, b, g1.am, x.fr2, lo, (fuel - 1) as nat), g1.c.stk.last().bb == x.k2,
{
    hide(ctx); hide(foot); hide(term); hide(step); hide(iter); hide(inst_body); hide(plain); hide(same_act); hide(step_term); hide(run_block); hide(plain_term); hide(term_ok);
    hide(callees_in);
    reveal(run_rq); reveal(mid); reveal(term_rq);
    lemma_jumped(m, e, c, x.m1, x.f1, b, am, x.a1, x.k2, x.fr2, lo, g1);
}

} // verus!
