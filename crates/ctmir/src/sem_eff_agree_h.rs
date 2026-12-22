//! Terminators, for the proof of `sem_eff_agree`: a jump in both, or a call with its arguments related.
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
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the preconditions

/// `sem_eff`'s frame before a terminator holds `sem`'s, and `sem`'s jumps.
#[verifier::opaque]
pub open spec fn term_rq(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, t: TerminatorKind, fuel: nat) -> bool {
    &&& world(m, pol, s, rs) && ctx(m, e, mem, b, f, am, fr, lo) && lo <= mem.objs.len() && c.stk.len() > 0
    &&& term_ok(m, pol, b, t) && plain_term(m, pol, b, t) && callees_in(m, pol, b, t, s) && step_term(m, pol, b, t, fr, fuel) is Jump
}

/// Arguments that hold `sem`'s, for a call of a body that completes in `sem`.
pub ghost struct Ca { pub i: nat, pub cb: Body, pub us: Seq<EV>, pub vs: Seq<Val>, pub dl: Option<Loc>, pub dest: Option<Pl>, pub next: nat, pub g: Option<GenericArgs> }

#[verifier::opaque]
pub open spec fn callee_rq(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, a: Ca, fuel: nat) -> bool {
    let (cb, us, vs) = (a.cb, a.us, a.vs);
    &&& world(m, pol, s, rs) && s.contains(a.i) && inst_body(m, a.i) == Some(cb) && leaf_of(m.insts@[a.i as int]) is None
    &&& ctx(m, e, mem, b, f, am, fr, lo) && lo <= mem.objs.len() && c.stk.len() > 0 && us.len() == vs.len()
    &&& us.len() <= 1 || forall|j: int| 0 <= j < us.len() ==> (#[trigger] us[j]).ty == cb.locals@[j + 1].ty
    &&& forall|j: int| 0 <= j < us.len() ==> rep(m, mem, am, vs[j], cb.locals@[j + 1].ty, (#[trigger] us[j]).bs, yes(us[j].bs.len()))
    &&& body_call(m, pol, a.i, cb, vs, fr, fuel) is Ok && dest_ok(m, mem, am, a.dl, a.dest)
}

/// `sem_eff`'s call, and the frame `sem`'s leaves.
#[verifier::opaque]
pub open spec fn ca_st(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, f: EFr, a: Ca) -> St { call(m, e, c, mem, f, Tgt { j: a.i, vs: a.us, g: a.g }, a.dest, Some(a.next)) }

#[verifier::opaque]
pub open spec fn ca_out(m: MirCrate, pol: CallPolicy, fr: Frame, a: Ca, fuel: nat) -> Frame {
    put_ret((body_call(m, pol, a.i, a.cb, a.vs, fr, fuel)->Ok_0).1, a.dl, (body_call(m, pol, a.i, a.cb, a.vs, fr, fuel)->Ok_0).0)->Some_0
}

/// The last frame is at a block of the set whose run completes in `sem`.
#[verifier::opaque]
pub open spec fn run_rq(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, j: nat, b: Body, am: AMap, fr: Frame, lo: nat, fuel: nat) -> bool {
    &&& world(m, pol, s, rs) && s.contains(j) && inst_body(m, j) == Some(b) && c.stk.len() > 0 && c.stk.last().inst == j && rs(j).contains(c.stk.last().bb) && lo <= c.mem.objs.len()
    &&& ctx(m, e, c.mem, b, c.stk.last(), am, fr, lo) && run_block(m, pol, b, c.stk.last().bb, fr, fuel) is Done
}

/// A terminator that is over (it ended badly, or jumped), or the call it makes.
#[verifier::opaque]
pub open spec fn head_ok(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, t: TerminatorKind, fuel: nat, h: Result<Got, Ca>) -> bool {
    let j = step_term(m, pol, b, t, fr, fuel);
    let st = term(m, e, c, b, mem, f, t);
    match h {
        Ok(g) => jumped(m, e, st, c, mem, f, b, am, j->Jump_0, j->Jump_1, lo, g),
        Err(a) => callee_rq(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, a, fuel) && st == ca_st(m, e, c, mem, f, a) && ca_out(m, pol, fr, a, fuel) == j->Jump_1 && a.next == j->Jump_0,
    }
}

/// The callee of a completed `Call`.
pub proof fn lemma_old_callee(m: MirCrate, pol: CallPolicy, b: Body, func: Operand, args: Vec<Operand>, destination: Place, target: Option<BasicBlockIdx>, unwind: Json, fr: Frame, fuel: nat)
    requires
        ({
            let t = TerminatorKind::Call { func, args, destination, target, unwind };
            term_ok(m, pol, b, t) && plain_term(m, pol, b, t) && step_term(m, pol, b, t, fr, fuel) is Jump
        }),
    ensures func is Constant, callee_of(m, func) matches Some((i, _)) && inst_body(m, i) is Some && !rust_call(m.insts@[i as int]),
{
    hide(step_term); hide(term_ok); hide(plain_term); hide(callee_of); hide(inst_body); hide(leaf_of); hide(rust_call); hide(body_call);
    lemma_old_call(m, pol, b, func, args, destination, target, unwind, fr, fuel);
}

/// The arguments of a call, at the types of the callee's parameters.
pub proof fn lemma_call_reps(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, xs: Seq<Operand>, cb: Body)
    requires ctx(m, e, mem, b, f, am, fr, lo), eval_ops(m, fr, xs, xs.len()) is Some, opers(m, e, b, mem, f, xs, xs.len()) is Ok, crate::sem::args_typed(m, b, xs, cb),
    ensures
        ({
            let us = opers(m, e, b, mem, f, xs, xs.len())->Ok_0;
            let vs = eval_ops(m, fr, xs, xs.len())->Some_0.0;
            us.len() == vs.len() && forall|k: int| 0 <= k < us.len() ==> (#[trigger] us[k]).ty == cb.locals@[k + 1].ty && rep(m, mem, am, vs[k], cb.locals@[k + 1].ty, us[k].bs, yes(us[k].bs.len()))
        }),
{
    hide(ctx); hide(rep); hide(opers); hide(eval_ops); hide(op_ty);
    lemma_opers(m, e, mem, b, f, am, fr, lo, xs, xs.len());
    let us = opers(m, e, b, mem, f, xs, xs.len())->Ok_0;
    let vs = eval_ops(m, fr, xs, xs.len())->Some_0.0;
    assert forall|k: int| 0 <= k < us.len() implies (#[trigger] us[k]).ty == cb.locals@[k + 1].ty && rep(m, mem, am, vs[k], cb.locals@[k + 1].ty, us[k].bs, yes(us[k].bs.len())) by {
        assert(op_ty(m, b, xs[k]) == Some(cb.locals@[k + 1].ty));
        assert(holds(m, mem, am, vs[k], us[k]));
    }
}

/// Where a call's result goes, in both.
pub proof fn lemma_call_dest(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, p: Place)
    requires ctx(m, e, mem, b, f, am, fr, lo), eval_place(fr, p) is Some, eval_place(fr, p)->Some_0.0 is At, place(m, e, b, mem, f, p) is Ok,
    ensures dest_ok(m, mem, am, Some(eval_place(fr, p)->Some_0.0->At_0), Some(place(m, e, b, mem, f, p)->Ok_0)),
{
    hide(frel); hide(place); hide(eval_place); hide(lay_ok);
    lemma_place(m, e, mem, b, f, am, fr, lo, p);
}

/// What `sem` says of a completed `Call`.
pub proof fn lemma_call_sem(
    m: MirCrate, pol: CallPolicy, b: Body, func: Operand, args: Vec<Operand>, destination: Place, target: Option<BasicBlockIdx>, unwind: Json, fr: Frame, fuel: nat, i: nat, ga: GenericArgs,
)
    requires
        callee_of(m, func) == Some((i, ga)),
        ({
            let t = TerminatorKind::Call { func, args, destination, target, unwind };
            term_ok(m, pol, b, t) && plain_term(m, pol, b, t) && step_term(m, pol, b, t, fr, fuel) is Jump
        }),
    ensures
        ({
            let j = step_term(m, pol, b, TerminatorKind::Call { func, args, destination, target, unwind }, fr, fuel);
            let cb = inst_body(m, i)->Some_0;
            let vs = eval_ops(m, fr, args@, args@.len())->Some_0.0;
            let q = eval_place(fr, destination)->Some_0.0;
            let r = body_call(m, pol, i, cb, vs, fr, fuel);
            &&& target is Some && j->Jump_0 == target->Some_0 as nat && inst_body(m, i) is Some && eval_ops(m, fr, args@, args@.len()) is Some && eval_place(fr, destination) is Some && q is At
            &&& r is Ok && crate::sem::args_typed(m, b, args@, cb)
        }),
{
    hide(step_term); hide(ctx); hide(eval_ops); hide(eval_place); hide(body_call); hide(inst_body); hide(leaf_of); hide(term_ok); hide(plain_term); hide(callees_in); hide(vstore);
    hide(crate::sem::args_typed); hide(rust_call);
    lemma_old_call(m, pol, b, func, args, destination, target, unwind, fr, fuel);
}

pub proof fn lemma_call_in(
    m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, func: Operand, args: Vec<Operand>,
    destination: Place, target: Option<BasicBlockIdx>, unwind: Json, fuel: nat, i: nat, ga: GenericArgs,
)
    requires term_rq(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, TerminatorKind::Call { func, args, destination, target, unwind }, fuel), callee_of(m, func) == Some((i, ga)),
    ensures leaf_of(m.insts@[i as int]) is None && s.contains(i) && world(m, pol, s, rs) && ctx(m, e, mem, b, f, am, fr, lo) && lo <= mem.objs.len() && c.stk.len() > 0,
{
    hide(step_term); hide(ctx); hide(eval_ops); hide(eval_place); hide(body_call); hide(inst_body); hide(leaf_of); hide(term_ok); hide(plain_term); hide(vstore); hide(crate::sem::args_typed);
    hide(rust_call);
    reveal(term_rq);
    lemma_old_call(m, pol, b, func, args, destination, target, unwind, fr, fuel);
}

/// A call's arguments, put together.
pub proof fn lemma_ca(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, a: Ca, fuel: nat)
    requires
        world(m, pol, s, rs), s.contains(a.i), inst_body(m, a.i) == Some(a.cb), leaf_of(m.insts@[a.i as int]) is None, ctx(m, e, mem, b, f, am, fr, lo), lo <= mem.objs.len(), c.stk.len() > 0,
        a.us.len() == a.vs.len(), body_call(m, pol, a.i, a.cb, a.vs, fr, fuel) is Ok, dest_ok(m, mem, am, a.dl, a.dest),
        forall|k: int| 0 <= k < a.us.len() ==> (#[trigger] a.us[k]).ty == a.cb.locals@[k + 1].ty && rep(m, mem, am, a.vs[k], a.cb.locals@[k + 1].ty, a.us[k].bs, yes(a.us[k].bs.len())),
    ensures callee_rq(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, a, fuel),
{
    hide(ctx); hide(rep); hide(body_call); hide(inst_body); hide(leaf_of); hide(dest_ok);
    reveal(callee_rq);
}

pub proof fn lemma_ca_out(m: MirCrate, pol: CallPolicy, fr: Frame, a: Ca, fuel: nat)
    ensures ca_out(m, pol, fr, a, fuel) == put_ret((body_call(m, pol, a.i, a.cb, a.vs, fr, fuel)->Ok_0).1, a.dl, (body_call(m, pol, a.i, a.cb, a.vs, fr, fuel)->Ok_0).0)->Some_0,
{
    hide(body_call); hide(put_ret);
    reveal(ca_out);
}

/// The arguments of a call hold `sem`'s: no terminator in sight.
pub proof fn lemma_call_flat(
    m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, xs: Seq<Operand>,
    p: Place, fuel: nat, a: Ca,
)
    requires
        world(m, pol, s, rs), s.contains(a.i), inst_body(m, a.i) == Some(a.cb), leaf_of(m.insts@[a.i as int]) is None, ctx(m, e, mem, b, f, am, fr, lo), lo <= mem.objs.len(), c.stk.len() > 0,
        eval_ops(m, fr, xs, xs.len()) is Some, opers(m, e, b, mem, f, xs, xs.len()) is Ok, crate::sem::args_typed(m, b, xs, a.cb), eval_place(fr, p) is Some, eval_place(fr, p)->Some_0.0 is At,
        place(m, e, b, mem, f, p) is Ok, a.vs == eval_ops(m, fr, xs, xs.len())->Some_0.0, a.us == opers(m, e, b, mem, f, xs, xs.len())->Ok_0, a.dl == Some(eval_place(fr, p)->Some_0.0->At_0),
        a.dest == Some(place(m, e, b, mem, f, p)->Ok_0), body_call(m, pol, a.i, a.cb, a.vs, fr, fuel) is Ok,
    ensures callee_rq(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, a, fuel),
{
    hide(dest_ok); hide(ctx); hide(rep); hide(frel); hide(opers); hide(place); hide(eval_ops); hide(eval_place); hide(body_call); hide(inst_body); hide(leaf_of); hide(crate::sem::args_typed);
    lemma_call_reps(m, e, mem, b, f, am, fr, lo, xs, a.cb);
    lemma_call_dest(m, e, mem, b, f, am, fr, lo, p);
    lemma_ca(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, a, fuel);
}

/// The arguments of a `Call` hold `sem`'s.
pub proof fn lemma_call_rq(
    m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, func: Operand, args: Vec<Operand>,
    destination: Place, target: Option<BasicBlockIdx>, unwind: Json, fuel: nat, i: nat, ga: GenericArgs,
) -> (a: Ca)
    requires
        term_rq(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, TerminatorKind::Call { func, args, destination, target, unwind }, fuel), callee_of(m, func) == Some((i, ga)),
        oper(m, e, b, mem, f, func) is Ok, opers(m, e, b, mem, f, args@, args@.len()) is Ok, place(m, e, b, mem, f, destination) is Ok,
    ensures
        ({
            let j = step_term(m, pol, b, TerminatorKind::Call { func, args, destination, target, unwind }, fr, fuel);
            &&& callee_rq(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, a, fuel) && ca_out(m, pol, fr, a, fuel) == j->Jump_1 && a.next == j->Jump_0 && target is Some && a.next == target->Some_0 as nat
            &&& a.i == i && a.g == Some(ga) && a.us == opers(m, e, b, mem, f, args@, args@.len())->Ok_0 && a.dest == Some(place(m, e, b, mem, f, destination)->Ok_0)
        }),
{
    hide(step_term); hide(ctx); hide(opers); hide(place); hide(eval_ops); hide(eval_place); hide(body_call); hide(inst_body); hide(leaf_of); hide(term_ok); hide(plain_term); hide(callees_in);
    hide(oper); hide(crate::sem::args_typed); hide(callee_of); hide(put_ret);
    let t = TerminatorKind::Call { func, args, destination, target, unwind };
    assert(term_ok(m, pol, b, t) && plain_term(m, pol, b, t) && step_term(m, pol, b, t, fr, fuel) is Jump) by { reveal(term_rq); }
    lemma_call_sem(m, pol, b, func, args, destination, target, unwind, fr, fuel, i, ga);
    lemma_call_in(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, func, args, destination, target, unwind, fuel, i, ga);
    let a = Ca {
        i, cb: inst_body(m, i)->Some_0, us: opers(m, e, b, mem, f, args@, args@.len())->Ok_0, vs: eval_ops(m, fr, args@, args@.len())->Some_0.0, dl: Some(eval_place(fr, destination)->Some_0.0->At_0),
        dest: Some(place(m, e, b, mem, f, destination)->Ok_0), next: target->Some_0 as nat, g: Some(ga),
    };
    lemma_call_flat(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, args@, destination, fuel, a);
    lemma_call_out(m, pol, b, func, args, destination, target, unwind, fr, fuel, i, ga);
    lemma_ca_out(m, pol, fr, a, fuel);
    a
}

/// `Call`.
pub proof fn lemma_call(
    m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, func: Operand, args: Vec<Operand>,
    destination: Place, target: Option<BasicBlockIdx>, unwind: Json, fuel: nat,
) -> (h: Result<Got, Ca>)
    requires term_rq(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, TerminatorKind::Call { func, args, destination, target, unwind }, fuel),
    ensures head_ok(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, TerminatorKind::Call { func, args, destination, target, unwind }, fuel, h),
{
    hide(term); hide(step_term); hide(call); hide(target_of); hide(callee_of); hide(oper); hide(opers); hide(place); hide(inst_body); hide(leaf_of); hide(rust_call);
    reveal(term_rq); reveal(head_ok);
    let t = TerminatorKind::Call { func, args, destination, target, unwind };
    let st = term(m, e, c, b, mem, f, t);
    let j = step_term(m, pol, b, t, fr, fuel);
    let dead = Got { k: 0, c, mem, f, am };
    lemma_term_call(m, e, c, mem, b, f, func, args, destination, target, unwind);
    lemma_np_oper(m, e, b, mem, f, func);
    lemma_np_opers(m, e, b, mem, f, args@, args@.len());
    lemma_np_place(m, e, b, mem, f, destination);
    if !(oper(m, e, b, mem, f, func) is Ok && opers(m, e, b, mem, f, args@, args@.len()) is Ok && place(m, e, b, mem, f, destination) is Ok) {
        lemma_bad(m, e, st, c, mem, f, b, am, j->Jump_0, j->Jump_1, lo, dead);
        return Ok(dead);
    }
    let fv = oper(m, e, b, mem, f, func)->Ok_0;
    let us = opers(m, e, b, mem, f, args@, args@.len())->Ok_0;
    lemma_old_callee(m, pol, b, func, args, destination, target, unwind, fr, fuel);
    let (i, ga) = callee_of(m, func)->Some_0;
    assert(fv.ty == func->Constant_0.const_.ty) by { reveal(oper); lemma_const_ty(m, e, func->Constant_0); }
    lemma_target(m, e, mem, func->Constant_0, fv, us, i, ga);
    if target_of(m, e, mem, fv, us) is Err {
        lemma_bad(m, e, st, c, mem, f, b, am, j->Jump_0, j->Jump_1, lo, dead);
        return Ok(dead);
    }
    let a = lemma_call_rq(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, func, args, destination, target, unwind, fuel, i, ga);
    assert(st == ca_st(m, e, c, mem, f, a)) by { reveal(ca_st); }
    Err(a)
}

/// The argument of a `Drop`'s glue holds `sem`'s.
pub proof fn lemma_drop_rq(
    m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, p: Place, target: BasicBlockIdx, unwind: Json, fuel: nat, d: DropRow, i: nat,
) -> (a: Ca)
    requires
        term_rq(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, TerminatorKind::Drop { place: p, target, unwind }, fuel), place(m, e, b, mem, f, p) is Ok,
        drop_row(m, place(m, e, b, mem, f, p)->Ok_0.ty) == Some(d), !d.empty, inst_idx(m, d.glue) == Some(i), place_ty(m, b, p) == Some(place(m, e, b, mem, f, p)->Ok_0.ty),
    ensures
        ({
            let j = step_term(m, pol, b, TerminatorKind::Drop { place: p, target, unwind }, fr, fuel);
            let pl = place(m, e, b, mem, f, p)->Ok_0;
            &&& callee_rq(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, a, fuel) && ca_out(m, pol, fr, a, fuel) == j->Jump_1 && a.next == j->Jump_0 && a.next == target as nat
            &&& a.i == i && a.g is None && a.us == seq![EV { ty: pl.ty, bs: ptr_bs(pl.p, pl.meta) }] && a.dest is None
        }),
{
    hide(step_term); hide(ctx); hide(rep); hide(place); hide(eval_place); hide(body_call); hide(leaf_of); hide(term_ok); hide(plain_term); hide(callees_in);
    reveal(term_rq); reveal(ca_out);
    lemma_old_drop(m, pol, b, s, p, target, unwind, fr, fuel);
    let l = eval_place(fr, p)->Some_0.0->At_0;
    let pl = place(m, e, b, mem, f, p)->Ok_0;
    let gb = glue_of(m, d.glue)->Some_0.1;
    assert(frel(m, e, mem, b, f, am, fr, lo) && lay_ok(m) && e.strict && mem_ok(m, e, mem)) by { reveal(ctx); }
    lemma_place(m, e, mem, b, f, am, fr, lo, p);
    lemma_place_ty(m, e, b, mem, f, p);
    assert(loc_at(m, am, l)->Some_0.id < mem.objs.len()) by {
        lemma_path_gd_id(m, am, l);
        assert(cell(m, mem, am, crate::sem::root_val(fr, l.root)->Some_0, root_at(am, l.root)->Some_0));
    }
    lemma_mut_rep(m, mem, am, l, pl, gb.locals@[1].ty);
    let a = Ca { i, cb: gb, us: seq![EV { ty: pl.ty, bs: ptr_bs(pl.p, pl.meta) }], vs: seq![Val::Mut(l)], dl: None, dest: None, next: target as nat, g: None };
    assert(callee_rq(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, a, fuel)) by { reveal(callee_rq); }
    a
}

/// The place of a `Drop` is of the type `sem` says, and no trait object.
pub proof fn lemma_drop_ty(
    m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, p: Place, target: BasicBlockIdx, unwind: Json, fuel: nat,
)
    requires term_rq(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, TerminatorKind::Drop { place: p, target, unwind }, fuel), place(m, e, b, mem, f, p) is Ok,
    ensures
        ({
            let j = step_term(m, pol, b, TerminatorKind::Drop { place: p, target, unwind }, fr, fuel);
            let pl = place(m, e, b, mem, f, p)->Ok_0;
            &&& place_ty(m, b, p) == Some(pl.ty) && (rigid(m, pl.ty) is Some && rigid(m, pl.ty)->Some_0 is Dynamic ==> pl.meta is None)
            &&& drop_row(m, pl.ty) matches Some(d) && if d.empty { j->Jump_1 == fr } else { inst_idx(m, d.glue) is Some }
            &&& j->Jump_0 == target as nat && ctx(m, e, mem, b, f, am, fr, lo) && lo <= mem.objs.len() && c.stk.len() > 0
        }),
{
    hide(step_term); hide(rep); hide(place); hide(eval_place); hide(body_call); hide(inst_body); hide(leaf_of); hide(term_ok); hide(plain_term); hide(callees_in);
    reveal(term_rq);
    lemma_old_drop(m, pol, b, s, p, target, unwind, fr, fuel);
    lemma_place(m, e, mem, b, f, am, fr, lo, p);
    lemma_place_ty(m, e, b, mem, f, p);
}

/// `Drop`.
pub proof fn lemma_drop(
    m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, p: Place, target: BasicBlockIdx, unwind: Json, fuel: nat,
) -> (h: Result<Got, Ca>)
    requires term_rq(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, TerminatorKind::Drop { place: p, target, unwind }, fuel),
    ensures head_ok(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, TerminatorKind::Drop { place: p, target, unwind }, fuel, h),
{
    hide(term); hide(step_term); hide(call); hide(place); hide(ctx); hide(rigid); hide(drop_row); hide(inst_idx); hide(at);
    reveal(head_ok);
    let t = TerminatorKind::Drop { place: p, target, unwind };
    let st = term(m, e, c, b, mem, f, t);
    let j = step_term(m, pol, b, t, fr, fuel);
    if place(m, e, b, mem, f, p) is Ok { lemma_drop_ty(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, p, target, unwind, fuel); }
    let d = drop_row(m, place(m, e, b, mem, f, p)->Ok_0.ty)->Some_0;
    lemma_term_drop(m, e, c, mem, b, f, p, target, unwind, d);
    if place(m, e, b, mem, f, p) is Err { lemma_np_place(m, e, b, mem, f, p); }
    if bad(st) {
        let dead = Got { k: 0, c, mem, f, am };
        lemma_bad(m, e, st, c, mem, f, b, am, j->Jump_0, j->Jump_1, lo, dead);
        return Ok(dead);
    }
    if d.empty { return Ok(lemma_at(m, e, c, mem, b, f, am, fr, lo, target as nat)); }
    let a = lemma_drop_rq(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, p, target, unwind, fuel, d, inst_idx(m, d.glue)->Some_0);
    assert(st == ca_st(m, e, c, mem, f, a)) by { reveal(ca_st); }
    Err(a)
}

/// One terminator that jumps, but for the run of what it calls.
pub proof fn lemma_term_head(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, t: TerminatorKind, fuel: nat) -> (h: Result<Got, Ca>)
    requires term_rq(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, t, fuel),
    ensures head_ok(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, t, fuel, h),
{
    hide(run_block); hide(mir_run); hide(body_call); hide(crate::sem::leaf_call); hide(ctx); hide(at); hide(crate::sem::call_step); hide(crate::sem::drop_step);
    hide(crate::sem::switch_step); hide(crate::sem::assert_step);
    reveal(term_rq); reveal(head_ok);
    match t {
        TerminatorKind::Goto { target } => Ok(lemma_at(m, e, c, mem, b, f, am, fr, lo, target as nat)),
        TerminatorKind::SwitchInt { discr, targets } => Ok(lemma_switch(m, e, c, mem, b, f, am, fr, lo, discr, targets)),
        TerminatorKind::Assert { cond, expected, msg, target, unwind } => Ok(lemma_assert(m, e, c, mem, b, f, am, fr, lo, cond, expected, msg, target, unwind)),
        TerminatorKind::Drop { place, target, unwind } => lemma_drop(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, place, target, unwind, fuel),
        TerminatorKind::Call { func, args, destination, target, unwind } => lemma_call(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, func, args, destination, target, unwind, fuel),
        _ => arbitrary(),
    }
}

} // verus!
