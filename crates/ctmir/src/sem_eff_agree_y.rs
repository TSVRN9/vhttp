//! Runs, for the proof of `sem_eff_agree`: `sem`'s big steps against `sem_eff`'s small ones, by induction on `sem`'s fuel,
//! and the theorem.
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
#[cfg(verus_keep_ghost)]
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
proof fn lemma_old_callee(m: MirCrate, pol: CallPolicy, b: Body, func: Operand, args: Vec<Operand>, destination: Place, target: Option<BasicBlockIdx>, unwind: Json, fr: Frame, fuel: nat)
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
proof fn lemma_call_reps(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, xs: Seq<Operand>, cb: Body)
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
proof fn lemma_call_dest(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, p: Place)
    requires ctx(m, e, mem, b, f, am, fr, lo), eval_place(fr, p) is Some, eval_place(fr, p)->Some_0.0 is At, place(m, e, b, mem, f, p) is Ok,
    ensures dest_ok(m, mem, am, Some(eval_place(fr, p)->Some_0.0->At_0), Some(place(m, e, b, mem, f, p)->Ok_0)),
{
    hide(frel); hide(place); hide(eval_place); hide(lay_ok);
    lemma_place(m, e, mem, b, f, am, fr, lo, p);
}

/// What `sem` says of a completed `Call`.
proof fn lemma_call_sem(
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

proof fn lemma_call_in(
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
proof fn lemma_ca(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, a: Ca, fuel: nat)
    requires
        world(m, pol, s, rs), s.contains(a.i), inst_body(m, a.i) == Some(a.cb), leaf_of(m.insts@[a.i as int]) is None, ctx(m, e, mem, b, f, am, fr, lo), lo <= mem.objs.len(), c.stk.len() > 0,
        a.us.len() == a.vs.len(), body_call(m, pol, a.i, a.cb, a.vs, fr, fuel) is Ok, dest_ok(m, mem, am, a.dl, a.dest),
        forall|k: int| 0 <= k < a.us.len() ==> (#[trigger] a.us[k]).ty == a.cb.locals@[k + 1].ty && rep(m, mem, am, a.vs[k], a.cb.locals@[k + 1].ty, a.us[k].bs, yes(a.us[k].bs.len())),
    ensures callee_rq(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, a, fuel),
{
    hide(ctx); hide(rep); hide(body_call); hide(inst_body); hide(leaf_of); hide(dest_ok);
    reveal(callee_rq);
}

proof fn lemma_ca_out(m: MirCrate, pol: CallPolicy, fr: Frame, a: Ca, fuel: nat)
    ensures ca_out(m, pol, fr, a, fuel) == put_ret((body_call(m, pol, a.i, a.cb, a.vs, fr, fuel)->Ok_0).1, a.dl, (body_call(m, pol, a.i, a.cb, a.vs, fr, fuel)->Ok_0).0)->Some_0,
{
    hide(body_call); hide(put_ret);
    reveal(ca_out);
}

/// The arguments of a call hold `sem`'s: no terminator in sight.
proof fn lemma_call_flat(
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
proof fn lemma_call_rq(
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
proof fn lemma_call(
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
proof fn lemma_drop_rq(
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
proof fn lemma_drop_ty(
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
proof fn lemma_drop(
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
proof fn lemma_term_head(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, t: TerminatorKind, fuel: nat) -> (h: Result<Got, Ca>)
    requires term_rq(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, t, fuel),
    ensures head_ok(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, t, fuel, h),
{
    hide(run_block); hide(mir_run); hide(body_call); hide(crate::sem::leaf_call); hide(ctx); hide(plain); hide(at); hide(crate::sem::call_step); hide(crate::sem::drop_step);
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

/// The callee's start: its configuration, regions and frame.
pub ghost struct Cs { pub c1: Cfg, pub am1: AMap, pub ent: Frame }

/// The callee runs from `x`.
#[verifier::opaque]
pub open spec fn entered(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, a: Ca, fuel: nat, x: Cs) -> bool {
    let rg = rgs(m, am, a.cb, a.vs);
    let f1 = x.c1.stk.last();
    &&& fuel > 0 && run_rq(m, e, pol, s, rs, x.c1, a.i, a.cb, x.am1, x.ent, mem.objs.len(), (fuel - 1) as nat) && f1.bb == 0
    &&& ca_st(m, e, c, mem, f, a) == St::Go(x.c1) && x.am1.slots == rg && foot(m, mem, x.c1.mem, rg, mem.objs.len())
    &&& f1.muts == muts_of(m, a.cb, a.us) && f1.next == Some(a.next) && f1.dest == a.dest
    &&& x.c1.stk.len() == c.stk.len() + 1 && x.c1.stk.drop_last() == c.stk.update(c.stk.len() - 1, f) && x.c1.io == c.io
    &&& args_at(m, mem, am, a.cb, a.vs) && muts_at(m, mem, a.cb, a.us, rg)
    &&& return_to(m, a.cb, fr, a.vs, run_block(m, pol, a.cb, 0, x.ent, (fuel - 1) as nat)->Done_0) == Some(((body_call(m, pol, a.i, a.cb, a.vs, fr, fuel)->Ok_0).0, (body_call(m, pol, a.i, a.cb, a.vs, fr, fuel)->Ok_0).1))
    &&& run_block(m, pol, a.cb, 0, x.ent, (fuel - 1) as nat)->Done_0.locals[0] == (body_call(m, pol, a.i, a.cb, a.vs, fr, fuel)->Ok_0).0
}

proof fn lemma_callee_args(
    m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, i: nat, cb: Body, us: Seq<EV>, vs: Seq<Val>, dest: Option<Pl>, next: nat,
) -> (am1: AMap)
    requires
        ctx(m, e, mem, b, f, am, fr, lo), args_ok(m, cb, fr, vs), us.len() == vs.len(), cb.spread_arg is None, enter(m, e, mem, i, cb, us, dest, Some(next)) is Ok,
        us.len() <= 1 || forall|j: int| 0 <= j < us.len() ==> (#[trigger] us[j]).ty == cb.locals@[j + 1].ty,
        forall|j: int| 0 <= j < us.len() ==> rep(m, mem, am, vs[j], cb.locals@[j + 1].ty, (#[trigger] us[j]).bs, yes(us[j].bs.len())),
    ensures
        ({
            let rg = rgs(m, am, cb, vs);
            let (m1, f1) = enter(m, e, mem, i, cb, us, dest, Some(next))->Ok_0;
            ctx(m, e, m1, cb, f1, am1, callee_fr(m, cb, vs, call_slots(m, cb, fr, vs)), mem.objs.len()) && am1.slots == rg && foot(m, mem, m1, rg, mem.objs.len()) && mem.objs.len() <= m1.objs.len()
                && f1 == (EFr { inst: i, bb: 0, locs: f1.locs, muts: muts_of(m, cb, us), dest, next: Some(next) }) && args_at(m, mem, am, cb, vs) && muts_at(m, mem, cb, us, rg)
        }),
{
    hide(enter); hide(foot); hide(rep); hide(args_in); hide(args_at); hide(muts_at); hide(callee_fr); hide(call_slots); hide(lay_ok); hide(args_ok); hide(shape);
    let rg = rgs(m, am, cb, vs);
    let slots = call_slots(m, cb, fr, vs);
    let (m1, f1) = enter(m, e, mem, i, cb, us, dest, Some(next))->Ok_0;
    lemma_call_args(m, e, mem, b, f, am, fr, lo, cb, us, vs, i, dest, Some(next));
    lemma_args_muts(m, mem, am, cb, us, vs, slots);
    assert(mem_ok(m, e, mem)) by { reveal(shape); }
    let am1 = lemma_enter(m, e, mem, i, cb, us, dest, Some(next), vs, slots, rg);
    assert(foot(m, mem, m1, rg, mem.objs.len())) by { reveal(foot); lemma_grows_push(mem, m1); }
    am1
}

proof fn lemma_first(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, i: nat, b: Body)
    requires world(m, pol, s, rs), s.contains(i), inst_body(m, i) == Some(b),
    ensures b.spread_arg is None, rs(i).contains(0),
{
    reveal(world);
    assert(body_in(m, pol, s, rs, i));
}

proof fn lemma_callee_head(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, a: Ca, fuel: nat) -> (h: Result<Got, Cs>)
    requires callee_rq(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, a, fuel),
    ensures
        match h {
            Ok(g) => jumped(m, e, ca_st(m, e, c, mem, f, a), c, mem, f, b, am, a.next, ca_out(m, pol, fr, a, fuel), lo, g),
            Err(x) => entered(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, a, fuel, x),
        },
{
    hide(run_block); hide(body_call); hide(call); hide(enter); hide(ctx); hide(foot); hide(rep); hide(return_to); hide(args_at); hide(muts_at); hide(leaf_of); hide(callee_fr);
    let (i, cb, us, vs, dest, next) = (a.i, a.cb, a.us, a.vs, a.dest, a.next);
    reveal(callee_rq);
    lemma_call_body(m, e, c, mem, f, i, cb, us, dest, next, a.g);
    assert(ca_st(m, e, c, mem, f, a) == call(m, e, c, mem, f, Tgt { j: i, vs: us, g: a.g }, dest, Some(next))) by { reveal(ca_st); }
    lemma_body_call(m, pol, i, cb, vs, fr, fuel);
    assert(cb.spread_arg is None && rs(i).contains(0)) by { lemma_first(m, pol, s, rs, i, cb); }
    if enter(m, e, mem, i, cb, us, dest, Some(next)) is Err {
        lemma_np_enter(m, e, mem, i, cb, us, dest, Some(next));
        let dead = Got { k: 0, c, mem, f, am };
        lemma_bad(m, e, ca_st(m, e, c, mem, f, a), c, mem, f, b, am, next, ca_out(m, pol, fr, a, fuel), lo, dead);
        return Ok(dead);
    }
    let (m1, f1) = enter(m, e, mem, i, cb, us, dest, Some(next))->Ok_0;
    let am1 = lemma_callee_args(m, e, mem, b, f, am, fr, lo, i, cb, us, vs, dest, next);
    let c1 = Cfg { mem: m1, stk: c.stk.update(c.stk.len() - 1, f).push(f1), io: c.io };
    let ent = callee_fr(m, cb, vs, call_slots(m, cb, fr, vs));
    assert(c1.stk.last() == f1);
    assert(c1.stk.drop_last() =~= c.stk.update(c.stk.len() - 1, f));
    assert(run_rq(m, e, pol, s, rs, c1, i, cb, am1, ent, mem.objs.len(), (fuel - 1) as nat)) by { reveal(run_rq); }
    let x = Cs { c1, am1, ent };
    assert(entered(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, a, fuel, x)) by { reveal(entered); }
    Err(x)
}

/// What an activation that did not end badly says.
proof fn lemma_fin(m: MirCrate, e: EEnv, c: Cfg, b: Body, am: AMap, fr: Frame, lo: nat, g: Got)
    requires fin(m, e, c, b, am, fr, lo, g), !bad(iter(m, e, c, g.k)),
    ensures
        iter(m, e, c, g.k) == St::Go(g.c), step(m, e, g.c) == ret(m, e, g.c, b, g.mem, g.f), ctx(m, e, g.mem, b, g.f, g.am, fr, lo), foot(m, c.mem, g.mem, am.slots, lo), g.am.slots == am.slots,
        g.c.stk.len() == c.stk.len(), g.c.stk.drop_last() == c.stk.drop_last(), g.c.io == c.io, g.f.muts == c.stk.last().muts, g.f.next == c.stk.last().next, g.f.dest == c.stk.last().dest,
{
    hide(ctx); hide(foot); hide(iter); hide(step); hide(ret);
    reveal(fin);
}

/// A callee that ended badly.
proof fn lemma_late(m: MirCrate, e: EEnv, st: St, c1: Cfg, c: Cfg, mem: Mem, f: EFr, b: Body, am: AMap, t: nat, fr: Frame, lo: nat, g: Got)
    requires st == St::Go(c1), bad(iter(m, e, c1, g.k)),
    ensures jumped(m, e, st, c, mem, f, b, am, t, fr, lo, g),
{
    hide(iter);
    reveal(jumped);
}

/// The callee's steps, the return, and what is after it.
proof fn lemma_back_jump(m: MirCrate, e: EEnv, st: St, c1: Cfg, g1: Got, c: Cfg, mem: Mem, f: EFr, b: Body, am: AMap, t: nat, fr: Frame, lo: nat, g2: Got) -> (r: Got)
    requires st == St::Go(c1), iter(m, e, c1, g1.k) == St::Go(g1.c), jumped(m, e, step(m, e, g1.c), c, mem, f, b, am, t, fr, lo, g2),
    ensures jumped(m, e, st, c, mem, f, b, am, t, fr, lo, r),
{
    hide(iter); hide(step); hide(ctx); hide(foot);
    reveal(jumped);
    lemma_iter_add(m, e, c1, g1.k, 1);
    lemma_iter_one(m, e, g1.c);
    lemma_iter_add(m, e, c1, g1.k + 1, g2.k);
    Got { k: g1.k + 1 + g2.k, ..g2 }
}

/// The callee ran, and returns.
proof fn lemma_callee_tail(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, a: Ca, fuel: nat, x: Cs, g1: Got) -> (r: Got)
    requires
        callee_rq(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, a, fuel), entered(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, a, fuel, x),
        fin(m, e, x.c1, a.cb, x.am1, run_block(m, pol, a.cb, 0, x.ent, (fuel - 1) as nat)->Done_0, mem.objs.len(), g1),
    ensures jumped(m, e, ca_st(m, e, c, mem, f, a), c, mem, f, b, am, a.next, ca_out(m, pol, fr, a, fuel), lo, r),
{
    hide(run_block); hide(body_call); hide(call); hide(ctx); hide(foot); hide(return_to); hide(iter); hide(step); hide(ret); hide(args_at); hide(muts_at); hide(rgs);
    reveal(callee_rq); reveal(entered); reveal(ca_out);
    let (i, cb, us, vs, dl, dest, next, g) = (a.i, a.cb, a.us, a.vs, a.dl, a.dest, a.next, a.g);
    let st = ca_st(m, e, c, mem, f, a);
    let out = ca_out(m, pol, fr, a, fuel);
    let (c1, ent) = (x.c1, x.ent);
    let f1 = c1.stk.last();
    let rg = rgs(m, am, cb, vs);
    let cf = run_block(m, pol, cb, 0, ent, (fuel - 1) as nat)->Done_0;
    if bad(iter(m, e, c1, g1.k)) {
        lemma_late(m, e, st, c1, c, mem, f, b, am, next, out, lo, g1);
        return g1;
    }
    lemma_fin(m, e, c1, cb, x.am1, cf, mem.objs.len(), g1);
    lemma_foot_trans(m, mem, c1.mem, g1.mem, rg, mem.objs.len());
    let g2 = lemma_ret(m, e, c, mem, b, f, am, fr, lo, cb, us, vs, dl, next, g1.c, g1.mem, g1.f, g1.am, cf);
    lemma_back_jump(m, e, st, c1, g1, c, mem, f, b, am, next, out, lo, g2)
}

/// **A call of a body**, from its entry to the caller's next block.
proof fn lemma_callee(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, a: Ca, fuel: nat) -> (r: Got)
    requires callee_rq(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, a, fuel),
    ensures jumped(m, e, ca_st(m, e, c, mem, f, a), c, mem, f, b, am, a.next, ca_out(m, pol, fr, a, fuel), lo, r),
    decreases fuel, 0nat,
{
    hide(run_block); hide(body_call); hide(foot);
    reveal(entered);
    match lemma_callee_head(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, a, fuel) {
        Ok(g) => g,
        Err(x) => {
            let g1 = lemma_run(m, e, pol, s, rs, x.c1, a.i, a.cb, x.am1, x.ent, mem.objs.len(), (fuel - 1) as nat);
            lemma_callee_tail(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, a, fuel, x, g1)
        },
    }
}

/// **One terminator that jumps.**
proof fn lemma_term(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, t: TerminatorKind, fuel: nat) -> (g: Got)
    requires term_rq(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, t, fuel),
    ensures ({ let j = step_term(m, pol, b, t, fr, fuel); jumped(m, e, term(m, e, c, b, mem, f, t), c, mem, f, b, am, j->Jump_0, j->Jump_1, lo, g) }),
    decreases fuel, 1nat,
{
    hide(term); hide(step_term);
    reveal(head_ok);
    match lemma_term_head(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, t, fuel) { Ok(g) => g, Err(a) => lemma_callee(m, e, pol, s, rs, c, mem, b, f, am, fr, lo, a, fuel) }
}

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
proof fn lemma_run_facts(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, j: nat, b: Body, am: AMap, fr: Frame, lo: nat, fuel: nat)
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

proof fn lemma_fin_bad(m: MirCrate, e: EEnv, c: Cfg, b: Body, am: AMap, fr: Frame, lo: nat, g: Got)
    requires bad(step(m, e, c)), g.k == 1,
    ensures fin(m, e, c, b, am, fr, lo, g),
{
    hide(step);
    reveal(fin);
    lemma_iter_one(m, e, c);
}

proof fn lemma_fin_ret(m: MirCrate, e: EEnv, c: Cfg, b: Body, am: AMap, fr: Frame, lo: nat, g: Got)
    requires
        g.k == 0, g.c == c, c.stk.len() > 0, step(m, e, c) == ret(m, e, c, b, g.mem, g.f), ctx(m, e, g.mem, b, g.f, g.am, fr, lo), foot(m, c.mem, g.mem, am.slots, lo), g.am.slots == am.slots,
        same_act(c.stk.last(), g.f),
    ensures fin(m, e, c, b, am, fr, lo, g),
{
    hide(step); hide(ret); hide(ctx); hide(foot);
    reveal(fin);
}

proof fn lemma_mid(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, j: nat, b: Body, am: AMap, fr: Frame, lo: nat, fuel: nat, m1: Mem, f1: EFr, a1: AMap) -> (x: Bs)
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

proof fn lemma_ret_facts(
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
    lemma_run_facts(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel);
    assert(c.stk.len() > 0) by { reveal(run_rq); }
    lemma_term_return(m, e, c, b, m1, f1);
}

/// After a block's statements, at a `Return`.
proof fn lemma_exec_ret(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, j: nat, b: Body, am: AMap, fr: Frame, lo: nat, fuel: nat, m1: Mem, f1: EFr, a1: AMap) -> (g: Got)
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
proof fn lemma_exec_done(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, j: nat, b: Body, am: AMap, fr: Frame, lo: nat, fuel: nat, m1: Mem, f1: EFr, a1: AMap) -> (h: Result<Got, Bs>)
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

proof fn lemma_run_head(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, j: nat, b: Body, am: AMap, fr: Frame, lo: nat, fuel: nat) -> (h: Result<Got, Bs>)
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
proof fn lemma_run_next(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, j: nat, b: Body, am: AMap, fr: Frame, lo: nat, fuel: nat, x: Bs, g1: Got)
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

/// **The run of an activation**, from the start of a block.
pub proof fn lemma_run(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, j: nat, b: Body, am: AMap, fr: Frame, lo: nat, fuel: nat) -> (g: Got)
    requires run_rq(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel),
    ensures fin(m, e, c, b, am, run_block(m, pol, b, c.stk.last().bb, fr, fuel)->Done_0, lo, g),
    decreases fuel, 2nat,
{
    hide(run_block); hide(step_term); hide(term); hide(iter); hide(foot);
    reveal(mid);
    match lemma_run_head(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel) {
        Ok(g) => g,
        Err(x) => {
            let o = run_block(m, pol, b, c.stk.last().bb, fr, fuel)->Done_0;
            let g1 = lemma_term(m, e, pol, s, rs, c, x.m1, b, x.f1, x.a1, x.fr1, lo, x.t, fuel);
            assert(c.stk.len() > 0) by { reveal(run_rq); }
            if bad(iter(m, e, c, 1 + g1.k)) { return lemma_chain(m, e, c, x.m1, x.f1, b, am, x.a1, x.k2, x.fr2, o, lo, g1, g1); }
            lemma_run_next(m, e, pol, s, rs, c, j, b, am, fr, lo, fuel, x, g1);
            let g2 = lemma_run(m, e, pol, s, rs, g1.c, j, b, g1.am, x.fr2, lo, (fuel - 1) as nat);
            lemma_chain(m, e, c, x.m1, x.f1, b, am, x.a1, x.k2, x.fr2, o, lo, g1, g2)
        },
    }
}

// ------------------------------------------------------------------ the theorem

/// The run's result, for whoever started it.
proof fn lemma_end(m: MirCrate, e: EEnv, c: Cfg, m3: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, rs: Seq<Option<Rg>>)
    requires ctx(m, e, m3, b, f, am, fr, lo), am.slots == rs, c.stk.len() == 1, fr_free(fr, rs),
    ensures ret(m, e, c, b, m3, f) matches St::Halt(o) && ends(m, b, fr, rs, c.io, o),
{
    let m4 = kill_all(m3, f.locs, f.locs.len());
    lemma_kill_all(m, e, m3, f.locs, f.locs.len(), lo);
    lemma_frel_ok(m, e, m3, b, f, am, fr, lo);
    if loc_pl(b, m3, f, 0) is Ok {
        lemma_np_get(m, e, m3, loc_pl(b, m3, f, 0)->Ok_0);
        if get(m, e, m3, loc_pl(b, m3, f, 0)->Ok_0) is Ok {
            assert(am_grows(m4, am0(), am0()));
            lemma_result(m, e, m3, b, f, am, fr, lo, m4, am0());
            assert forall|j: int| 0 <= j < rs.len() implies ((#[trigger] rs[j]) matches Some(r) ==> slot_rep(m, m4, am0(), fr.slots[j], r)) by {
                if let Some(r) = rs[j] {
                    assert(root_at(am, Root::Slot(j as nat)) == Some(r));
                    assert(cell(m, m3, am, fr.slots[j], r));
                    lemma_cell_free(m, m3, am, am0(), fr.slots[j], r);
                    lemma_cell_mono(m, m3, am0(), m4, am0(), fr.slots[j], r);
                    lemma_slot_reg(m, m4, am0(), fr.slots[j], r);
                }
            }
        }
    }
}

/// **`sem_eff` agrees with `sem`** for every instance of a plain closed set.
pub proof fn theorem_agrees(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, i: nat)
    requires plain(m, pol, s, rs), s.contains(i), lay_ok(m), const_mem(m),
    ensures agrees(m, pol, i),
{
    assert forall|e: EEnv, mem: Mem, vs: Seq<EV>, args: Seq<Val>, slots: Seq<Val>, rg: Seq<Option<Rg>>, io: Io, fuel: nat| #[trigger] agrees_at(m, pol, i, e, mem, vs, args, slots, rg, io, fuel) by {
        lemma_agrees_at(m, e, pol, s, rs, i, mem, vs, args, slots, rg, io, fuel);
    }
}

proof fn lemma_agrees_at(
    m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, i: nat, mem: Mem, vs: Seq<EV>, args: Seq<Val>, slots: Seq<Val>, rg: Seq<Option<Rg>>, io: Io, fuel: nat,
)
    requires plain(m, pol, s, rs), s.contains(i), lay_ok(m), const_mem(m),
    ensures agrees_at(m, pol, i, e, mem, vs, args, slots, rg, io, fuel),
{
    hide(plain); hide(args_rep); hide(mir_run); hide(eff_run); hide(ends); hide(mem_ok);
    if e.strict && mem_ok(m, e, mem) && args_rep(m, mem, inst_body(m, i)->Some_0, vs, args, slots, rg) {
        if let Out::Done(fr, _, _) = mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel) {
            if fr_free(fr, rg) { let n = lemma_entry(m, e, pol, s, rs, i, mem, vs, args, slots, rg, io, fuel); }
        }
    }
}

proof fn lemma_eff_run(m: MirCrate, e: EEnv, i: nat, b: Body, vs: Seq<EV>, mem: Mem, io: Io)
    requires inst_body(m, i) == Some(b),
    ensures
        forall|n: nat| #[trigger] eff_run(m, e, i, vs, mem, io, n) == match enter(m, e, mem, i, b, vs, None, None) {
            Ok((m1, f)) => run(m, e, Cfg { mem: m1, stk: seq![f], io }, n),
            Err(r) => EOut::Stop(r, io),
        },
{
    hide(enter); hide(run);
}

/// The entry's frame, in both.
proof fn lemma_entry_head(
    m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, i: nat, b: Body, mem: Mem, vs: Seq<EV>, args: Seq<Val>, slots: Seq<Val>, rg: Seq<Option<Rg>>, c: Cfg,
    fuel: nat,
) -> (am: AMap)
    requires
        world(m, pol, s, rs), s.contains(i), lay_ok(m), const_mem(m), inst_body(m, i) == Some(b), e.strict, mem_ok(m, e, mem), args_rep(m, mem, b, vs, args, slots, rg),
        enter(m, e, mem, i, b, vs, None, None) matches Ok((m1, f1)) && c.mem == m1 && c.stk == seq![f1],
        run_block(m, pol, b, 0, callee_fr(m, b, args, slots), fuel) is Done,
    ensures run_rq(m, e, pol, s, rs, c, i, b, am, callee_fr(m, b, args, slots), mem.objs.len(), fuel), am.slots == rg, c.stk.last().bb == 0,
{
    hide(run_block); hide(lay_ok); hide(mem_ok); hide(rep); hide(callee_fr); hide(frel);
    lemma_first(m, pol, s, rs, i, b);
    let f1 = enter(m, e, mem, i, b, vs, None, None)->Ok_0.1;
    assert(args_in(m, mem, b, vs, args, slots, rg)) by {
        assert forall|j: int| 0 <= j < vs.len() implies arg_in(m, mem, (#[trigger] vs[j]).bs, b.locals@[j + 1].ty, args[j], slots[j], rg[j]) by { assert(arg_rep(m, mem, vs[j], b.locals@[j + 1].ty, args[j], slots[j], rg[j])); }
    }
    let am = lemma_enter(m, e, mem, i, b, vs, None, None, args, slots, rg);
    assert(c.stk.last() == f1);
    reveal(run_rq);
    am
}

/// The entry's last step.
proof fn lemma_entry_tail(m: MirCrate, e: EEnv, i: nat, b: Body, mem: Mem, vs: Seq<EV>, rg: Seq<Option<Rg>>, io: Io, c: Cfg, am: AMap, fr: Frame, g: Got) -> (n: nat)
    requires
        inst_body(m, i) == Some(b), enter(m, e, mem, i, b, vs, None, None) matches Ok((m1, f1)) && c == (Cfg { mem: m1, stk: seq![f1], io }), am.slots == rg, fr_free(fr, rg),
        fin(m, e, c, b, am, fr, mem.objs.len(), g),
    ensures ends(m, b, fr, rg, io, eff_run(m, e, i, vs, mem, io, n)),
{
    hide(iter); hide(run); hide(ctx); hide(enter); hide(step); hide(ret); hide(eff_run); hide(ends); hide(foot);
    lemma_eff_run(m, e, i, b, vs, mem, io);
    if bad(iter(m, e, c, g.k)) {
        lemma_iter_run(m, e, c, g.k, 0);
        assert(g.k > 0) by { reveal(iter); }
        lemma_bad_ends(m, b, fr, rg, io, iter(m, e, c, g.k)->Halt_0);
        return g.k;
    }
    lemma_fin(m, e, c, b, am, fr, mem.objs.len(), g);
    lemma_iter_run(m, e, c, g.k, 1);
    lemma_end(m, e, g.c, g.mem, b, g.f, g.am, fr, mem.objs.len(), rg);
    assert(run(m, e, g.c, 1) == step(m, e, g.c)->Halt_0) by { reveal(run); }
    g.k + 1
}

proof fn lemma_bad_ends(m: MirCrate, b: Body, fr: Frame, rs: Seq<Option<Rg>>, io: Io, o: EOut)
    requires bad(St::Halt(o)),
    ensures ends(m, b, fr, rs, io, o),
{
}

proof fn lemma_entry(
    m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, i: nat, mem: Mem, vs: Seq<EV>, args: Seq<Val>, slots: Seq<Val>, rg: Seq<Option<Rg>>, io: Io, fuel: nat,
) -> (n: nat)
    requires
        plain(m, pol, s, rs), s.contains(i), lay_ok(m), const_mem(m), e.strict, mem_ok(m, e, mem), args_rep(m, mem, inst_body(m, i)->Some_0, vs, args, slots, rg),
        mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel) matches Out::Done(fr, _, _) && fr_free(fr, rg),
    ensures ends(m, inst_body(m, i)->Some_0, mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel)->Done_0, rg, io, eff_run(m, e, i, vs, mem, io, n)),
{
    hide(plain); hide(mir_run); hide(run_block); hide(eff_run); hide(ends); hide(args_rep); hide(enter); hide(callee_fr);
    let b = inst_body(m, i)->Some_0;
    lemma_mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel);
    assert(world(m, pol, s, rs)) by { reveal(world); }
    lemma_first(m, pol, s, rs, i, b);
    lemma_mir_entry(m, i, b, args, slots);
    let ent = callee_fr(m, b, args, slots);
    let fr = run_block(m, pol, b, 0, ent, fuel)->Done_0;
    if enter(m, e, mem, i, b, vs, None, None) is Err {
        lemma_np_enter(m, e, mem, i, b, vs, None, None);
        lemma_eff_run(m, e, i, b, vs, mem, io);
        let o = eff_run(m, e, i, vs, mem, io, 0);
        lemma_bad_ends(m, b, fr, rg, io, o);
        return 0;
    }
    let (m1, f1) = enter(m, e, mem, i, b, vs, None, None)->Ok_0;
    let c = Cfg { mem: m1, stk: seq![f1], io };
    let am = lemma_entry_head(m, e, pol, s, rs, i, b, mem, vs, args, slots, rg, c, fuel);
    let g = lemma_run(m, e, pol, s, rs, c, i, b, am, ent, mem.objs.len(), fuel);
    lemma_entry_tail(m, e, i, b, mem, vs, rg, io, c, am, fr, g)
}

} // verus!
