//! One step of a run, for the proof of `sem_eff_agree`: jumps, the step that returns, and what `sem`'s big steps unfold to.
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

// ------------------------------------------------------------------ steps

/// The configuration after `n` steps, or where the run halted.
pub open spec fn iter(m: MirCrate, e: EEnv, c: Cfg, n: nat) -> St
    decreases n,
{
    if n == 0 { St::Go(c) } else { match step(m, e, c) { St::Go(c1) => iter(m, e, c1, (n - 1) as nat), h => h } }
}

pub proof fn lemma_iter_run(m: MirCrate, e: EEnv, c: Cfg, n: nat, k: nat)
    ensures run(m, e, c, n + k) == match iter(m, e, c, n) { St::Go(c1) => run(m, e, c1, k), St::Halt(o) => if n > 0 { o } else { run(m, e, c, k) } },
    decreases n,
{
    if n > 0 { if let St::Go(c1) = step(m, e, c) { lemma_iter_run(m, e, c1, (n - 1) as nat, k); } }
}

pub proof fn lemma_iter_add(m: MirCrate, e: EEnv, c: Cfg, n: nat, k: nat)
    ensures iter(m, e, c, n + k) == match iter(m, e, c, n) { St::Go(c1) => iter(m, e, c1, k), h => h },
    decreases n,
{
    if n > 0 { if let St::Go(c1) = step(m, e, c) { lemma_iter_add(m, e, c1, (n - 1) as nat, k); } }
}

/// Undefined, a construct without semantics, or an unusable address: not a panic.
pub open spec fn bad(s: St) -> bool { s matches St::Halt(EOut::Stop(r, _)) && !(r is Panic) }

/// Where a run of a block, or of a whole activation, got: after `k` steps at `c`, with the memory `mem` and the frame `f` that hold
/// `sem`'s frame at the regions `am`.
pub ghost struct Got { pub k: nat, pub c: Cfg, pub mem: Mem, pub f: EFr, pub am: AMap }

/// The configurations differ only in memory and the last frame.
pub open spec fn same_stk(c: Cfg, c2: Cfg) -> bool { c.stk.len() > 0 && c2.stk.len() == c.stk.len() && c2.stk.drop_last() == c.stk.drop_last() && c2.io == c.io }

/// What is kept of the start: the memory below, the slots, the activation.
pub open spec fn kept(m: MirCrate, mem: Mem, f: EFr, am: AMap, lo: nat, g: Got) -> bool {
    foot(m, mem, g.mem, am.slots, lo) && g.am.slots == am.slots && same_act(f, g.f)
}

/// The activation of `c`'s last frame, from there, is about to return `fr`, or its run ended badly.
#[verifier::opaque]
pub open spec fn fin(m: MirCrate, e: EEnv, c: Cfg, b: Body, am: AMap, fr: Frame, lo: nat, g: Got) -> bool {
    bad(iter(m, e, c, g.k)) || (iter(m, e, c, g.k) == St::Go(g.c) && same_stk(c, g.c) && step(m, e, g.c) == ret(m, e, g.c, b, g.mem, g.f)
        && ctx(m, e, g.mem, b, g.f, g.am, fr, lo) && kept(m, c.mem, c.stk.last(), am, lo, g))
}

/// After a terminator from the state (`mem`, `f`): the last frame is at block `t` and holds `fr`.
#[verifier::opaque]
pub open spec fn jumped(m: MirCrate, e: EEnv, s: St, c: Cfg, mem: Mem, f: EFr, b: Body, am: AMap, t: nat, fr: Frame, lo: nat, g: Got) -> bool {
    let r = match s { St::Go(c1) => iter(m, e, c1, g.k), h => h };
    bad(r) || (r == St::Go(g.c) && same_stk(c, g.c) && g.c.mem == g.mem && g.c.stk.last() == g.f && g.f.bb == t
        && ctx(m, e, g.mem, b, g.f, g.am, fr, lo) && kept(m, mem, f, am, lo, g))
}

pub proof fn lemma_bb(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, k: nat)
    requires ctx(m, e, mem, b, f, am, fr, lo),
    ensures ctx(m, e, mem, b, EFr { bb: k, ..f }, am, fr, lo),
{

}

// ------------------------------------------------------------------ jumps

/// A jump within the frame.
pub proof fn lemma_at(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, t: nat) -> (g: Got)
    requires ctx(m, e, mem, b, f, am, fr, lo), lo <= mem.objs.len(), c.stk.len() > 0,
    ensures jumped(m, e, at(c, mem, f, t), c, mem, f, b, am, t, fr, lo, g),
{
    reveal(jumped);
    let f2 = EFr { bb: t, ..f };
    lemma_bb(m, e, mem, b, f, am, fr, lo, t);
    lemma_foot_refl(m, mem, am.slots, lo);
    let c2 = Cfg { mem, stk: c.stk.update(c.stk.len() - 1, f2), io: c.io };
    assert(c2.stk.drop_last() =~= c.stk.drop_last());
    Got { k: 0, c: c2, mem, f: f2, am }
}

/// A run that ended badly.
pub proof fn lemma_bad(m: MirCrate, e: EEnv, s: St, c: Cfg, mem: Mem, f: EFr, b: Body, am: AMap, t: nat, fr: Frame, lo: nat, g: Got)
    requires bad(s),
    ensures jumped(m, e, s, c, mem, f, b, am, t, fr, lo, g),
{
    reveal(jumped);
}

pub proof fn lemma_holds_int(m: MirCrate, mem: Mem, am: AMap, x: u128, v: EV)
    requires holds(m, mem, am, Val::Int(x), v), int_val(v.bs) is Ok,
    ensures int_val(v.bs)->Ok_0 == x,
{
    lemma_int_of(m, mem, am, x, v.ty, v.bs);
}

/// The two find the same branch.
pub proof fn lemma_pick(m: MirCrate, fr: Frame, x: Operand, tg: SwitchTargets)
    requires crate::sem::switch_step(m, fr, x, tg) is Jump,
    ensures
        eval_op(m, fr, x) is Some && eval_op(m, fr, x)->Some_0.0 is Int, crate::sem::switch_step(m, fr, x, tg)->Jump_1 == fr,
        crate::sem::switch_step(m, fr, x, tg)->Jump_0 == pick(tg, eval_op(m, fr, x)->Some_0.0->Int_0),
{
    hide(eval_op);
    broadcast use crate::look::lemma_find_spec;
    let d = eval_op(m, fr, x)->Some_0.0->Int_0;
    let k1 = find(tg.branches@, |br: (u128, BasicBlockIdx)| br.0 == d);
    let k2 = find(tg.branches@, |r: (u128, BasicBlockIdx)| r.0 == d);
    if k1 is Some { assert(tg.branches@[k1->Some_0 as int].0 == d); }
    if k2 is Some { assert(tg.branches@[k2->Some_0 as int].0 == d); }
    assert(k1 == k2);
}

pub proof fn lemma_term_switch(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, b: Body, f: EFr, x: Operand, tg: SwitchTargets)
    ensures
        term(m, e, c, b, mem, f, TerminatorKind::SwitchInt { discr: x, targets: tg }) == match oper(m, e, b, mem, f, x) {
            Ok(v) => match int_val(v.bs) { Ok(d) => at(c, mem, f, pick(tg, d)), Err(r) => stop(c, r) },
            Err(r) => stop(c, r),
        },
{
    hide(oper); hide(int_val); hide(pick);
}

/// `SwitchInt`.
pub proof fn lemma_switch(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, x: Operand, tg: SwitchTargets) -> (g: Got)
    requires
        ctx(m, e, mem, b, f, am, fr, lo), lo <= mem.objs.len(), c.stk.len() > 0, crate::sem::switch_step(m, fr, x, tg) is Jump,
    ensures
        ({
            let s = crate::sem::switch_step(m, fr, x, tg);
            s->Jump_1 == fr && jumped(m, e, term(m, e, c, b, mem, f, TerminatorKind::SwitchInt { discr: x, targets: tg }), c, mem, f, b, am, s->Jump_0, fr, lo, g)
        }),
{
    hide(ctx); hide(oper); hide(eval_op); hide(crate::sem::switch_step); hide(pick); hide(holds); hide(at); hide(term); hide(frel); hide(lay_ok);
    lemma_term_switch(m, e, c, mem, b, f, x, tg);
    lemma_pick(m, fr, x, tg);
    let t = crate::sem::switch_step(m, fr, x, tg)->Jump_0;
    let g = lemma_at(m, e, c, mem, b, f, am, fr, lo, t);
    lemma_np_oper(m, e, b, mem, f, x);
    if let Ok(v) = oper(m, e, b, mem, f, x) {
        lemma_oper(m, e, mem, b, f, am, fr, lo, x);
        if int_val(v.bs) is Ok { assert(holds(m, mem, am, eval_op(m, fr, x)->Some_0.0, v)); lemma_holds_int(m, mem, am, eval_op(m, fr, x)->Some_0.0->Int_0, v); }
    }
    assert(bad(term(m, e, c, b, mem, f, TerminatorKind::SwitchInt { discr: x, targets: tg })) || term(m, e, c, b, mem, f, TerminatorKind::SwitchInt { discr: x, targets: tg }) == at(c, mem, f, t));
    let s = term(m, e, c, b, mem, f, TerminatorKind::SwitchInt { discr: x, targets: tg });
    if bad(s) { lemma_bad(m, e, s, c, mem, f, b, am, t, fr, lo, g); }
    g
}

pub proof fn lemma_term_assert(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, b: Body, f: EFr, x: Operand, exp: bool, msg: Json, target: BasicBlockIdx, unwind: Json)
    ensures
        term(m, e, c, b, mem, f, TerminatorKind::Assert { cond: x, expected: exp, msg, target, unwind }) == match oper(m, e, b, mem, f, x) {
            Ok(v) => match int_val(v.bs) { Ok(d) => if (d != 0) == exp { at(c, mem, f, target as nat) } else { stop(c, Er::Panic) }, Err(r) => stop(c, r) },
            Err(r) => stop(c, r),
        },
        oper(m, e, b, mem, f, x) matches Ok(v) ==> np(int_val(v.bs)),
{
    hide(oper);
}

/// What a completed entry ran.
pub proof fn lemma_mir_run(m: MirCrate, pol: CallPolicy, i: nat, fr: Frame, fuel: nat)
    requires mir_run(m, pol, i, fr, fuel) is Done,
    ensures inst_body(m, i) matches Some(b) && mir_run(m, pol, i, fr, fuel) == run_block(m, pol, b, 0, fr, fuel),
{
    hide(step_term); hide(crate::sem::call_step); hide(crate::sem::drop_step); hide(body_call); hide(exec_stmts);
}

/// `Assert`.
pub proof fn lemma_assert(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, x: Operand, exp: bool, msg: Json, target: BasicBlockIdx, unwind: Json) -> (g: Got)
    requires
        ctx(m, e, mem, b, f, am, fr, lo), lo <= mem.objs.len(), c.stk.len() > 0, crate::sem::assert_step(m, fr, x, exp, target) is Jump,
    ensures
        ({
            let s = crate::sem::assert_step(m, fr, x, exp, target);
            s->Jump_1 == fr && jumped(m, e, term(m, e, c, b, mem, f, TerminatorKind::Assert { cond: x, expected: exp, msg, target, unwind }), c, mem, f, b, am, s->Jump_0, fr, lo, g)
        }),
{
    hide(ctx); hide(oper); hide(eval_op); hide(int_val); hide(at); hide(term); hide(holds);
    lemma_term_assert(m, e, c, mem, b, f, x, exp, msg, target, unwind);
    let g = lemma_at(m, e, c, mem, b, f, am, fr, lo, target as nat);
    let s = term(m, e, c, b, mem, f, TerminatorKind::Assert { cond: x, expected: exp, msg, target, unwind });
    lemma_np_oper(m, e, b, mem, f, x);
    if let Ok(v) = oper(m, e, b, mem, f, x) {
        lemma_oper(m, e, mem, b, f, am, fr, lo, x);
        if int_val(v.bs) is Ok { assert(holds(m, mem, am, eval_op(m, fr, x)->Some_0.0, v)); lemma_holds_int(m, mem, am, eval_op(m, fr, x)->Some_0.0->Int_0, v); }
    }
    assert(bad(s) || s == at(c, mem, f, target as nat));
    if bad(s) { lemma_bad(m, e, s, c, mem, f, b, am, target as nat, fr, lo, g); }
    g
}

// ------------------------------------------------------------------ calls

/// The result is stored for a call, and dropped for a drop.
pub open spec fn put_ret(fr: Frame, dl: Option<Loc>, v: Val) -> Option<Frame> { match dl { Some(l) => vstore(fr, l, v), None => Some(fr) } }

pub open spec fn dest_ok(m: MirCrate, mem: Mem, am: AMap, dl: Option<Loc>, dest: Option<Pl>) -> bool {
    match (dl, dest) { (Some(l), Some(d)) => prel(m, mem, am, PRes::At(l), d) && d.var is None, (None, None) => true, _ => false }
}

/// The step that returns to the caller.
pub proof fn lemma_ret(
    m: MirCrate, e: EEnv, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, cb: Body, us: Seq<EV>, vs: Seq<Val>, dl: Option<Loc>, next: nat, c3: Cfg, m3: Mem,
    f3: EFr, am3: AMap, cf: Frame,
) -> (g: Got)
    requires
        ctx(m, e, mem, b, f, am, fr, lo), lo <= mem.objs.len(), c.stk.len() > 0, args_at(m, mem, am, cb, vs), muts_at(m, mem, cb, us, rgs(m, am, cb, vs)),
        ctx(m, e, m3, cb, f3, am3, cf, mem.objs.len()), am3.slots == rgs(m, am, cb, vs), foot(m, mem, m3, rgs(m, am, cb, vs), mem.objs.len()),
        f3.muts == muts_of(m, cb, us), f3.next == Some(next), dest_ok(m, mem, am, dl, f3.dest),
        c3.stk.len() == c.stk.len() + 1, c3.stk.drop_last() == c.stk.update(c.stk.len() - 1, f), c3.io == c.io,
        return_to(m, cb, fr, vs, cf) is Some,
    ensures
        ret(m, e, c3, cb, m3, f3) is Go ==> put_ret(return_to(m, cb, fr, vs, cf)->Some_0.1, dl, cf.locals[0]) is Some,
        jumped(m, e, ret(m, e, c3, cb, m3, f3), c, mem, f, b, am, next, put_ret(return_to(m, cb, fr, vs, cf)->Some_0.1, dl, cf.locals[0])->Some_0, lo, g),
{
    hide(ctx); hide(foot); hide(rep); hide(prel); hide(get); hide(set); hide(muts_ok); hide(return_to); hide(vstore); hide(grows); hide(am_grows); hide(args_at); hide(muts_at);
    reveal(jumped);
    let m4 = kill_all(m3, f3.locs, f3.locs.len());
    let fr2 = return_to(m, cb, fr, vs, cf)->Some_0.1;
    let s = ret(m, e, c3, cb, m3, f3);
    assert(e.strict) by { reveal(ctx); }
    if loc_pl(cb, m3, f3, 0) is Ok { lemma_np_get(m, e, m3, loc_pl(cb, m3, f3, 0)->Ok_0); }
    if s is Halt {
        if f3.dest is Some && loc_pl(cb, m3, f3, 0) is Ok && get(m, e, m3, loc_pl(cb, m3, f3, 0)->Ok_0) is Ok { lemma_np_set(m, e, m4, f3.dest->Some_0, get(m, e, m3, loc_pl(cb, m3, f3, 0)->Ok_0)->Ok_0.bs); }
        assert(bad(s));
        return Got { k: 0, c, mem, f, am };
    }
    let v = get(m, e, m3, loc_pl(cb, m3, f3, 0)->Ok_0)->Ok_0;
    assert(muts_ok(m, m4, f3.muts));
    lemma_back(m, e, mem, b, f, am, fr, lo, cb, us, vs, m3, f3, am3, cf);
    assert(cf.locals.len() > 0 && crate::sem::mut_free(cf.locals[0])) by { reveal(return_to); }
    lemma_result(m, e, m3, cb, f3, am3, cf, mem.objs.len(), m4, am);
    let f5 = EFr { bb: next, ..f };
    let stk = c.stk.update(c.stk.len() - 1, f);
    assert(stk.update(stk.len() - 1, EFr { bb: next, ..stk.last() }) =~= c.stk.update(c.stk.len() - 1, f5));
    let c5 = s->Go_0;
    assert(c5.stk == c.stk.update(c.stk.len() - 1, f5));
    assert(c5.stk.drop_last() =~= c.stk.drop_last());
    match (dl, f3.dest) {
        (Some(l), Some(d)) => {
            assert(prel(m, m4, am, PRes::At(l), d)) by {
                reveal(prel); reveal(foot); reveal(grows); reveal(ctx);
                let r = crate::sem_eff_agree::loc_at(m, am, l)->Some_0;
                lemma_path_gd_id(m, am, l);
                assert(root_at(am, l.root) is Some);
                assert(cell(m, mem, am, crate::sem::root_val(fr, l.root)->Some_0, root_at(am, l.root)->Some_0));
                assert(foot(m, mem, m4, am.slots, lo));
                assert(obj_grows(mem.objs[r.id as int], m4.objs[r.id as int], m4.log, mem.log.len(), r.id));
            }
            assert(lo <= m4.objs.len()) by { reveal(foot); reveal(grows); }
            lemma_set(m, e, m4, b, f, am, fr2, lo, l, d, cf.locals[0], v.bs);
            let m5 = set(m, e, m4, d, v.bs)->Ok_0;
            lemma_foot_trans(m, mem, m4, m5, am.slots, lo);
            lemma_bb(m, e, m5, b, f, am, vstore(fr2, l, cf.locals[0])->Some_0, lo, next);
            Got { k: 0, c: c5, mem: m5, f: f5, am }
        },
        _ => {
            lemma_bb(m, e, m4, b, f, am, fr2, lo, next);
            Got { k: 0, c: c5, mem: m4, f: f5, am }
        },
    }
}

/// A location is in its root's object.
pub proof fn lemma_path_gd_id(m: MirCrate, am: AMap, l: Loc)
    ensures loc_at(m, am, l) matches Some(r) ==> root_at(am, l.root) is Some && r.id == root_at(am, l.root)->Some_0.id,
{
    if let Some(r0) = root_at(am, l.root) { crate::sem_eff_agree_p::lemma_path_gd(m, r0, l.path, l.path.len()); }
}

/// The set of instances with its blocks, and the policy.
#[verifier::opaque]
pub open spec fn world(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>) -> bool { plain(m, pol, s, rs) }

pub proof fn lemma_args_muts(m: MirCrate, mem: Mem, am: AMap, cb: Body, us: Seq<EV>, vs: Seq<Val>, slots: Seq<Val>)
    requires args_in(m, mem, cb, us, vs, slots, rgs(m, am, cb, vs)),
    ensures muts_at(m, mem, cb, us, rgs(m, am, cb, vs)),
{
    let rs = rgs(m, am, cb, vs);
    assert forall|j: int| 0 <= j < us.len() && is_mut_ref(m, (#[trigger] cb.locals@[j + 1]).ty) implies rs[j] is Some && (split_ptr(us[j].bs) matches Ok((p, _)) && p == rg_pv(mem, rs[j]->Some_0)) by {
        assert(arg_in(m, mem, us[j].bs, cb.locals@[j + 1].ty, vs[j], slots[j], rs[j]));
    }
}

/// What a completed `body_call` ran.
pub proof fn lemma_body_call(m: MirCrate, pol: CallPolicy, i: nat, cb: Body, vs: Seq<Val>, fr: Frame, fuel: nat)
    requires body_call(m, pol, i, cb, vs, fr, fuel) is Ok, inst_body(m, i) == Some(cb),
    ensures
        ({
            let slots = call_slots(m, cb, fr, vs);
            let o = run_block(m, pol, cb, 0, callee_fr(m, cb, vs, slots), (fuel - 1) as nat);
            let (v, f2, _, _) = body_call(m, pol, i, cb, vs, fr, fuel)->Ok_0;
            fuel > 0 && args_ok(m, cb, fr, vs) && o is Done && return_to(m, cb, fr, vs, o->Done_0) == Some((v, f2)) && v == o->Done_0.locals[0]
        }),
{
    hide(step_term); hide(crate::sem::call_step); hide(crate::sem::drop_step); hide(crate::sem::switch_step); hide(crate::sem::assert_step); hide(crate::sem::leaf_call); hide(args_ok);
    hide(call_slots); hide(crate::sem::write_back);
    lemma_mir_entry(m, i, cb, vs, call_slots(m, cb, fr, vs));
}

pub proof fn lemma_mir_entry(m: MirCrate, i: nat, b: Body, args: Seq<Val>, slots: Seq<Val>)
    requires inst_body(m, i) == Some(b),
    ensures mir_entry(m, i, args, slots) == callee_fr(m, b, args, slots),
{
    assert(mir_entry(m, i, args, slots).locals =~= callee_fr(m, b, args, slots).locals);
}

/// `sem_eff`'s call of a body.
pub proof fn lemma_call_body(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, f: EFr, i: nat, cb: Body, us: Seq<EV>, dest: Option<Pl>, next: nat, g: Option<GenericArgs>)
    requires inst_body(m, i) == Some(cb), leaf_of(m.insts@[i as int]) is None,
    ensures
        call(m, e, c, mem, f, Tgt { j: i, vs: us, g }, dest, Some(next)) == match enter(m, e, mem, i, cb, us, dest, Some(next)) {
            Ok((m1, f1)) => St::Go(Cfg { mem: m1, stk: c.stk.update(c.stk.len() - 1, f).push(f1), io: c.io }),
            Err(r) => stop(c, r),
        },
{
    hide(step_term); hide(run_block); hide(mir_run); hide(body_call); hide(crate::sem::call_step); hide(crate::sem::drop_step); hide(crate::sem::switch_step); hide(crate::sem::assert_step);
    hide(crate::sem::leaf_call); hide(leaf_of); hide(enter); hide(leaf); hide(panics);
}


pub proof fn lemma_iter_one(m: MirCrate, e: EEnv, c: Cfg)
    ensures iter(m, e, c, 1) == step(m, e, c),
{
    reveal_with_fuel(iter, 2);
}

/// A constant's type is its own.
pub proof fn lemma_const_ty(m: MirCrate, e: EEnv, c: ConstOperand)
    ensures const_ev(m, e, c) matches Ok(v) ==> v.ty == c.const_.ty,
{

}

/// `sem_eff` finds the callee `sem` does.
pub proof fn lemma_target(m: MirCrate, e: EEnv, mem: Mem, c: ConstOperand, f: EV, vs: Seq<EV>, j: nat, g: GenericArgs)
    requires callee_of(m, Operand::Constant(c)) == Some((j, g)), f.ty == c.const_.ty, inst_body(m, j) is Some, !rust_call(m.insts@[j as int]),
    ensures np(target_of(m, e, mem, f, vs)), target_of(m, e, mem, f, vs) matches Ok(t) ==> t == (Tgt { j, vs, g: Some(g) }),
{
    broadcast use crate::look::lemma_find_spec;
    let k1 = find(m.calls@, |r: Call| r.fn_ty == c.const_.ty);
    let k2 = find(m.calls@, |r: Call| r.fn_ty == f.ty);
    assert(k1 is Some && k2 is Some);
    assert(k1 == k2) by {
        let (a, d) = (k1->Some_0, k2->Some_0);
        assert(m.calls@[a as int].fn_ty == f.ty && m.calls@[d as int].fn_ty == f.ty);
        if a < d { assert(!(m.calls@[a as int].fn_ty == f.ty)); }
        if d < a { assert(!(m.calls@[d as int].fn_ty == f.ty)); }
    }
}

pub proof fn lemma_callee_const(m: MirCrate, func: Operand)
    ensures callee_of(m, func) is Some ==> func is Constant,
{

}

pub proof fn lemma_old_call_step(m: MirCrate, pol: CallPolicy, b: Body, func: Operand, args: Vec<Operand>, destination: Place, target: Option<BasicBlockIdx>, unwind: Json, fr: Frame, fuel: nat)
    ensures
        step_term(m, pol, b, TerminatorKind::Call { func, args, destination, target, unwind }, fr, fuel) == match target {
            Some(tb) => crate::sem::call_step(m, pol, b, func, args@, destination, tb as nat, fr, fuel),
            None => Step::Stop(Out::Panic),
        },
{
    hide(run_block); hide(mir_run); hide(body_call); hide(crate::sem::drop_step); hide(crate::sem::switch_step); hide(crate::sem::assert_step);
}

/// What the static gate says of a `Call`.
pub proof fn lemma_call_ok(m: MirCrate, pol: CallPolicy, b: Body, func: Operand, args: Vec<Operand>, destination: Place, target: Option<BasicBlockIdx>, unwind: Json)
    requires ({ let t = TerminatorKind::Call { func, args, destination, target, unwind }; term_ok(m, pol, b, t) && plain_term(m, pol, b, t) }), target is Some,
    ensures
        func is Constant, callee_of(m, func) matches Some((i, ga)) && body_fn(m, pol, i, ga) && (inst_body(m, i) matches Some(cb) && args@.len() == cb.arg_count && crate::sem::args_typed(m, b, args@, cb)),
{
    hide(leaf_of); hide(rust_call); hide(inst_body); hide(crate::sem::args_typed); hide(crate::sem::sig_ok); hide(crate::sem::place_ok); hide(crate::sem::ops_ok); hide(is_leaf);
    hide(crate::sem::leaf_ok); hide(place_ty); hide(callee_of);
    lemma_callee_const(m, func);
}

/// What a completed call of a body did.
pub proof fn lemma_call_step(m: MirCrate, pol: CallPolicy, b: Body, func: Operand, args: Seq<Operand>, dest: Place, tb: nat, fr: Frame, fuel: nat, i: nat, ga: GenericArgs, cb: Body)
    requires callee_of(m, func) == Some((i, ga)), i < m.insts@.len(), !is_leaf(m, pol, m.insts@[i as int].key@, ga), inst_body(m, i) == Some(cb), crate::sem::call_step(m, pol, b, func, args, dest, tb, fr, fuel) is Jump,
    ensures
        ({
            let j = crate::sem::call_step(m, pol, b, func, args, dest, tb, fr, fuel);
            j->Jump_0 == tb && (eval_ops(m, fr, args, args.len()) matches Some((vs, _, _)) && (eval_place(fr, dest) matches Some((q, _)) && q is At && (body_call(m, pol, i, cb, vs, fr, fuel) matches Ok((v, f2, _, _))
                && vstore(f2, q->At_0, v) == Some(j->Jump_1))))
        }),
{
    hide(eval_ops); hide(eval_place); hide(inst_body); hide(vstore); hide(is_leaf); hide(crate::sem::leaf_call); hide(run_block); hide(mir_run); hide(crate::sem::drop_step);
    hide(step_term); hide(place_ty); hide(callee_of);
}

/// The frame after a completed `call_step`.
pub proof fn lemma_call_put(m: MirCrate, pol: CallPolicy, b: Body, func: Operand, args: Seq<Operand>, dest: Place, tb: nat, fr: Frame, fuel: nat, i: nat, ga: GenericArgs, cb: Body)
    requires callee_of(m, func) == Some((i, ga)), i < m.insts@.len(), !is_leaf(m, pol, m.insts@[i as int].key@, ga), inst_body(m, i) == Some(cb), crate::sem::call_step(m, pol, b, func, args, dest, tb, fr, fuel) is Jump,
    ensures
        ({
            let r = body_call(m, pol, i, cb, eval_ops(m, fr, args, args.len())->Some_0.0, fr, fuel);
            put_ret(r->Ok_0.1, Some(eval_place(fr, dest)->Some_0.0->At_0), r->Ok_0.0) == Some(crate::sem::call_step(m, pol, b, func, args, dest, tb, fr, fuel)->Jump_1)
        }),
{
    hide(eval_ops); hide(eval_place); hide(body_call); hide(inst_body); hide(vstore); hide(is_leaf); hide(crate::sem::call_step); hide(callee_of);
    lemma_call_step(m, pol, b, func, args, dest, tb, fr, fuel, i, ga, cb);
}

/// What a completed `Call` did in `sem`.
pub proof fn lemma_old_call(m: MirCrate, pol: CallPolicy, b: Body, func: Operand, args: Vec<Operand>, destination: Place, target: Option<BasicBlockIdx>, unwind: Json, fr: Frame, fuel: nat)
    requires
        ({
            let t = TerminatorKind::Call { func, args, destination, target, unwind };
            term_ok(m, pol, b, t) && plain_term(m, pol, b, t) && step_term(m, pol, b, t, fr, fuel) is Jump
        }),
    ensures
        ({
            let j = step_term(m, pol, b, TerminatorKind::Call { func, args, destination, target, unwind }, fr, fuel);
            &&& target is Some && j->Jump_0 == target->Some_0 as nat && func is Constant
            &&& callee_of(m, func) matches Some((i, ga)) && body_fn(m, pol, i, ga) && (inst_body(m, i) matches Some(cb) && args@.len() == cb.arg_count && crate::sem::args_typed(m, b, args@, cb)
                && (eval_ops(m, fr, args@, args@.len()) matches Some((vs, _, _)) && (eval_place(fr, destination) matches Some((q, _)) && q is At && (body_call(m, pol, i, cb, vs, fr, fuel) matches Ok((v, f2, _, _))
                    && vstore(f2, q->At_0, v) == Some(j->Jump_1)))))
        }),
{
    hide(eval_ops); hide(eval_place); hide(inst_body); hide(vstore); hide(is_leaf); hide(run_block); hide(mir_run); hide(crate::sem::call_step); hide(step_term); hide(body_call);
    hide(callee_of); hide(term_ok); hide(plain_term); hide(crate::sem::args_typed); hide(leaf_of); hide(rust_call);
    lemma_old_call_step(m, pol, b, func, args, destination, target, unwind, fr, fuel);
    lemma_call_ok(m, pol, b, func, args, destination, target, unwind);
    let (i, ga) = callee_of(m, func)->Some_0;
    lemma_call_step(m, pol, b, func, args@, destination, target->Some_0 as nat, fr, fuel, i, ga, inst_body(m, i)->Some_0);
}

pub proof fn lemma_term_call(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, b: Body, f: EFr, func: Operand, args: Vec<Operand>, destination: Place, target: Option<BasicBlockIdx>, unwind: Json)
    ensures
        term(m, e, c, b, mem, f, TerminatorKind::Call { func, args, destination, target, unwind }) ==
            match (oper(m, e, b, mem, f, func), opers(m, e, b, mem, f, args@, args@.len()), place(m, e, b, mem, f, destination)) {
                (Ok(x), Ok(vs), Ok(d)) => match target_of(m, e, mem, x, vs) {
                    Ok(g) => call(m, e, c, mem, f, g, Some(d), match target { Some(k) => Some(k as nat), None => None }),
                    Err(r) => stop(c, r),
                },
                (Err(r), _, _) => stop(c, r),
                (_, Err(r), _) => stop(c, r),
                (_, _, Err(r)) => stop(c, r),
            },
{
    hide(oper); hide(opers); hide(place); hide(target_of); hide(call);
}


/// The bytes of a pointer to the place at `l`.
pub proof fn lemma_mut_rep(m: MirCrate, mem: Mem, am: AMap, l: Loc, pl: Pl, t: Ty)
    requires prel(m, mem, am, PRes::At(l), pl), pl.var is None, small(pl), is_mut_ref(m, t), pointee(m, t) == Some(pl.ty), loc_at(m, am, l)->Some_0.id < mem.objs.len(),
    ensures ({ let bs = ptr_bs(pl.p, pl.meta); rep(m, mem, am, Val::Mut(l), t, bs, yes(bs.len())) }),
{
    lemma_split(pl.p, pl.meta);
}

/// What a completed `Drop` did in `sem`.
pub proof fn lemma_old_drop(m: MirCrate, pol: CallPolicy, b: Body, s: Set<nat>, p: Place, target: BasicBlockIdx, unwind: Json, fr: Frame, fuel: nat)
    requires
        ({
            let t = TerminatorKind::Drop { place: p, target, unwind };
            term_ok(m, pol, b, t) && plain_term(m, pol, b, t) && callees_in(m, pol, b, t, s) && step_term(m, pol, b, t, fr, fuel) is Jump
        }),
    ensures
        ({
            let j = step_term(m, pol, b, TerminatorKind::Drop { place: p, target, unwind }, fr, fuel);
            &&& j->Jump_0 == target as nat
            &&& eval_place(fr, p) matches Some((q, _)) && q is At && (place_ty(m, b, p) matches Some(ty) && (drop_row(m, ty) matches Some(d) && if d.empty { j->Jump_1 == fr } else {
                glue_of(m, d.glue) matches Some((i, gb)) && s.contains(i) && inst_idx(m, d.glue) == Some(i) && inst_body(m, i) == Some(gb) && leaf_of(m.insts@[i as int]) is None && is_mut_ref(m, gb.locals@[1].ty)
                    && pointee(m, gb.locals@[1].ty) == Some(ty) && (body_call(m, pol, i, gb, seq![Val::Mut(q->At_0)], fr, fuel) matches Ok((_, f2, _, _)) && f2 == j->Jump_1)
            }))
        }),
{
    hide(run_block); hide(mir_run); hide(crate::sem::call_step); hide(crate::sem::switch_step); hide(crate::sem::assert_step); hide(crate::sem::leaf_call); hide(eval_place);
    hide(leaf_of); hide(inst_body); hide(crate::sem::sig_ok); hide(crate::sem::place_ok); hide(place_ty); hide(drop_row); hide(inst_idx); hide(is_mut_ref); hide(pointee); hide(vec_int);
}

pub proof fn lemma_term_drop(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, b: Body, f: EFr, p: Place, target: BasicBlockIdx, unwind: Json, d: DropRow)
    requires place(m, e, b, mem, f, p) matches Ok(pl) ==> drop_row(m, pl.ty) == Some(d) && (rigid(m, pl.ty) is Some && rigid(m, pl.ty)->Some_0 is Dynamic ==> pl.meta is None),
    ensures
        ({
            let st = term(m, e, c, b, mem, f, TerminatorKind::Drop { place: p, target, unwind });
            match place(m, e, b, mem, f, p) {
                Ok(pl) => if rigid(m, pl.ty) is Some && rigid(m, pl.ty)->Some_0 is Dynamic { bad(st) } else if d.empty { st == at(c, mem, f, target as nat) } else {
                    inst_idx(m, d.glue) matches Some(i) ==> st == call(m, e, c, mem, f, Tgt { j: i, vs: seq![EV { ty: pl.ty, bs: ptr_bs(pl.p, pl.meta) }], g: None }, None, Some(target as nat))
                },
                Err(r) => st == stop(c, r),
            }
        }),
{
    hide(place); hide(call); hide(inst_idx); hide(drop_row); hide(rigid);
}


// ------------------------------------------------------------------ blocks


/// A jump stays among the blocks reached.
pub proof fn lemma_succ(m: MirCrate, pol: CallPolicy, b: Body, t: TerminatorKind, fr: Frame, fuel: nat, r: Set<nat>)
    requires succs_in(t, r), step_term(m, pol, b, t, fr, fuel) is Jump,
    ensures r.contains(step_term(m, pol, b, t, fr, fuel)->Jump_0),
{
    hide(run_block); hide(mir_run); hide(body_call); hide(crate::sem::leaf_call);
    broadcast use crate::look::lemma_find_spec;
}

/// One block of `sem`.
pub proof fn lemma_old_block(m: MirCrate, pol: CallPolicy, b: Body, bb: nat, fr: Frame, fuel: nat)
    requires run_block(m, pol, b, bb, fr, fuel) is Done,
    ensures
        ({
            let k = b.blocks@[bb as int];
            let t = k.terminator.kind;
            let o = run_block(m, pol, b, bb, fr, fuel)->Done_0;
            &&& fuel > 0 && bb < b.blocks@.len() && block_ok(m, pol, b, k)
            &&& exec_stmts(m, b, fr, k.statements@, k.statements@.len()) matches Some((f1, _, _)) && if t is Return { o == f1 } else {
                step_term(m, pol, b, t, f1, fuel) matches Step::Jump(k2, f2, _, _) && run_block(m, pol, b, k2, f2, (fuel - 1) as nat) is Done && run_block(m, pol, b, k2, f2, (fuel - 1) as nat)->Done_0 == o
            }
        }),
{
    hide(mir_run); hide(body_call); hide(crate::sem::call_step); hide(crate::sem::drop_step); hide(crate::sem::switch_step); hide(crate::sem::assert_step); hide(crate::sem::leaf_call);
    hide(exec_stmts);
    let k = b.blocks@[bb as int];
    if let Some((f1, _, _)) = exec_stmts(m, b, fr, k.statements@, k.statements@.len()) {
        if k.terminator.kind is Return { lemma_old_return(m, pol, b, f1, fuel); } else { lemma_not_done(m, pol, b, k.terminator.kind, f1, fuel); }
    }
}

pub proof fn lemma_old_return(m: MirCrate, pol: CallPolicy, b: Body, fr: Frame, fuel: nat)
    ensures step_term(m, pol, b, TerminatorKind::Return, fr, fuel) == Step::Stop(Out::Done(fr, seq![], 1)),
{
    hide(run_block); hide(mir_run); hide(body_call); hide(crate::sem::call_step); hide(crate::sem::drop_step); hide(crate::sem::switch_step); hide(crate::sem::assert_step);
    hide(crate::sem::leaf_call);
}

/// One block of `sem_eff`.
pub proof fn lemma_new_block(m: MirCrate, e: EEnv, c: Cfg, b: Body)
    requires c.stk.len() > 0, inst_body(m, c.stk.last().inst) == Some(b), c.stk.last().bb < b.blocks@.len(),
    ensures
        ({
            let k = b.blocks@[c.stk.last().bb as int];
            step(m, e, c) == match stmts(m, e, b, c.mem, c.stk.last(), k.statements@, k.statements@.len()) { Ok((m1, f1)) => term(m, e, c, b, m1, f1, k.terminator.kind), Err(r) => stop(c, r) }
        }),
{
    hide(stmts); hide(term);
}

/// A block that jumps, and the run from there.
pub proof fn lemma_chain(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, f: EFr, b: Body, am: AMap, a1: AMap, t: nat, fr1: Frame, fr: Frame, lo: nat, g1: Got, g2: Got) -> (g: Got)
    requires
        c.stk.len() > 0, foot(m, c.mem, mem, am.slots, lo), a1.slots == am.slots, same_act(c.stk.last(), f), jumped(m, e, step(m, e, c), c, mem, f, b, a1, t, fr1, lo, g1),
        !bad(iter(m, e, c, 1 + g1.k)) ==> fin(m, e, g1.c, b, g1.am, fr, lo, g2),
    ensures fin(m, e, c, b, am, fr, lo, g),
{
    hide(ctx); hide(foot); hide(step); hide(ret); hide(iter);
    reveal(jumped); reveal(fin);
    lemma_iter_one(m, e, c);
    lemma_iter_add(m, e, c, 1, g1.k);
    lemma_iter_add(m, e, c, 1 + g1.k, g2.k);
    if bad(iter(m, e, c, 1 + g1.k)) { return Got { k: 1 + g1.k, ..g1 }; }
    if !bad(iter(m, e, g1.c, g2.k)) {
        lemma_foot_trans(m, c.mem, mem, g1.mem, am.slots, lo);
        lemma_foot_trans(m, c.mem, g1.mem, g2.mem, am.slots, lo);
    }
    Got { k: 1 + g1.k + g2.k, ..g2 }
}

/// What a jump that did not end badly says.
pub proof fn lemma_jumped(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, f: EFr, b: Body, am: AMap, a1: AMap, t: nat, fr: Frame, lo: nat, g: Got)
    requires c.stk.len() > 0, jumped(m, e, step(m, e, c), c, mem, f, b, a1, t, fr, lo, g), !bad(iter(m, e, c, 1 + g.k)), lo <= mem.objs.len(), same_act(c.stk.last(), f),
    ensures
        g.c.stk.len() > 0, g.c.stk.last() == g.f, g.c.mem == g.mem, g.f.bb == t, g.f.inst == c.stk.last().inst, lo <= g.mem.objs.len(), ctx(m, e, g.mem, b, g.f, g.am, fr, lo),
{
    hide(ctx); hide(step); hide(iter);
    reveal(jumped);
    lemma_iter_one(m, e, c);
    lemma_iter_add(m, e, c, 1, g.k);
}


/// What a plain closed set says of one of its blocks.
pub proof fn lemma_block_ok(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, j: nat, b: Body, bb: nat)
    requires plain(m, pol, s, rs), s.contains(j), inst_body(m, j) == Some(b), rs(j).contains(bb),
    ensures
        ({
            let k = b.blocks@[bb as int];
            let (ss, t) = (k.statements@, k.terminator.kind);
            bb < b.blocks@.len() && term_ok(m, pol, b, t) && plain_term(m, pol, b, t) && callees_in(m, pol, b, t, s) && succs_in(t, rs(j)) && stmts_kinds(ss)
                && forall|i: int| 0 <= i < ss.len() ==> stmt_ok(m, b, #[trigger] ss[i]) && plain_stmt(m, b, ss[i])
        }),
{
    hide(step_term); hide(run_block); hide(mir_run); hide(body_call); hide(crate::sem::call_step); hide(crate::sem::drop_step); hide(crate::sem::switch_step); hide(crate::sem::assert_step);
    hide(crate::sem::leaf_call); hide(plain_stmt); hide(plain_term); hide(term_ok); hide(callees_in); hide(succs_in); hide(inst_body); hide(crate::sem::sig_ok); hide(crate::sem::locals_ok);
    reveal(block_ok);
    assert(body_in(m, pol, s, rs, j));
    let ss = b.blocks@[bb as int].statements@;
    assert forall|i: int| 0 <= i < ss.len() implies !((#[trigger] ss[i]).kind is SetDiscriminant) && !(ss[i].kind is Intrinsic) by { assert(stmt_ok(m, b, ss[i])); }
}

pub open spec fn stmts_kinds(ss: Seq<Statement>) -> bool { forall|i: int| 0 <= i < ss.len() ==> !((#[trigger] ss[i]).kind is SetDiscriminant) && !(ss[i].kind is Intrinsic) }

/// Only `Return` ends an activation.
pub proof fn lemma_not_done(m: MirCrate, pol: CallPolicy, b: Body, t: TerminatorKind, fr: Frame, fuel: nat)
    requires !(t is Return),
    ensures !(step_term(m, pol, b, t, fr, fuel) matches Step::Stop(Out::Done(_, _, _))),
{
    hide(run_block); hide(mir_run); hide(crate::sem::leaf_call);
}

/// `Return` in `sem_eff`.
pub proof fn lemma_term_return(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, f: EFr)
    ensures term(m, e, c, b, mem, f, TerminatorKind::Return) == ret(m, e, c, b, mem, f),
{
    hide(ret); hide(oper); hide(opers); hide(place); hide(call);
}

/// The frame `sem` goes on with after a completed `Call`.
pub proof fn lemma_call_out(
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
            let r = body_call(m, pol, i, inst_body(m, i)->Some_0, eval_ops(m, fr, args@, args@.len())->Some_0.0, fr, fuel);
            put_ret(r->Ok_0.1, Some(eval_place(fr, destination)->Some_0.0->At_0), r->Ok_0.0) == Some(j->Jump_1)
        }),
{
    hide(eval_ops); hide(eval_place); hide(inst_body); hide(vstore); hide(is_leaf); hide(run_block); hide(mir_run); hide(crate::sem::call_step); hide(step_term); hide(body_call);
    hide(callee_of); hide(term_ok); hide(plain_term); hide(crate::sem::args_typed); hide(leaf_of); hide(rust_call); hide(put_ret);
    lemma_old_call_step(m, pol, b, func, args, destination, target, unwind, fr, fuel);
    lemma_call_ok(m, pol, b, func, args, destination, target, unwind);
    lemma_call_put(m, pol, b, func, args@, destination, target->Some_0 as nat, fr, fuel, i, ga, inst_body(m, i)->Some_0);
}

} // verus!
