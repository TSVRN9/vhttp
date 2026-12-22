//! A callee's entry, for the proof of `sem_eff_agree`.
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

pub proof fn lemma_callee_args(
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

pub proof fn lemma_first(m: MirCrate, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, i: nat, b: Body)
    requires world(m, pol, s, rs), s.contains(i), inst_body(m, i) == Some(b),
    ensures b.spread_arg is None, rs(i).contains(0),
{
    reveal(world);
    assert(body_in(m, pol, s, rs, i));
}

pub proof fn lemma_callee_head(m: MirCrate, e: EEnv, pol: CallPolicy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, c: Cfg, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, a: Ca, fuel: nat) -> (h: Result<Got, Cs>)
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

} // verus!
