//! A callee's return, for the proof of `sem_eff_agree`.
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
use crate::sem_eff_agree_u::*;
use vstd::prelude::*;

verus! {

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

} // verus!
