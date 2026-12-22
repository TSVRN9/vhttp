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
#[allow(unused_imports)]
use crate::sem_eff_agree_m::*;
#[allow(unused_imports)]
use crate::sem_eff_agree_q::*;
#[allow(unused_imports)]
use crate::sem_eff_agree_l::*;
use vstd::prelude::*;

verus! {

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
