//! Termination of a bounded root from its cost certificate: at any fuel past the certified bound a run ends in `Done`,
//! `Panic` or `Stuck` (`theorem_total`), so a `bounded` line's root cannot be vacuous because its runs diverge or leave the
//! subset. `ctcore::cost`'s theorem bounds completed runs only. Here the certificate's potential is the measure: every
//! block pays its terminator's step, so it falls by at least 1 per block entered and per call, as fuel does, and the
//! simulation (`sim_run`) keeps the MIR run at a core frame where the certificate holds. What stays open is
//! `Stuck`: UB, or a mis-shaped value.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::pipeline::{lemma_entry_poly, run_ends, total_mir};
#[allow(unused_imports)]
use crate::policy::*;
#[allow(unused_imports)]
use crate::lower::FnInfo;
#[allow(unused_imports)]
use crate::rel::*;
#[allow(unused_imports)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::sim::*;
#[allow(unused_imports)]
use crate::sim_call::*;
#[allow(unused_imports)]
use crate::sim_entry::*;
#[allow(unused_imports)]
use crate::sim_exec::*;
#[allow(unused_imports)]
use crate::sim_op::*;
#[allow(unused_imports)]
use crate::sim_run::*;
#[allow(unused_imports)]
use crate::sim_stmt::*;
#[cfg(verus_keep_ghost)]
use ctcore::cost::{all_cert_for, block_step_ok, call_out_ok, cert_for, facts_hold, frame_len_ok, poly_val, Cert, Poly};
#[cfg(verus_keep_ghost)]
use ctcore::ct::{ok_prog, ok_term, plc, wf_term, FnLab};
#[cfg(verus_keep_ghost)]
use ctcore::sem::with_locals;
#[allow(unused_imports)]
use ctcore::sem::{Event, Frame, Val};
#[allow(unused_imports)]
use ctcore::syntax as c;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ core: the potential falls

/// The certified program: what `theorem_cost` requires of it.
pub open spec fn certified(p: c::Program, ls: Seq<FnLab>, certs: Seq<Cert>, sums: Seq<Option<Poly>>) -> bool {
    ok_prog(p, ls) && certs.len() == p.fns@.len() && sums.len() == p.fns@.len() && all_cert_for(p, certs, sums)
}

/// Core frame `fr` at the start of block `b` of fn `f` is one the certificate speaks of.
pub open spec fn live(p: c::Program, ls: Seq<FnLab>, certs: Seq<Cert>, sums: Seq<Option<Poly>>, f: nat, b: nat, fr: Frame) -> bool {
    f < p.fns@.len() && sums[f as int] is Some && plc(p, ls, f, fr) && facts_hold(fr, certs[f as int].blocks@[b as int].facts@)
        && frame_len_ok(fr)
}

pub open spec fn pot(certs: Seq<Cert>, f: nat, b: nat, fr: Frame) -> nat { poly_val(fr, certs[f as int].blocks@[b as int].pot) }

/// The certificate at a live block, and what holds after its statements.
proof fn lemma_live(p: c::Program, ls: Seq<FnLab>, certs: Seq<Cert>, sums: Seq<Option<Poly>>, f: nat, b: nat, fr: Frame)
    requires certified(p, ls, certs, sums), live(p, ls, certs, sums, f, b, fr), b < p.fns@[f as int].blocks@.len(),
    ensures ({
        let blk = p.fns@[f as int].blocks@[b as int];
        let f1 = ctcore::sem::exec_stmts(blk.stmts@, 0, fr).0;
        &&& block_step_ok(p, f, b, certs[f as int], sums, fr)
        &&& plc(p, ls, f, f1) && frame_len_ok(f1) && ok_term(p, ls, f, blk.term) && wf_term(p, f, blk.term)
    }),
{
    hide(ok_prog);
    hide(ctcore::sem::exec_stmts);
    reveal(all_cert_for);
    assert(cert_for(p, f, certs[f as int], sums));
    ctcore::cost::lemma_plc_block(p, ls, f, b, fr);
    ctcore::cost::lemma_exec_stmts_len_ok(p.fns@[f as int].blocks@[b as int].stmts@, 0, fr);
}

/// A fn's summary is its entry block's potential, where no fact is owed.
proof fn lemma_entry_pot(p: c::Program, certs: Seq<Cert>, sums: Seq<Option<Poly>>, g: nat, fr: Frame)
    requires all_cert_for(p, certs, sums), g < p.fns@.len(), sums[g as int] is Some,
    ensures facts_hold(fr, certs[g as int].blocks@[0].facts@), poly_val(fr, sums[g as int]->Some_0) == pot(certs, g, 0, fr),
{
    reveal(all_cert_for);
    assert(cert_for(p, g, certs[g as int], sums));
    ctcore::cost::lemma_monos_view(fr, sums[g as int]->Some_0.monos@, certs[g as int].blocks@[0].pot.monos@);
}

/// The successor of a live block is live and its potential is lower.
proof fn lemma_next_pays(p: c::Program, ls: Seq<FnLab>, certs: Seq<Cert>, sums: Seq<Option<Poly>>, f: nat, b: nat, fr: Frame, fuel: nat)
    requires certified(p, ls, certs, sums), live(p, ls, certs, sums, f, b, fr), b < p.fns@[f as int].blocks@.len(),
        core_next(p, f, b, fr, fuel) is Some,
    ensures ({
        let (t, f2) = core_next(p, f, b, fr, fuel)->Some_0;
        live(p, ls, certs, sums, f, t, f2) && pot(certs, f, t, f2) < pot(certs, f, b, fr)
    }),
{
    hide(ok_prog);
    hide(plc);
    hide(frame_len_ok);
    hide(ctcore::sem::exec_stmts);
    hide(ctcore::sem::run_from);
    hide(ctcore::sem::call_enter);
    hide(ctcore::sem::call_leave);
    hide(ctcore::sem::exec_intr);
    lemma_live(p, ls, certs, sums, f, b, fr);
    let blk = p.fns@[f as int].blocks@[b as int];
    let f1 = ctcore::sem::exec_stmts(blk.stmts@, 0, fr).0;
    match blk.term {
        c::Term::Call(c::Callee::Intr(k), args, dst, _) => {
            ctcore::ct_lemmas::lemma_plc_intr(p, ls, f, f1, k, args@, dst);
            ctcore::cost::lemma_intr_len_ok(k, f1, args@, dst);
        },
        c::Term::Call(c::Callee::Fn(_), _, _, _) => lemma_call_pays(p, ls, certs, sums, f, b, fr, fuel),
        _ => {},
    }
}

/// `lemma_next_pays` after a call of a fn: the callee's run stays within its summary (`cost_from`).
proof fn lemma_call_pays(p: c::Program, ls: Seq<FnLab>, certs: Seq<Cert>, sums: Seq<Option<Poly>>, f: nat, b: nat, fr: Frame, fuel: nat)
    requires certified(p, ls, certs, sums), live(p, ls, certs, sums, f, b, fr), b < p.fns@[f as int].blocks@.len(),
        core_next(p, f, b, fr, fuel) is Some,
        p.fns@[f as int].blocks@[b as int].term matches c::Term::Call(c::Callee::Fn(_), _, _, _),
    ensures ({
        let (t, f2) = core_next(p, f, b, fr, fuel)->Some_0;
        live(p, ls, certs, sums, f, t, f2) && pot(certs, f, t, f2) < pot(certs, f, b, fr)
    }),
{
    hide(ok_prog);
    hide(plc);
    hide(frame_len_ok);
    hide(ctcore::sem::exec_stmts);
    hide(ctcore::sem::run_from);
    hide(ctcore::sem::call_enter);
    hide(ctcore::sem::call_leave);
    hide(poly_val);
    lemma_enter_pays(p, ls, certs, sums, f, b, fr);
    lemma_live(p, ls, certs, sums, f, b, fr);
    let blk = p.fns@[f as int].blocks@[b as int];
    let f1 = ctcore::sem::exec_stmts(blk.stmts@, 0, fr).0;
    if let c::Term::Call(c::Callee::Fn(h), args, dst, next) = blk.term {
        let (cf, wb, _) = ctcore::sem::call_enter(p, h as nat, f1, args@);
        ctcore::cost::lemma_plc_enter(p, ls, f, h, args, dst, next, f1);
        lemma_entry_pot(p, certs, sums, h as nat, cf);
        let n1 = (fuel - 1) as nat;
        ctcore::cost::cost_from(p, ls, certs, sums, h as nat, 0, cf, n1);
        ctcore::cost::lemma_plc_reachable(p, ls, h as nat, 0, cf, n1);
        ctcore::cost::lemma_run_len_ok(p, h as nat, 0, cf, n1);
        let (out, _, n) = ctcore::sem::run_from(p, h as nat, 0, cf, n1)->Some_0;
        ctcore::ct_lemmas::lemma_plc_call_leave(p, ls, f, h as nat, f1, out, wb, dst);
        ctcore::cost::lemma_call_leave_len_ok(f1, out, wb, dst);
        assert(call_out_ok(certs[f as int], next as nat, pot(certs, f, b, fr), blk.stmts@.len(), f1, wb, dst, out, n));
    }
}

/// The callee of a live call block is live at its entry, below the caller's potential.
proof fn lemma_enter_pays(p: c::Program, ls: Seq<FnLab>, certs: Seq<Cert>, sums: Seq<Option<Poly>>, f: nat, b: nat, fr: Frame)
    requires certified(p, ls, certs, sums), live(p, ls, certs, sums, f, b, fr), b < p.fns@[f as int].blocks@.len(),
        p.fns@[f as int].blocks@[b as int].term matches c::Term::Call(c::Callee::Fn(_), _, _, _),
    ensures ({
        let term = p.fns@[f as int].blocks@[b as int].term;
        let h = term->Call_0->Fn_0 as nat;
        let cf = ctcore::sem::call_enter(p, h, ctcore::sem::exec_stmts(p.fns@[f as int].blocks@[b as int].stmts@, 0, fr).0, term->Call_1@).0;
        live(p, ls, certs, sums, h, 0, cf) && pot(certs, h, 0, cf) < pot(certs, f, b, fr)
    }),
{
    hide(ok_prog);
    hide(plc);
    hide(frame_len_ok);
    hide(ctcore::sem::exec_stmts);
    hide(ctcore::sem::call_enter);
    hide(ctcore::sem::call_leave);
    hide(poly_val);
    lemma_live(p, ls, certs, sums, f, b, fr);
    let blk = p.fns@[f as int].blocks@[b as int];
    let f1 = ctcore::sem::exec_stmts(blk.stmts@, 0, fr).0;
    if let c::Term::Call(c::Callee::Fn(h), args, dst, next) = blk.term {
        let (cf, wb, _) = ctcore::sem::call_enter(p, h as nat, f1, args@);
        ctcore::cost::lemma_plc_enter(p, ls, f, h, args, dst, next, f1);
        ctcore::cost::lemma_call_enter_len_ok(p, h as nat, f1, args@);
        assert(sums[h as int] is Some);
        lemma_entry_pot(p, certs, sums, h as nat, cf);
        assert(call_out_ok(certs[f as int], next as nat, pot(certs, f, b, fr), blk.stmts@.len(), f1, wb, dst, cf, pot(certs, h as nat, 0, cf)));
    }
}

// ------------------------------------------------------------------ MIR: a step that runs out of fuel does so in a callee

/// Instance `j`'s run from its entry on arguments `vs` of a caller at `fr`.
pub open spec fn callee_run(m: MirCrate, pol: CallPolicy, j: nat, vs: Seq<Val>, fr: Frame, fuel: nat) -> Out {
    mir_run(m, pol, j, mir_entry(m, j, vs, call_slots(m, inst_body(m, j)->Some_0, fr, vs)), (fuel - 1) as nat)
}

proof fn lemma_bc_fuel(m: MirCrate, pol: CallPolicy, j: nat, cb: Body, vs: Seq<Val>, fr: Frame, fuel: nat)
    requires fuel > 0, inst_body(m, j) == Some(cb), body_call(m, pol, j, cb, vs, fr, fuel) == Err::<(Val, Frame, Seq<Event>, nat), Out>(Out::Fuel),
    ensures args_ok(m, cb, fr, vs), callee_run(m, pol, j, vs, fr, fuel) is Fuel,
{
    hide(return_to);
}

proof fn lemma_call_fuel(m: MirCrate, pol: CallPolicy, b: Body, func: Operand, args: Seq<Operand>, dest: Place, tb: nat, fr: Frame, fuel: nat)
    requires fuel > 0, call_step(m, pol, b, func, args, dest, tb, fr, fuel) == Step::Stop(Out::Fuel),
    ensures ({
        let (j, gargs) = callee_of(m, func)->Some_0;
        let vs = eval_ops(m, fr, args, args.len())->Some_0.0;
        &&& callee_of(m, func) is Some && eval_ops(m, fr, args, args.len()) is Some && inst_body(m, j) is Some
        &&& !is_leaf(m, pol, m.insts@[j as int].key@, gargs)
        &&& args_ok(m, inst_body(m, j)->Some_0, fr, vs) && callee_run(m, pol, j, vs, fr, fuel) is Fuel
    }),
{
    hide(is_leaf);
    hide(leaf_call);
    hide(eval_ops);
    hide(eval_place);
    hide(inst_body);
    hide(store);
    hide(args_ok);
    let (j, _) = callee_of(m, func)->Some_0;
    let vs = eval_ops(m, fr, args, args.len())->Some_0.0;
    if let Some(cb) = inst_body(m, j) {
        if body_call(m, pol, j, cb, vs, fr, fuel) == Err::<(Val, Frame, Seq<Event>, nat), Out>(Out::Fuel) { lemma_bc_fuel(m, pol, j, cb, vs, fr, fuel); }
    }
}

proof fn lemma_drop_fuel(m: MirCrate, pol: CallPolicy, b: Body, place: Place, tb: nat, fr: Frame, fuel: nat)
    requires fuel > 0, drop_step(m, pol, b, place, tb, fr, fuel) == Step::Stop(Out::Fuel),
    ensures ({
        let t = place_ty(m, b, place)->Some_0;
        let d = drop_row(m, t)->Some_0;
        let (jg, gb) = glue_of(m, d.glue)->Some_0;
        let l = eval_place(fr, place)->Some_0.0->At_0;
        &&& place_ty(m, b, place) is Some && drop_row(m, t) is Some && !(d.empty || vec_flat(m, t)) && glue_of(m, d.glue) is Some
        &&& eval_place(fr, place) is Some && eval_place(fr, place)->Some_0.0 == PRes::At(l) && inst_body(m, jg) == Some(gb)
        &&& args_ok(m, gb, fr, seq![Val::Mut(l)]) && callee_run(m, pol, jg, seq![Val::Mut(l)], fr, fuel) is Fuel
    }),
{
    hide(args_ok);
    hide(eval_place);
    hide(place_ty);
    hide(drop_row);
    hide(vec_flat);
    if let (Some(t), Some((PRes::At(l), _))) = (place_ty(m, b, place), eval_place(fr, place)) {
        if let Some(d) = drop_row(m, t) {
            if let Some((jg, gb)) = glue_of(m, d.glue) {
                if body_call(m, pol, jg, gb, seq![Val::Mut(l)], fr, fuel) == Err::<(Val, Frame, Seq<Event>, nat), Out>(Out::Fuel) {
                    lemma_bc_fuel(m, pol, jg, gb, seq![Val::Mut(l)], fr, fuel);
                }
            }
        }
    }
}

// ------------------------------------------------------------------ the callee's image

/// The callee whose run gave `Fuel`: instance `j2` at MIR frame `me`, imaged by core fn `h` (marks `rh`), which core's
/// block calls from `fct`.
pub ghost struct Callee { pub j2: nat, pub h: nat, pub rh: Seq<bool>, pub me: Frame }

pub open spec fn callee_ok(m: MirCrate, pol: Policy, ord: Seq<usize>, p: c::Program, ct: c::Term, fct: Frame, fuel: nat, x: Callee) -> bool {
    let cf = ctcore::sem::call_enter(p, x.h, fct, ct->Call_1@).0;
    &&& ct is Call && ct->Call_0 is Fn && ct->Call_0->Fn_0 as nat == x.h
    &&& body_sim_pre(m, pol, ord, x.j2, p, x.h, x.rh) && x.rh.len() > 0 && x.rh[0]
    &&& fr_rel(x.me, cf) && x.me.locals.len() == inst_body(m, x.j2)->Some_0.locals@.len() && cf.locals.len() == p.fns@[x.h as int].locals@.len()
    &&& mir_run(m, cpol(pol), x.j2, x.me, (fuel - 1) as nat) is Fuel
}

proof fn lemma_callee(m: MirCrate, pol: Policy, ord: Seq<usize>, p: c::Program, ct: c::Term, h: nat, j2: nat, f1: Frame, fct: Frame, vs: Seq<Val>, fuel: nat)
    -> (x: Callee)
    requires prog_ok(m, pol, ord, p), h < ord.len(), ord[h as int] as nat == j2, inst_body(m, j2) is Some,
        ct is Call && ct->Call_0 is Fn && ct->Call_0->Fn_0 as nat == h,
        args_ok(m, inst_body(m, j2)->Some_0, f1, vs), fr_rel(f1, fct), ctcore::sem::op_vals(fct, ct->Call_1@) == vs,
        callee_run(m, cpol(pol), j2, vs, f1, fuel) is Fuel,
    ensures callee_ok(m, pol, ord, p, ct, fct, fuel, x),
{
    hide(ctcore::sem::call_enter);
    hide(ctcore::sem::op_vals);
    hide(mir_entry);
    hide(call_slots);
    hide(lowers_body);
    hide(mir_run);
    hide(fr_rel);
    hide(args_ok);
    let cb = inst_body(m, j2)->Some_0;
    assert(fn_ok(m, pol, ord, p, h as int));
    let rh = choose|rh: Seq<bool>| lowers_body(m, pol, ord, ord[h as int] as nat, p.fns@[h as int], rh);
    lemma_lb_entry(m, pol, ord, j2, p.fns@[h as int], rh);
    lemma_call_entry(m, j2, cb, p, h, f1, fct, ct->Call_1@, vs);
    Callee { j2, h, rh, me: mir_entry(m, j2, vs, call_slots(m, cb, f1, vs)) }
}

/// A call that runs out of fuel does so in its callee, whose image core calls at the same point.
#[verifier::spinoff_prover]
proof fn lemma_call_callee(m: MirCrate, pol: Policy, ord: Seq<usize>, b: Body, func: Operand, args: Seq<Operand>, dest: Place, tb: BasicBlockIdx,
    pre: Seq<c::Stmt>, base: nat, ct: c::Term, f1: Frame, fcs: Frame, fuel: nat, p: c::Program) -> (x: Callee)
    requires prog_ok(m, pol, ord, p), lowers_call(m, pol, ord, b, func, args, dest, tb, pre, base, ct), fr_rel(f1, fcs), f1.locals.len() <= base,
        fcs.locals.len() >= base + pre.len(), fuel > 0,
        call_step(m, cpol(pol), b, func, args, dest, tb as nat, f1, fuel) == Step::Stop(Out::Fuel),
    ensures callee_ok(m, pol, ord, p, ct, ctcore::sem::exec_stmts(pre, 0, fcs).0, fuel, x),
{
    hide(call_step);
    hide(lowers_ops);
    hide(lowers_place);
    hide(fr_rel);
    hide(callee_ok);
    hide(callee_run);
    hide(prog_ok);
    hide(args_ok);
    hide(eval_ops);
    hide(is_leaf);
    hide(ctcore::sem::op_vals);
    hide(ctcore::sem::exec_stmts);
    lemma_call_fuel(m, cpol(pol), b, func, args, dest, tb as nat, f1, fuel);
    lemma_ops(m, b, f1, fcs, args, ct->Call_1@, pre, base);
    let vs = eval_ops(m, f1, args, args.len())->Some_0.0;
    lemma_callee(m, pol, ord, p, ct, ct->Call_0->Fn_0 as nat, callee_of(m, func)->Some_0.0, f1, ctcore::sem::exec_stmts(pre, 0, fcs).0, vs, fuel)
}

/// A drop that runs out of fuel does so in its glue, whose image core calls at the same point.
proof fn lemma_drop_callee(m: MirCrate, pol: Policy, ord: Seq<usize>, b: Body, nloc: nat, ncore: nat, place: Place, target: BasicBlockIdx,
    pre: Seq<c::Stmt>, ct: c::Term, f1: Frame, fcs: Frame, fuel: nat, p: c::Program) -> (x: Callee)
    requires prog_ok(m, pol, ord, p), lowers_drop(m, ord, b, nloc, ncore, place, target, pre, ct),
        fr_rel(f1, fcs), f1.locals.len() == nloc, fcs.locals.len() == ncore, fuel > 0,
        drop_step(m, cpol(pol), b, place, target as nat, f1, fuel) == Step::Stop(Out::Fuel),
    ensures callee_ok(m, pol, ord, p, ct, ctcore::sem::exec_stmts(pre, 0, fcs).0, fuel, x),
{
    hide(drop_step);
    hide(lowers_place);
    hide(fr_rel);
    hide(callee_ok);
    hide(callee_run);
    hide(prog_ok);
    hide(args_ok);
    hide(eval_place);
    hide(ctcore::sem::exec_stmts);
    lemma_drop_fuel(m, cpol(pol), b, place, target as nat, f1, fuel);
    let d = drop_row(m, place_ty(m, b, place)->Some_0)->Some_0;
    let jg = glue_of(m, d.glue)->Some_0.0;
    let x = pre[0]->Assign_0.local as nat;
    lemma_noidx_ev(f1, place);
    let l = eval_place(f1, place)->Some_0.0->At_0;
    lemma_drop_ref(m, b, place, pre, x, f1, fcs, l);
    let fct = with_locals(fcs, fcs.locals.update(x as int, Val::Mut(l)));
    lemma_eval_tmp(fct, ct->Call_1@[0], x);
    assert(ctcore::sem::op_vals(fct, ct->Call_1@) =~= seq![Val::Mut(l)]);
    lemma_callee(m, pol, ord, p, ct, ct->Call_0->Fn_0 as nat, jg, f1, fct, seq![Val::Mut(l)], fuel)
}

/// Core's frame before the terminator of block `bb` run from `fc`.
pub open spec fn pre_term(p: c::Program, g: nat, bb: nat, fc: Frame) -> Frame {
    ctcore::sem::exec_stmts(p.fns@[g as int].blocks@[bb as int].stmts@, 0, fc).0
}

/// A reached block that stops out of fuel at its terminator.
proof fn lemma_stop_callee(m: MirCrate, pol: Policy, ord: Seq<usize>, j: nat, p: c::Program, g: nat, r: Seq<bool>, bb: nat, fm: Frame, fc: Frame, fuel: nat)
    -> (x: Callee)
    requires body_sim_pre(m, pol, ord, j, p, g, r), blk_pre_ok(m, pol, ord, j, p, g, r, bb), fuel > 0,
        post_stmts(m, pol, j, p, g, bb, fm, fc, fuel),
        step_term(m, cpol(pol), inst_body(m, j)->Some_0, inst_body(m, j)->Some_0.blocks@[bb as int].terminator.kind,
            blk_f1(m, inst_body(m, j)->Some_0, bb, fm), fuel) == Step::Stop(Out::Fuel),
    ensures callee_ok(m, pol, ord, p, p.fns@[g as int].blocks@[bb as int].term, pre_term(p, g, bb, fc), fuel, x),
{
    hide(call_step);
    hide(drop_step);
    hide(exec_stmts);
    hide(ctcore::sem::exec_stmts);
    hide(xs);
    hide(fr_rel);
    hide(run_block);
    hide(lowers_call);
    hide(lowers_drop);
    hide(lowers_op);
    hide(ss_rel);
    hide(prog_ok);
    hide(callee_ok);
    hide(lowers_body);
    let b = inst_body(m, j)->Some_0;
    let cb = p.fns@[g as int];
    let (nloc, ncore) = (b.locals@.len(), cb.locals@.len());
    let ct = cb.blocks@[bb as int].term;
    let cs = cb.blocks@[bb as int].stmts@;
    let kind = b.blocks@[bb as int].terminator.kind;
    let lo = blk_lo(m, b, bb) as int;
    let pre = cs.subrange(lo, cs.len() as int);
    let f1 = blk_f1(m, b, bb, fm);
    let fcs = xs(cs, 0, lo, fc).0;
    let base = choose|base: nat| tmps_in(base, pre.len(), nloc, ncore) && #[trigger] lowers_term_at(m, pol, ord, b, nloc, ncore, kind, pre, ct, base);
    lemma_step_cd(m, cpol(pol), b, kind, f1, fuel);
    match kind {
        TerminatorKind::Call { func, args, destination, target: Some(tb), unwind: _ } =>
            lemma_call_callee(m, pol, ord, b, func, args@, destination, tb, pre, base, ct, f1, fcs, fuel, p),
        TerminatorKind::Drop { place, target, unwind: _ } =>
            lemma_drop_callee(m, pol, ord, b, nloc, ncore, place, target, pre, ct, f1, fcs, fuel, p),
        _ => { assert(false); arbitrary() },
    }
}

// ------------------------------------------------------------------ the induction

/// The hypotheses of the induction at block `bb`: its image is related, live and below `fuel` in potential.
pub open spec fn at_ok(m: MirCrate, pol: Policy, ord: Seq<usize>, p: c::Program, ls: Seq<FnLab>, certs: Seq<Cert>, sums: Seq<Option<Poly>>,
    j: nat, g: nat, r: Seq<bool>, bb: nat, fm: Frame, fc: Frame, fuel: nat) -> bool {
    &&& at_parts(m, pol, ord, j, p, g, r, bb, fm, fc)
    &&& live(p, ls, certs, sums, g, bb, fc) && pot(certs, g, bb, fc) < fuel
}

/// `at_ok`'s simulation part.
pub open spec fn at_parts(m: MirCrate, pol: Policy, ord: Seq<usize>, j: nat, p: c::Program, g: nat, r: Seq<bool>, bb: nat, fm: Frame, fc: Frame) -> bool {
    &&& body_sim_pre(m, pol, ord, j, p, g, r) && bb < r.len() && r[bb as int]
    &&& fr_rel(fm, fc) && fm.locals.len() == inst_body(m, j)->Some_0.locals@.len() && fc.locals.len() == p.fns@[g as int].locals@.len()
}

/// A reached block runs out of fuel only at its terminator or after its jump.
#[verifier::spinoff_prover]
proof fn lemma_block_fuel(m: MirCrate, pol: Policy, ord: Seq<usize>, j: nat, p: c::Program, g: nat, r: Seq<bool>, bb: nat, fm: Frame, fc: Frame, fuel: nat)
    requires at_parts(m, pol, ord, j, p, g, r, bb, fm, fc), fuel > 0,
        run_block(m, cpol(pol), inst_body(m, j)->Some_0, bb, fm, fuel) is Fuel,
    ensures blk_pre_ok(m, pol, ord, j, p, g, r, bb), post_stmts(m, pol, j, p, g, bb, fm, fc, fuel),
        ({
            let b = inst_body(m, j)->Some_0;
            let st = step_term(m, cpol(pol), b, b.blocks@[bb as int].terminator.kind, blk_f1(m, b, bb, fm), fuel);
            st == Step::Stop(Out::Fuel) || (st is Jump && run_block(m, cpol(pol), b, st->Jump_0, st->Jump_1, (fuel - 1) as nat) is Fuel)
        }),
{
    hide(step_term);
    hide(exec_stmts);
    hide(lowers_body);
    hide(prog_ok);
    hide(fr_rel);
    hide(ss_rel);
    hide(lowers_term);
    hide(xs);
    hide(ctcore::sem::exec_stmts);
    lemma_reached(m, pol, ord, j, p.fns@[g as int], r, bb);
    assert(exec_stmts(m, inst_body(m, j)->Some_0, fm, inst_body(m, j)->Some_0.blocks@[bb as int].statements@,
        inst_body(m, j)->Some_0.blocks@[bb as int].statements@.len()) is Some);
    lemma_block_pre(m, pol, ord, j, p, g, r, bb, fm, fc, fuel);
}

/// A jump's target meets the hypotheses at one less fuel.
proof fn lemma_jump_at(m: MirCrate, pol: Policy, ord: Seq<usize>, p: c::Program, ls: Seq<FnLab>, certs: Seq<Cert>, sums: Seq<Option<Poly>>,
    j: nat, g: nat, r: Seq<bool>, bb: nat, fm: Frame, fc: Frame, fuel: nat) -> (fnext: Frame)
    requires at_ok(m, pol, ord, p, ls, certs, sums, j, g, r, bb, fm, fc, fuel), certified(p, ls, certs, sums), fuel > 0,
        blk_pre_ok(m, pol, ord, j, p, g, r, bb), post_stmts(m, pol, j, p, g, bb, fm, fc, fuel),
        step_term(m, cpol(pol), inst_body(m, j)->Some_0, inst_body(m, j)->Some_0.blocks@[bb as int].terminator.kind,
            blk_f1(m, inst_body(m, j)->Some_0, bb, fm), fuel) is Jump,
    ensures ({
        let b = inst_body(m, j)->Some_0;
        let st = step_term(m, cpol(pol), b, b.blocks@[bb as int].terminator.kind, blk_f1(m, b, bb, fm), fuel);
        at_ok(m, pol, ord, p, ls, certs, sums, j, g, r, st->Jump_0, st->Jump_1, fnext, (fuel - 1) as nat)
    }),
{
    hide(step_term);
    hide(run_block);
    hide(exec_stmts);
    hide(ctcore::sem::run_from);
    hide(lowers_body);
    hide(prog_ok);
    hide(fr_rel);
    hide(post_stmts);
    hide(blk_pre_ok);
    hide(certified);
    hide(live);
    hide(pot);
    hide(core_next);
    assert(bb < p.fns@[g as int].blocks@.len()) by { reveal(blk_pre_ok); }
    let kind = inst_body(m, j)->Some_0.blocks@[bb as int].terminator.kind;
    let fnext = if kind is Call { lemma_call_facts(m, pol, ord, j, p, g, r, bb, fm, fc, fuel) }
        else if kind is Drop { lemma_drop_facts(m, pol, ord, j, p, g, r, bb, fm, fc, fuel) }
        else { lemma_jump_facts(m, pol, ord, j, p, g, r, bb, fm, fc, fuel) };
    assert(jump_sim(m, pol, j, p, g, r, bb, fm, fc, fuel, fnext));
    lemma_next_pays(p, ls, certs, sums, g, bb, fc, fuel);
    fnext
}

/// A run that gives `Fuel` is its entry block's.
proof fn lemma_run_entry(m: MirCrate, pol: CallPolicy, i: nat, fr: Frame, fuel: nat)
    requires mir_run(m, pol, i, fr, fuel) is Fuel,
    ensures run_block(m, pol, inst_body(m, i)->Some_0, 0, fr, fuel) is Fuel,
{
}

/// A callee entered out of a block that meets the hypotheses meets them at one less fuel.
proof fn lemma_callee_at(m: MirCrate, pol: Policy, ord: Seq<usize>, p: c::Program, ls: Seq<FnLab>, certs: Seq<Cert>, sums: Seq<Option<Poly>>,
    j: nat, g: nat, r: Seq<bool>, bb: nat, fm: Frame, fc: Frame, fuel: nat, x: Callee)
    requires at_ok(m, pol, ord, p, ls, certs, sums, j, g, r, bb, fm, fc, fuel), certified(p, ls, certs, sums), fuel > 0,
        bb < p.fns@[g as int].blocks@.len(),
        callee_ok(m, pol, ord, p, p.fns@[g as int].blocks@[bb as int].term, pre_term(p, g, bb, fc), fuel, x),
    ensures at_ok(m, pol, ord, p, ls, certs, sums, x.j2, x.h, x.rh, 0, x.me,
            ctcore::sem::call_enter(p, x.h, pre_term(p, g, bb, fc), p.fns@[g as int].blocks@[bb as int].term->Call_1@).0, (fuel - 1) as nat),
        run_block(m, cpol(pol), inst_body(m, x.j2)->Some_0, 0, x.me, (fuel - 1) as nat) is Fuel,
{
    hide(run_block);
    hide(mir_run);
    hide(inst_body);
    hide(body_sim_pre);
    hide(ctcore::ct::ok_prog);
    hide(ctcore::sem::exec_stmts);
    hide(ctcore::sem::call_enter);
    hide(lowers_body);
    hide(prog_ok);
    hide(fr_rel);
    hide(certified);
    hide(live);
    hide(pot);
    lemma_enter_pays(p, ls, certs, sums, g, bb, fc);
    lemma_run_entry(m, cpol(pol), x.j2, x.me, (fuel - 1) as nat);
}

/// A reached block whose image is live, run on more fuel than its potential, does not run out.
proof fn lemma_no_fuel(m: MirCrate, pol: Policy, ord: Seq<usize>, p: c::Program, ls: Seq<FnLab>, certs: Seq<Cert>, sums: Seq<Option<Poly>>,
    j: nat, g: nat, r: Seq<bool>, bb: nat, fm: Frame, fc: Frame, fuel: nat)
    requires at_ok(m, pol, ord, p, ls, certs, sums, j, g, r, bb, fm, fc, fuel), certified(p, ls, certs, sums),
    ensures !(run_block(m, cpol(pol), inst_body(m, j)->Some_0, bb, fm, fuel) is Fuel),
    decreases fuel,
{
    hide(step_term);
    hide(run_block);
    hide(blk_f1);
    hide(at_ok);
    hide(certified);
    hide(post_stmts);
    hide(blk_pre_ok);
    hide(callee_ok);
    hide(ctcore::sem::call_enter);
    let b = inst_body(m, j)->Some_0;
    if run_block(m, cpol(pol), b, bb, fm, fuel) is Fuel {
        assert(fuel > 0) by { reveal(at_ok); }
        assert(at_parts(m, pol, ord, j, p, g, r, bb, fm, fc)) by { reveal(at_ok); }
        lemma_block_fuel(m, pol, ord, j, p, g, r, bb, fm, fc, fuel);
        let st = step_term(m, cpol(pol), b, b.blocks@[bb as int].terminator.kind, blk_f1(m, b, bb, fm), fuel);
        if st is Jump {
            let fnext = lemma_jump_at(m, pol, ord, p, ls, certs, sums, j, g, r, bb, fm, fc, fuel);
            lemma_no_fuel(m, pol, ord, p, ls, certs, sums, j, g, r, st->Jump_0, st->Jump_1, fnext, (fuel - 1) as nat);
        } else {
            assert(body_sim_pre(m, pol, ord, j, p, g, r)) by { reveal(at_ok); }
            let x = lemma_stop_callee(m, pol, ord, j, p, g, r, bb, fm, fc, fuel);
            assert(bb < p.fns@[g as int].blocks@.len()) by { reveal(blk_pre_ok); }
            lemma_callee_at(m, pol, ord, p, ls, certs, sums, j, g, r, bb, fm, fc, fuel, x);
            let cf = ctcore::sem::call_enter(p, x.h, pre_term(p, g, bb, fc), p.fns@[g as int].blocks@[bb as int].term->Call_1@).0;
            lemma_no_fuel(m, pol, ord, p, ls, certs, sums, x.j2, x.h, x.rh, 0, x.me, cf, (fuel - 1) as nat);
        }
    }
}

/// Every instance the program images, with its reached blocks, is in the subset.
proof fn lemma_in_subset(m: MirCrate, pol: Policy, root: Seq<u8>, p: c::Program, infos: Seq<FnInfo>)
    requires lowers(m, pol, root, p, infos),
    ensures in_subset(m, cpol(pol), infos[0].inst as nat),
{
    let all = choose|all: Seq<Seq<bool>>| lowers_rs(m, pol, root, p, infos, all);
    let ord = ords(infos);
    let at = |j: nat, g: int| 0 <= g < infos.len() && infos[g].inst as nat == j;
    let rs = |j: nat| marks(all[choose|g: int| #[trigger] at(j, g)]);
    let s = ord_set(ord);
    assert forall|j: nat| #[trigger] s.contains(j) implies body_in(m, cpol(pol), s, rs, j) by {
        let ns = ord.map_values(|x: usize| x as nat);
        ns.to_set_ensures();
        let k = choose|k: int| 0 <= k < ns.len() && #[trigger] ns[k] == j;
        assert(at(j, k));
        let g = choose|g: int| #[trigger] at(j, g);
        let r = all[g];
        assert(lowers_body(m, pol, ord, j, p.fns@[g], r));
        let (b, cb) = (inst_body(m, j)->Some_0, p.fns@[g]);
        crate::lower_fn::lemma_marks(r, 0);
        assert forall|bb: nat| #[trigger] rs(j).contains(bb) implies bb < b.blocks@.len() && block_ok(m, cpol(pol), b, b.blocks@[bb as int])
            && succs_in(b.blocks@[bb as int].terminator.kind, rs(j)) && callees_in(m, cpol(pol), b, b.blocks@[bb as int].terminator.kind, s) by {
            crate::lower_fn::lemma_marks(r, bb);
            assert(block_rel(m, pol, ord, b, b.locals@.len(), cb.locals@.len(), r, b.blocks@[bb as int], cb.blocks@[bb as int], r[bb as int]));
        }
    }
    assert(s.contains(infos[0].inst as nat)) by {
        ord.map_values(|x: usize| x as nat).to_set_ensures();
        assert(ord.map_values(|x: usize| x as nat)[0] == infos[0].inst as nat);
    }
    assert(closed(m, cpol(pol), s, rs));
}

/// The root's entry meets the induction's hypotheses for some marks.
#[verifier::spinoff_prover]
proof fn lemma_root_at(m: MirCrate, pol: Policy, root: Seq<u8>, p: c::Program, infos: Seq<FnInfo>, ls: Seq<FnLab>, certs: Seq<Cert>,
    sums: Seq<Option<Poly>>, args: Seq<Val>, slots: Seq<Val>, fuel: nat) -> (r: Seq<bool>)
    requires lowers(m, pol, root, p, infos), certified(p, ls, certs, sums), sums[0] is Some, wt_args(m, infos[0].inst as nat, args, slots),
        poly_val(ctcore::sem::init_entry(p, 0, args, slots), sums[0]->Some_0) < fuel,
    ensures at_ok(m, pol, ords(infos), p, ls, certs, sums, infos[0].inst as nat, 0, r, 0, mir_entry(m, infos[0].inst as nat, args, slots),
        ctcore::sem::init_entry(p, 0, args, slots), fuel),
{
    hide(ok_prog);
    hide(lowers_body);
    hide(fr_rel);
    hide(mir_entry);
    hide(ctcore::sem::init_entry);
    hide(plc);
    hide(frame_len_ok);
    hide(prog_ok);
    hide(poly_val);
    hide(facts_hold);
    hide(info_ok);
    let i = infos[0].inst as nat;
    let all = choose|all: Seq<Seq<bool>>| lowers_rs(m, pol, root, p, infos, all);
    let ord = ords(infos);
    let r = all[0];
    let fc = ctcore::sem::init_entry(p, 0, args, slots);
    assert(lowers_body(m, pol, ord, i, p.fns@[0], r));
    lemma_lb_entry(m, pol, ord, i, p.fns@[0], r);
    lemma_prog_ok(m, pol, root, p, infos, all);
    lemma_entry(m, pol, ord, i, p, 0, r, args, slots);
    lemma_entry_premises(m, pol, root, p, infos, 0, args, slots);
    lemma_entry_pot(p, certs, sums, 0, fc);
    ctcore::cost::lemma_entry_plc(p, ls, 0, args, slots);
    ctcore::cost::lemma_init_entry_len_ok(p, 0, args, slots);
    r
}

/// **Termination.** A run of a translated, certified root on well-typed arguments, on more fuel than its summary `b`
/// at core's entry frame, returns, panics or gets stuck: it neither exhausts its fuel nor leaves the subset.
pub proof fn theorem_total(m: MirCrate, pol: Policy, root: Seq<u8>, p: c::Program, infos: Seq<FnInfo>, ls: Seq<FnLab>,
    certs: Seq<Cert>, sums: Seq<Option<Poly>>, b: Poly, args: Seq<Val>, slots: Seq<Val>, fuel: nat)
    requires lowers(m, pol, root, p, infos), ok_prog(p, ls), certs.len() == p.fns@.len(), sums.len() == p.fns@.len(),
        sums[0] == Some(b), forall|g: int| 0 <= g < p.fns@.len() && sums[g] is Some ==> cert_for(p, g as nat, certs[g], sums),
        wt_args(m, infos[0].inst as nat, args, slots), poly_val(mir_entry(m, infos[0].inst as nat, args, slots), b) < fuel,
    ensures run_ends(m, cpol(pol), infos[0].inst as nat, args, slots, fuel),
{
    hide(lowers);
    hide(ok_prog);
    hide(wt_args);
    hide(mir_entry);
    hide(ctcore::sem::init_entry);
    hide(poly_val);
    hide(run_block);
    hide(mir_run);
    hide(inst_body);
    hide(cert_for);
    hide(ords);
    hide(at_ok);
    hide(in_subset);
    let i = infos[0].inst as nat;
    let fm = mir_entry(m, i, args, slots);
    assert(all_cert_for(p, certs, sums)) by { reveal(all_cert_for); }
    lemma_entry_poly(m, pol, root, p, infos, b, args, slots);
    let r = lemma_root_at(m, pol, root, p, infos, ls, certs, sums, args, slots, fuel);
    lemma_no_fuel(m, pol, ords(infos), p, ls, certs, sums, i, 0, r, 0, fm, ctcore::sem::init_entry(p, 0, args, slots), fuel);
    if mir_run(m, cpol(pol), i, fm, fuel) is Fuel { lemma_run_entry(m, cpol(pol), i, fm, fuel); }
    lemma_in_subset(m, pol, root, p, infos);
    crate::sem_subset::theorem_in_subset_no_unsup(m, cpol(pol), i, fm, fuel);
}

/// **The termination theorem over MIR** for a root `theorem_cost_mir` covers.
pub proof fn theorem_total_mir(m: MirCrate, pol: Policy, root: Seq<u8>, p: c::Program, infos: Seq<FnInfo>, ls: Seq<FnLab>,
    certs: Seq<Cert>, sums: Seq<Option<Poly>>, b: Poly)
    requires lowers(m, pol, root, p, infos), ok_prog(p, ls), certs.len() == p.fns@.len(), sums.len() == p.fns@.len(),
        sums[0] == Some(b), forall|g: int| 0 <= g < p.fns@.len() && sums[g] is Some ==> cert_for(p, g as nat, certs[g], sums),
    ensures total_mir(m, cpol(pol), infos[0].inst as nat, b),
{
    hide(lowers);
    hide(ok_prog);
    hide(cert_for);
    hide(wt_args);
    hide(mir_entry);
    hide(poly_val);
    hide(run_ends);
    let i = infos[0].inst as nat;
    assert forall|args: Seq<Val>, slots: Seq<Val>, fuel: nat| wt_args(m, i, args, slots) && poly_val(mir_entry(m, i, args, slots), b) < fuel
        implies #[trigger] run_ends(m, cpol(pol), i, args, slots, fuel) by {
        theorem_total(m, pol, root, p, infos, ls, certs, sums, b, args, slots, fuel);
    }
}

} // verus!
