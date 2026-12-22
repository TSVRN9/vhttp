//! Fuel monotonicity of the MIR semantics (carryover row of phase 9t2): a run that ends other than by running out of
//! fuel ends the same way (outcome, final frame, trace, steps) on any larger fuel. So `pipeline::ct_mir` may relate
//! runs of two fuels: both are the runs at the larger one.
#[allow(unused_imports)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::Frame;
#[allow(unused_imports)]
use ctcore::sem::Val;
use vstd::prelude::*;

verus! {

/// `mir_run` on `f2 >= f1` fuel is `mir_run` on `f1`, unless that ran out.
pub proof fn lemma_mir_run_fuel_mono(m: MirCrate, pol: CallPolicy, i: nat, fr: Frame, f1: nat, f2: nat)
    requires f1 <= f2,
    ensures !(mir_run(m, pol, i, fr, f1) is Fuel) ==> mir_run(m, pol, i, fr, f2) == mir_run(m, pol, i, fr, f1),
    decreases f1, 4nat,
{
    if let Some(b) = inst_body(m, i) { lemma_run_block_fuel(m, pol, b, 0, fr, f1, f2); }
}

/// `lemma_mir_run_fuel_mono` for completed runs, as `mir_run_fn` reads them.
pub proof fn lemma_mir_run_fn_fuel(m: MirCrate, pol: CallPolicy, i: nat, fr: Frame, f1: nat, f2: nat)
    requires f1 <= f2, mir_run_fn(m, pol, i, fr, f1) is Some,
    ensures mir_run_fn(m, pol, i, fr, f2) == mir_run_fn(m, pol, i, fr, f1),
{
    lemma_mir_run_fuel_mono(m, pol, i, fr, f1, f2);
}

proof fn lemma_run_block_fuel(m: MirCrate, pol: CallPolicy, b: Body, bb: nat, fr: Frame, f1: nat, f2: nat)
    requires f1 <= f2,
    ensures !(run_block(m, pol, b, bb, fr, f1) is Fuel) ==> run_block(m, pol, b, bb, fr, f2) == run_block(m, pol, b, bb, fr, f1),
    decreases f1, 3nat,
{
    hide(exec_stmts);
    if f1 > 0 && bb < b.blocks@.len() && block_ok(m, pol, b, b.blocks@[bb as int]) {
        let blk = b.blocks@[bb as int];
        if let Some((g, _, _)) = exec_stmts(m, b, fr, blk.statements@, blk.statements@.len()) {
            let k = blk.terminator.kind;
            lemma_step_term_fuel(m, pol, b, k, g, f1, f2);
            if let Step::Jump(t, g2, _, _) = step_term(m, pol, b, k, g, f1) {
                lemma_run_block_fuel(m, pol, b, t, g2, (f1 - 1) as nat, (f2 - 1) as nat);
            }
        }
    }
}

proof fn lemma_step_term_fuel(m: MirCrate, pol: CallPolicy, b: Body, t: TerminatorKind, fr: Frame, f1: nat, f2: nat)
    requires f1 <= f2,
    ensures step_term(m, pol, b, t, fr, f1) != Step::Stop(Out::Fuel) ==> step_term(m, pol, b, t, fr, f2) == step_term(m, pol, b, t, fr, f1),
    decreases f1, 2nat,
{
    hide(switch_step);
    hide(assert_step);
    match t {
        TerminatorKind::Drop { place, target, unwind: _ } => lemma_drop_step_fuel(m, pol, b, place, target as nat, fr, f1, f2),
        TerminatorKind::Call { func, args, destination, target: Some(tb), unwind: _ } =>
            lemma_call_step_fuel(m, pol, b, func, args@, destination, tb as nat, fr, f1, f2),
        TerminatorKind::Call { func, args, destination, target: None, unwind: _ } =>
            lemma_call_step_fuel(m, pol, b, func, args@, destination, 0, fr, f1, f2),
        _ => {},
    }
}

proof fn lemma_body_call_fuel(m: MirCrate, pol: CallPolicy, j: nat, cb: Body, vs: Seq<Val>, fr: Frame, f1: nat, f2: nat)
    requires f1 <= f2,
    ensures !(body_call(m, pol, j, cb, vs, fr, f1) matches Err(Out::Fuel))
        ==> body_call(m, pol, j, cb, vs, fr, f2) == body_call(m, pol, j, cb, vs, fr, f1),
    decreases f1, 0nat,
{
    hide(mir_entry);
    hide(return_to);
    hide(args_ok);
    if f1 > 0 {
        lemma_mir_run_fuel_mono(m, pol, j, mir_entry(m, j, vs, call_slots(m, cb, fr, vs)), (f1 - 1) as nat, (f2 - 1) as nat);
    }
}

proof fn lemma_call_step_fuel(m: MirCrate, pol: CallPolicy, b: Body, func: Operand, args: Seq<Operand>, dest: Place, tb: nat, fr: Frame,
    f1: nat, f2: nat)
    requires f1 <= f2,
    ensures call_step(m, pol, b, func, args, dest, tb, fr, f1) != Step::Stop(Out::Fuel)
        ==> call_step(m, pol, b, func, args, dest, tb, fr, f2) == call_step(m, pol, b, func, args, dest, tb, fr, f1),
    decreases f1, 1nat,
{
    hide(leaf_call);
    hide(is_leaf);
    hide(callee_of);
    hide(eval_ops);
    hide(eval_place);
    hide(inst_body);
    hide(store);
    if let Some((j, _)) = callee_of(m, func) {
        if let Some((vs, _, _)) = eval_ops(m, fr, args, args.len()) {
            if let Some(cb) = inst_body(m, j) { lemma_body_call_fuel(m, pol, j, cb, vs, fr, f1, f2); }
        }
    }
}

proof fn lemma_drop_step_fuel(m: MirCrate, pol: CallPolicy, b: Body, place: Place, tb: nat, fr: Frame, f1: nat, f2: nat)
    requires f1 <= f2,
    ensures drop_step(m, pol, b, place, tb, fr, f1) != Step::Stop(Out::Fuel)
        ==> drop_step(m, pol, b, place, tb, fr, f2) == drop_step(m, pol, b, place, tb, fr, f1),
    decreases f1, 1nat,
{
    hide(place_ty);
    hide(eval_place);
    hide(drop_row);
    hide(vec_flat);
    hide(glue_of);
    if let (Some(t), Some((PRes::At(l), _))) = (place_ty(m, b, place), eval_place(fr, place)) {
        if let Some(d) = drop_row(m, t) {
            if let Some((j, gb)) = glue_of(m, d.glue) { lemma_body_call_fuel(m, pol, j, gb, seq![Val::Mut(l)], fr, f1, f2); }
        }
    }
}

} // verus!
