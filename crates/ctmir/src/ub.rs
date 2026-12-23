//! Undefined behaviour a MIR run meets, as a predicate over the run of `ctmir::sem` (specs only). `sem` itself stops in
//! `Out::Stuck` for some of it and reads a wrong enum variant's fields through, so the predicate walks the run: `run_ub`
//! holds when some statement or terminator the run reaches has one of
//! - an `Index`, or a `ConstantIndex`, outside its array (`proj_ub`);
//! - a `Downcast` to a variant other than the stored one (`proj_ub`);
//! - `/` or `%` by 0 or `MIN / -1`, or an unchecked operator past its range (`!bin_ok`);
//! - the `Unreachable` terminator.
//! rustc puts a check before each (`Assert`, a `SwitchInt` on the discriminant); `guard_x` checks that it did in a
//! constant-time or `bounded` root's bodies. UB in a callee that a call with no return target runs is `Out::Stuck` (`sem::diverge_step`), not
//! told here: `typed` refuses such a call. An ill-typed or uninitialized value is none of these: `ctmir::typed` proves a checked body has none.
#[cfg(verus_keep_ghost)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{Frame, Loc, Root, Val};
use vstd::prelude::*;

verus! {

/// Projection `e` of the array or enum value at `p` is out of bounds, or names a variant not stored there.
pub open spec fn proj_ub(fr: Frame, p: PRes, e: ProjectionElem) -> bool {
    pres_val(fr, p) matches Some(cur) && match e {
        ProjectionElem::Index(x) => cur matches Val::Arr(vs) && (root_val(fr, Root::Local(x as nat)) matches Some(Val::Int(i)) && i as nat >= vs.len()),
        ProjectionElem::ConstantIndex { offset, min_length, from_end } => cur matches Val::Arr(vs)
            && !(vs.len() >= min_length && (if from_end { 1 <= offset <= vs.len() } else { offset < vs.len() })),
        ProjectionElem::Downcast(k) => cur matches Val::Adt(j, _) && j != k as nat,
        _ => false,
    }
}

pub open spec fn place_base(p: Place) -> PRes { PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] }) }

/// Some projection of `p`, after those before it, is `proj_ub`.
pub open spec fn place_ub(fr: Frame, p: Place) -> bool {
    exists|n: nat| n < p.projection@.len() && #[trigger] places(fr, place_base(p), p.projection@, n) is Some
        && proj_ub(fr, places(fr, place_base(p), p.projection@, n)->Some_0.0, p.projection@[n as int])
}

pub open spec fn op_ub(fr: Frame, x: Operand) -> bool {
    match x { Operand::Copy(p) => place_ub(fr, p), Operand::Move(p) => place_ub(fr, p), _ => false }
}

pub open spec fn ops_ub(fr: Frame, xs: Seq<Operand>) -> bool { exists|k: int| 0 <= k < xs.len() && op_ub(fr, #[trigger] xs[k]) }

/// The operands evaluate to ints on which `op` is undefined.
pub open spec fn bin_ub(m: MirCrate, b: Body, fr: Frame, op: BinOp, x: Operand, y: Operand) -> bool {
    match (eval_op(m, fr, x), eval_op(m, fr, y), op_ty(m, b, x), op_ty(m, b, y)) {
        (Some((Val::Int(a), _, _)), Some((Val::Int(c), _, _)), Some(tx), Some(ty)) => match (int_ty(m, tx), int_ty(m, ty)) {
            (Some(it), Some(rt)) => !bin_ok(op, it, rt, a, c),
            _ => false,
        },
        _ => false,
    }
}

pub open spec fn rv_ub(m: MirCrate, b: Body, fr: Frame, rv: Rvalue) -> bool {
    match rv {
        Rvalue::Use(x, _) => op_ub(fr, x),
        Rvalue::BinaryOp(op, x, y) => op_ub(fr, x) || op_ub(fr, y) || bin_ub(m, b, fr, op, x, y),
        Rvalue::CheckedBinaryOp(_, x, y) => op_ub(fr, x) || op_ub(fr, y),
        Rvalue::UnaryOp(_, x) => op_ub(fr, x),
        Rvalue::Cast(_, x, _) => op_ub(fr, x),
        Rvalue::Aggregate(_, xs) => ops_ub(fr, xs@),
        Rvalue::Repeat(x, _) => op_ub(fr, x),
        Rvalue::Ref(_, _, p) => place_ub(fr, p),
        Rvalue::Len(p) => place_ub(fr, p),
        Rvalue::Discriminant(p) => place_ub(fr, p),
        Rvalue::CopyForDeref(p) => place_ub(fr, p),
        _ => false,
    }
}

pub open spec fn stmt_ub(m: MirCrate, b: Body, fr: Frame, s: Statement) -> bool {
    match s.kind {
        StatementKind::Assign(p, rv) => rv_ub(m, b, fr, rv) || place_ub(fr, p),
        StatementKind::SetDiscriminant { place, .. } => place_ub(fr, place),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) => op_ub(fr, x) || (eval_op(m, fr, x) matches Some((Val::Int(n), _, _)) && n != 1),
        _ => false,
    }
}

/// One of the first `n` statements, reached from `fr`, is `stmt_ub`.
pub open spec fn stmts_ub(m: MirCrate, b: Body, fr: Frame, ss: Seq<Statement>, n: nat) -> bool
    decreases n,
{
    n > 0 && n <= ss.len() && (stmts_ub(m, b, fr, ss, (n - 1) as nat)
        || (exec_stmts(m, b, fr, ss, (n - 1) as nat) matches Some((f, _, _)) && stmt_ub(m, b, f, ss[n - 1])))
}

/// The run of `insts[j]` from `fr` meets UB within `fuel`.
pub open spec fn run_ub(m: MirCrate, pol: CallPolicy, j: nat, fr: Frame, fuel: nat) -> bool
    decreases fuel, 3nat,
{
    inst_body(m, j) matches Some(b) && block_ub(m, pol, b, 0, fr, fuel)
}

/// The run of `b` from block `bb` and `fr` meets UB within `fuel`: in the block, in a body it calls, or later.
pub open spec fn block_ub(m: MirCrate, pol: CallPolicy, b: Body, bb: nat, fr: Frame, fuel: nat) -> bool
    decreases fuel, 2nat,
{
    if fuel == 0 || bb >= b.blocks@.len() { false } else {
        let blk = b.blocks@[bb as int];
        stmts_ub(m, b, fr, blk.statements@, blk.statements@.len())
        || (exec_stmts(m, b, fr, blk.statements@, blk.statements@.len()) matches Some((f1, _, _)) && (
            term_ub(m, pol, b, blk.terminator.kind, f1, fuel)
            || (step_term(m, pol, b, blk.terminator.kind, f1, fuel) matches Step::Jump(t, f2, _, _)
                && block_ub(m, pol, b, t, f2, (fuel - 1) as nat))))
    }
}

/// The terminator itself, its operands or places, or the body it calls.
pub open spec fn term_ub(m: MirCrate, pol: CallPolicy, b: Body, t: TerminatorKind, fr: Frame, fuel: nat) -> bool
    decreases fuel, 1nat,
{
    match t {
        TerminatorKind::Unreachable => true,
        TerminatorKind::SwitchInt { discr, .. } => op_ub(fr, discr),
        TerminatorKind::Assert { cond, .. } => op_ub(fr, cond),
        TerminatorKind::Drop { place, .. } => place_ub(fr, place) || match (place_ty(m, b, place), eval_place(fr, place)) {
            (Some(ty), Some((PRes::At(l), _))) => drop_row(m, ty) matches Some(d) && !(d.empty || vec_flat(m, ty))
                && (glue_of(m, d.glue) matches Some((j, gb)) && call_ub(m, pol, j, gb, seq![Val::Mut(l)], fr, fuel)),
            _ => false,
        },
        TerminatorKind::Call { func, args, destination, .. } => ops_ub(fr, args@) || place_ub(fr, destination)
            || (callee_of(m, func) matches Some((j, g)) && !is_leaf(m, pol, m.insts@[j as int].key@, g)
                && (inst_body(m, j) matches Some(cb) && (eval_ops(m, fr, args@, args@.len()) matches Some((vs, _, _))
                    && call_ub(m, pol, j, cb, vs, fr, fuel)))),
        _ => false,
    }
}

/// The body call `body_call` makes: its callee's run on 1 less fuel.
pub open spec fn call_ub(m: MirCrate, pol: CallPolicy, j: nat, cb: Body, vs: Seq<Val>, fr: Frame, fuel: nat) -> bool
    decreases fuel, 0nat,
{
    fuel > 0 && args_ok(m, cb, fr, vs) && run_ub(m, pol, j, mir_entry(m, j, vs, call_slots(m, cb, fr, vs)), (fuel - 1) as nat)
}

} // verus!
