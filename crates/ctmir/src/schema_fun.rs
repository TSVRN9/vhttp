//! `decode_crate` (`schema`) is functional: one JSON value, and so one dump, decodes to one MIR crate. `eq_crate` is
//! equality up to views: every scalar equal, every string equal by its bytes, every `Vec` equal in length and element
//! by element, every raw `Json` part `jeq`. (Rust `==` is out of reach for a spec: `Vec` equality does not follow from
//! view equality, and `print` itself determines a `Json` only up to views.) `eq_<t>` names every field and variant of
//! `mir`'s `<t>` that holds a `Vec` or a `Json`; its last arm, `x == y`, covers the rest. `fun_<t>` proves the clause
//! `decode_<t>` functional; types that hold neither get `x == y` itself. With `json_inj::theorem_print_injective`,
//! `theorem_dump_crate`: the dump's bytes determine the crate, whichever value they are read as the `print` of.
#[cfg(verus_keep_ghost)]
use crate::e9_view::{lemma_arr, lemma_enum, lemma_obj};
#[cfg(verus_keep_ghost)]
use crate::json::print;
#[allow(unused_imports)]
use crate::json::Json;
#[cfg(verus_keep_ghost)]
use crate::json_inj::{jeq, theorem_print_injective};
#[allow(unused_imports)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::schema::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ equality up to views

pub open spec fn eq_opt_str(x: Option<Vec<u8>>, y: Option<Vec<u8>>) -> bool {
    match (x, y) { (Some(x), Some(y)) => x@ == y@, _ => x is None && y is None }
}

pub open spec fn eq_strs(x: Seq<Vec<u8>>, y: Seq<Vec<u8>>) -> bool {
    x.len() == y.len() && forall|i: int| 0 <= i < x.len() ==> (#[trigger] x[i])@ == y[i]@
}

pub open spec fn eq_item(x: Item, y: Item) -> bool {
    &&& x.def == y.def
    &&& x.name@ == y.name@
    &&& x.inst == y.inst
    &&& eq_strs(x.attrs@, y.attrs@)
}

pub open spec fn eq_instance_kind(x: InstanceKind, y: InstanceKind) -> bool {
    match (x, y) {
        (InstanceKind::Unknown(x), InstanceKind::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_projection_elem(x: ProjectionElem, y: ProjectionElem) -> bool {
    match (x, y) {
        (ProjectionElem::Unknown(x), ProjectionElem::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_projection(x: Seq<ProjectionElem>, y: Seq<ProjectionElem>) -> bool {
    x.len() == y.len() && forall|i: int| 0 <= i < x.len() ==> eq_projection_elem(#[trigger] x[i], y[i])
}

pub open spec fn eq_place(x: Place, y: Place) -> bool {
    &&& x.local == y.local
    &&& eq_projection(x.projection@, y.projection@)
}

pub open spec fn eq_ty_const(x: TyConst, y: TyConst) -> bool {
    &&& jeq(x.kind, y.kind)
    &&& x.id == y.id
}

pub open spec fn eq_generic_arg_kind(x: GenericArgKind, y: GenericArgKind) -> bool {
    match (x, y) {
        (GenericArgKind::Lifetime(x), GenericArgKind::Lifetime(y)) => jeq(x, y),
        (GenericArgKind::Const(x), GenericArgKind::Const(y)) => eq_ty_const(x, y),
        (GenericArgKind::Unknown(x), GenericArgKind::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_generic_arg_kinds(x: Seq<GenericArgKind>, y: Seq<GenericArgKind>) -> bool {
    x.len() == y.len() && forall|i: int| 0 <= i < x.len() ==> eq_generic_arg_kind(#[trigger] x[i], y[i])
}

pub open spec fn eq_generic_args(x: GenericArgs, y: GenericArgs) -> bool {
    eq_generic_arg_kinds(x.0@, y.0@)
}

pub open spec fn eq_mutability(x: Mutability, y: Mutability) -> bool {
    match (x, y) {
        (Mutability::Unknown(x), Mutability::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_aggregate_kind(x: AggregateKind, y: AggregateKind) -> bool {
    match (x, y) {
        (AggregateKind::Adt(x0, x1, x2, x3, x4), AggregateKind::Adt(y0, y1, y2, y3, y4)) =>
            x0 == y0 && x1 == y1 && eq_generic_args(x2, y2) && jeq(x3, y3) && x4 == y4,
        (AggregateKind::Closure(x0, x1), AggregateKind::Closure(y0, y1)) =>
            x0 == y0 && eq_generic_args(x1, y1),
        (AggregateKind::Coroutine(x0, x1), AggregateKind::Coroutine(y0, y1)) =>
            jeq(x0, y0) && jeq(x1, y1),
        (AggregateKind::CoroutineClosure(x0, x1), AggregateKind::CoroutineClosure(y0, y1)) =>
            jeq(x0, y0) && jeq(x1, y1),
        (AggregateKind::RawPtr(x0, x1), AggregateKind::RawPtr(y0, y1)) =>
            x0 == y0 && eq_mutability(x1, y1),
        (AggregateKind::Unknown(x), AggregateKind::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_provenance_map(x: ProvenanceMap, y: ProvenanceMap) -> bool {
    x.ptrs@ == y.ptrs@
}

pub open spec fn eq_allocation(x: Allocation, y: Allocation) -> bool {
    &&& x.bytes@ == y.bytes@
    &&& eq_provenance_map(x.provenance, y.provenance)
    &&& x.align == y.align
    &&& eq_mutability(x.mutability, y.mutability)
}

pub open spec fn eq_constant_kind(x: ConstantKind, y: ConstantKind) -> bool {
    match (x, y) {
        (ConstantKind::Ty(x), ConstantKind::Ty(y)) => eq_ty_const(x, y),
        (ConstantKind::Allocated(x), ConstantKind::Allocated(y)) => eq_allocation(x, y),
        (ConstantKind::Unevaluated(x), ConstantKind::Unevaluated(y)) => jeq(x, y),
        (ConstantKind::Param(x), ConstantKind::Param(y)) => jeq(x, y),
        (ConstantKind::Unknown(x), ConstantKind::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_mir_const(x: MirConst, y: MirConst) -> bool {
    &&& eq_constant_kind(x.kind, y.kind)
    &&& x.ty == y.ty
    &&& x.id == y.id
}

pub open spec fn eq_const_operand(x: ConstOperand, y: ConstOperand) -> bool {
    &&& x.span == y.span
    &&& jeq(x.user_ty, y.user_ty)
    &&& eq_mir_const(x.const_, y.const_)
}

pub open spec fn eq_operand(x: Operand, y: Operand) -> bool {
    match (x, y) {
        (Operand::Copy(x), Operand::Copy(y)) => eq_place(x, y),
        (Operand::Move(x), Operand::Move(y)) => eq_place(x, y),
        (Operand::Constant(x), Operand::Constant(y)) => eq_const_operand(x, y),
        (Operand::RuntimeChecks(x), Operand::RuntimeChecks(y)) => jeq(x, y),
        (Operand::Unknown(x), Operand::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_bin_op(x: BinOp, y: BinOp) -> bool {
    match (x, y) {
        (BinOp::Unknown(x), BinOp::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_pointer_coercion(x: PointerCoercion, y: PointerCoercion) -> bool {
    match (x, y) {
        (PointerCoercion::ReifyFnPointer(x), PointerCoercion::ReifyFnPointer(y)) => jeq(x, y),
        (PointerCoercion::ClosureFnPointer(x), PointerCoercion::ClosureFnPointer(y)) => jeq(x, y),
        (PointerCoercion::Unknown(x), PointerCoercion::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_cast_kind(x: CastKind, y: CastKind) -> bool {
    match (x, y) {
        (CastKind::PointerCoercion(x), CastKind::PointerCoercion(y)) => eq_pointer_coercion(x, y),
        (CastKind::Unknown(x), CastKind::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_borrow_kind(x: BorrowKind, y: BorrowKind) -> bool {
    match (x, y) {
        (BorrowKind::Fake(x), BorrowKind::Fake(y)) => jeq(x, y),
        (BorrowKind::Mut { kind: x }, BorrowKind::Mut { kind: y }) => jeq(x, y),
        (BorrowKind::Unknown(x), BorrowKind::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_un_op(x: UnOp, y: UnOp) -> bool {
    match (x, y) {
        (UnOp::Unknown(x), UnOp::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_operands(x: Seq<Operand>, y: Seq<Operand>) -> bool {
    x.len() == y.len() && forall|i: int| 0 <= i < x.len() ==> eq_operand(#[trigger] x[i], y[i])
}

pub open spec fn eq_rvalue(x: Rvalue, y: Rvalue) -> bool {
    match (x, y) {
        (Rvalue::AddressOf(x0, x1), Rvalue::AddressOf(y0, y1)) =>
            jeq(x0, y0) && eq_place(x1, y1),
        (Rvalue::Aggregate(x0, x1), Rvalue::Aggregate(y0, y1)) =>
            eq_aggregate_kind(x0, y0) && eq_operands(x1@, y1@),
        (Rvalue::BinaryOp(x0, x1, x2), Rvalue::BinaryOp(y0, y1, y2)) =>
            eq_bin_op(x0, y0) && eq_operand(x1, y1) && eq_operand(x2, y2),
        (Rvalue::Cast(x0, x1, x2), Rvalue::Cast(y0, y1, y2)) =>
            eq_cast_kind(x0, y0) && eq_operand(x1, y1) && x2 == y2,
        (Rvalue::CheckedBinaryOp(x0, x1, x2), Rvalue::CheckedBinaryOp(y0, y1, y2)) =>
            eq_bin_op(x0, y0) && eq_operand(x1, y1) && eq_operand(x2, y2),
        (Rvalue::CopyForDeref(x), Rvalue::CopyForDeref(y)) => eq_place(x, y),
        (Rvalue::Discriminant(x), Rvalue::Discriminant(y)) => eq_place(x, y),
        (Rvalue::Len(x), Rvalue::Len(y)) => eq_place(x, y),
        (Rvalue::Ref(x0, x1, x2), Rvalue::Ref(y0, y1, y2)) =>
            jeq(x0, y0) && eq_borrow_kind(x1, y1) && eq_place(x2, y2),
        (Rvalue::Repeat(x0, x1), Rvalue::Repeat(y0, y1)) =>
            eq_operand(x0, y0) && eq_ty_const(x1, y1),
        (Rvalue::ThreadLocalRef(x), Rvalue::ThreadLocalRef(y)) => jeq(x, y),
        (Rvalue::UnaryOp(x0, x1), Rvalue::UnaryOp(y0, y1)) =>
            eq_un_op(x0, y0) && eq_operand(x1, y1),
        (Rvalue::Use(x0, x1), Rvalue::Use(y0, y1)) =>
            eq_operand(x0, y0) && jeq(x1, y1),
        (Rvalue::Reborrow(x0, x1, x2), Rvalue::Reborrow(y0, y1, y2)) =>
            x0 == y0 && eq_mutability(x1, y1) && eq_place(x2, y2),
        (Rvalue::Unknown(x), Rvalue::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_copy_non_overlapping(x: CopyNonOverlapping, y: CopyNonOverlapping) -> bool {
    &&& eq_operand(x.src, y.src)
    &&& eq_operand(x.dst, y.dst)
    &&& eq_operand(x.count, y.count)
}

pub open spec fn eq_intrinsic(x: NonDivergingIntrinsic, y: NonDivergingIntrinsic) -> bool {
    match (x, y) {
        (NonDivergingIntrinsic::Assume(x), NonDivergingIntrinsic::Assume(y)) => eq_operand(x, y),
        (NonDivergingIntrinsic::CopyNonOverlapping(x),
         NonDivergingIntrinsic::CopyNonOverlapping(y)) => eq_copy_non_overlapping(x, y),
        (NonDivergingIntrinsic::Unknown(x), NonDivergingIntrinsic::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_statement_kind(x: StatementKind, y: StatementKind) -> bool {
    match (x, y) {
        (StatementKind::Assign(x0, x1), StatementKind::Assign(y0, y1)) =>
            eq_place(x0, y0) && eq_rvalue(x1, y1),
        (StatementKind::FakeRead(x0, x1), StatementKind::FakeRead(y0, y1)) =>
            jeq(x0, y0) && eq_place(x1, y1),
        (StatementKind::SetDiscriminant { place: x0, variant_index: x1 },
         StatementKind::SetDiscriminant { place: y0, variant_index: y1 }) =>
            eq_place(x0, y0) && x1 == y1,
        (StatementKind::PlaceMention(x), StatementKind::PlaceMention(y)) => eq_place(x, y),
        (StatementKind::AscribeUserType { place: x0, projections: x1, variance: x2 },
         StatementKind::AscribeUserType { place: y0, projections: y1, variance: y2 }) =>
            eq_place(x0, y0) && jeq(x1, y1) && jeq(x2, y2),
        (StatementKind::Coverage(x), StatementKind::Coverage(y)) => jeq(x, y),
        (StatementKind::Intrinsic(x), StatementKind::Intrinsic(y)) => eq_intrinsic(x, y),
        (StatementKind::Unknown(x), StatementKind::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_statement(x: Statement, y: Statement) -> bool {
    &&& eq_statement_kind(x.kind, y.kind)
    &&& x.span == y.span
}

pub open spec fn eq_switch_targets(x: SwitchTargets, y: SwitchTargets) -> bool {
    &&& x.branches@ == y.branches@
    &&& x.otherwise == y.otherwise
}

pub open spec fn eq_terminator_kind(x: TerminatorKind, y: TerminatorKind) -> bool {
    match (x, y) {
        (TerminatorKind::SwitchInt { discr: x0, targets: x1 }, TerminatorKind::SwitchInt { discr: y0, targets: y1 }) =>
            eq_operand(x0, y0) && eq_switch_targets(x1, y1),
        (TerminatorKind::Drop { place: x0, target: x1, unwind: x2 },
         TerminatorKind::Drop { place: y0, target: y1, unwind: y2 }) =>
            eq_place(x0, y0) && x1 == y1 && jeq(x2, y2),
        (TerminatorKind::Call { func: x0, args: x1, destination: x2, target: x3, unwind: x4 },
         TerminatorKind::Call { func: y0, args: y1, destination: y2, target: y3, unwind: y4 }) =>
            eq_operand(x0, y0) && eq_operands(x1@, y1@) && eq_place(x2, y2) && x3 == y3 && jeq(x4, y4),
        (TerminatorKind::Assert { cond: x0, expected: x1, msg: x2, target: x3, unwind: x4 },
         TerminatorKind::Assert { cond: y0, expected: y1, msg: y2, target: y3, unwind: y4 }) =>
            eq_operand(x0, y0) && x1 == y1 && jeq(x2, y2) && x3 == y3 && jeq(x4, y4),
        (TerminatorKind::InlineAsm { template: x0, operands: x1, options: x2, line_spans: x3, destination: x4, unwind: x5 },
         TerminatorKind::InlineAsm { template: y0, operands: y1, options: y2, line_spans: y3, destination: y4, unwind: y5 }) =>
            jeq(x0, y0) && jeq(x1, y1) && jeq(x2, y2) && jeq(x3, y3) && jeq(x4, y4) && jeq(x5, y5),
        (TerminatorKind::Unknown(x), TerminatorKind::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_terminator(x: Terminator, y: Terminator) -> bool {
    &&& eq_terminator_kind(x.kind, y.kind)
    &&& x.span == y.span
}

pub open spec fn eq_statements(x: Seq<Statement>, y: Seq<Statement>) -> bool {
    x.len() == y.len() && forall|i: int| 0 <= i < x.len() ==> eq_statement(#[trigger] x[i], y[i])
}

pub open spec fn eq_basic_block(x: BasicBlock, y: BasicBlock) -> bool {
    &&& eq_statements(x.statements@, y.statements@)
    &&& eq_terminator(x.terminator, y.terminator)
}

pub open spec fn eq_local_decl(x: LocalDecl, y: LocalDecl) -> bool {
    &&& x.ty == y.ty
    &&& x.span == y.span
    &&& eq_mutability(x.mutability, y.mutability)
}

pub open spec fn eq_var_debug_info_contents(x: VarDebugInfoContents, y: VarDebugInfoContents) -> bool {
    match (x, y) {
        (VarDebugInfoContents::Place(x), VarDebugInfoContents::Place(y)) => eq_place(x, y),
        (VarDebugInfoContents::Const(x), VarDebugInfoContents::Const(y)) => eq_const_operand(x, y),
        (VarDebugInfoContents::Unknown(x), VarDebugInfoContents::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_var_debug_info(x: VarDebugInfo, y: VarDebugInfo) -> bool {
    &&& x.name@ == y.name@
    &&& jeq(x.source_info, y.source_info)
    &&& jeq(x.composite, y.composite)
    &&& eq_var_debug_info_contents(x.value, y.value)
    &&& x.argument_index == y.argument_index
}

pub open spec fn eq_blocks(x: Seq<BasicBlock>, y: Seq<BasicBlock>) -> bool {
    x.len() == y.len() && forall|i: int| 0 <= i < x.len() ==> eq_basic_block(#[trigger] x[i], y[i])
}

pub open spec fn eq_locals(x: Seq<LocalDecl>, y: Seq<LocalDecl>) -> bool {
    x.len() == y.len() && forall|i: int| 0 <= i < x.len() ==> eq_local_decl(#[trigger] x[i], y[i])
}

pub open spec fn eq_var_debug_infos(x: Seq<VarDebugInfo>, y: Seq<VarDebugInfo>) -> bool {
    x.len() == y.len() && forall|i: int| 0 <= i < x.len() ==> eq_var_debug_info(#[trigger] x[i], y[i])
}

pub open spec fn eq_body(x: Body, y: Body) -> bool {
    &&& eq_blocks(x.blocks@, y.blocks@)
    &&& eq_locals(x.locals@, y.locals@)
    &&& x.arg_count == y.arg_count
    &&& eq_var_debug_infos(x.var_debug_info@, y.var_debug_info@)
    &&& x.spread_arg == y.spread_arg
    &&& x.span == y.span
}

pub open spec fn eq_fn_sig(x: FnSig, y: FnSig) -> bool {
    &&& x.inputs_and_output@ == y.inputs_and_output@
    &&& x.c_variadic == y.c_variadic
    &&& jeq(x.safety, y.safety)
    &&& jeq(x.abi, y.abi)
}

pub open spec fn eq_opt_body(x: Option<Body>, y: Option<Body>) -> bool {
    match (x, y) { (Some(x), Some(y)) => eq_body(x, y), _ => x is None && y is None }
}

pub open spec fn eq_opt_fn_sig(x: Option<FnSig>, y: Option<FnSig>) -> bool {
    match (x, y) { (Some(x), Some(y)) => eq_fn_sig(x, y), _ => x is None && y is None }
}

pub open spec fn eq_inst(x: Inst, y: Inst) -> bool {
    &&& x.id == y.id
    &&& x.def == y.def
    &&& x.name@ == y.name@
    &&& x.key@ == y.key@
    &&& x.krate@ == y.krate@
    &&& x.path@ == y.path@
    &&& eq_opt_str(x.parent_kind, y.parent_kind)
    &&& eq_instance_kind(x.kind, y.kind)
    &&& eq_opt_body(x.body, y.body)
    &&& eq_opt_fn_sig(x.fn_sig, y.fn_sig)
}

pub open spec fn eq_call(x: Call, y: Call) -> bool {
    &&& x.fn_ty == y.fn_ty
    &&& x.def == y.def
    &&& x.def_name@ == y.def_name@
    &&& eq_generic_args(x.args, y.args)
    &&& x.resolved == y.resolved
}

pub open spec fn eq_int_ty(x: IntTy, y: IntTy) -> bool {
    match (x, y) {
        (IntTy::Unknown(x), IntTy::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_uint_ty(x: UintTy, y: UintTy) -> bool {
    match (x, y) {
        (UintTy::Unknown(x), UintTy::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_rigid_ty(x: RigidTy, y: RigidTy) -> bool {
    match (x, y) {
        (RigidTy::Int(x), RigidTy::Int(y)) => eq_int_ty(x, y),
        (RigidTy::Uint(x), RigidTy::Uint(y)) => eq_uint_ty(x, y),
        (RigidTy::Float(x), RigidTy::Float(y)) => jeq(x, y),
        (RigidTy::Adt(x0, x1), RigidTy::Adt(y0, y1)) =>
            x0 == y0 && eq_generic_args(x1, y1),
        (RigidTy::Foreign(x), RigidTy::Foreign(y)) => jeq(x, y),
        (RigidTy::Array(x0, x1), RigidTy::Array(y0, y1)) =>
            x0 == y0 && eq_ty_const(x1, y1),
        (RigidTy::Pat(x0, x1), RigidTy::Pat(y0, y1)) =>
            x0 == y0 && jeq(x1, y1),
        (RigidTy::RawPtr(x0, x1), RigidTy::RawPtr(y0, y1)) =>
            x0 == y0 && eq_mutability(x1, y1),
        (RigidTy::Ref(x0, x1, x2), RigidTy::Ref(y0, y1, y2)) =>
            jeq(x0, y0) && x1 == y1 && eq_mutability(x2, y2),
        (RigidTy::FnDef(x0, x1), RigidTy::FnDef(y0, y1)) =>
            x0 == y0 && eq_generic_args(x1, y1),
        (RigidTy::FnPtr(x), RigidTy::FnPtr(y)) => jeq(x, y),
        (RigidTy::Closure(x0, x1), RigidTy::Closure(y0, y1)) =>
            x0 == y0 && eq_generic_args(x1, y1),
        (RigidTy::Coroutine(x0, x1), RigidTy::Coroutine(y0, y1)) =>
            jeq(x0, y0) && jeq(x1, y1),
        (RigidTy::CoroutineClosure(x0, x1), RigidTy::CoroutineClosure(y0, y1)) =>
            jeq(x0, y0) && jeq(x1, y1),
        (RigidTy::Dynamic(x0, x1), RigidTy::Dynamic(y0, y1)) =>
            jeq(x0, y0) && jeq(x1, y1),
        (RigidTy::Tuple(x), RigidTy::Tuple(y)) => x@ == y@,
        (RigidTy::CoroutineWitness(x0, x1), RigidTy::CoroutineWitness(y0, y1)) =>
            jeq(x0, y0) && jeq(x1, y1),
        (RigidTy::Unknown(x), RigidTy::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_ty_kind(x: TyKind, y: TyKind) -> bool {
    match (x, y) {
        (TyKind::RigidTy(x), TyKind::RigidTy(y)) => eq_rigid_ty(x, y),
        (TyKind::Alias(x0, x1), TyKind::Alias(y0, y1)) =>
            jeq(x0, y0) && jeq(x1, y1),
        (TyKind::Param(x), TyKind::Param(y)) => jeq(x, y),
        (TyKind::Bound(x0, x1), TyKind::Bound(y0, y1)) =>
            jeq(x0, y0) && jeq(x1, y1),
        (TyKind::Unknown(x), TyKind::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_ty_row(x: TyRow, y: TyRow) -> bool {
    &&& x.id == y.id
    &&& eq_ty_kind(x.kind, y.kind)
}

pub open spec fn eq_adt_kind(x: AdtKind, y: AdtKind) -> bool {
    match (x, y) {
        (AdtKind::Unknown(x), AdtKind::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_adt_variant(x: AdtVariant, y: AdtVariant) -> bool {
    &&& x.discr == y.discr
    &&& x.fields@ == y.fields@
}

pub open spec fn eq_adt_variants(x: Seq<AdtVariant>, y: Seq<AdtVariant>) -> bool {
    x.len() == y.len() && forall|i: int| 0 <= i < x.len() ==> eq_adt_variant(#[trigger] x[i], y[i])
}

pub open spec fn eq_adt(x: Adt, y: Adt) -> bool {
    &&& x.ty == y.ty
    &&& x.name@ == y.name@
    &&& eq_adt_kind(x.kind, y.kind)
    &&& x.is_box == y.is_box
    &&& eq_adt_variants(x.variants@, y.variants@)
}

pub open spec fn eq_fields_shape(x: FieldsShape, y: FieldsShape) -> bool {
    match (x, y) {
        (FieldsShape::Arbitrary { offsets: x }, FieldsShape::Arbitrary { offsets: y }) => x@ == y@,
        (FieldsShape::Unknown(x), FieldsShape::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_integer_length(x: IntegerLength, y: IntegerLength) -> bool {
    match (x, y) {
        (IntegerLength::Unknown(x), IntegerLength::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_primitive(x: Primitive, y: Primitive) -> bool {
    match (x, y) {
        (Primitive::Int { length: x0, signed: x1 }, Primitive::Int { length: y0, signed: y1 }) =>
            eq_integer_length(x0, y0) && x1 == y1,
        (Primitive::Float { length: x }, Primitive::Float { length: y }) => jeq(x, y),
        (Primitive::Unknown(x), Primitive::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_scalar(x: Scalar, y: Scalar) -> bool {
    match (x, y) {
        (Scalar::Initialized { value: x0, valid_range: x1 }, Scalar::Initialized { value: y0, valid_range: y1 }) =>
            eq_primitive(x0, y0) && x1 == y1,
        (Scalar::Union { value: x }, Scalar::Union { value: y }) => eq_primitive(x, y),
        (Scalar::Unknown(x), Scalar::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_tag_encoding(x: TagEncoding, y: TagEncoding) -> bool {
    match (x, y) {
        (TagEncoding::Unknown(x), TagEncoding::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_variant_fields(x: VariantFields, y: VariantFields) -> bool {
    x.offsets@ == y.offsets@
}

pub open spec fn eq_variant_fields_list(x: Seq<VariantFields>, y: Seq<VariantFields>) -> bool {
    x.len() == y.len() && forall|i: int| 0 <= i < x.len() ==> eq_variant_fields(#[trigger] x[i], y[i])
}

pub open spec fn eq_variants_shape(x: VariantsShape, y: VariantsShape) -> bool {
    match (x, y) {
        (VariantsShape::Multiple { tag: x0, tag_encoding: x1, tag_field: x2, variants: x3 },
         VariantsShape::Multiple { tag: y0, tag_encoding: y1, tag_field: y2, variants: y3 }) =>
            eq_scalar(x0, y0) && eq_tag_encoding(x1, y1) && x2 == y2 && eq_variant_fields_list(x3@, y3@),
        (VariantsShape::Unknown(x), VariantsShape::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_layout_shape(x: LayoutShape, y: LayoutShape) -> bool {
    &&& eq_fields_shape(x.fields, y.fields)
    &&& eq_variants_shape(x.variants, y.variants)
    &&& jeq(x.abi, y.abi)
    &&& x.abi_align == y.abi_align
    &&& x.size == y.size
}

pub open spec fn eq_layout_row(x: LayoutRow, y: LayoutRow) -> bool {
    &&& x.ty == y.ty
    &&& eq_layout_shape(x.shape, y.shape)
}

pub open spec fn eq_global_alloc(x: GlobalAlloc, y: GlobalAlloc) -> bool {
    match (x, y) {
        (GlobalAlloc::Function(x), GlobalAlloc::Function(y)) => jeq(x, y),
        (GlobalAlloc::VTable(x0, x1), GlobalAlloc::VTable(y0, y1)) =>
            jeq(x0, y0) && jeq(x1, y1),
        (GlobalAlloc::Memory(x), GlobalAlloc::Memory(y)) => eq_allocation(x, y),
        (GlobalAlloc::Unknown(x), GlobalAlloc::Unknown(y)) => jeq(x, y),
        _ => x == y,
    }
}

pub open spec fn eq_alloc_row(x: AllocRow, y: AllocRow) -> bool {
    &&& x.id == y.id
    &&& eq_global_alloc(x.alloc, y.alloc)
}

pub open spec fn eq_span_row(x: SpanRow, y: SpanRow) -> bool {
    &&& x.id == y.id
    &&& x.file@ == y.file@
    &&& x.line == y.line
}

pub open spec fn eq_items(x: Seq<Item>, y: Seq<Item>) -> bool {
    x.len() == y.len() && forall|i: int| 0 <= i < x.len() ==> eq_item(#[trigger] x[i], y[i])
}

pub open spec fn eq_insts(x: Seq<Inst>, y: Seq<Inst>) -> bool {
    x.len() == y.len() && forall|i: int| 0 <= i < x.len() ==> eq_inst(#[trigger] x[i], y[i])
}

pub open spec fn eq_calls(x: Seq<Call>, y: Seq<Call>) -> bool {
    x.len() == y.len() && forall|i: int| 0 <= i < x.len() ==> eq_call(#[trigger] x[i], y[i])
}

pub open spec fn eq_ty_rows(x: Seq<TyRow>, y: Seq<TyRow>) -> bool {
    x.len() == y.len() && forall|i: int| 0 <= i < x.len() ==> eq_ty_row(#[trigger] x[i], y[i])
}

pub open spec fn eq_adts(x: Seq<Adt>, y: Seq<Adt>) -> bool {
    x.len() == y.len() && forall|i: int| 0 <= i < x.len() ==> eq_adt(#[trigger] x[i], y[i])
}

pub open spec fn eq_layouts(x: Seq<LayoutRow>, y: Seq<LayoutRow>) -> bool {
    x.len() == y.len() && forall|i: int| 0 <= i < x.len() ==> eq_layout_row(#[trigger] x[i], y[i])
}

pub open spec fn eq_allocs(x: Seq<AllocRow>, y: Seq<AllocRow>) -> bool {
    x.len() == y.len() && forall|i: int| 0 <= i < x.len() ==> eq_alloc_row(#[trigger] x[i], y[i])
}

pub open spec fn eq_spans(x: Seq<SpanRow>, y: Seq<SpanRow>) -> bool {
    x.len() == y.len() && forall|i: int| 0 <= i < x.len() ==> eq_span_row(#[trigger] x[i], y[i])
}

pub open spec fn eq_crate(x: MirCrate, y: MirCrate) -> bool {
    &&& x.crate_name@ == y.crate_name@
    &&& eq_items(x.items@, y.items@)
    &&& eq_insts(x.insts@, y.insts@)
    &&& eq_calls(x.calls@, y.calls@)
    &&& x.drops@ == y.drops@
    &&& eq_ty_rows(x.tys@, y.tys@)
    &&& eq_adts(x.adts@, y.adts@)
    &&& x.consts@ == y.consts@
    &&& eq_layouts(x.layouts@, y.layouts@)
    &&& eq_allocs(x.allocs@, y.allocs@)
    &&& eq_spans(x.spans@, y.spans@)
}

// ------------------------------------------------------------------ each clause is a function of its JSON value

proof fn fun_strs(a: Json, b: Json, x: Seq<Vec<u8>>, y: Seq<Vec<u8>>)
    requires jeq(a, b), decode_strs(a, x), decode_strs(b, y),
    ensures eq_strs(x, y),
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies (#[trigger] x[i])@ == y[i]@ by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_str(p, x[i]) && decode_str(q, y[i]));
    }
}

proof fn fun_item(a: Json, b: Json, x: Item, y: Item)
    requires jeq(a, b), decode_item(a, x), decode_item(b, y),
    ensures eq_item(x, y),
{
    lemma_obj(a, b);
    fun_strs(fld(a, 3), fld(b, 3), x.attrs@, y.attrs@);
}

proof fn fun_instance_kind(a: Json, b: Json, x: InstanceKind, y: InstanceKind)
    requires jeq(a, b), decode_instance_kind(a, x), decode_instance_kind(b, y),
    ensures eq_instance_kind(x, y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    if !unit(a) && p is Obj { lemma_obj(p, q); }
}

proof fn fun_projection_elem(a: Json, b: Json, x: ProjectionElem, y: ProjectionElem)
    requires jeq(a, b), decode_projection_elem(a, x), decode_projection_elem(b, y),
    ensures eq_projection_elem(x, y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    if !unit(a) && p is Arr { lemma_arr(p, q); }
    if !unit(a) && p is Obj { lemma_obj(p, q); }
}

proof fn fun_projection(a: Json, b: Json, x: Seq<ProjectionElem>, y: Seq<ProjectionElem>)
    requires jeq(a, b), decode_projection(a, x), decode_projection(b, y),
    ensures eq_projection(x, y),
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies eq_projection_elem(#[trigger] x[i], y[i]) by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_projection_elem(p, x[i]) && decode_projection_elem(q, y[i]));
        fun_projection_elem(p, q, x[i], y[i]);
    }
}

proof fn fun_place(a: Json, b: Json, x: Place, y: Place)
    requires jeq(a, b), decode_place(a, x), decode_place(b, y),
    ensures eq_place(x, y),
{
    lemma_obj(a, b);
    fun_projection(fld(a, 1), fld(b, 1), x.projection@, y.projection@);
}

proof fn fun_ty_const(a: Json, b: Json, x: TyConst, y: TyConst)
    requires jeq(a, b), decode_ty_const(a, x), decode_ty_const(b, y),
    ensures eq_ty_const(x, y),
{
    lemma_obj(a, b);
}

proof fn fun_generic_arg_kind(a: Json, b: Json, x: GenericArgKind, y: GenericArgKind)
    requires jeq(a, b), decode_generic_arg_kind(a, x), decode_generic_arg_kind(b, y),
    ensures eq_generic_arg_kind(x, y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    match (x, y) {
        (GenericArgKind::Const(x), GenericArgKind::Const(y)) => fun_ty_const(p, q, x, y),
        _ => {},
    }
}

proof fn fun_generic_arg_kinds(a: Json, b: Json, x: Seq<GenericArgKind>, y: Seq<GenericArgKind>)
    requires jeq(a, b), decode_generic_arg_kinds(a, x), decode_generic_arg_kinds(b, y),
    ensures eq_generic_arg_kinds(x, y),
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies eq_generic_arg_kind(#[trigger] x[i], y[i]) by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_generic_arg_kind(p, x[i]) && decode_generic_arg_kind(q, y[i]));
        fun_generic_arg_kind(p, q, x[i], y[i]);
    }
}

proof fn fun_generic_args(a: Json, b: Json, x: GenericArgs, y: GenericArgs)
    requires jeq(a, b), decode_generic_args(a, x), decode_generic_args(b, y),
    ensures eq_generic_args(x, y),
{
    fun_generic_arg_kinds(a, b, x.0@, y.0@);
}

proof fn fun_mutability(a: Json, b: Json, x: Mutability, y: Mutability)
    requires jeq(a, b), decode_mutability(a, x), decode_mutability(b, y),
    ensures eq_mutability(x, y),
{
    lemma_enum(a, b);
}

proof fn fun_aggregate_kind(a: Json, b: Json, x: AggregateKind, y: AggregateKind)
    requires jeq(a, b), decode_aggregate_kind(a, x), decode_aggregate_kind(b, y),
    ensures eq_aggregate_kind(x, y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    if !unit(a) && p is Arr { lemma_arr(p, q); }
    match (x, y) {
        (AggregateKind::Adt(_, _, x2, _, _),
         AggregateKind::Adt(_, _, y2, _, _)) => fun_generic_args(at(p, 2), at(q, 2), x2, y2),
        (AggregateKind::Closure(_, x1), AggregateKind::Closure(_, y1)) => fun_generic_args(at(p, 1), at(q, 1), x1, y1),
        (AggregateKind::RawPtr(_, x1), AggregateKind::RawPtr(_, y1)) => fun_mutability(at(p, 1), at(q, 1), x1, y1),
        _ => {},
    }
}

proof fn fun_ptrs(a: Json, b: Json, x: Seq<(usize, AllocId)>, y: Seq<(usize, AllocId)>)
    requires jeq(a, b), decode_ptrs(a, x), decode_ptrs(b, y),
    ensures x == y,
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies #[trigger] x[i] == y[i] by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_ptr(p, x[i]) && decode_ptr(q, y[i]));
        lemma_arr(p, q);
    }
    assert(x =~= y);
}

proof fn fun_provenance_map(a: Json, b: Json, x: ProvenanceMap, y: ProvenanceMap)
    requires jeq(a, b), decode_provenance_map(a, x), decode_provenance_map(b, y),
    ensures eq_provenance_map(x, y),
{
    lemma_obj(a, b);
    fun_ptrs(fld(a, 0), fld(b, 0), x.ptrs@, y.ptrs@);
}

proof fn fun_bytes(a: Json, b: Json, x: Seq<Option<u8>>, y: Seq<Option<u8>>)
    requires jeq(a, b), decode_bytes(a, x), decode_bytes(b, y),
    ensures x == y,
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies #[trigger] x[i] == y[i] by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_opt_u8(p, x[i]) && decode_opt_u8(q, y[i]));
    }
    assert(x =~= y);
}

proof fn fun_allocation(a: Json, b: Json, x: Allocation, y: Allocation)
    requires jeq(a, b), decode_allocation(a, x), decode_allocation(b, y),
    ensures eq_allocation(x, y),
{
    lemma_obj(a, b);
    fun_bytes(fld(a, 0), fld(b, 0), x.bytes@, y.bytes@);
    fun_provenance_map(fld(a, 1), fld(b, 1), x.provenance, y.provenance);
    fun_mutability(fld(a, 3), fld(b, 3), x.mutability, y.mutability);
}

proof fn fun_constant_kind(a: Json, b: Json, x: ConstantKind, y: ConstantKind)
    requires jeq(a, b), decode_constant_kind(a, x), decode_constant_kind(b, y),
    ensures eq_constant_kind(x, y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    match (x, y) {
        (ConstantKind::Ty(x), ConstantKind::Ty(y)) => fun_ty_const(p, q, x, y),
        (ConstantKind::Allocated(x), ConstantKind::Allocated(y)) => fun_allocation(p, q, x, y),
        _ => {},
    }
}

proof fn fun_mir_const(a: Json, b: Json, x: MirConst, y: MirConst)
    requires jeq(a, b), decode_mir_const(a, x), decode_mir_const(b, y),
    ensures eq_mir_const(x, y),
{
    lemma_obj(a, b);
    fun_constant_kind(fld(a, 0), fld(b, 0), x.kind, y.kind);
}

proof fn fun_const_operand(a: Json, b: Json, x: ConstOperand, y: ConstOperand)
    requires jeq(a, b), decode_const_operand(a, x), decode_const_operand(b, y),
    ensures eq_const_operand(x, y),
{
    lemma_obj(a, b);
    fun_mir_const(fld(a, 2), fld(b, 2), x.const_, y.const_);
}

proof fn fun_operand(a: Json, b: Json, x: Operand, y: Operand)
    requires jeq(a, b), decode_operand(a, x), decode_operand(b, y),
    ensures eq_operand(x, y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    match (x, y) {
        (Operand::Copy(x), Operand::Copy(y)) => fun_place(p, q, x, y),
        (Operand::Move(x), Operand::Move(y)) => fun_place(p, q, x, y),
        (Operand::Constant(x), Operand::Constant(y)) => fun_const_operand(p, q, x, y),
        _ => {},
    }
}

proof fn fun_bin_op(a: Json, b: Json, x: BinOp, y: BinOp)
    requires jeq(a, b), decode_bin_op(a, x), decode_bin_op(b, y),
    ensures eq_bin_op(x, y),
{
    lemma_enum(a, b);
}

proof fn fun_pointer_coercion(a: Json, b: Json, x: PointerCoercion, y: PointerCoercion)
    requires jeq(a, b), decode_pointer_coercion(a, x), decode_pointer_coercion(b, y),
    ensures eq_pointer_coercion(x, y),
{
    lemma_enum(a, b);
}

proof fn fun_cast_kind(a: Json, b: Json, x: CastKind, y: CastKind)
    requires jeq(a, b), decode_cast_kind(a, x), decode_cast_kind(b, y),
    ensures eq_cast_kind(x, y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    match (x, y) {
        (CastKind::PointerCoercion(x), CastKind::PointerCoercion(y)) => fun_pointer_coercion(p, q, x, y),
        _ => {},
    }
}

proof fn fun_borrow_kind(a: Json, b: Json, x: BorrowKind, y: BorrowKind)
    requires jeq(a, b), decode_borrow_kind(a, x), decode_borrow_kind(b, y),
    ensures eq_borrow_kind(x, y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    if !unit(a) && p is Obj { lemma_obj(p, q); }
}

proof fn fun_un_op(a: Json, b: Json, x: UnOp, y: UnOp)
    requires jeq(a, b), decode_un_op(a, x), decode_un_op(b, y),
    ensures eq_un_op(x, y),
{
    lemma_enum(a, b);
}

proof fn fun_operands(a: Json, b: Json, x: Seq<Operand>, y: Seq<Operand>)
    requires jeq(a, b), decode_operands(a, x), decode_operands(b, y),
    ensures eq_operands(x, y),
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies eq_operand(#[trigger] x[i], y[i]) by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_operand(p, x[i]) && decode_operand(q, y[i]));
        fun_operand(p, q, x[i], y[i]);
    }
}

proof fn fun_rvalue(a: Json, b: Json, x: Rvalue, y: Rvalue)
    requires jeq(a, b), decode_rvalue(a, x), decode_rvalue(b, y),
    ensures eq_rvalue(x, y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    if !unit(a) && p is Arr { lemma_arr(p, q); }
    match (x, y) {
        (Rvalue::AddressOf(_, x1), Rvalue::AddressOf(_, y1)) => fun_place(at(p, 1), at(q, 1), x1, y1),
        (Rvalue::Aggregate(x0, x1), Rvalue::Aggregate(y0, y1)) => {
            fun_aggregate_kind(at(p, 0), at(q, 0), x0, y0);
            fun_operands(at(p, 1), at(q, 1), x1@, y1@);
        },
        (Rvalue::BinaryOp(x0, x1, x2), Rvalue::BinaryOp(y0, y1, y2)) => {
            fun_bin_op(at(p, 0), at(q, 0), x0, y0);
            fun_operand(at(p, 1), at(q, 1), x1, y1);
            fun_operand(at(p, 2), at(q, 2), x2, y2);
        },
        (Rvalue::Cast(x0, x1, _), Rvalue::Cast(y0, y1, _)) => {
            fun_cast_kind(at(p, 0), at(q, 0), x0, y0);
            fun_operand(at(p, 1), at(q, 1), x1, y1);
        },
        (Rvalue::CheckedBinaryOp(x0, x1, x2), Rvalue::CheckedBinaryOp(y0, y1, y2)) => {
            fun_bin_op(at(p, 0), at(q, 0), x0, y0);
            fun_operand(at(p, 1), at(q, 1), x1, y1);
            fun_operand(at(p, 2), at(q, 2), x2, y2);
        },
        (Rvalue::CopyForDeref(x), Rvalue::CopyForDeref(y)) => fun_place(p, q, x, y),
        (Rvalue::Discriminant(x), Rvalue::Discriminant(y)) => fun_place(p, q, x, y),
        (Rvalue::Len(x), Rvalue::Len(y)) => fun_place(p, q, x, y),
        (Rvalue::Ref(_, x1, x2), Rvalue::Ref(_, y1, y2)) => {
            fun_borrow_kind(at(p, 1), at(q, 1), x1, y1);
            fun_place(at(p, 2), at(q, 2), x2, y2);
        },
        (Rvalue::Repeat(x0, x1), Rvalue::Repeat(y0, y1)) => {
            fun_operand(at(p, 0), at(q, 0), x0, y0);
            fun_ty_const(at(p, 1), at(q, 1), x1, y1);
        },
        (Rvalue::UnaryOp(x0, x1), Rvalue::UnaryOp(y0, y1)) => {
            fun_un_op(at(p, 0), at(q, 0), x0, y0);
            fun_operand(at(p, 1), at(q, 1), x1, y1);
        },
        (Rvalue::Use(x0, _), Rvalue::Use(y0, _)) => fun_operand(at(p, 0), at(q, 0), x0, y0),
        (Rvalue::Reborrow(_, x1, x2), Rvalue::Reborrow(_, y1, y2)) => {
            fun_mutability(at(p, 1), at(q, 1), x1, y1);
            fun_place(at(p, 2), at(q, 2), x2, y2);
        },
        _ => {},
    }
}

proof fn fun_intrinsic(a: Json, b: Json, x: NonDivergingIntrinsic, y: NonDivergingIntrinsic)
    requires jeq(a, b), decode_intrinsic(a, x), decode_intrinsic(b, y),
    ensures eq_intrinsic(x, y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    match (x, y) {
        (NonDivergingIntrinsic::Assume(x), NonDivergingIntrinsic::Assume(y)) => fun_operand(p, q, x, y),
        (NonDivergingIntrinsic::CopyNonOverlapping(x), NonDivergingIntrinsic::CopyNonOverlapping(y)) => {
            lemma_obj(p, q);
            fun_operand(fld(p, 0), fld(q, 0), x.src, y.src);
            fun_operand(fld(p, 1), fld(q, 1), x.dst, y.dst);
            fun_operand(fld(p, 2), fld(q, 2), x.count, y.count);
        },
        _ => {},
    }
}

proof fn fun_statement_kind(a: Json, b: Json, x: StatementKind, y: StatementKind)
    requires jeq(a, b), decode_statement_kind(a, x), decode_statement_kind(b, y),
    ensures eq_statement_kind(x, y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    if !unit(a) && p is Arr { lemma_arr(p, q); }
    if !unit(a) && p is Obj { lemma_obj(p, q); }
    match (x, y) {
        (StatementKind::Assign(x0, x1), StatementKind::Assign(y0, y1)) => {
            fun_place(at(p, 0), at(q, 0), x0, y0);
            fun_rvalue(at(p, 1), at(q, 1), x1, y1);
        },
        (StatementKind::FakeRead(_, x1), StatementKind::FakeRead(_, y1)) => fun_place(at(p, 1), at(q, 1), x1, y1),
        (StatementKind::SetDiscriminant { place: x0, .. },
         StatementKind::SetDiscriminant { place: y0, .. }) => fun_place(fld(p, 0), fld(q, 0), x0, y0),
        (StatementKind::PlaceMention(x), StatementKind::PlaceMention(y)) => fun_place(p, q, x, y),
        (StatementKind::AscribeUserType { place: x0, .. },
         StatementKind::AscribeUserType { place: y0, .. }) => fun_place(fld(p, 0), fld(q, 0), x0, y0),
        (StatementKind::Intrinsic(x), StatementKind::Intrinsic(y)) => fun_intrinsic(p, q, x, y),
        _ => {},
    }
}

proof fn fun_statement(a: Json, b: Json, x: Statement, y: Statement)
    requires jeq(a, b), decode_statement(a, x), decode_statement(b, y),
    ensures eq_statement(x, y),
{
    lemma_obj(a, b);
    fun_statement_kind(fld(a, 0), fld(b, 0), x.kind, y.kind);
}

proof fn fun_branches(a: Json, b: Json, x: Seq<(u128, BasicBlockIdx)>, y: Seq<(u128, BasicBlockIdx)>)
    requires jeq(a, b), decode_branches(a, x), decode_branches(b, y),
    ensures x == y,
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies #[trigger] x[i] == y[i] by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_branch(p, x[i]) && decode_branch(q, y[i]));
        lemma_arr(p, q);
    }
    assert(x =~= y);
}

proof fn fun_switch_targets(a: Json, b: Json, x: SwitchTargets, y: SwitchTargets)
    requires jeq(a, b), decode_switch_targets(a, x), decode_switch_targets(b, y),
    ensures eq_switch_targets(x, y),
{
    lemma_obj(a, b);
    fun_branches(fld(a, 0), fld(b, 0), x.branches@, y.branches@);
}

proof fn fun_terminator_kind(a: Json, b: Json, x: TerminatorKind, y: TerminatorKind)
    requires jeq(a, b), decode_terminator_kind(a, x), decode_terminator_kind(b, y),
    ensures eq_terminator_kind(x, y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    if !unit(a) && p is Obj { lemma_obj(p, q); }
    match (x, y) {
        (TerminatorKind::SwitchInt { discr: x0, targets: x1 },
         TerminatorKind::SwitchInt { discr: y0, targets: y1 }) => {
            fun_operand(fld(p, 0), fld(q, 0), x0, y0);
            fun_switch_targets(fld(p, 1), fld(q, 1), x1, y1);
        },
        (TerminatorKind::Drop { place: x0, .. },
         TerminatorKind::Drop { place: y0, .. }) => fun_place(fld(p, 0), fld(q, 0), x0, y0),
        (TerminatorKind::Call { func: x0, args: x1, destination: x2, .. },
         TerminatorKind::Call { func: y0, args: y1, destination: y2, .. }) => {
            fun_operand(fld(p, 0), fld(q, 0), x0, y0);
            fun_operands(fld(p, 1), fld(q, 1), x1@, y1@);
            fun_place(fld(p, 2), fld(q, 2), x2, y2);
        },
        (TerminatorKind::Assert { cond: x0, .. },
         TerminatorKind::Assert { cond: y0, .. }) => fun_operand(fld(p, 0), fld(q, 0), x0, y0),
        _ => {},
    }
}

proof fn fun_terminator(a: Json, b: Json, x: Terminator, y: Terminator)
    requires jeq(a, b), decode_terminator(a, x), decode_terminator(b, y),
    ensures eq_terminator(x, y),
{
    lemma_obj(a, b);
    fun_terminator_kind(fld(a, 0), fld(b, 0), x.kind, y.kind);
}

proof fn fun_statements(a: Json, b: Json, x: Seq<Statement>, y: Seq<Statement>)
    requires jeq(a, b), decode_statements(a, x), decode_statements(b, y),
    ensures eq_statements(x, y),
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies eq_statement(#[trigger] x[i], y[i]) by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_statement(p, x[i]) && decode_statement(q, y[i]));
        fun_statement(p, q, x[i], y[i]);
    }
}

proof fn fun_basic_block(a: Json, b: Json, x: BasicBlock, y: BasicBlock)
    requires jeq(a, b), decode_basic_block(a, x), decode_basic_block(b, y),
    ensures eq_basic_block(x, y),
{
    lemma_obj(a, b);
    fun_statements(fld(a, 0), fld(b, 0), x.statements@, y.statements@);
    fun_terminator(fld(a, 1), fld(b, 1), x.terminator, y.terminator);
}

proof fn fun_local_decl(a: Json, b: Json, x: LocalDecl, y: LocalDecl)
    requires jeq(a, b), decode_local_decl(a, x), decode_local_decl(b, y),
    ensures eq_local_decl(x, y),
{
    lemma_obj(a, b);
    fun_mutability(fld(a, 2), fld(b, 2), x.mutability, y.mutability);
}

proof fn fun_var_debug_info_contents(a: Json, b: Json, x: VarDebugInfoContents, y: VarDebugInfoContents)
    requires jeq(a, b), decode_var_debug_info_contents(a, x), decode_var_debug_info_contents(b, y),
    ensures eq_var_debug_info_contents(x, y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    match (x, y) {
        (VarDebugInfoContents::Place(x), VarDebugInfoContents::Place(y)) => fun_place(p, q, x, y),
        (VarDebugInfoContents::Const(x), VarDebugInfoContents::Const(y)) => fun_const_operand(p, q, x, y),
        _ => {},
    }
}

proof fn fun_var_debug_info(a: Json, b: Json, x: VarDebugInfo, y: VarDebugInfo)
    requires jeq(a, b), decode_var_debug_info(a, x), decode_var_debug_info(b, y),
    ensures eq_var_debug_info(x, y),
{
    lemma_obj(a, b);
    fun_var_debug_info_contents(fld(a, 3), fld(b, 3), x.value, y.value);
}

proof fn fun_blocks(a: Json, b: Json, x: Seq<BasicBlock>, y: Seq<BasicBlock>)
    requires jeq(a, b), decode_blocks(a, x), decode_blocks(b, y),
    ensures eq_blocks(x, y),
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies eq_basic_block(#[trigger] x[i], y[i]) by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_basic_block(p, x[i]) && decode_basic_block(q, y[i]));
        fun_basic_block(p, q, x[i], y[i]);
    }
}

proof fn fun_locals(a: Json, b: Json, x: Seq<LocalDecl>, y: Seq<LocalDecl>)
    requires jeq(a, b), decode_locals(a, x), decode_locals(b, y),
    ensures eq_locals(x, y),
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies eq_local_decl(#[trigger] x[i], y[i]) by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_local_decl(p, x[i]) && decode_local_decl(q, y[i]));
        fun_local_decl(p, q, x[i], y[i]);
    }
}

proof fn fun_var_debug_infos(a: Json, b: Json, x: Seq<VarDebugInfo>, y: Seq<VarDebugInfo>)
    requires jeq(a, b), decode_var_debug_infos(a, x), decode_var_debug_infos(b, y),
    ensures eq_var_debug_infos(x, y),
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies eq_var_debug_info(#[trigger] x[i], y[i]) by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_var_debug_info(p, x[i]) && decode_var_debug_info(q, y[i]));
        fun_var_debug_info(p, q, x[i], y[i]);
    }
}

proof fn fun_body(a: Json, b: Json, x: Body, y: Body)
    requires jeq(a, b), decode_body(a, x), decode_body(b, y),
    ensures eq_body(x, y),
{
    lemma_obj(a, b);
    fun_blocks(fld(a, 0), fld(b, 0), x.blocks@, y.blocks@);
    fun_locals(fld(a, 1), fld(b, 1), x.locals@, y.locals@);
    fun_var_debug_infos(fld(a, 3), fld(b, 3), x.var_debug_info@, y.var_debug_info@);
}

proof fn fun_tys(a: Json, b: Json, x: Seq<Ty>, y: Seq<Ty>)
    requires jeq(a, b), decode_tys(a, x), decode_tys(b, y),
    ensures x == y,
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies #[trigger] x[i] == y[i] by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_usize(p, x[i]) && decode_usize(q, y[i]));
    }
    assert(x =~= y);
}

proof fn fun_fn_sig(a: Json, b: Json, x: FnSig, y: FnSig)
    requires jeq(a, b), decode_fn_sig(a, x), decode_fn_sig(b, y),
    ensures eq_fn_sig(x, y),
{
    lemma_obj(a, b);
    fun_tys(fld(a, 0), fld(b, 0), x.inputs_and_output@, y.inputs_and_output@);
}

proof fn fun_opt_body(a: Json, b: Json, x: Option<Body>, y: Option<Body>)
    requires jeq(a, b), decode_opt_body(a, x), decode_opt_body(b, y),
    ensures eq_opt_body(x, y),
{
    if x is Some && y is Some { fun_body(a, b, x->Some_0, y->Some_0); }
}

proof fn fun_opt_fn_sig(a: Json, b: Json, x: Option<FnSig>, y: Option<FnSig>)
    requires jeq(a, b), decode_opt_fn_sig(a, x), decode_opt_fn_sig(b, y),
    ensures eq_opt_fn_sig(x, y),
{
    if x is Some && y is Some { fun_fn_sig(a, b, x->Some_0, y->Some_0); }
}

proof fn fun_inst(a: Json, b: Json, x: Inst, y: Inst)
    requires jeq(a, b), decode_inst(a, x), decode_inst(b, y),
    ensures eq_inst(x, y),
{
    lemma_obj(a, b);
    fun_instance_kind(fld(a, 7), fld(b, 7), x.kind, y.kind);
    fun_opt_body(fld(a, 8), fld(b, 8), x.body, y.body);
    fun_opt_fn_sig(fld(a, 9), fld(b, 9), x.fn_sig, y.fn_sig);
}

proof fn fun_call(a: Json, b: Json, x: Call, y: Call)
    requires jeq(a, b), decode_call(a, x), decode_call(b, y),
    ensures eq_call(x, y),
{
    lemma_obj(a, b);
    fun_generic_args(fld(a, 3), fld(b, 3), x.args, y.args);
}

proof fn fun_drop_row(a: Json, b: Json, x: DropRow, y: DropRow)
    requires jeq(a, b), decode_drop_row(a, x), decode_drop_row(b, y),
    ensures x == y,
{
    lemma_obj(a, b);
}

proof fn fun_int_ty(a: Json, b: Json, x: IntTy, y: IntTy)
    requires jeq(a, b), decode_int_ty(a, x), decode_int_ty(b, y),
    ensures eq_int_ty(x, y),
{
    lemma_enum(a, b);
}

proof fn fun_uint_ty(a: Json, b: Json, x: UintTy, y: UintTy)
    requires jeq(a, b), decode_uint_ty(a, x), decode_uint_ty(b, y),
    ensures eq_uint_ty(x, y),
{
    lemma_enum(a, b);
}

proof fn fun_rigid_ty(a: Json, b: Json, x: RigidTy, y: RigidTy)
    requires jeq(a, b), decode_rigid_ty(a, x), decode_rigid_ty(b, y),
    ensures eq_rigid_ty(x, y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    if !unit(a) && p is Arr { lemma_arr(p, q); }
    match (x, y) {
        (RigidTy::Int(x), RigidTy::Int(y)) => fun_int_ty(p, q, x, y),
        (RigidTy::Uint(x), RigidTy::Uint(y)) => fun_uint_ty(p, q, x, y),
        (RigidTy::Adt(_, x1), RigidTy::Adt(_, y1)) => fun_generic_args(at(p, 1), at(q, 1), x1, y1),
        (RigidTy::Array(_, x1), RigidTy::Array(_, y1)) => fun_ty_const(at(p, 1), at(q, 1), x1, y1),
        (RigidTy::RawPtr(_, x1), RigidTy::RawPtr(_, y1)) => fun_mutability(at(p, 1), at(q, 1), x1, y1),
        (RigidTy::Ref(_, _, x2), RigidTy::Ref(_, _, y2)) => fun_mutability(at(p, 2), at(q, 2), x2, y2),
        (RigidTy::FnDef(_, x1), RigidTy::FnDef(_, y1)) => fun_generic_args(at(p, 1), at(q, 1), x1, y1),
        (RigidTy::Closure(_, x1), RigidTy::Closure(_, y1)) => fun_generic_args(at(p, 1), at(q, 1), x1, y1),
        (RigidTy::Tuple(x), RigidTy::Tuple(y)) => fun_tys(p, q, x@, y@),
        _ => {},
    }
}

proof fn fun_ty_kind(a: Json, b: Json, x: TyKind, y: TyKind)
    requires jeq(a, b), decode_ty_kind(a, x), decode_ty_kind(b, y),
    ensures eq_ty_kind(x, y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    if !unit(a) && p is Arr { lemma_arr(p, q); }
    match (x, y) {
        (TyKind::RigidTy(x), TyKind::RigidTy(y)) => fun_rigid_ty(p, q, x, y),
        _ => {},
    }
}

proof fn fun_ty_row(a: Json, b: Json, x: TyRow, y: TyRow)
    requires jeq(a, b), decode_ty_row(a, x), decode_ty_row(b, y),
    ensures eq_ty_row(x, y),
{
    lemma_obj(a, b);
    fun_ty_kind(fld(a, 1), fld(b, 1), x.kind, y.kind);
}

proof fn fun_adt_kind(a: Json, b: Json, x: AdtKind, y: AdtKind)
    requires jeq(a, b), decode_adt_kind(a, x), decode_adt_kind(b, y),
    ensures eq_adt_kind(x, y),
{
    lemma_enum(a, b);
}

proof fn fun_adt_variant(a: Json, b: Json, x: AdtVariant, y: AdtVariant)
    requires jeq(a, b), decode_adt_variant(a, x), decode_adt_variant(b, y),
    ensures eq_adt_variant(x, y),
{
    lemma_obj(a, b);
    fun_tys(fld(a, 1), fld(b, 1), x.fields@, y.fields@);
}

proof fn fun_adt_variants(a: Json, b: Json, x: Seq<AdtVariant>, y: Seq<AdtVariant>)
    requires jeq(a, b), decode_adt_variants(a, x), decode_adt_variants(b, y),
    ensures eq_adt_variants(x, y),
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies eq_adt_variant(#[trigger] x[i], y[i]) by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_adt_variant(p, x[i]) && decode_adt_variant(q, y[i]));
        fun_adt_variant(p, q, x[i], y[i]);
    }
}

proof fn fun_adt(a: Json, b: Json, x: Adt, y: Adt)
    requires jeq(a, b), decode_adt(a, x), decode_adt(b, y),
    ensures eq_adt(x, y),
{
    lemma_obj(a, b);
    fun_adt_kind(fld(a, 2), fld(b, 2), x.kind, y.kind);
    fun_adt_variants(fld(a, 4), fld(b, 4), x.variants@, y.variants@);
}

proof fn fun_const_row(a: Json, b: Json, x: ConstRow, y: ConstRow)
    requires jeq(a, b), decode_const_row(a, x), decode_const_row(b, y),
    ensures x == y,
{
    lemma_obj(a, b);
}

proof fn fun_machine_size(a: Json, b: Json, x: MachineSize, y: MachineSize)
    requires jeq(a, b), decode_machine_size(a, x), decode_machine_size(b, y),
    ensures x == y,
{
    lemma_obj(a, b);
}

proof fn fun_machine_sizes(a: Json, b: Json, x: Seq<MachineSize>, y: Seq<MachineSize>)
    requires jeq(a, b), decode_machine_sizes(a, x), decode_machine_sizes(b, y),
    ensures x == y,
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies #[trigger] x[i] == y[i] by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_machine_size(p, x[i]) && decode_machine_size(q, y[i]));
        fun_machine_size(p, q, x[i], y[i]);
    }
    assert(x =~= y);
}

proof fn fun_fields_shape(a: Json, b: Json, x: FieldsShape, y: FieldsShape)
    requires jeq(a, b), decode_fields_shape(a, x), decode_fields_shape(b, y),
    ensures eq_fields_shape(x, y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    if !unit(a) && p is Obj { lemma_obj(p, q); }
    match (x, y) {
        (FieldsShape::Array { stride: x0, .. },
         FieldsShape::Array { stride: y0, .. }) => fun_machine_size(fld(p, 0), fld(q, 0), x0, y0),
        (FieldsShape::Arbitrary { offsets: x },
         FieldsShape::Arbitrary { offsets: y }) => fun_machine_sizes(fld(p, 0), fld(q, 0), x@, y@),
        _ => {},
    }
}

proof fn fun_integer_length(a: Json, b: Json, x: IntegerLength, y: IntegerLength)
    requires jeq(a, b), decode_integer_length(a, x), decode_integer_length(b, y),
    ensures eq_integer_length(x, y),
{
    lemma_enum(a, b);
}

proof fn fun_primitive(a: Json, b: Json, x: Primitive, y: Primitive)
    requires jeq(a, b), decode_primitive(a, x), decode_primitive(b, y),
    ensures eq_primitive(x, y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    if !unit(a) && p is Obj { lemma_obj(p, q); }
    match (x, y) {
        (Primitive::Int { length: x0, .. },
         Primitive::Int { length: y0, .. }) => fun_integer_length(fld(p, 0), fld(q, 0), x0, y0),
        _ => {},
    }
}

proof fn fun_wrapping_range(a: Json, b: Json, x: WrappingRange, y: WrappingRange)
    requires jeq(a, b), decode_wrapping_range(a, x), decode_wrapping_range(b, y),
    ensures x == y,
{
    lemma_obj(a, b);
}

proof fn fun_scalar(a: Json, b: Json, x: Scalar, y: Scalar)
    requires jeq(a, b), decode_scalar(a, x), decode_scalar(b, y),
    ensures eq_scalar(x, y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    if !unit(a) && p is Obj { lemma_obj(p, q); }
    match (x, y) {
        (Scalar::Initialized { value: x0, valid_range: x1 }, Scalar::Initialized { value: y0, valid_range: y1 }) => {
            fun_primitive(fld(p, 0), fld(q, 0), x0, y0);
            fun_wrapping_range(fld(p, 1), fld(q, 1), x1, y1);
        },
        (Scalar::Union { value: x }, Scalar::Union { value: y }) => fun_primitive(fld(p, 0), fld(q, 0), x, y),
        _ => {},
    }
}

proof fn fun_range_inclusive(a: Json, b: Json, x: RangeInclusive, y: RangeInclusive)
    requires jeq(a, b), decode_range_inclusive(a, x), decode_range_inclusive(b, y),
    ensures x == y,
{
    lemma_obj(a, b);
}

proof fn fun_tag_encoding(a: Json, b: Json, x: TagEncoding, y: TagEncoding)
    requires jeq(a, b), decode_tag_encoding(a, x), decode_tag_encoding(b, y),
    ensures eq_tag_encoding(x, y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    if !unit(a) && p is Obj { lemma_obj(p, q); }
    match (x, y) {
        (TagEncoding::Niche { niche_variants: x1, .. },
         TagEncoding::Niche { niche_variants: y1, .. }) => fun_range_inclusive(fld(p, 1), fld(q, 1), x1, y1),
        _ => {},
    }
}

proof fn fun_variant_fields(a: Json, b: Json, x: VariantFields, y: VariantFields)
    requires jeq(a, b), decode_variant_fields(a, x), decode_variant_fields(b, y),
    ensures eq_variant_fields(x, y),
{
    lemma_obj(a, b);
    fun_machine_sizes(fld(a, 0), fld(b, 0), x.offsets@, y.offsets@);
}

proof fn fun_variant_fields_list(a: Json, b: Json, x: Seq<VariantFields>, y: Seq<VariantFields>)
    requires jeq(a, b), decode_variant_fields_list(a, x), decode_variant_fields_list(b, y),
    ensures eq_variant_fields_list(x, y),
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies eq_variant_fields(#[trigger] x[i], y[i]) by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_variant_fields(p, x[i]) && decode_variant_fields(q, y[i]));
        fun_variant_fields(p, q, x[i], y[i]);
    }
}

proof fn fun_variants_shape(a: Json, b: Json, x: VariantsShape, y: VariantsShape)
    requires jeq(a, b), decode_variants_shape(a, x), decode_variants_shape(b, y),
    ensures eq_variants_shape(x, y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    if !unit(a) && p is Obj { lemma_obj(p, q); }
    match (x, y) {
        (VariantsShape::Multiple { tag: x0, tag_encoding: x1, variants: x3, .. },
         VariantsShape::Multiple { tag: y0, tag_encoding: y1, variants: y3, .. }) => {
            fun_scalar(fld(p, 0), fld(q, 0), x0, y0);
            fun_tag_encoding(fld(p, 1), fld(q, 1), x1, y1);
            fun_variant_fields_list(fld(p, 3), fld(q, 3), x3@, y3@);
        },
        _ => {},
    }
}

proof fn fun_layout_shape(a: Json, b: Json, x: LayoutShape, y: LayoutShape)
    requires jeq(a, b), decode_layout_shape(a, x), decode_layout_shape(b, y),
    ensures eq_layout_shape(x, y),
{
    lemma_obj(a, b);
    fun_fields_shape(fld(a, 0), fld(b, 0), x.fields, y.fields);
    fun_variants_shape(fld(a, 1), fld(b, 1), x.variants, y.variants);
    fun_machine_size(fld(a, 4), fld(b, 4), x.size, y.size);
}

proof fn fun_layout_row(a: Json, b: Json, x: LayoutRow, y: LayoutRow)
    requires jeq(a, b), decode_layout_row(a, x), decode_layout_row(b, y),
    ensures eq_layout_row(x, y),
{
    lemma_obj(a, b);
    fun_layout_shape(fld(a, 1), fld(b, 1), x.shape, y.shape);
}

proof fn fun_global_alloc(a: Json, b: Json, x: GlobalAlloc, y: GlobalAlloc)
    requires jeq(a, b), decode_global_alloc(a, x), decode_global_alloc(b, y),
    ensures eq_global_alloc(x, y),
{
    lemma_enum(a, b);
    let (p, q) = (fld(a, 0), fld(b, 0));
    if !unit(a) && p is Arr { lemma_arr(p, q); }
    if !unit(a) && p is Obj { lemma_obj(p, q); }
    match (x, y) {
        (GlobalAlloc::Memory(x), GlobalAlloc::Memory(y)) => fun_allocation(p, q, x, y),
        _ => {},
    }
}

proof fn fun_alloc_row(a: Json, b: Json, x: AllocRow, y: AllocRow)
    requires jeq(a, b), decode_alloc_row(a, x), decode_alloc_row(b, y),
    ensures eq_alloc_row(x, y),
{
    lemma_obj(a, b);
    fun_global_alloc(fld(a, 1), fld(b, 1), x.alloc, y.alloc);
}

proof fn fun_span_row(a: Json, b: Json, x: SpanRow, y: SpanRow)
    requires jeq(a, b), decode_span_row(a, x), decode_span_row(b, y),
    ensures eq_span_row(x, y),
{
    lemma_obj(a, b);
}

proof fn fun_items(a: Json, b: Json, x: Seq<Item>, y: Seq<Item>)
    requires jeq(a, b), decode_items(a, x), decode_items(b, y),
    ensures eq_items(x, y),
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies eq_item(#[trigger] x[i], y[i]) by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_item(p, x[i]) && decode_item(q, y[i]));
        fun_item(p, q, x[i], y[i]);
    }
}

proof fn fun_insts(a: Json, b: Json, x: Seq<Inst>, y: Seq<Inst>)
    requires jeq(a, b), decode_insts(a, x), decode_insts(b, y),
    ensures eq_insts(x, y),
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies eq_inst(#[trigger] x[i], y[i]) by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_inst(p, x[i]) && decode_inst(q, y[i]));
        fun_inst(p, q, x[i], y[i]);
    }
}

proof fn fun_calls(a: Json, b: Json, x: Seq<Call>, y: Seq<Call>)
    requires jeq(a, b), decode_calls(a, x), decode_calls(b, y),
    ensures eq_calls(x, y),
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies eq_call(#[trigger] x[i], y[i]) by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_call(p, x[i]) && decode_call(q, y[i]));
        fun_call(p, q, x[i], y[i]);
    }
}

proof fn fun_drops(a: Json, b: Json, x: Seq<DropRow>, y: Seq<DropRow>)
    requires jeq(a, b), decode_drops(a, x), decode_drops(b, y),
    ensures x == y,
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies #[trigger] x[i] == y[i] by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_drop_row(p, x[i]) && decode_drop_row(q, y[i]));
        fun_drop_row(p, q, x[i], y[i]);
    }
    assert(x =~= y);
}

proof fn fun_ty_rows(a: Json, b: Json, x: Seq<TyRow>, y: Seq<TyRow>)
    requires jeq(a, b), decode_ty_rows(a, x), decode_ty_rows(b, y),
    ensures eq_ty_rows(x, y),
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies eq_ty_row(#[trigger] x[i], y[i]) by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_ty_row(p, x[i]) && decode_ty_row(q, y[i]));
        fun_ty_row(p, q, x[i], y[i]);
    }
}

proof fn fun_adts(a: Json, b: Json, x: Seq<Adt>, y: Seq<Adt>)
    requires jeq(a, b), decode_adts(a, x), decode_adts(b, y),
    ensures eq_adts(x, y),
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies eq_adt(#[trigger] x[i], y[i]) by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_adt(p, x[i]) && decode_adt(q, y[i]));
        fun_adt(p, q, x[i], y[i]);
    }
}

proof fn fun_consts(a: Json, b: Json, x: Seq<ConstRow>, y: Seq<ConstRow>)
    requires jeq(a, b), decode_consts(a, x), decode_consts(b, y),
    ensures x == y,
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies #[trigger] x[i] == y[i] by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_const_row(p, x[i]) && decode_const_row(q, y[i]));
        fun_const_row(p, q, x[i], y[i]);
    }
    assert(x =~= y);
}

proof fn fun_layouts(a: Json, b: Json, x: Seq<LayoutRow>, y: Seq<LayoutRow>)
    requires jeq(a, b), decode_layouts(a, x), decode_layouts(b, y),
    ensures eq_layouts(x, y),
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies eq_layout_row(#[trigger] x[i], y[i]) by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_layout_row(p, x[i]) && decode_layout_row(q, y[i]));
        fun_layout_row(p, q, x[i], y[i]);
    }
}

proof fn fun_allocs(a: Json, b: Json, x: Seq<AllocRow>, y: Seq<AllocRow>)
    requires jeq(a, b), decode_allocs(a, x), decode_allocs(b, y),
    ensures eq_allocs(x, y),
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies eq_alloc_row(#[trigger] x[i], y[i]) by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_alloc_row(p, x[i]) && decode_alloc_row(q, y[i]));
        fun_alloc_row(p, q, x[i], y[i]);
    }
}

proof fn fun_spans(a: Json, b: Json, x: Seq<SpanRow>, y: Seq<SpanRow>)
    requires jeq(a, b), decode_spans(a, x), decode_spans(b, y),
    ensures eq_spans(x, y),
{
    lemma_arr(a, b);
    assert forall|i: int| 0 <= i < x.len() implies eq_span_row(#[trigger] x[i], y[i]) by {
        let (p, q) = (items(a)[i], items(b)[i]);
        assert(decode_span_row(p, x[i]) && decode_span_row(q, y[i]));
        fun_span_row(p, q, x[i], y[i]);
    }
}

proof fn fun_crate(a: Json, b: Json, x: MirCrate, y: MirCrate)
    requires jeq(a, b), decode_crate(a, x), decode_crate(b, y),
    ensures eq_crate(x, y),
{
    lemma_obj(a, b);
    fun_items(fld(a, 1), fld(b, 1), x.items@, y.items@);
    fun_insts(fld(a, 2), fld(b, 2), x.insts@, y.insts@);
    fun_calls(fld(a, 3), fld(b, 3), x.calls@, y.calls@);
    fun_drops(fld(a, 4), fld(b, 4), x.drops@, y.drops@);
    fun_ty_rows(fld(a, 5), fld(b, 5), x.tys@, y.tys@);
    fun_adts(fld(a, 6), fld(b, 6), x.adts@, y.adts@);
    fun_consts(fld(a, 7), fld(b, 7), x.consts@, y.consts@);
    fun_layouts(fld(a, 8), fld(b, 8), x.layouts@, y.layouts@);
    fun_allocs(fld(a, 9), fld(b, 9), x.allocs@, y.allocs@);
    fun_spans(fld(a, 10), fld(b, 10), x.spans@, y.spans@);
}

// ------------------------------------------------------------------ the dump

/// **`decode_crate` is functional**: two readings of one JSON value (up to views) are one crate (up to views).
pub proof fn theorem_decode_functional(a: Json, b: Json, x: MirCrate, y: MirCrate)
    requires jeq(a, b), decode_crate(a, x), decode_crate(b, y),
    ensures eq_crate(x, y),
{
    fun_crate(a, b, x, y);
}

/// The one crate the bytes `dump` hold: every crate that a value printing `dump` decodes to is `m`, up to views.
pub open spec fn dump_crate(dump: Seq<u8>, m: MirCrate) -> bool {
    forall|j: Json, x: MirCrate| print(j) == dump && #[trigger] decode_crate(j, x) ==> eq_crate(x, m)
}

/// **A dump holds one crate**: any two values that print the same bytes decode to one crate, up to views.
pub proof fn theorem_dump_crate(a: Json, b: Json, x: MirCrate, y: MirCrate)
    requires print(a) == print(b), decode_crate(a, x), decode_crate(b, y),
    ensures eq_crate(x, y),
{
    theorem_print_injective(a, b);
    theorem_decode_functional(a, b, x, y);
}

pub proof fn lemma_dump_crate(j: Json, m: MirCrate)
    requires decode_crate(j, m),
    ensures dump_crate(print(j), m),
{
    assert forall|j2: Json, x: MirCrate| print(j2) == print(j) && #[trigger] decode_crate(j2, x) implies eq_crate(x, m) by {
        theorem_dump_crate(j2, j, x, m);
    }
}

} // verus!
