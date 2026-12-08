//! The secret-reach check's flow test (verified against `taint::flow_ok`): whether a reached fn's
//! flows are clean, so that the check may follow it instead of needing an `exclude` entry.
use crate::look::*;
use crate::mir::*;
#[allow(unused_imports)]
use crate::taint::*;
#[allow(unused_imports)]
use crate::taint_run::*;
#[allow(unused_imports)]
use crate::taint_x::*;
use vstd::prelude::*;

verus! {

/// Row `i` of `t`, cut at `off`, exists.
pub open spec fn row_ok(t: Seq<bool>, off: Seq<usize>, i: usize) -> bool {
    i + 1 < off.len() && offs_ok(off, (off.len() - 1) as nat, t.len())
}

fn idx_ok_x(t: &Vec<bool>, off: &Vec<usize>, i: usize, ps: &Vec<ProjectionElem>) -> (r: bool)
    requires row_ok(t@, off@, i),
    ensures r == idx_ok(tview(t@, off@), i as nat, ps@),
{
    let mut k: usize = 0;
    while k < ps.len()
        invariant k <= ps@.len(), row_ok(t@, off@, i),
            forall|q: int| 0 <= q < k && (#[trigger] ps@[q]) is Index ==> !in_t(tview(t@, off@), i as int, ps@[q]->Index_0 as int),
        decreases ps.len() - k,
    {
        if let ProjectionElem::Index(l) = &ps[k] {
            if get(t, off, i, *l) { return false; }
        }
        k += 1;
    }
    true
}

fn op_iok_x(t: &Vec<bool>, off: &Vec<usize>, i: usize, o: &Operand) -> (r: bool)
    requires row_ok(t@, off@, i),
    ensures r == op_iok(tview(t@, off@), i as nat, *o),
{
    match o {
        Operand::Copy(p) | Operand::Move(p) => idx_ok_x(t, off, i, &p.projection),
        _ => true,
    }
}

/// Some local of operand `o` is tainted.
fn op_t(t: &Vec<bool>, off: &Vec<usize>, i: usize, o: &Operand) -> (r: bool)
    requires row_ok(t@, off@, i),
    ensures r == any_t(tview(t@, off@), i as nat, op_locals(*o)),
{
    let mut v: Vec<usize> = Vec::new();
    x_op_locals(o, &mut v);
    proof { assert(nv(v@) =~= op_locals(*o)); }
    any_x(t, off, i, &v)
}

fn rv_iok_x(t: &Vec<bool>, off: &Vec<usize>, i: usize, rv: &Rvalue) -> (r: bool)
    requires row_ok(t@, off@, i),
    ensures r ==> rv_iok(tview(t@, off@), i as nat, *rv),
{
    match rv {
        Rvalue::AddressOf(_, p) | Rvalue::CopyForDeref(p) | Rvalue::Discriminant(p) | Rvalue::Len(p)
        | Rvalue::Ref(_, _, p) | Rvalue::Reborrow(_, _, p) => idx_ok_x(t, off, i, &p.projection),
        Rvalue::Aggregate(_, os) => {
            let mut k: usize = 0;
            while k < os.len()
                invariant k <= os@.len(), row_ok(t@, off@, i), forall|q: int| 0 <= q < k ==> op_iok(tview(t@, off@), i as nat, #[trigger] os@[q]),
                decreases os.len() - k,
            {
                if !op_iok_x(t, off, i, &os[k]) { return false; }
                k += 1;
            }
            true
        },
        Rvalue::BinaryOp(_, a, b) | Rvalue::CheckedBinaryOp(_, a, b) => op_iok_x(t, off, i, a) && op_iok_x(t, off, i, b),
        Rvalue::Cast(_, o, _) | Rvalue::Repeat(o, _) | Rvalue::UnaryOp(_, o) | Rvalue::Use(o, _) => op_iok_x(t, off, i, o),
        _ => true,
    }
}

fn bin_vt_x(t: &Vec<bool>, off: &Vec<usize>, i: usize, op: &BinOp, a: &Operand, b: &Operand) -> (r: bool)
    requires row_ok(t@, off@, i),
    ensures r == bin_vt_ok(tview(t@, off@), i as nat, *op, *a, *b),
{
    let dv = matches!(op, BinOp::Div | BinOp::Rem | BinOp::Unknown(_));
    let sh = matches!(op, BinOp::Shl | BinOp::ShlUnchecked | BinOp::Shr | BinOp::ShrUnchecked | BinOp::Offset);
    let ta = op_t(t, off, i, a);
    let tb = op_t(t, off, i, b);
    !(dv && (ta || tb)) && !(sh && tb)
}

fn x_ptrish(m: &MirCrate, t: Ty, fuel: usize) -> (r: bool)
    ensures r == ptrish(*m, t, fuel as nat),
    decreases fuel,
{
    match x_rigid(m, t) {
        Some(RigidTy::RawPtr(_, _)) | Some(RigidTy::Ref(_, _, _)) => true,
        Some(RigidTy::Pat(base, _)) => fuel > 0 && x_ptrish(m, *base, fuel - 1),
        Some(RigidTy::Adt(_, _)) => {
            if fuel == 0 { return false; }
            match x_adt_row(m, t) {
                Some(a) => a.variants.len() == 1 && a.variants[0].fields.len() >= 1 && x_ptrish(m, a.variants[0].fields[0], fuel - 1),
                None => false,
            }
        },
        _ => false,
    }
}

fn x_op_ty(m: &MirCrate, b: &Body, o: &Operand) -> (r: Option<Ty>)
    ensures r == op_ty(*m, *b, *o),
{
    match o {
        Operand::Copy(p) | Operand::Move(p) => x_tplace_ty(m, b, p),
        Operand::Constant(c) => Some(c.const_.ty),
        _ => None,
    }
}

fn cast_vt_x(m: &MirCrate, b: &Body, k: &CastKind, o: &Operand, ty: Ty) -> (r: bool)
    ensures r == cast_vt(*m, *b, *k, *o, ty),
{
    if matches!(k, CastKind::PointerWithExposedProvenance | CastKind::FloatToInt | CastKind::FloatToFloat | CastKind::IntToFloat
        | CastKind::Unknown(_)) { return true; }
    if !matches!(k, CastKind::Transmute) { return false; }
    x_ptrish(m, ty, 6) && !(match x_op_ty(m, b, o) { Some(s) => x_ptrish(m, s, 6), None => false })
}

fn rv_vt_x(m: &MirCrate, b: &Body, t: &Vec<bool>, off: &Vec<usize>, i: usize, rv: &Rvalue) -> (r: bool)
    requires row_ok(t@, off@, i),
    ensures r == rv_vt_ok(*m, *b, tview(t@, off@), i as nat, *rv),
{
    match rv {
        Rvalue::BinaryOp(op, x, y) | Rvalue::CheckedBinaryOp(op, x, y) => bin_vt_x(t, off, i, op, x, y),
        Rvalue::Cast(k, o, ty) => !(cast_vt_x(m, b, k, o, *ty) && op_t(t, off, i, o)),
        _ => true,
    }
}

fn stmt_flow_x(m: &MirCrate, b: &Body, t: &Vec<bool>, off: &Vec<usize>, i: usize, s: &Statement) -> (r: bool)
    requires row_ok(t@, off@, i),
    ensures r ==> stmt_flow_ok(*m, *b, tview(t@, off@), i as nat, *s),
{
    match &s.kind {
        StatementKind::Assign(p, rv) => idx_ok_x(t, off, i, &p.projection) && rv_iok_x(t, off, i, rv) && rv_vt_x(m, b, t, off, i, rv),
        StatementKind::SetDiscriminant { place, variant_index: _ } => idx_ok_x(t, off, i, &place.projection),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(o)) => op_iok_x(t, off, i, o),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) =>
            op_iok_x(t, off, i, &c.src) && op_iok_x(t, off, i, &c.dst) && op_iok_x(t, off, i, &c.count) && !op_t(t, off, i, &c.count),
        _ => true,
    }
}

fn term_flow_x(t: &Vec<bool>, off: &Vec<usize>, i: usize, tk: &TerminatorKind) -> (r: bool)
    requires row_ok(t@, off@, i),
    ensures r ==> term_flow_ok(tview(t@, off@), i as nat, *tk),
{
    match tk {
        TerminatorKind::SwitchInt { discr, targets: _ } => !op_t(t, off, i, discr),
        TerminatorKind::Assert { cond, .. } => !op_t(t, off, i, cond),
        TerminatorKind::Call { func, args, destination, .. } => {
            if !op_iok_x(t, off, i, func) || !idx_ok_x(t, off, i, &destination.projection) { return false; }
            let mut k: usize = 0;
            while k < args.len()
                invariant k <= args@.len(), row_ok(t@, off@, i), forall|q: int| 0 <= q < k ==> op_iok(tview(t@, off@), i as nat, #[trigger] args@[q]),
                decreases args.len() - k,
            {
                if !op_iok_x(t, off, i, &args[k]) { return false; }
                k += 1;
            }
            true
        },
        TerminatorKind::Drop { place, .. } => idx_ok_x(t, off, i, &place.projection),
        _ => true,
    }
}

/// `flow_ok` of fn `i` (body `b`, `opq` its `body_opq`): `(true, _)` when it holds, else `(false, bb)` with the first
/// block that breaks it.
pub fn flow_x(m: &MirCrate, t: &Vec<bool>, off: &Vec<usize>, i: usize, b: &Body, opq: bool) -> (r: (bool, usize))
    requires row_ok(t@, off@, i), opq == body_opq(*b),
    ensures r.0 ==> flow_ok(*m, tview(t@, off@), i as nat, *b),
{
    if opq { return (false, 0); }
    let mut bb: usize = 0;
    while bb < b.blocks.len()
        invariant bb <= b.blocks@.len(), row_ok(t@, off@, i),
            forall|x: int, k: int| 0 <= x < bb && 0 <= k < b.blocks@[x].statements@.len()
                ==> stmt_flow_ok(*m, *b, tview(t@, off@), i as nat, #[trigger] b.blocks@[x].statements@[k]),
            forall|x: int| 0 <= x < bb ==> term_flow_ok(tview(t@, off@), i as nat, #[trigger] b.blocks@[x].terminator.kind),
        decreases b.blocks.len() - bb,
    {
        let ss = &b.blocks[bb].statements;
        let mut k: usize = 0;
        while k < ss.len()
            invariant k <= ss@.len(), bb < b.blocks@.len(), *ss == b.blocks@[bb as int].statements, row_ok(t@, off@, i),
                forall|q: int| 0 <= q < k ==> stmt_flow_ok(*m, *b, tview(t@, off@), i as nat, #[trigger] ss@[q]),
            decreases ss.len() - k,
        {
            if !stmt_flow_x(m, b, t, off, i, &ss[k]) { return (false, bb); }
            k += 1;
        }
        if !term_flow_x(t, off, i, &b.blocks[bb].terminator.kind) { return (false, bb); }
        bb += 1;
    }
    (true, 0)
}

} // verus!
