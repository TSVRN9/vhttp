//! The secret-reach check's flow test (verified against `taint_kind::kflow_ok`): whether a reached fn's
//! flows are clean, so that the check may follow it instead of needing an `exclude` entry.
use crate::look::*;
use crate::mir::*;
#[allow(unused_imports)]
use crate::taint::*;
#[allow(unused_imports)]
use crate::taint_run::*;
#[allow(unused_imports)]
use crate::taint_x::*;
#[allow(unused_imports)]
use crate::taint_kind::*;
use crate::taint_kx::{x_kop, x_kld, x_nd, kbx, KX, TyM};
#[cfg(verus_keep_ghost)]
use crate::taint_kx::{kview, rpre, tym_ok};
#[allow(unused_imports)]
use crate::taint_acc::*;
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
    requires i + 1 < off@.len(), offs_ok(off@, (off@.len() - 1) as nat, t@.len()),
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

pub fn x_op_ty(m: &MirCrate, b: &Body, o: &Operand) -> (r: Option<Ty>)
    ensures r == op_ty(*m, *b, *o),
{
    match o {
        Operand::Copy(p) | Operand::Move(p) => x_tplace_ty(m, b, p),
        Operand::Constant(c) => Some(c.const_.ty),
        _ => None,
    }
}

pub fn cast_vt_x(m: &MirCrate, b: &Body, k: &CastKind, o: &Operand, ty: Ty) -> (r: bool)
    ensures r == cast_vt(*m, *b, *k, *o, ty),
{
    if matches!(k, CastKind::PointerWithExposedProvenance | CastKind::FloatToInt | CastKind::FloatToFloat | CastKind::IntToFloat
        | CastKind::Unknown(_)) { return true; }
    if !matches!(k, CastKind::Transmute) { return false; }
    x_ptrish(m, ty, 6) && !(match x_op_ty(m, b, o) { Some(s) => x_ptrish(m, s, 6), None => false })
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

/// Operand `o`'s own bytes may be secret (`kown`, only implied).
fn x_kown(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<bool>, kx: &KX, off: &Vec<usize>, i: usize, o: &Operand, tm: &mut TyM) -> (r: bool)
    requires rpre(t@, off@, *kx, i), tym_ok(*m, *old(tm)),
    ensures tym_ok(*m, *final(tm)), kown(*m, *tp, *b, tview(t@, off@), kview(*kx, off@), i as nat, *o) ==> r,
{
    let x = x_kop(m, tp, b, t, kx, off, i, o, tm);
    x.0 || x.1
}

fn krv_vt_x(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<bool>, kx: &KX, off: &Vec<usize>, i: usize, rv: &Rvalue, tm: &mut TyM) -> (r: bool)
    requires rpre(t@, off@, *kx, i), tym_ok(*m, *old(tm)),
    ensures tym_ok(*m, *final(tm)), r ==> krv_vt_ok(*m, *tp, *b, tview(t@, off@), kview(*kx, off@), i as nat, *rv),
{
    match rv {
        Rvalue::BinaryOp(op, x, y) | Rvalue::CheckedBinaryOp(op, x, y) => {
            let dv = matches!(op, BinOp::Div | BinOp::Rem | BinOp::Unknown(_));
            let sh = matches!(op, BinOp::Shl | BinOp::ShlUnchecked | BinOp::Shr | BinOp::ShrUnchecked | BinOp::Offset);
            let ox = x_kown(m, tp, b, t, kx, off, i, x, tm);
            let oy = x_kown(m, tp, b, t, kx, off, i, y, tm);
            !(dv && (ox || oy)) && !(sh && oy)
        },
        Rvalue::Cast(k, o, ty) => !(cast_vt_x(m, b, k, o, *ty) && x_kown(m, tp, b, t, kx, off, i, o, tm)),
        _ => true,
    }
}

fn kstmt_flow_x(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<bool>, kx: &KX, off: &Vec<usize>, i: usize, s: &Statement, tm: &mut TyM) -> (r: bool)
    requires rpre(t@, off@, *kx, i), tym_ok(*m, *old(tm)),
    ensures tym_ok(*m, *final(tm)), r ==> kstmt_flow_ok(*m, *tp, *b, tview(t@, off@), kview(*kx, off@), i as nat, *s),
{
    match &s.kind {
        StatementKind::Assign(p, rv) => idx_ok_x(t, off, i, &p.projection) && rv_iok_x(t, off, i, rv) && krv_vt_x(m, tp, b, t, kx, off, i, rv, tm),
        StatementKind::SetDiscriminant { place, variant_index: _ } => idx_ok_x(t, off, i, &place.projection),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(o)) => op_iok_x(t, off, i, o),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) =>
            op_iok_x(t, off, i, &c.src) && op_iok_x(t, off, i, &c.dst) && op_iok_x(t, off, i, &c.count) && !x_kown(m, tp, b, t, kx, off, i, &c.count, tm),
        _ => true,
    }
}

/// What a decision on operand `o` reads of its own bytes (`taint_acc::aown`, only implied): a bool's bool byte, else `kown`.
fn x_aown(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<bool>, kx: &KX, ax: &Vec<bool>, off: &Vec<usize>, i: usize, o: &Operand, tm: &mut TyM)
    -> (r: bool)
    requires rpre(t@, off@, *kx, i), ax@.len() == t@.len(), tym_ok(*m, *old(tm)),
    ensures tym_ok(*m, *final(tm)), aown(*m, *tp, *b, tview(t@, off@), kview(*kx, off@), tview(ax@, off@), i as nat, *o) ==> r,
{
    match o {
        Operand::Copy(p) | Operand::Move(p) => {
            if let Some(u) = x_tplace_ty(m, b, p) {
                if matches!(x_rigid(m, u), Some(RigidTy::Bool)) {
                    proof { reveal_with_fuel(bool_free, 2); assert(!bool_free(*m, u, bfuel())); }
                    return (if x_nd(&p.projection) == 0 { kbx(t, ax, off, i, p.local) } else { get(t, off, i, p.local) }) || x_kld(t, kx, off, i, p);
                }
            }
            x_kown(m, tp, b, t, kx, off, i, o, tm)
        },
        _ => x_kown(m, tp, b, t, kx, off, i, o, tm),
    }
}

fn kterm_flow_x(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<bool>, kx: &KX, ax: &Vec<bool>, off: &Vec<usize>, i: usize, tk: &TerminatorKind, tm: &mut TyM) -> (r: bool)
    requires rpre(t@, off@, *kx, i), ax@.len() == t@.len(), tym_ok(*m, *old(tm)),
    ensures tym_ok(*m, *final(tm)), r ==> kterm_flow_ok(*m, *tp, *b, tview(t@, off@), kview(*kx, off@), tview(ax@, off@), i as nat, *tk),
{
    match tk {
        TerminatorKind::SwitchInt { discr, targets: _ } => !x_aown(m, tp, b, t, kx, ax, off, i, discr, tm),
        TerminatorKind::Assert { cond, .. } => !x_aown(m, tp, b, t, kx, ax, off, i, cond, tm),
        _ => term_flow_x(t, off, i, tk),
    }
}

/// `kflow_ok` of fn `i` (body `b`, `opq` its `body_opq`): `(true, _)` when it holds, else `(false, bb)` with the first
/// block that breaks it.
pub fn kflow_x(m: &MirCrate, tp: &TPol, t: &Vec<bool>, kx: &KX, ax: &Vec<bool>, off: &Vec<usize>, i: usize, b: &Body, opq: bool, tm: &mut TyM)
    -> (r: (bool, usize))
    requires rpre(t@, off@, *kx, i), ax@.len() == t@.len(), opq == body_opq(*b), tym_ok(*m, *old(tm)),
    ensures tym_ok(*m, *final(tm)), r.0 ==> kflow_ok(*m, *tp, tview(t@, off@), kview(*kx, off@), tview(ax@, off@), i as nat, *b),
{
    if opq { return (false, 0); }
    let ghost tv = tview(t@, off@);
    let ghost kv = kview(*kx, off@);
    let ghost av = tview(ax@, off@);
    let mut bb: usize = 0;
    while bb < b.blocks.len()
        invariant bb <= b.blocks@.len(), rpre(t@, off@, *kx, i), ax@.len() == t@.len(), tym_ok(*m, *tm), tv == tview(t@, off@), kv == kview(*kx, off@), av == tview(ax@, off@),
            forall|x: int, k: int| 0 <= x < bb && 0 <= k < b.blocks@[x].statements@.len()
                ==> kstmt_flow_ok(*m, *tp, *b, tv, kv, i as nat, #[trigger] b.blocks@[x].statements@[k]),
            forall|x: int| 0 <= x < bb ==> kterm_flow_ok(*m, *tp, *b, tv, kv, av, i as nat, #[trigger] b.blocks@[x].terminator.kind),
        decreases b.blocks.len() - bb,
    {
        let ss = &b.blocks[bb].statements;
        let mut k: usize = 0;
        while k < ss.len()
            invariant k <= ss@.len(), bb < b.blocks@.len(), *ss == b.blocks@[bb as int].statements, rpre(t@, off@, *kx, i), tym_ok(*m, *tm),
                tv == tview(t@, off@), kv == kview(*kx, off@),
                forall|q: int| 0 <= q < k ==> kstmt_flow_ok(*m, *tp, *b, tv, kv, i as nat, #[trigger] ss@[q]),
            decreases ss.len() - k,
        {
            if !kstmt_flow_x(m, tp, b, t, kx, off, i, &ss[k], tm) { return (false, bb); }
            k += 1;
        }
        if !kterm_flow_x(m, tp, b, t, kx, ax, off, i, &b.blocks[bb].terminator.kind, tm) { return (false, bb); }
        bb += 1;
    }
    (true, 0)
}

} // verus!
