//! The exec half of `sem::names_ok`: no body writes through a box while it has a second name or an old snapshot of one.
use crate::look::{x_adt_row, x_rigid, x_tfuel, x_vec_elem};
use crate::lower::{x_op_ty, x_place_ty, x_proj_ty};
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
use vstd::prelude::*;

verus! {

fn x_all_free(m: &MirCrate, ts: &Vec<Ty>, fuel: usize, refs: bool) -> (r: bool)
    ensures r ==> forall|i: int| 0 <= i < ts@.len() ==> holds_no(*m, #[trigger] ts@[i], fuel as nat, refs),
    decreases fuel, 1nat,
{
    let mut k: usize = 0;
    while k < ts.len()
        invariant k <= ts@.len(), forall|i: int| 0 <= i < k ==> holds_no(*m, #[trigger] ts@[i], fuel as nat, refs),
        decreases ts.len() - k,
    {
        if !x_holds_no(m, ts[k], fuel, refs) { return false; }
        k += 1;
    }
    true
}

fn x_holds_no(m: &MirCrate, t: Ty, fuel: usize, refs: bool) -> (r: bool)
    ensures r ==> holds_no(*m, t, fuel as nat, refs),
    decreases fuel, 0nat,
{
    if fuel == 0 { return false; }
    let f = fuel - 1;
    match x_rigid(m, t) {
        Some(r) => match r {
            RigidTy::Bool | RigidTy::Int(_) | RigidTy::Uint(_) | RigidTy::Str | RigidTy::Never | RigidTy::FnDef(_, _) | RigidTy::FnPtr(_) => true,
            RigidTy::Ref(_, _, _) => !refs,
            RigidTy::Pat(base, _) => x_holds_no(m, *base, f, refs),
            RigidTy::Tuple(ts) => x_all_free(m, ts, f, refs),
            RigidTy::Array(e, _) => x_holds_no(m, *e, f, refs),
            RigidTy::Slice(e) => x_holds_no(m, *e, f, refs),
            RigidTy::Adt(_, _) => match x_vec_elem(m, t) {
                Some(e) => x_holds_no(m, e, f, refs),
                None => match x_adt_row(m, t) {
                    Some(a) => {
                        if a.is_box { return false; }
                        let mut k: usize = 0;
                        while k < a.variants.len()
                            invariant k <= a.variants@.len(), f < fuel,
                                forall|kk: int, i: int| 0 <= kk < k && 0 <= i < a.variants@[kk].fields@.len()
                                    ==> holds_no(*m, #[trigger] a.variants@[kk].fields@[i], f as nat, refs),
                            decreases a.variants.len() - k,
                        {
                            if !x_all_free(m, &a.variants[k].fields, f, refs) { return false; }
                            k += 1;
                        }
                        true
                    },
                    None => false,
                },
            },
            _ => false,
        },
        None => false,
    }
}

fn x_box_at(m: &MirCrate, b: &Body, p: &Place) -> (r: bool)
    ensures !r ==> !box_at(*m, *b, *p),
{
    let tf = match x_tfuel(m) { Some(f) => f, None => return true };
    match x_place_ty(m, b, p) { Some(t) => !x_holds_no(m, t, tf, false), None => true }
}

fn x_thru_box(m: &MirCrate, b: &Body, p: &Place) -> (r: bool)
    ensures !r ==> !thru_box(*m, *b, *p),
{
    if p.local >= b.locals.len() { return false; }
    let mut u = Some(b.locals[p.local].ty);
    let ghost t0 = b.locals@[p.local as int].ty;
    let mut k: usize = 0;
    while k < p.projection.len()
        invariant k <= p.projection@.len(), p.local < b.locals@.len(), t0 == b.locals@[p.local as int].ty, tys_along(*m, t0, p.projection@, k as nat) == u,
            forall|n: nat| n < k ==> !(#[trigger] tys_along(*m, t0, p.projection@, n) matches Some(t) && adt_row(*m, t) matches Some(a) && a.is_box),
        decreases p.projection.len() - k,
    {
        u = match u {
            Some(t) => {
                if let Some(a) = x_adt_row(m, t) { if a.is_box { return true; } }
                x_proj_ty(m, t, &p.projection[k])
            },
            None => None,
        };
        k += 1;
    }
    false
}

fn x_op_names(m: &MirCrate, b: &Body, x: &Operand) -> (r: bool)
    ensures !r ==> !op_names(*m, *b, *x),
{
    match x { Operand::Copy(p) => x_box_at(m, b, p), _ => false }
}

fn x_ops_name(m: &MirCrate, b: &Body, xs: &Vec<Operand>) -> (r: bool)
    ensures !r ==> !ops_name(*m, *b, xs@),
{
    let mut k: usize = 0;
    while k < xs.len()
        invariant k <= xs@.len(), forall|i: int| 0 <= i < k ==> !op_names(*m, *b, #[trigger] xs@[i]),
        decreases xs.len() - k,
    {
        if x_op_names(m, b, &xs[k]) { return true; }
        k += 1;
    }
    false
}

fn x_stmt_names(m: &MirCrate, b: &Body, s: &Statement) -> (r: bool)
    ensures !r ==> !stmt_names(*m, *b, *s),
{
    match &s.kind {
        StatementKind::Assign(_, rv) => match rv {
            Rvalue::Use(x, _) | Rvalue::UnaryOp(_, x) | Rvalue::Cast(_, x, _) | Rvalue::Repeat(x, _) => x_op_names(m, b, x),
            Rvalue::BinaryOp(_, x, y) | Rvalue::CheckedBinaryOp(_, x, y) => x_op_names(m, b, x) || x_op_names(m, b, y),
            Rvalue::Aggregate(_, xs) => x_ops_name(m, b, xs),
            Rvalue::CopyForDeref(p) => x_box_at(m, b, p),
            _ => false,
        },
        _ => false,
    }
}

fn x_stmt_thru(m: &MirCrate, b: &Body, s: &Statement) -> (r: bool)
    ensures !r ==> !stmt_thru(*m, *b, *s),
{
    match &s.kind {
        StatementKind::Assign(p, rv) => x_thru_box(m, b, p) || match rv {
            Rvalue::Ref(_, k, q) => !matches!(k, BorrowKind::Shared) && x_thru_box(m, b, q),
            _ => false,
        },
        StatementKind::SetDiscriminant { place, .. } => x_thru_box(m, b, place),
        _ => false,
    }
}

/// `block_names` of some block (`thru` false), or `block_thru` of some block.
fn x_some(m: &MirCrate, b: &Body, thru: bool) -> (r: bool)
    ensures !r ==> forall|k: int| 0 <= k < b.blocks@.len() ==> !(if thru { block_thru(*m, *b, #[trigger] b.blocks@[k]) } else { block_names(*m, *b, b.blocks@[k]) }),
{
    let mut k: usize = 0;
    while k < b.blocks.len()
        invariant k <= b.blocks@.len(),
            forall|i: int| 0 <= i < k ==> !(if thru { block_thru(*m, *b, #[trigger] b.blocks@[i]) } else { block_names(*m, *b, b.blocks@[i]) }),
        decreases b.blocks.len() - k,
    {
        let bl = &b.blocks[k];
        let t = match &bl.terminator.kind {
            TerminatorKind::Call { args, destination, .. } => if thru { x_thru_box(m, b, destination) } else { x_ops_name(m, b, args) },
            TerminatorKind::Drop { place, .. } => thru && x_thru_box(m, b, place),
            TerminatorKind::SwitchInt { discr, .. } => !thru && x_op_names(m, b, discr),
            TerminatorKind::Assert { cond, .. } => !thru && x_op_names(m, b, cond),
            _ => false,
        };
        if t { return true; }
        let mut n: usize = 0;
        while n < bl.statements.len()
            invariant n <= bl.statements@.len(),
                forall|i: int| 0 <= i < n ==> !(if thru { stmt_thru(*m, *b, #[trigger] bl.statements@[i]) } else { stmt_names(*m, *b, bl.statements@[i]) }),
            decreases bl.statements.len() - n,
        {
            if thru { if x_stmt_thru(m, b, &bl.statements[n]) { return true; } } else if x_stmt_names(m, b, &bl.statements[n]) { return true; }
            n += 1;
        }
        k += 1;
    }
    false
}

fn x_plain(m: &MirCrate, t: Ty) -> (r: bool)
    ensures r ==> plain(*m, t),
{
    match x_tfuel(m) { Some(f) => x_holds_no(m, t, f, true), None => false }
}

fn x_snaps(m: &MirCrate, b: &Body, s: &Statement) -> (r: bool)
    ensures !r ==> !snaps(*m, *b, *s),
{
    match &s.kind {
        StatementKind::Assign(_, Rvalue::Ref(_, k, p)) => !matches!(k, BorrowKind::Mut { .. }) && (x_box_at(m, b, p) || x_thru_box(m, b, p)),
        _ => false,
    }
}

fn x_op_on(x: &Operand, r: Local) -> (y: bool)
    ensures y == op_on(*x, r),
{
    match x { Operand::Copy(p) | Operand::Move(p) => p.local == r, Operand::Constant(_) => false, _ => true }
}

fn x_ops_on(xs: &Vec<Operand>, r: Local) -> (y: bool)
    ensures !y ==> forall|i: int| 0 <= i < xs@.len() ==> !op_on(#[trigger] xs@[i], r),
{
    let mut k: usize = 0;
    while k < xs.len()
        invariant k <= xs@.len(), forall|i: int| 0 <= i < k ==> !op_on(#[trigger] xs@[i], r),
        decreases xs.len() - k,
    {
        if x_op_on(&xs[k], r) { return true; }
        k += 1;
    }
    false
}

fn x_stmt_on(s: &Statement, r: Local) -> (y: bool)
    ensures !y ==> !stmt_on(*s, r),
{
    match &s.kind {
        StatementKind::Assign(p, rv) => (p.local == r && p.projection.len() > 0) || match rv {
            Rvalue::Use(x, _) | Rvalue::UnaryOp(_, x) | Rvalue::Cast(_, x, _) | Rvalue::Repeat(x, _) => x_op_on(x, r),
            Rvalue::BinaryOp(_, x, y) | Rvalue::CheckedBinaryOp(_, x, y) => x_op_on(x, r) || x_op_on(y, r),
            Rvalue::Aggregate(_, xs) => x_ops_on(xs, r),
            Rvalue::Ref(_, _, p) | Rvalue::CopyForDeref(p) | Rvalue::Discriminant(p) | Rvalue::Len(p) => p.local == r,
            _ => true,
        },
        StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop | StatementKind::ConstEvalCounter => false,
        _ => true,
    }
}

fn x_block_spares(k: &BasicBlock, r: Local) -> (y: bool)
    ensures y ==> block_spares(*k, r),
{
    let mut n: usize = 0;
    let mut fresh = false;
    while n < k.statements.len()
        invariant n <= k.statements@.len(), forall|i: int| 0 <= i < n ==> !stmt_on(#[trigger] k.statements@[i], r),
            fresh ==> exists|i: int| 0 <= i < n && fresh_ref(#[trigger] k.statements@[i], r),
        decreases k.statements.len() - n,
    {
        let s = &k.statements[n];
        if x_stmt_on(s, r) { return false; }
        if let StatementKind::Assign(p, Rvalue::Ref(_, _, _)) = &s.kind {
            if p.local == r && p.projection.len() == 0 { proof { assert(fresh_ref(k.statements@[n as int], r)); } fresh = true; }
        }
        n += 1;
    }
    match &k.terminator.kind {
        TerminatorKind::Goto { .. } | TerminatorKind::Return | TerminatorKind::Resume | TerminatorKind::Unreachable | TerminatorKind::Abort => true,
        TerminatorKind::SwitchInt { discr, .. } => !x_op_on(discr, r),
        TerminatorKind::Assert { cond, .. } => !x_op_on(cond, r),
        TerminatorKind::Drop { place, .. } => place.local != r,
        TerminatorKind::Call { args, destination, .. } => destination.local != r && (fresh || !x_ops_on(args, r)),
        _ => false,
    }
}

fn x_call_keeps_none(m: &MirCrate, b: &Body, t: &TerminatorKind) -> (y: bool)
    ensures y ==> call_keeps_none(*m, *b, *t),
{
    let (args, d) = match t { TerminatorKind::Call { args, destination, .. } => (args, destination), _ => return false };
    match x_place_ty(m, b, d) { Some(u) => if !x_plain(m, u) { return false; }, None => return false }
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(),
            forall|i: int| 0 <= i < k ==> match op_ty(*m, *b, #[trigger] args@[i]) {
                Some(u) => match rigid(*m, u) { Some(RigidTy::Ref(_, p, mu)) => mu is Not || plain(*m, p), _ => true },
                None => false,
            },
        decreases args.len() - k,
    {
        match x_op_ty(m, b, &args[k]) {
            Some(u) => match x_rigid(m, u) {
                Some(RigidTy::Ref(_, p, mu)) => if !matches!(mu, Mutability::Not) && !x_plain(m, *p) { return false; },
                _ => {},
            },
            None => return false,
        }
        k += 1;
    }
    true
}

fn x_snap_ok(m: &MirCrate, b: &Body, k: usize, n: usize) -> (y: bool)
    requires k < b.blocks@.len(), n < b.blocks@[k as int].statements@.len(),
    ensures y ==> snap_ok(*m, *b, k as int, n as int),
{
    let bl = &b.blocks[k];
    let d = match &bl.statements[n].kind { StatementKind::Assign(d, _) => d, _ => return false };
    if d.projection.len() != 0 || d.local <= b.arg_count { return false; }
    if !x_call_keeps_none(m, b, &bl.terminator.kind) { return false; }
    if n >= bl.statements.len() { return false; }
    let mut i: usize = n + 1;
    while i < bl.statements.len()
        invariant n < i <= bl.statements@.len(), forall|j: int| n < j < i ==> !stmt_thru(*m, *b, #[trigger] bl.statements@[j]),
        decreases bl.statements.len() - i,
    {
        if x_stmt_thru(m, b, &bl.statements[i]) { return false; }
        i += 1;
    }
    let mut k2: usize = 0;
    while k2 < b.blocks.len()
        invariant k2 <= b.blocks@.len(), forall|j: int| 0 <= j < k2 ==> block_spares(#[trigger] b.blocks@[j], d.local),
        decreases b.blocks.len() - k2,
    {
        if !x_block_spares(&b.blocks[k2], d.local) { return false; }
        k2 += 1;
    }
    true
}

fn x_snaps_ok(m: &MirCrate, b: &Body) -> (y: bool)
    ensures y ==> forall|k: int| #![trigger b.blocks@[k]] 0 <= k < b.blocks@.len() ==> block_snaps_ok(*m, *b, k),
{
    let mut k: usize = 0;
    while k < b.blocks.len()
        invariant k <= b.blocks@.len(), forall|j: int| #![trigger b.blocks@[j]] 0 <= j < k ==> block_snaps_ok(*m, *b, j),
        decreases b.blocks.len() - k,
    {
        let mut n: usize = 0;
        while n < b.blocks[k as usize].statements.len()
            invariant k < b.blocks@.len(), n <= b.blocks@[k as int].statements@.len(),
                forall|i: int| 0 <= i < n && snaps(*m, *b, #[trigger] b.blocks@[k as int].statements@[i]) ==> snap_ok(*m, *b, k as int, i),
            decreases b.blocks@[k as int].statements@.len() - n,
        {
            if x_snaps(m, b, &b.blocks[k].statements[n]) && !x_snap_ok(m, b, k, n) { return false; }
            n += 1;
        }
        k += 1;
    }
    true
}

pub fn x_names_ok(m: &MirCrate, b: &Body) -> (r: bool)
    ensures r ==> names_ok(*m, *b),
{
    !x_some(m, b, true) || (!x_some(m, b, false) && x_snaps_ok(m, b))
}

} // verus!
