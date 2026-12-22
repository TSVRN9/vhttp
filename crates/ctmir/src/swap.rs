//! `std::mem::swap` without raw pointers. Its body takes `&raw mut *a` and `&raw mut *b` and hands both to the compiler's
//! `typed_swap_nonoverlapping`, which exchanges the two contents: `t = *a; *a = *b; *b = t`. `swapped` puts these three
//! assignments in place of the call. `unbox::unboxed` uses it, so **this spec is part of the MIR model** (P-MIR).
//!
//! Why the meaning is kept: the pointers are the arguments' own and go nowhere else (`is_swap` fixes every statement of the
//! body), so what the intrinsic exchanges are `*a` and `*b`; two live `&mut` do not overlap, which is what the intrinsic asks
//! of its caller. A `swap` of any other form is left as it is, and is then outside the subset, as any raw pointer is.
use crate::json::{bytes_eq, Json};
use crate::look::{x_callee_of, x_rigid};
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{callee_of, rigid};
use vstd::prelude::*;

verus! {

pub open spec fn whole(p: Place, x: Local) -> bool { p.local == x && p.projection@.len() == 0 }

pub open spec fn behind(p: Place, x: Local) -> bool { p.local == x && p.projection@.len() == 1 && p.projection@[0] is Deref }

/// `x = &raw (*a)`
pub open spec fn takes(s: Statement, x: Local, a: Local) -> bool {
    s.kind matches StatementKind::Assign(q, Rvalue::AddressOf(_, p)) && whole(q, x) && behind(p, a)
}

pub open spec fn moves(o: Operand, x: Local) -> bool { o matches Operand::Move(p) && whole(p, x) }

/// `typed_swap_nonoverlapping(move _3, move _4)`, then block 1.
pub open spec fn swaps(m: MirCrate, t: TerminatorKind) -> bool {
    t matches TerminatorKind::Call { func, args, destination, target: Some(1), unwind: _ }
        && args@.len() == 2 && moves(args@[0], 3) && moves(args@[1], 4) && whole(destination, 0)
        && (callee_of(m, func) matches Some((j, _)) && j < m.insts@.len()
            && m.insts@[j as int].key@ == b"std::intrinsics::typed_swap_nonoverlapping"@)
}

/// The type `a`, a `&mut`, refers to, when `p` is the raw pointer to it.
pub open spec fn swap_ty(m: MirCrate, a: Ty, p: Ty) -> Option<Ty> {
    match (rigid(m, a), rigid(m, p)) {
        (Some(RigidTy::Ref(_, t, Mutability::Mut)), Some(RigidTy::RawPtr(u, Mutability::Mut))) => if t == u { Some(t) } else { None },
        _ => None,
    }
}

/// The block after the call: locals die, and the fn returns.
pub open spec fn ends(k: BasicBlock) -> bool {
    k.terminator.kind is Return && forall|n: int| 0 <= n < k.statements@.len() ==> (#[trigger] k.statements@[n]).kind is StorageDead
}

/// `b` is the body rustc gives `fn swap<T>(_1: &mut T, _2: &mut T)`.
pub open spec fn is_swap(m: MirCrate, b: Body) -> bool {
    &&& b.arg_count == 2 && b.locals@.len() == 5 && b.blocks@.len() == 2
    &&& swap_ty(m, b.locals@[1].ty, b.locals@[3].ty) is Some && b.locals@[2].ty == b.locals@[1].ty && b.locals@[4].ty == b.locals@[3].ty
    &&& rigid(m, b.locals@[0].ty) matches Some(RigidTy::Tuple(ts)) && ts@.len() == 0
    &&& b.blocks@[0].statements@.len() == 4
    &&& b.blocks@[0].statements@[0].kind == StatementKind::StorageLive(3) && takes(b.blocks@[0].statements@[1], 3, 1)
    &&& b.blocks@[0].statements@[2].kind == StatementKind::StorageLive(4) && takes(b.blocks@[0].statements@[3], 4, 2)
    &&& swaps(m, b.blocks@[0].terminator.kind)
    &&& ends(b.blocks@[1])
}

/// `t = copy *a`
pub open spec fn saves(s: StatementKind, t: Local, a: Local) -> bool {
    s matches StatementKind::Assign(q, Rvalue::Use(Operand::Copy(p), _)) && whole(q, t) && behind(p, a)
}

/// `*a = copy *b`
pub open spec fn copies(s: StatementKind, a: Local, b: Local) -> bool {
    s matches StatementKind::Assign(q, Rvalue::Use(Operand::Copy(p), _)) && behind(q, a) && behind(p, b)
}

/// `*b = move t`
pub open spec fn puts(s: StatementKind, b: Local, t: Local) -> bool {
    s matches StatementKind::Assign(q, Rvalue::Use(o, _)) && behind(q, b) && moves(o, t)
}

/// `b2` is the `swap` `b` by assignments: `_3` holds a `T`, and `_4` is no longer used, a `()`.
pub open spec fn swapped(m: MirCrate, b: Body, b2: Body) -> bool {
    let (ss, s2) = (b.blocks@[0].statements@, b2.blocks@[0].statements@);
    &&& b2 == (Body { blocks: b2.blocks, locals: b2.locals, ..b })
    &&& b2.locals@.len() == 5 && b2.locals@[0] == b.locals@[0] && b2.locals@[1] == b.locals@[1] && b2.locals@[2] == b.locals@[2]
    &&& b2.locals@[3] == (LocalDecl { ty: swap_ty(m, b.locals@[1].ty, b.locals@[3].ty)->Some_0, ..b.locals@[3] })
    &&& b2.locals@[4] == (LocalDecl { ty: b.locals@[0].ty, ..b.locals@[4] })
    &&& b2.blocks@.len() == 2 && b2.blocks@[1] == b.blocks@[1]
    &&& b2.blocks@[0].terminator == (Terminator { kind: TerminatorKind::Goto { target: 1 }, ..b.blocks@[0].terminator })
    &&& s2.len() == 4 && s2[0] == ss[0] && s2[1].span == ss[1].span && s2[2].span == ss[2].span && s2[3].span == ss[3].span
    &&& saves(s2[1].kind, 3, 1) && copies(s2[2].kind, 1, 2) && puts(s2[3].kind, 2, 3)
}

// ------------------------------------------------------------------ exec

fn x_whole(p: &Place, x: Local) -> (r: bool) ensures r == whole(*p, x) { p.local == x && p.projection.len() == 0 }

fn x_behind(p: &Place, x: Local) -> (r: bool)
    ensures r == behind(*p, x),
{
    p.local == x && p.projection.len() == 1 && matches!(p.projection[0], ProjectionElem::Deref)
}

fn x_takes(s: &Statement, x: Local, a: Local) -> (r: bool)
    ensures r == takes(*s, x, a),
{
    match &s.kind { StatementKind::Assign(q, Rvalue::AddressOf(_, p)) => x_whole(q, x) && x_behind(p, a), _ => false }
}

fn x_moves(o: &Operand, x: Local) -> (r: bool) ensures r == moves(*o, x) { match o { Operand::Move(p) => x_whole(p, x), _ => false } }

fn x_live(s: &Statement, x: Local) -> (r: bool)
    ensures r == (s.kind == StatementKind::StorageLive(x)),
{
    match &s.kind { StatementKind::StorageLive(y) => *y == x, _ => false }
}

fn x_swaps(m: &MirCrate, t: &TerminatorKind) -> (r: bool)
    ensures r == swaps(*m, *t),
{
    match t {
        TerminatorKind::Call { func, args, destination, target: Some(g), unwind: _ } => {
            if !(*g == 1 && args.len() == 2 && x_moves(&args[0], 3) && x_moves(&args[1], 4) && x_whole(destination, 0)) { return false; }
            match x_callee_of(m, func) {
                Some((j, _)) => j < m.insts.len() && bytes_eq(m.insts[j].key.as_slice(), b"std::intrinsics::typed_swap_nonoverlapping"),
                None => false,
            }
        },
        _ => false,
    }
}

fn x_swap_ty(m: &MirCrate, a: Ty, p: Ty) -> (r: Option<Ty>)
    ensures r == swap_ty(*m, a, p),
{
    match (x_rigid(m, a), x_rigid(m, p)) {
        (Some(RigidTy::Ref(_, t, Mutability::Mut)), Some(RigidTy::RawPtr(u, Mutability::Mut))) => if *t == *u { Some(*t) } else { None },
        _ => None,
    }
}

fn x_ends(k: &BasicBlock) -> (r: bool)
    ensures r == ends(*k),
{
    let mut n: usize = 0;
    while n < k.statements.len()
        invariant n <= k.statements@.len(), forall|i: int| 0 <= i < n ==> (#[trigger] k.statements@[i]).kind is StorageDead,
        decreases k.statements.len() - n,
    {
        if !matches!(k.statements[n].kind, StatementKind::StorageDead(_)) { return false; }
        n += 1;
    }
    matches!(k.terminator.kind, TerminatorKind::Return)
}

pub fn x_is_swap(m: &MirCrate, b: &Body) -> (r: bool)
    ensures r == is_swap(*m, *b),
{
    if !(b.arg_count == 2 && b.locals.len() == 5 && b.blocks.len() == 2) { return false; }
    let ls = &b.locals;
    if !(x_swap_ty(m, ls[1].ty, ls[3].ty).is_some() && ls[2].ty == ls[1].ty && ls[4].ty == ls[3].ty) { return false; }
    let unit = match x_rigid(m, ls[0].ty) { Some(RigidTy::Tuple(ts)) => ts.len() == 0, _ => false };
    let k = &b.blocks[0];
    let ss = &k.statements;
    unit && ss.len() == 4 && x_live(&ss[0], 3) && x_takes(&ss[1], 3, 1) && x_live(&ss[2], 4) && x_takes(&ss[3], 4, 2)
        && x_swaps(m, &k.terminator.kind) && x_ends(&b.blocks[1])
}

fn at(x: Local) -> (r: Place) ensures whole(r, x) { Place { local: x, projection: Vec::new() } }

fn beyond(x: Local) -> (r: Place)
    ensures behind(r, x),
{
    let mut projection = Vec::new();
    projection.push(ProjectionElem::Deref);
    Place { local: x, projection }
}

/// The type `T` of a `swap<T>`.
pub fn x_swap_elem(m: &MirCrate, b: &Body) -> (r: Ty)
    requires is_swap(*m, *b),
    ensures Some(r) == swap_ty(*m, b.locals@[1].ty, b.locals@[3].ty),
{
    match x_swap_ty(m, b.locals[1].ty, b.locals[3].ty) { Some(t) => t, None => 0 }
}

pub fn fix_swap(Ghost(m): Ghost<MirCrate>, b: &mut Body, t: Ty)
    requires is_swap(m, *old(b)), Some(t) == swap_ty(m, old(b).locals@[1].ty, old(b).locals@[3].ty),
    ensures swapped(m, *old(b), *final(b)),
{
    let u = b.locals[0].ty;
    b.locals[3].ty = t;
    b.locals[4].ty = u;
    let k = &mut b.blocks[0];
    k.statements[1].kind = StatementKind::Assign(at(3), Rvalue::Use(Operand::Copy(beyond(1)), Json::Null));
    k.statements[2].kind = StatementKind::Assign(beyond(1), Rvalue::Use(Operand::Copy(beyond(2)), Json::Null));
    k.statements[3].kind = StatementKind::Assign(beyond(2), Rvalue::Use(Operand::Move(at(3)), Json::Null));
    k.terminator.kind = TerminatorKind::Goto { target: 1 };
}

} // verus!
