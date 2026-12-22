//! Box contents without raw pointers. rustc reaches the contents of a box `B` in two steps (its `ElaborateBoxDerefs`
//! pass): `p = copy B.0.0 as *const T (Transmute)`, or `n = copy B.0.0; p = copy n as *const T (Transmute)`, and in the
//! very next statement or terminator `(*p).rest`. `unboxed` undoes that pass: the use becomes `B.0.rest`, field 0 of a box
//! being its contents in `sem`'s values, and each pointer local that has such a definition becomes a `()` that its
//! definitions set. `sem` runs the crate this gives, so **this spec is part of the MIR model** (P-MIR).
//!
//! Why the meaning is kept: nothing runs between a definition and the use after it, so `B` still names the same box; `B`
//! has no `Index`, so reading its pointer leaves no event behind; a definition stays one step. Whatever does not have this
//! form is left as it is, and then it is outside the subset: a raw pointer type is in no local, a `()` has no `Deref`, and
//! no operator, cast or signature of the subset takes a pointer. This is about pointers only. Two names of one box, which
//! rustc makes by copying it, are `sem::names_ok`'s to refuse.
use crate::look::{x_adt_row, x_box_elem, x_rigid, x_sized};
use crate::lower::x_proj_ty;
use crate::mir::*;
use crate::json::bytes_eq;
use crate::swap::{fix_swap, x_is_swap, x_swap_elem};
#[cfg(verus_keep_ghost)]
use crate::swap::{is_swap, swap_ty, swapped};
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, box_elem, rigid, sized, tys_along};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the spec

/// `*const T`, `*mut T` or `NonNull<T>` of a sized `T`: `T`.
pub open spec fn ptr_elem(m: MirCrate, t: Ty) -> Option<Ty> {
    let p = match (rigid(m, t), adt_row(m, t)) {
        (Some(RigidTy::RawPtr(p, _)), _) => Some(p),
        (Some(RigidTy::Adt(_, ga)), Some(a)) =>
            if a.name@ == b"std::ptr::NonNull"@ && ga.0@.len() == 1 && ga.0@[0] is Type { Some(ga.0@[0]->Type_0) } else { None },
        _ => None,
    };
    match p { Some(p) => if sized(m, p) { Some(p) } else { None }, None => None }
}

/// What pointer local `x` points at; `None` for any other local, a parameter and the result included.
pub open spec fn pointee(m: MirCrate, b: Body, x: int) -> Option<Ty> {
    if b.arg_count < x < b.locals@.len() { ptr_elem(m, b.locals@[x].ty) } else { None }
}

/// A place as a local and its projections.
pub type Path = (Local, Seq<ProjectionElem>);

/// A projection that leaves no event.
pub open spec fn quiet(e: ProjectionElem) -> bool { e is Deref || e is Field || e is Downcast }

/// `ps` ends in `.0.0`.
pub open spec fn ends00(ps: Seq<ProjectionElem>) -> bool {
    let k = ps.len() - 2;
    k >= 0 && (ps[k] matches ProjectionElem::Field(0, _)) && (ps[k + 1] matches ProjectionElem::Field(0, _))
}

/// The contents, of type `e`, of the box `B` whose pointer `p` reads (`p` is `B.0.0`).
pub open spec fn contents(m: MirCrate, b: Body, p: Path, e: Ty) -> Option<Path> {
    let k = p.1.len() - 2;
    if ends00(p.1) && p.0 < b.locals@.len()
        && (forall|i: int| 0 <= i < k ==> quiet(#[trigger] p.1[i]))
        && (tys_along(m, b.locals@[p.0 as int].ty, p.1, k as nat) matches Some(t) && box_elem(m, t) == Some(e)) {
        Some((p.0, p.1.take(k).push(ProjectionElem::Field(0, e))))
    } else { None }
}

/// The place whose copy a pointer's definition takes.
pub open spec fn copied(rv: Rvalue) -> Option<Place> {
    match rv { Rvalue::Use(Operand::Copy(p), _) => Some(p), Rvalue::Cast(CastKind::Transmute, Operand::Copy(p), _) => Some(p), _ => None }
}

/// The local that statement `s` assigns whole.
pub open spec fn sets(s: Statement) -> Option<Local> {
    match s.kind { StatementKind::Assign(q, _) => if q.projection@.len() == 0 { Some(q.local) } else { None }, _ => None }
}

/// Just before statement `n` of `ss`, what the pointer that statement `n - 1` sets points to.
pub open spec fn target(m: MirCrate, b: Body, ss: Seq<Statement>, n: nat) -> Option<Path>
    decreases n, 0nat,
{
    if n == 0 || n > ss.len() { None } else {
        match (sets(ss[n - 1]), ss[n - 1].kind) {
            (Some(x), StatementKind::Assign(_, rv)) => match (pointee(m, b, x as int), copied(rv)) {
                (Some(e), Some(p)) => if p.projection@.len() == 0 {
                    if at(m, b, ss, (n - 1) as nat, p.local) && pointee(m, b, p.local as int) == Some(e) { target(m, b, ss, (n - 1) as nat) } else { None }
                } else if ends00(p.projection@) { contents(m, b, seen(m, b, ss, (n - 1) as nat, p), e) } else { None },
                _ => None,
            },
            _ => None,
        }
    }
}

/// `x` is a pointer into a box that statement `n - 1` set.
pub open spec fn at(m: MirCrate, b: Body, ss: Seq<Statement>, n: nat, x: Local) -> bool
    decreases n, 1nat,
{
    0 < n <= ss.len() && sets(ss[n - 1]) == Some(x) && target(m, b, ss, n) is Some
}

/// Place `p` as statement `n` means it: through the box itself.
pub open spec fn seen(m: MirCrate, b: Body, ss: Seq<Statement>, n: nat, p: Place) -> Path
    decreases n, 2nat,
{
    if p.projection@.len() > 0 && p.projection@[0] is Deref && at(m, b, ss, n, p.local) {
        let t = target(m, b, ss, n)->Some_0;
        (t.0, t.1 + p.projection@.skip(1))
    } else { (p.local, p.projection@) }
}

/// Where a place is read from: a body, the statements of a block and an index into them (their number for the terminator).
pub ghost struct Pos { pub m: MirCrate, pub b: Body, pub ss: Seq<Statement>, pub n: nat }

pub open spec fn un_place(c: Pos, p: Place, q: Place) -> bool { (q.local, q.projection@) == seen(c.m, c.b, c.ss, c.n, p) }

pub open spec fn un_op(c: Pos, x: Operand, y: Operand) -> bool {
    match x {
        Operand::Copy(p) => y is Copy && un_place(c, p, y->Copy_0),
        Operand::Move(p) => y is Move && un_place(c, p, y->Move_0),
        _ => y == x,
    }
}

pub open spec fn un_ops(c: Pos, xs: Seq<Operand>, ys: Seq<Operand>) -> bool {
    xs.len() == ys.len() && forall|k: int| 0 <= k < xs.len() ==> un_op(c, #[trigger] xs[k], ys[k])
}

pub open spec fn un_rv(c: Pos, x: Rvalue, y: Rvalue) -> bool {
    match x {
        Rvalue::Use(a, w) => y matches Rvalue::Use(a2, w2) && un_op(c, a, a2) && w2 == w,
        Rvalue::UnaryOp(o, a) => y matches Rvalue::UnaryOp(o2, a2) && un_op(c, a, a2) && o2 == o,
        Rvalue::Cast(k, a, t) => y matches Rvalue::Cast(k2, a2, t2) && un_op(c, a, a2) && k2 == k && t2 == t,
        Rvalue::Repeat(a, n) => y matches Rvalue::Repeat(a2, n2) && un_op(c, a, a2) && n2 == n,
        Rvalue::BinaryOp(o, a, b) => y matches Rvalue::BinaryOp(o2, a2, b2) && un_op(c, a, a2) && un_op(c, b, b2) && o2 == o,
        Rvalue::CheckedBinaryOp(o, a, b) => y matches Rvalue::CheckedBinaryOp(o2, a2, b2) && un_op(c, a, a2) && un_op(c, b, b2) && o2 == o,
        Rvalue::Aggregate(k, xs) => y matches Rvalue::Aggregate(k2, ys) && un_ops(c, xs@, ys@) && k2 == k,
        Rvalue::Ref(r, k, p) => y matches Rvalue::Ref(r2, k2, q) && un_place(c, p, q) && r2 == r && k2 == k,
        Rvalue::Len(p) => y matches Rvalue::Len(q) && un_place(c, p, q),
        Rvalue::Discriminant(p) => y matches Rvalue::Discriminant(q) && un_place(c, p, q),
        Rvalue::CopyForDeref(p) => y matches Rvalue::CopyForDeref(q) && un_place(c, p, q),
        _ => y == x,
    }
}

pub open spec fn is_unit(rv: Rvalue) -> bool { rv matches Rvalue::Aggregate(AggregateKind::Tuple, xs) && xs@.len() == 0 }

/// Statement `n`: a pointer into a box is set to `()`, any other assignment goes through the box itself.
pub open spec fn un_stmt(c: Pos, t: Statement) -> bool {
    let s = c.ss[c.n as int];
    t.span == s.span && match s.kind {
        StatementKind::Assign(p, rv) => t.kind matches StatementKind::Assign(q, rv2)
            && if target(c.m, c.b, c.ss, c.n + 1) is Some { q == p && is_unit(rv2) } else { un_place(c, p, q) && un_rv(c, rv, rv2) },
        _ => t.kind == s.kind,
    }
}

pub open spec fn un_term(c: Pos, x: TerminatorKind, y: TerminatorKind) -> bool {
    match x {
        TerminatorKind::SwitchInt { discr, targets } =>
            y matches TerminatorKind::SwitchInt { discr: d2, targets: t2 } && un_op(c, discr, d2) && t2 == targets,
        TerminatorKind::Drop { place, target, unwind } =>
            y matches TerminatorKind::Drop { place: p2, target: t2, unwind: u2 } && un_place(c, place, p2) && t2 == target && u2 == unwind,
        TerminatorKind::Call { func, args, destination, target, unwind } =>
            y matches TerminatorKind::Call { func: f2, args: a2, destination: d2, target: t2, unwind: u2 }
                && f2 == func && un_ops(c, args@, a2@) && un_place(c, destination, d2) && t2 == target && u2 == unwind,
        TerminatorKind::Assert { cond, expected, msg, target, unwind } =>
            y matches TerminatorKind::Assert { cond: c2, expected: e2, msg: m2, target: t2, unwind: u2 }
                && un_op(c, cond, c2) && e2 == expected && m2 == msg && t2 == target && u2 == unwind,
        _ => y == x,
    }
}

pub open spec fn un_block(m: MirCrate, b: Body, x: BasicBlock, y: BasicBlock) -> bool {
    let ss = x.statements@;
    &&& y.statements@.len() == ss.len()
    &&& forall|n: int| 0 <= n < ss.len() ==> un_stmt(Pos { m, b, ss, n: n as nat }, #[trigger] y.statements@[n])
    &&& un_term(Pos { m, b, ss, n: ss.len() }, x.terminator.kind, y.terminator.kind) && y.terminator.span == x.terminator.span
}

/// `t` is the type `()`.
pub open spec fn unit_ty(m: MirCrate, t: Ty) -> bool { rigid(m, t) matches Some(RigidTy::Tuple(ts)) && ts@.len() == 0 }

/// Some statement of `b` sets `x` to a pointer into a box.
pub open spec fn boxed(m: MirCrate, b: Body, x: int) -> bool {
    exists|k: int, n: nat| 0 <= k < b.blocks@.len() && x == x as Local && #[trigger] at(m, b, b.blocks@[k].statements@, n, x as Local)
}

pub open spec fn un_local(m: MirCrate, b: Body, x: int, d: LocalDecl) -> bool {
    let o = b.locals@[x];
    d.span == o.span && d.mutability == o.mutability && if boxed(m, b, x) { unit_ty(m, d.ty) } else { d.ty == o.ty }
}

pub open spec fn un_body(m: MirCrate, b: Body, b2: Body) -> bool {
    &&& b2.arg_count == b.arg_count && b2.var_debug_info == b.var_debug_info && b2.spread_arg == b.spread_arg && b2.span == b.span
    &&& b2.locals@.len() == b.locals@.len() && forall|x: int| 0 <= x < b.locals@.len() ==> un_local(m, b, x, #[trigger] b2.locals@[x])
    &&& b2.blocks@.len() == b.blocks@.len() && forall|k: int| 0 <= k < b.blocks@.len() ==> un_block(m, b, b.blocks@[k], #[trigger] b2.blocks@[k])
}

pub open spec fn un_inst(m: MirCrate, x: Inst, y: Inst) -> bool {
    &&& y == (Inst { body: y.body, ..x })
    &&& match x.body { Some(b) => y.body matches Some(b2) && if is_swap(m, b) { swapped(m, b, b2) } else { un_body(m, b, b2) }, None => y.body is None }
}

/// **`m` is the crate `m0` with its boxes' contents reached without pointers**: the same tables, and each body by `un_body`, or
/// by `swap::swapped` if it is `mem::swap`'s.
pub open spec fn unboxed(m0: MirCrate, m: MirCrate) -> bool {
    &&& m == (MirCrate { insts: m.insts, ..m0 })
    &&& m.insts@.len() == m0.insts@.len() && forall|i: int| 0 <= i < m0.insts@.len() ==> un_inst(m0, m0.insts@[i], #[trigger] m.insts@[i])
}

// ------------------------------------------------------------------ exec: the pointers of a block

/// `target` at an index: the local set there and what it points to.
struct Tg { x: Local, l: Local, ps: Vec<ProjectionElem> }

spec fn tg_ok(c: Pos, t: Option<Tg>) -> bool {
    match t {
        Some(t) => target(c.m, c.b, c.ss, c.n) == Some((t.l, t.ps@)) && c.n > 0 && sets(c.ss[c.n - 1]) == Some(t.x) && at(c.m, c.b, c.ss, c.n, t.x),
        None => target(c.m, c.b, c.ss, c.n) is None,
    }
}

fn x_ptr_elem(m: &MirCrate, t: Ty) -> (r: Option<Ty>)
    ensures r == ptr_elem(*m, t),
{
    let p = match x_rigid(m, t) {
        Some(RigidTy::RawPtr(p, _)) => Some(*p),
        Some(RigidTy::Adt(_, ga)) => match x_adt_row(m, t) {
            Some(a) => if ga.0.len() == 1 && bytes_eq(a.name.as_slice(), b"std::ptr::NonNull") {
                match &ga.0[0] { GenericArgKind::Type(e) => Some(*e), _ => None }
            } else { None },
            None => None,
        },
        _ => None,
    };
    match p { Some(p) => if x_sized(m, p) { Some(p) } else { None }, None => None }
}

fn x_pointee(m: &MirCrate, b: &Body, x: Local) -> (r: Option<Ty>)
    ensures r == pointee(*m, *b, x as int),
{
    if b.arg_count < x && x < b.locals.len() { x_ptr_elem(m, b.locals[x].ty) } else { None }
}

fn cp(e: &ProjectionElem) -> (r: Option<ProjectionElem>)
    ensures match r { Some(q) => q == *e && quiet(*e), None => !quiet(*e) },
{
    match e {
        ProjectionElem::Deref => Some(ProjectionElem::Deref),
        ProjectionElem::Field(i, t) => Some(ProjectionElem::Field(*i, *t)),
        ProjectionElem::Downcast(v) => Some(ProjectionElem::Downcast(*v)),
        _ => None,
    }
}

/// `ps[from..]` after `out`; `None` when one of them is not quiet.
fn cp_from(ps: &Vec<ProjectionElem>, from: usize, out: &mut Vec<ProjectionElem>) -> (ok: bool)
    requires from <= ps@.len(),
    ensures
        ok ==> final(out)@ == old(out)@ + ps@.skip(from as int) && forall|i: int| from <= i < ps@.len() ==> quiet(#[trigger] ps@[i]),
        !ok ==> exists|i: int| from <= i < ps@.len() && !quiet(#[trigger] ps@[i]),
{
    let mut k = from;
    while k < ps.len()
        invariant from <= k <= ps@.len(), out@ == old(out)@ + ps@.subrange(from as int, k as int),
            forall|i: int| from <= i < k ==> quiet(#[trigger] ps@[i]),
        decreases ps.len() - k,
    {
        match cp(&ps[k]) {
            Some(e) => { out.push(e); proof { assert(out@ =~= old(out)@ + ps@.subrange(from as int, k + 1)); } },
            None => { proof { assert(!quiet(ps@[k as int])); } return false; },
        }
        k += 1;
    }
    proof { assert(ps@.subrange(from as int, k as int) =~= ps@.skip(from as int)); }
    true
}

proof fn lemma_tys_none(m: MirCrate, t: Ty, ps: Seq<ProjectionElem>, k: nat, n: nat)
    requires k <= n, tys_along(m, t, ps, k) is None,
    ensures tys_along(m, t, ps, n) is None,
    decreases n - k,
{
    if k < n { lemma_tys_none(m, t, ps, k, (n - 1) as nat); }
}

fn x_tys(m: &MirCrate, t: Ty, ps: &Vec<ProjectionElem>, n: usize) -> (r: Option<Ty>)
    requires n <= ps@.len(),
    ensures r == tys_along(*m, t, ps@, n as nat),
{
    let mut u = t;
    let mut k: usize = 0;
    while k < n
        invariant k <= n <= ps@.len(), tys_along(*m, t, ps@, k as nat) == Some(u),
        decreases n - k,
    {
        u = match x_proj_ty(m, u, &ps[k]) {
            Some(v) => v,
            None => { proof { lemma_tys_none(*m, t, ps@, (k + 1) as nat, n as nat); } return None; },
        };
        k += 1;
    }
    Some(u)
}

fn field0(e: &ProjectionElem) -> (r: bool)
    ensures r == (*e matches ProjectionElem::Field(0, _)),
{
    matches!(e, ProjectionElem::Field(0, _))
}

/// `at` for a computed `target`.
fn x_at(t: &Option<Tg>, x: Local, Ghost(c): Ghost<Pos>) -> (r: bool)
    requires tg_ok(c, *t), c.n <= c.ss.len(),
    ensures r == at(c.m, c.b, c.ss, c.n, x), r ==> t is Some,
{
    match t { Some(t) => t.x == x, None => false }
}

/// `contents(seen(p))`.
fn x_contents(m: &MirCrate, b: &Body, t: &Option<Tg>, p: &Place, e: Ty, Ghost(c): Ghost<Pos>) -> (r: Option<(Local, Vec<ProjectionElem>)>)
    requires c.m == *m, c.b == *b, tg_ok(c, *t), c.n <= c.ss.len(), ends00(p.projection@),
    ensures match r {
        Some(q) => contents(*m, *b, seen(*m, *b, c.ss, c.n, *p), e) == Some((q.0, q.1@)),
        None => contents(*m, *b, seen(*m, *b, c.ss, c.n, *p), e) is None,
    },
{
    let ghost s = seen(*m, *b, c.ss, c.n, *p);
    let n = p.projection.len();
    let through = matches!(p.projection[0], ProjectionElem::Deref) && x_at(t, p.local, Ghost(c));
    let mut ps: Vec<ProjectionElem> = Vec::new();
    let mut l = p.local;
    let mut from: usize = 0;
    if through {
        if let Some(t) = t {
            l = t.l;
            from = 1;
            if !cp_from(&t.ps, 0, &mut ps) {
                proof {
                    let i = choose|i: int| 0 <= i < t.ps@.len() && !quiet(#[trigger] t.ps@[i]);
                    assert(s.1[i] == t.ps@[i]);
                }
                return None;
            }
            proof { assert(ps@ =~= t.ps@); }
        }
    }
    let ghost pre = ps@;
    if !cp_from(&p.projection, from, &mut ps) {
        proof {
            let i = choose|i: int| from <= i < n && !quiet(#[trigger] p.projection@[i]);
            assert(s.1[pre.len() + i - from] == p.projection@[i]);
        }
        return None;
    }
    proof { assert(ps@ =~= s.1); assert(s == (l, ps@)); }
    if l >= b.locals.len() { return None; }
    let k = ps.len() - 2;
    let bt = match x_tys(m, b.locals[l].ty, &ps, k) { Some(t) => t, None => return None };
    match x_box_elem(m, bt) { Some(u) => if u != e { return None; }, None => return None }
    ps.pop();
    ps.pop();
    ps.push(ProjectionElem::Field(0, e));
    proof { assert(ps@ =~= s.1.take(k as int).push(ProjectionElem::Field(0, e))); }
    Some((l, ps))
}

/// A target is quiet throughout.
proof fn lemma_quiet(m: MirCrate, b: Body, ss: Seq<Statement>, n: nat)
    ensures target(m, b, ss, n) matches Some(t) ==> forall|i: int| 0 <= i < t.1.len() ==> quiet(#[trigger] t.1[i]),
    decreases n,
{
    if 0 < n <= ss.len() {
        lemma_quiet(m, b, ss, (n - 1) as nat);
        if let (Some(x), StatementKind::Assign(_, rv)) = (sets(ss[n - 1]), ss[n - 1].kind) {
            if let (Some(e), Some(p)) = (pointee(m, b, x as int), copied(rv)) {
                let s = seen(m, b, ss, (n - 1) as nat, p);
                if let Some(t) = contents(m, b, s, e) {
                    let k = s.1.len() - 2;
                    assert forall|i: int| 0 <= i < t.1.len() implies quiet(#[trigger] t.1[i]) by { if i < k { assert(t.1[i] == s.1[i]); } }
                }
            }
        }
    }
}

/// `target` at `n + 1` from the one at `n`.
fn next(m: &MirCrate, b: &Body, ss: &Vec<Statement>, n: usize, t: &Option<Tg>) -> (r: Option<Tg>)
    requires n < ss@.len(), tg_ok(Pos { m: *m, b: *b, ss: ss@, n: n as nat }, *t),
    ensures tg_ok(Pos { m: *m, b: *b, ss: ss@, n: (n + 1) as nat }, r),
{
    let ghost c = Pos { m: *m, b: *b, ss: ss@, n: n as nat };
    let (q, rv) = match &ss[n].kind { StatementKind::Assign(q, rv) => (q, rv), _ => return None };
    if q.projection.len() != 0 { return None; }
    let p = match rv {
        Rvalue::Use(Operand::Copy(p), _) => p,
        Rvalue::Cast(CastKind::Transmute, Operand::Copy(p), _) => p,
        _ => return None,
    };
    if p.projection.len() == 0 {
        if !x_at(t, p.local, Ghost(c)) { return None; }
        let e = match x_pointee(m, b, q.local) { Some(e) => e, None => return None };
        match x_pointee(m, b, p.local) { Some(u) => if u != e { return None; }, None => return None }
        match t {
            Some(t) => {
                let mut ps: Vec<ProjectionElem> = Vec::new();
                let ok = cp_from(&t.ps, 0, &mut ps);
                proof {
                    lemma_quiet(*m, *b, ss@, n as nat);
                    let tp = target(*m, *b, ss@, n as nat)->Some_0;
                    assert(tp.1 == t.ps@);
                    assert forall|i: int| 0 <= i < t.ps@.len() implies quiet(#[trigger] t.ps@[i]) by { assert(quiet(tp.1[i])); }
                    assert(ok);
                    assert(ps@ =~= t.ps@);
                }
                Some(Tg { x: q.local, l: t.l, ps })
            },
            None => None,
        }
    } else {
        // the cheap test first: a type lookup walks the whole table
        let l = p.projection.len();
        if l < 2 || !field0(&p.projection[l - 2]) || !field0(&p.projection[l - 1]) { return None; }
        let e = match x_pointee(m, b, q.local) { Some(e) => e, None => return None };
        match x_contents(m, b, t, p, e, Ghost(c)) { Some((l, ps)) => Some(Tg { x: q.local, l, ps }), None => None }
    }
}

// ------------------------------------------------------------------ exec: the rewrite

fn fix_place(p: &mut Place, t: &Option<Tg>, Ghost(c): Ghost<Pos>)
    requires tg_ok(c, *t), c.n <= c.ss.len(),
    ensures un_place(c, *old(p), *final(p)),
{
    if p.projection.len() == 0 || !matches!(p.projection[0], ProjectionElem::Deref) || !x_at(t, p.local, Ghost(c)) { return; }
    if let Some(t) = t {
        let mut ps: Vec<ProjectionElem> = Vec::new();
        let ok = cp_from(&t.ps, 0, &mut ps);
        proof {
            lemma_quiet(c.m, c.b, c.ss, c.n);
            let tp = target(c.m, c.b, c.ss, c.n)->Some_0;
            assert(tp.1 == t.ps@);
            assert forall|i: int| 0 <= i < t.ps@.len() implies quiet(#[trigger] t.ps@[i]) by { assert(quiet(tp.1[i])); }
            assert(ok);
            assert(ps@ =~= t.ps@);
        }
        p.projection.remove(0);
        proof { assert(p.projection@ =~= old(p).projection@.skip(1)); }
        ps.append(&mut p.projection);
        p.projection = ps;
        p.local = t.l;
    }
}

fn fix_op(x: &mut Operand, t: &Option<Tg>, Ghost(c): Ghost<Pos>)
    requires tg_ok(c, *t), c.n <= c.ss.len(),
    ensures un_op(c, *old(x), *final(x)),
{
    match x {
        Operand::Copy(p) => fix_place(p, t, Ghost(c)),
        Operand::Move(p) => fix_place(p, t, Ghost(c)),
        _ => {},
    }
}

fn fix_ops(xs: &mut Vec<Operand>, t: &Option<Tg>, Ghost(c): Ghost<Pos>)
    requires tg_ok(c, *t), c.n <= c.ss.len(),
    ensures un_ops(c, old(xs)@, final(xs)@),
{
    let ghost o = xs@;
    let n = xs.len();
    let mut k: usize = 0;
    while k < n
        invariant k <= n == xs@.len() == o.len(), tg_ok(c, *t), c.n <= c.ss.len(),
            forall|i: int| 0 <= i < k ==> un_op(c, #[trigger] o[i], xs@[i]), forall|i: int| k <= i < n ==> xs@[i] == #[trigger] o[i],
        decreases n - k,
    {
        proof { assert(xs@[k as int] == o[k as int]); }
        fix_op(&mut xs[k], t, Ghost(c));
        k += 1;
    }
}

fn fix_rv(x: &mut Rvalue, t: &Option<Tg>, Ghost(c): Ghost<Pos>)
    requires tg_ok(c, *t), c.n <= c.ss.len(),
    ensures un_rv(c, *old(x), *final(x)),
{
    match x {
        Rvalue::Use(a, _) => fix_op(a, t, Ghost(c)),
        Rvalue::UnaryOp(_, a) => fix_op(a, t, Ghost(c)),
        Rvalue::Cast(_, a, _) => fix_op(a, t, Ghost(c)),
        Rvalue::Repeat(a, _) => fix_op(a, t, Ghost(c)),
        Rvalue::BinaryOp(_, a, b) => { fix_op(a, t, Ghost(c)); fix_op(b, t, Ghost(c)); },
        Rvalue::CheckedBinaryOp(_, a, b) => { fix_op(a, t, Ghost(c)); fix_op(b, t, Ghost(c)); },
        Rvalue::Aggregate(_, xs) => fix_ops(xs, t, Ghost(c)),
        Rvalue::Ref(_, _, p) => fix_place(p, t, Ghost(c)),
        Rvalue::Len(p) => fix_place(p, t, Ghost(c)),
        Rvalue::Discriminant(p) => fix_place(p, t, Ghost(c)),
        Rvalue::CopyForDeref(p) => fix_place(p, t, Ghost(c)),
        _ => {},
    }
}

fn fix_term(x: &mut TerminatorKind, t: &Option<Tg>, Ghost(c): Ghost<Pos>)
    requires tg_ok(c, *t), c.n <= c.ss.len(),
    ensures un_term(c, *old(x), *final(x)),
{
    match x {
        TerminatorKind::SwitchInt { discr, .. } => fix_op(discr, t, Ghost(c)),
        TerminatorKind::Drop { place, .. } => fix_place(place, t, Ghost(c)),
        TerminatorKind::Call { args, destination, .. } => { fix_ops(args, t, Ghost(c)); fix_place(destination, t, Ghost(c)); },
        TerminatorKind::Assert { cond, .. } => fix_op(cond, t, Ghost(c)),
        _ => {},
    }
}

/// Statement `c.n`: `t` is the target before it, `u` the one after.
fn fix_stmt(s: &mut Statement, t: &Option<Tg>, u: &Option<Tg>, Ghost(c): Ghost<Pos>)
    requires c.n < c.ss.len(), *old(s) == c.ss[c.n as int], tg_ok(c, *t), tg_ok(Pos { n: c.n + 1, ..c }, *u),
    ensures un_stmt(c, *final(s)),
{
    match &mut s.kind {
        StatementKind::Assign(q, rv) => if u.is_some() {
            *rv = Rvalue::Aggregate(AggregateKind::Tuple, Vec::new());
        } else {
            fix_place(q, t, Ghost(c));
            fix_rv(rv, t, Ghost(c));
        },
        _ => {},
    }
}

/// The targets of a block, and the locals they are set in, pushed on `xs`.
fn targets(m: &MirCrate, b: &Body, k: usize, xs: &mut Vec<Local>) -> (r: Vec<Option<Tg>>)
    requires k < b.blocks@.len(),
    ensures ({
        let ss = b.blocks@[k as int].statements@;
        &&& r@.len() == ss.len() + 1
        &&& forall|n: int| 0 <= n < r@.len() ==> tg_ok(Pos { m: *m, b: *b, ss, n: n as nat }, #[trigger] r@[n])
        &&& forall|x: Local| #[trigger] final(xs)@.contains(x) <==> old(xs)@.contains(x) || upto(*m, *b, ss, ss.len(), x)
    }),
{
    let ss = &b.blocks[k].statements;
    let ghost o = xs@;
    let mut r: Vec<Option<Tg>> = Vec::new();
    r.push(None);
    let mut n: usize = 0;
    while n < ss.len()
        invariant n <= ss@.len(), r@.len() == n + 1,
            forall|i: int| 0 <= i <= n ==> tg_ok(Pos { m: *m, b: *b, ss: ss@, n: i as nat }, #[trigger] r@[i]),
            forall|x: Local| #[trigger] xs@.contains(x) <==> o.contains(x) || upto(*m, *b, ss@, n as nat, x),
        decreases ss.len() - n,
    {
        let t = next(m, b, ss, n, &r[n]);
        let ghost x0 = xs@;
        if let Some(t) = &t { xs.push(t.x); }
        proof {
            let c1 = Pos { m: *m, b: *b, ss: ss@, n: (n + 1) as nat };
            assert(tg_ok(c1, t));
            assert forall|x: Local| #[trigger] xs@.contains(x) <==> o.contains(x) || upto(*m, *b, ss@, (n + 1) as nat, x) by {
                if xs@.contains(x) {
                    let j = xs@.index_of(x);
                    if j < x0.len() { assert(x0[j] == x); assert(x0.contains(x)); } else { assert(at(*m, *b, ss@, (n + 1) as nat, x)); }
                }
                if o.contains(x) || upto(*m, *b, ss@, n as nat, x) {
                    assert(x0.contains(x));
                    assert(xs@[x0.index_of(x)] == x);
                }
                if at(*m, *b, ss@, (n + 1) as nat, x) { assert(t is Some && t->Some_0.x == x); assert(xs@.last() == x); }
            }
        }
        r.push(t);
        n += 1;
    }
    r
}

fn fix_block(Ghost(m): Ghost<MirCrate>, Ghost(b): Ghost<Body>, x: &mut BasicBlock, ts: &Vec<Option<Tg>>)
    requires ts@.len() == old(x).statements@.len() + 1,
        forall|n: int| 0 <= n < ts@.len() ==> tg_ok(Pos { m: m, b, ss: old(x).statements@, n: n as nat }, #[trigger] ts@[n]),
    ensures un_block(m, b, *old(x), *final(x)),
{
    let ghost ss = x.statements@;
    let ghost t0 = x.terminator;
    let len = x.statements.len();
    let mut n: usize = 0;
    while n < len
        invariant n <= len == ss.len() == x.statements@.len(), ts@.len() == len + 1, x.terminator == t0,
            forall|i: int| 0 <= i < ts@.len() ==> tg_ok(Pos { m: m, b, ss, n: i as nat }, #[trigger] ts@[i]),
            forall|i: int| 0 <= i < n ==> un_stmt(Pos { m: m, b, ss, n: i as nat }, #[trigger] x.statements@[i]),
            forall|i: int| n <= i < len ==> #[trigger] x.statements@[i] == ss[i],
        decreases len - n,
    {
        let ghost c = Pos { m: m, b, ss, n: n as nat };
        proof { assert(x.statements@[n as int] == ss[n as int]); assert(tg_ok(Pos { m: m, b, ss, n: (n + 1) as nat }, ts@[n + 1])); }
        fix_stmt(&mut x.statements[n], &ts[n], &ts[n + 1], Ghost(c));
        n += 1;
    }
    fix_term(&mut x.terminator.kind, &ts[len], Ghost(Pos { m: m, b, ss, n: len as nat }));
}

fn x_unit_ty(m: &MirCrate) -> (r: Option<Ty>)
    ensures r matches Some(t) ==> unit_ty(*m, t),
{
    let mut k: usize = 0;
    while k < m.tys.len()
        decreases m.tys.len() - k,
    {
        if let TyKind::RigidTy(RigidTy::Tuple(ts)) = &m.tys[k].kind {
            if ts.len() == 0 {
                let t = m.tys[k].id;
                // the table's first row for the id is the one `rigid` reads
                if let Some(RigidTy::Tuple(us)) = x_rigid(m, t) { if us.len() == 0 { return Some(t); } }
            }
        }
        k += 1;
    }
    None
}

/// What a body's rewrite needs: the locals to retype and each block's targets; `sw`, the `T` of a `mem::swap::<T>`.
struct Plan { xs: Vec<Local>, ts: Vec<Vec<Option<Tg>>>, sw: Option<Ty> }

/// `x` is set to a pointer into a box before statement `n` of `ss` at the latest.
spec fn upto(m: MirCrate, b: Body, ss: Seq<Statement>, n: nat, x: Local) -> bool { exists|i: nat| i <= n && #[trigger] at(m, b, ss, i, x) }

spec fn plan_ok(m: MirCrate, o: Body, p: Plan) -> bool {
    &&& if is_swap(m, o) { p.sw is Some && p.sw == swap_ty(m, o.locals@[1].ty, o.locals@[3].ty) } else { p.sw is None }
    &&& p.ts@.len() == o.blocks@.len()
    &&& forall|j: int| 0 <= j < p.ts@.len() ==> #[trigger] tgs_ok(m, o, j, p.ts@[j]@)
    &&& forall|x: Local| #[trigger] p.xs@.contains(x) <==> boxed(m, o, x as int)
}

spec fn tgs_ok(m: MirCrate, o: Body, j: int, t: Seq<Option<Tg>>) -> bool {
    let ss = o.blocks@[j].statements@;
    t.len() == ss.len() + 1 && forall|n: int| 0 <= n < t.len() ==> tg_ok(Pos { m, b: o, ss, n: n as nat }, #[trigger] t[n])
}

spec fn boxed_to(m: MirCrate, b: Body, x: int, k: int) -> bool {
    exists|j: int, n: nat| 0 <= j < k && x == x as Local && #[trigger] at(m, b, b.blocks@[j].statements@, n, x as Local)
}

fn plan(m: &MirCrate, b: &Body) -> (r: Plan)
    ensures plan_ok(*m, *b, r),
{
    let mut xs: Vec<Local> = Vec::new();
    let mut ts: Vec<Vec<Option<Tg>>> = Vec::new();
    let mut k: usize = 0;
    while k < b.blocks.len()
        invariant k <= b.blocks@.len(), ts@.len() == k, forall|j: int| 0 <= j < k ==> #[trigger] tgs_ok(*m, *b, j, ts@[j]@),
            forall|x: Local| #[trigger] xs@.contains(x) <==> boxed_to(*m, *b, x as int, k as int),
        decreases b.blocks.len() - k,
    {
        let ghost x0 = xs@;
        let ghost t0 = ts@;
        let t = targets(m, b, k, &mut xs);
        proof {
            let ss = b.blocks@[k as int].statements@;
            assert(tgs_ok(*m, *b, k as int, t@));
            assert forall|x: Local| #[trigger] xs@.contains(x) <==> boxed_to(*m, *b, x as int, k + 1) by {
                assert(x0.contains(x) <==> boxed_to(*m, *b, x as int, k as int));
                if upto(*m, *b, ss, ss.len(), x) {
                    let n = choose|n: nat| n <= ss.len() && #[trigger] at(*m, *b, ss, n, x);
                    assert(at(*m, *b, b.blocks@[k as int].statements@, n, x as int as Local));
                }
            }
        }
        ts.push(t);
        proof { assert forall|j: int| 0 <= j < k + 1 implies #[trigger] tgs_ok(*m, *b, j, ts@[j]@) by { if j < k { assert(ts@[j] == t0[j]); } } }
        k += 1;
    }
    proof {
        assert forall|x: Local| #[trigger] xs@.contains(x) <==> boxed(*m, *b, x as int) by {
            assert(boxed_to(*m, *b, x as int, k as int) <==> boxed(*m, *b, x as int));
        }
    }
    let sw = if x_is_swap(m, b) { Some(x_swap_elem(m, b)) } else { None };
    Plan { xs, ts, sw }
}

/// `unit` is the type of `()`, or the plan retypes no local.
spec fn unit_for(m: MirCrate, unit: Option<Ty>, p: Plan) -> bool { match unit { Some(t) => unit_ty(m, t), None => p.xs@.len() == 0 } }

/// `b` through its boxes.
fn fix_body(Ghost(m): Ghost<MirCrate>, b: &mut Body, p: &Plan, unit: Option<Ty>)
    requires unit_for(m, unit, *p), plan_ok(m, *old(b), *p),
    ensures un_body(m, *old(b), *final(b)),
{
    let ghost o = *b;
    let nb = b.blocks.len();
    let mut k: usize = 0;
    while k < nb
        invariant k <= nb == b.blocks@.len() == o.blocks@.len(), plan_ok(m, o, *p), b.locals == o.locals, b.arg_count == o.arg_count,
            b.var_debug_info == o.var_debug_info, b.spread_arg == o.spread_arg, b.span == o.span,
            forall|j: int| 0 <= j < k ==> un_block(m, o, o.blocks@[j], #[trigger] b.blocks@[j]),
            forall|j: int| k <= j < nb ==> #[trigger] b.blocks@[j] == o.blocks@[j],
        decreases nb - k,
    {
        proof { assert(b.blocks@[k as int] == o.blocks@[k as int]); assert(tgs_ok(m, o, k as int, p.ts@[k as int]@)); }
        fix_block(Ghost(m), Ghost(o), &mut b.blocks[k], &p.ts[k]);
        k += 1;
    }
    let ghost bs = b.blocks@;
    let nl = b.locals.len();
    k = 0;
    while k < nl
        invariant k <= nl == b.locals@.len() == o.locals@.len(), unit_for(m, unit, *p), plan_ok(m, o, *p), b.arg_count == o.arg_count,
            b.var_debug_info == o.var_debug_info, b.spread_arg == o.spread_arg, b.span == o.span, b.blocks@ == bs,
            forall|j: int| 0 <= j < k ==> un_local(m, o, j, #[trigger] b.locals@[j]),
            forall|j: int| k <= j < nl ==> #[trigger] b.locals@[j] == o.locals@[j],
        decreases nl - k,
    {
        proof { assert(b.locals@[k as int] == o.locals@[k as int]); }
        if listed(&p.xs, k) { if let Some(t) = unit { b.locals[k].ty = t; } }
        k += 1;
    }
}

fn listed(xs: &Vec<Local>, x: Local) -> (r: bool)
    ensures r == xs@.contains(x),
{
    let mut k: usize = 0;
    while k < xs.len()
        invariant k <= xs@.len(), forall|i: int| 0 <= i < k ==> xs@[i] != x,
        decreases xs.len() - k,
    {
        if xs[k] == x { return true; }
        k += 1;
    }
    false
}

/// `m` with its boxes' contents reached without pointers; `None` if it has such pointers and no type `()` to give their
/// locals.
pub fn unbox(m: MirCrate) -> (r: Option<MirCrate>)
    ensures r matches Some(m2) ==> unboxed(m, m2),
{
    let ghost m0 = m;
    let unit = x_unit_ty(&m);
    let mut ps: Vec<Option<Plan>> = Vec::new();
    let n = m.insts.len();
    let mut k: usize = 0;
    while k < n
        invariant k <= n == m.insts@.len(), ps@.len() == k, unit matches Some(t) ==> unit_ty(m, t),
            forall|i: int| 0 <= i < k ==> #[trigger] inst_plan(m, m.insts@[i], ps@[i], unit),
        decreases n - k,
    {
        let p = match &m.insts[k].body { Some(b) => Some(plan(&m, b)), None => None };
        if let (None, Some(q)) = (&unit, &p) { if q.xs.len() > 0 { return None; } }
        let ghost p0 = ps@;
        proof { assert(inst_plan(m, m.insts@[k as int], p, unit)); }
        ps.push(p);
        proof { assert forall|i: int| 0 <= i < k + 1 implies #[trigger] inst_plan(m, m.insts@[i], ps@[i], unit) by { if i < k { assert(ps@[i] == p0[i]); } } }
        k += 1;
    }
    let mut m = m;
    k = 0;
    while k < n
        invariant k <= n == m.insts@.len() == m0.insts@.len() == ps@.len(), m == (MirCrate { insts: m.insts, ..m0 }),
            forall|i: int| 0 <= i < n ==> #[trigger] inst_plan(m0, m0.insts@[i], ps@[i], unit),
            forall|i: int| 0 <= i < k ==> un_inst(m0, m0.insts@[i], #[trigger] m.insts@[i]),
            forall|i: int| k <= i < n ==> #[trigger] m.insts@[i] == m0.insts@[i],
        decreases n - k,
    {
        proof { assert(m.insts@[k as int] == m0.insts@[k as int]); assert(inst_plan(m0, m0.insts@[k as int], ps@[k as int], unit)); }
        fix_inst(Ghost(m0), &mut m.insts[k], &ps[k], unit);
        k += 1;
    }
    Some(m)
}

spec fn inst_plan(m: MirCrate, x: Inst, p: Option<Plan>, unit: Option<Ty>) -> bool {
    match x.body { Some(b) => p matches Some(p) && plan_ok(m, b, p) && unit_for(m, unit, p), None => true }
}

fn fix_inst(Ghost(m): Ghost<MirCrate>, x: &mut Inst, p: &Option<Plan>, unit: Option<Ty>)
    requires inst_plan(m, *old(x), *p, unit),
    ensures un_inst(m, *old(x), *final(x)),
{
    if let (Some(b), Some(p)) = (&mut x.body, p) {
        match p.sw { Some(t) => fix_swap(Ghost(m), b, t), None => fix_body(Ghost(m), b, p, unit) }
    }
}

} // verus!
