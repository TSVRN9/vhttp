//! **The rules on places and values**: what a fn's places, operands and rvalues may be, computed from a certificate's labels alone (`leak_ct`).
//! `None`: not allowed, or not known. No proof here; `leak_cp` and `leak_cr` show that a run's values are as computed.
#[allow(unused_imports)]
use crate::leak_ct::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, layout, offs_of, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use crate::leak_rv::*;
#[cfg(verus_keep_ghost)]
use crate::leak_rval::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{const_usize, core_bin};
#[allow(unused_imports)]
use ctcore::syntax::IntTy as CTy;
use vstd::prelude::*;

verus! {

/// A place: where its pointer goes, its type and variant, and if it has metadata, which are always public and point into the world.
pub ghost struct Ap { pub d: Pd, pub ty: Ty, pub var: Option<nat>, pub wide: bool }

/// Offset 0 of region `k`.
pub open spec fn at0(k: usize) -> Pd { Pd { reg: k, lo: 0, hi: 1, st: 1 } }

/// Where the pointer word `l` goes.
pub open spec fn aptr(l: Cs) -> Option<Pd> { if l.len() != 8 { None } else if pubw(l) { Some(wd()) } else if l[0] is P && l == pw(l[0]->P_0) { Some(l[0]->P_0) } else { None } }

/// A pointer, of one or two words: where it goes, if it is wide.
pub open spec fn aptrs(l: Cs) -> Option<(Pd, bool)> {
    if l.len() == 8 { match aptr(l) { Some(d) => Some((d, false)), None => None } }
    else if l.len() == 16 && pubw(csub(l, 8, 8)) { match aptr(csub(l, 0, 8)) { Some(d) => Some((d, true)), None => None } }
    else { None }
}

/// The offset `fld_pl` adds, before it is rounded.
pub open spec fn foff(m: MirCrate, l: LayoutShape, ty: Ty, var: Option<nat>, i: nat) -> Option<nat> {
    match var {
        Some(k) => match var_offs(l, k) { Some(os) => off_at(os, i), None => None },
        None => match l.fields {
            FieldsShape::Union(_) => if is_union(m, ty) { Some(0nat) } else { None },
            FieldsShape::Arbitrary { .. } => if !one_var(m, ty) || !(l.variants is Single) { None } else { match var_offs(l, 0) { Some(os) => off_at(os, i), None => None } },
            _ => None,
        },
    }
}

/// An unsized field may be anywhere that its vtable's alignment says: only in the world.
pub open spec fn afld(c: Cert, m: MirCrate, a: Ap, i: nat, ft: Ty) -> Option<Ap> {
    match (layout(m, a.ty), layout(m, ft)) {
        (Some(l), Some(fl)) => match foff(m, l, a.ty, a.var, i) {
            Some(o) => if !unsz_lay(fl) { Some(Ap { d: padd(reg_of(c, a.d.reg as nat), a.d, o), ty: ft, var: None, wide: false }) }
                else if a.d.reg == 0 { Some(Ap { d: wd(), ty: ft, var: None, wide: a.wide }) } else { None },
            None => None,
        },
        _ => None,
    }
}

/// Element at an unknown index.
pub open spec fn aelem(c: Cert, m: MirCrate, a: Ap) -> Option<Ap> {
    match elem(m, a.ty) {
        Some((e, z)) => Some(Ap { d: pstep(reg_of(c, a.d.reg as nat), a.d, z, if a.wide { None } else { arr_len(m, a.ty) }), ty: e, var: None, wide: false }),
        None => None,
    }
}

pub open spec fn aproj(c: Cert, m: MirCrate, b: Body, ls: Seq<usize>, a: Ap, pe: ProjectionElem) -> Option<Ap> {
    match pe {
        ProjectionElem::Deref => match (pointee(m, a.ty), rd(c, m, a.d, a.ty)) {
            (Some(q), Some(l)) => match aptrs(l) { Some((d, w)) => Some(Ap { d, ty: q, var: None, wide: w }), None => None },
            _ => None,
        },
        ProjectionElem::Field(i, ft) => afld(c, m, a, i as nat, ft),
        ProjectionElem::Index(x) => if x < ls.len() && x < b.locals@.len() && prim(m, b.locals@[x as int].ty) is Some && (rd(c, m, at0(ls[x as int]), b.locals@[x as int].ty) matches Some(l) && nos(l)) { aelem(c, m, a) } else { None },
        ProjectionElem::ConstantIndex { offset, from_end, .. } => match (elem(m, a.ty), from_end, a.wide, arr_len(m, a.ty)) {
            (Some((e, z)), false, _, _) => Some(Ap { d: padd(reg_of(c, a.d.reg as nat), a.d, offset as nat * z), ty: e, var: None, wide: false }),
            (Some((e, z)), true, false, Some(n)) => if offset <= n { Some(Ap { d: padd(reg_of(c, a.d.reg as nat), a.d, (n - offset) as nat * z), ty: e, var: None, wide: false }) } else { None },
            _ => aelem(c, m, a),
        },
        ProjectionElem::Subslice { from, .. } => match elem(m, a.ty) { Some((_, z)) => Some(Ap { d: padd(reg_of(c, a.d.reg as nat), a.d, from as nat * z), ..a }), None => None },
        ProjectionElem::Downcast(k) => Some(Ap { var: Some(k as nat), ..a }),
        _ => None,
    }
}

pub open spec fn aprojs(c: Cert, m: MirCrate, b: Body, ls: Seq<usize>, base: Ap, ps: Seq<ProjectionElem>, n: nat) -> Option<Ap>
    decreases n,
{
    if n == 0 { Some(base) } else if n > ps.len() { None } else {
        match aprojs(c, m, b, ls, base, ps, (n - 1) as nat) { Some(a) => aproj(c, m, b, ls, a, ps[n - 1]), None => None }
    }
}

pub open spec fn aplace(c: Cert, m: MirCrate, b: Body, ls: Seq<usize>, p: Place) -> Option<Ap> {
    if p.local < ls.len() && p.local < b.locals@.len() {
        aprojs(c, m, b, ls, Ap { d: at0(ls[p.local as int]), ty: b.locals@[p.local as int].ty, var: None, wide: false }, p.projection@, p.projection@.len())
    } else { None }
}

// ------------------------------------------------------------------ operands

/// Constants are the program's: public, and what they point to is in the world.
pub open spec fn aop(c: Cert, m: MirCrate, b: Body, ls: Seq<usize>, x: Operand) -> Option<Cs> {
    match x {
        Operand::Copy(p) => match aplace(c, m, b, ls, p) { Some(a) => rd(c, m, a.d, a.ty), None => None },
        Operand::Move(p) => match aplace(c, m, b, ls, p) { Some(a) => rd(c, m, a.d, a.ty), None => None },
        Operand::Constant(o) => match szal(m, o.const_.ty) { Some((n, _)) => tc(m, o.const_.ty, fill(Cell::W, n), tfuel(m)), None => None },
        Operand::RuntimeChecks(_) => Some(fill(Cell::N, 1)),
        _ => None,
    }
}

pub open spec fn aops(c: Cert, m: MirCrate, b: Body, ls: Seq<usize>, xs: Seq<Operand>) -> Option<Seq<Cs>> {
    if forall|i: int| 0 <= i < xs.len() ==> aop(c, m, b, ls, #[trigger] xs[i]) is Some { Some(Seq::new(xs.len(), |i: int| aop(c, m, b, ls, xs[i])->Some_0)) } else { None }
}

// ------------------------------------------------------------------ rvalues

/// A number of `n` bytes, public or not.
pub open spec fn num(n: nat, p: bool) -> Cs { fill(if p { Cell::N } else { Cell::S }, n) }

/// Type `t` is a scalar of `n` bytes.
pub open spec fn num_len(m: MirCrate, t: Ty, n: nat) -> bool { prim(m, t) matches Some(it) && n == pbytes(it) }

/// The cells of a place's address.
pub open spec fn apw(a: Ap) -> Cs { if a.wide { pw(a.d) + fill(Cell::W, 8) } else { pw(a.d) } }

pub open spec fn abin(c: Cert, m: MirCrate, op: BinOp, l: Cs, r: Cs, dt: Ty, n: nat) -> Option<Cs> {
    if op is Offset {
        match (aptr(l), pointee(m, dt)) {
            (Some(d), Some(q)) => match szal(m, q) {
                Some((z, _)) => if n != 8 || !nos(r) { None } else if alnn(l) { Some(l) } else { Some(pw(pstep(reg_of(c, d.reg as nat), d, z, None))) },
                None => None,
            },
            _ => None,
        }
    } else if !(if op is Cmp { n == 1 } else { num_len(m, dt, n) }) { None }
    else if nos(l) && nos(r) { Some(num(n, true)) } else if is_div(op) || is_shift(op) && !nos(r) { None } else { Some(num(n, false)) }
}

pub open spec fn aun(m: MirCrate, op: UnOp, l: Cs, dt: Ty, n: nat) -> Option<Cs> {
    if op is PtrMetadata { if !nos(l) { None } else if l.len() == 16 && n == 8 && pubw(csub(l, 8, 8)) { Some(csub(l, 8, 8)) } else if l.len() == 8 && n == 0 { Some(seq![]) } else { None } }
    else if num_len(m, dt, n) { Some(num(n, nos(l))) } else { None }
}

pub open spec fn acast(m: MirCrate, ck: CastKind, l: Cs, to: Ty, n: nat) -> Option<Cs> {
    match ck {
        CastKind::IntToInt => if num_len(m, to, n) { Some(num(n, nos(l))) } else { None },
        CastKind::PtrToPtr => if !nos(l) { None } else if l.len() == n { Some(l) } else if l.len() == 16 && n == 8 && aptr(csub(l, 0, 8)) is Some { Some(csub(l, 0, 8)) } else { None },
        CastKind::PointerExposeAddress => if nos(l) && num_len(m, to, n) { Some(num(n, true)) } else { None },
        CastKind::Transmute => tc(m, to, l, tfuel(m)),
        CastKind::Subtype | CastKind::FnPtrToPtr => if nos(l) { Some(l) } else { None },
        CastKind::PointerCoercion(pc) => match pc {
            PointerCoercion::MutToConstPointer | PointerCoercion::ArrayToPointer | PointerCoercion::UnsafeFnPointer => if nos(l) { Some(l) } else { None },
            PointerCoercion::ReifyFnPointer(_) | PointerCoercion::ClosureFnPointer(_) => if nos(l) { Some(fill(Cell::W, 8)) } else { None },
            PointerCoercion::Unsize => if aptr(l) is Some { Some(l + fill(Cell::W, 8)) } else { None },
            _ => None,
        },
        _ => None,
    }
}

/// The first `j` of `ks` at offsets `os`, joined, on `n` bytes that hold nothing.
pub open spec fn abuild(os: Seq<Option<nat>>, ks: Seq<Cs>, n: nat, j: nat) -> Option<Cs>
    decreases j,
{
    if j == 0 { Some(fill(Cell::N, n)) } else if j > ks.len() || j > os.len() { None } else {
        match (abuild(os, ks, n, (j - 1) as nat), os[j - 1]) {
            (Some(a), Some(o)) => if o + ks[j - 1].len() <= n { Some(cput(a, o, ks[j - 1])) } else { None },
            _ => None,
        }
    }
}

pub open spec fn aagg(m: MirCrate, ak: AggregateKind, ks: Seq<Cs>, dt: Ty, n: nat) -> Option<Cs> {
    if ak is RawPtr { if ks.len() == 2 && aptr(ks[0]) is Some && ks[1].len() <= 8 && pubw(ks[1]) { Some(ks[0] + ks[1]) } else { None } }
    else if !tag_in(m, dt, n) { None }
    else { match agg_at(m, ak, ks.len(), dt) { Some(os) => mended(abuild(os, ks, n, ks.len())), None => None } }
}

pub open spec fn arep(l: Cs, n: nat) -> Option<Cs> {
    if l.len() == 0 { if n == 0 { Some(l) } else { None } } else if n % l.len() == 0 { Some(Seq::new(n, |i: int| l[i % l.len() as int])) } else { None }
}

/// The variant of what is at `d` is public.
pub open spec fn atag(c: Cert, m: MirCrate, d: Pd, t: Ty) -> bool {
    szal(m, t) matches Some((n, _)) ==> forall|s: int| #[trigger] pin(d, s) && roomy(reg_of(c, d.reg as nat), s, n) ==> tag_nos(m, t, cut(reg_of(c, d.reg as nat), s, n))
}

/// What `rv` gives a place of `n` bytes, before its length is checked.
pub open spec fn arv(c: Cert, m: MirCrate, b: Body, ls: Seq<usize>, rv: Rvalue, dt: Ty, n: nat) -> Option<Cs> {
    match rv {
        Rvalue::Use(x, _) => aop(c, m, b, ls, x),
        Rvalue::BinaryOp(op, x, y) => match (aop(c, m, b, ls, x), aop(c, m, b, ls, y)) { (Some(l), Some(r)) => abin(c, m, op, l, r, dt, n), _ => None },
        Rvalue::CheckedBinaryOp(_, x, y) => match (aop(c, m, b, ls, x), aop(c, m, b, ls, y)) { (Some(l), Some(r)) => Some(num(n, nos(l) && nos(r))), _ => None },
        Rvalue::UnaryOp(op, x) => match aop(c, m, b, ls, x) { Some(l) => aun(m, op, l, dt, n), None => None },
        Rvalue::Cast(ck, x, to) => match aop(c, m, b, ls, x) { Some(l) => acast(m, ck, l, to, n), None => None },
        Rvalue::Aggregate(ak, xs) => match aops(c, m, b, ls, xs@) { Some(ks) => aagg(m, ak, ks, dt, n), None => None },
        Rvalue::Repeat(x, _) => match aop(c, m, b, ls, x) { Some(l) => arep(l, n), None => None },
        Rvalue::Ref(_, _, p) => match aplace(c, m, b, ls, p) { Some(a) => Some(apw(a)), None => None },
        Rvalue::Reborrow(_, _, p) => match aplace(c, m, b, ls, p) { Some(a) => Some(apw(a)), None => None },
        Rvalue::AddressOf(_, p) => match aplace(c, m, b, ls, p) { Some(a) => Some(apw(a)), None => None },
        Rvalue::Len(p) => if aplace(c, m, b, ls, p) is Some && num_len(m, dt, n) { Some(num(n, true)) } else { None },
        Rvalue::Discriminant(p) => match aplace(c, m, b, ls, p) { Some(a) => if atag(c, m, a.d, a.ty) && num_len(m, dt, n) { Some(num(n, true)) } else { None }, None => None },
        Rvalue::CopyForDeref(p) => match aplace(c, m, b, ls, p) { Some(a) => rd(c, m, a.d, a.ty), None => None },
        _ => None,
    }
}

/// **The cells of `rv`** for a place of type `dt`.
pub open spec fn arval(c: Cert, m: MirCrate, b: Body, ls: Seq<usize>, rv: Rvalue, dt: Ty) -> Option<Cs> {
    match szal(m, dt) {
        Some((n, _)) => match arv(c, m, b, ls, rv, dt, n) { Some(k) => if k.len() == n { Some(k) } else { None }, None => None },
        None => None,
    }
}

} // verus!
