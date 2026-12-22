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

} // verus!
