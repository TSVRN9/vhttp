//! **The projections that read no memory, on terms** (docs/x86/bytes.md §2): `sem_eff_ev::proj` of a field, a constant index, a subslice and a downcast. Each function gives the place
//! that the projection leads to, or refuses; what it gives holds of every place that the term describes (`plain`), also that no error of MIR's is `Unsup`.
#[cfg(verus_keep_ghost)]
use crate::ef_frame::{firm, hale};
use crate::ef_place::{element, field, moved};
#[cfg(verus_keep_ghost)]
use crate::ef_place::sized;
#[cfg(verus_keep_ghost)]
use crate::ef_rvp::pl_fits;
use crate::ef_state::SPl;
#[cfg(verus_keep_ghost)]
use crate::ef_state::{pl_in, pl_ok};
use crate::ef_val::PK;
#[cfg(verus_keep_ghost)]
use crate::ef_val::{pk_ok, Vw};
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::mir::{Body, MirCrate, ProjectionElem};
use ctmir::mir::{AdtKind, FieldsShape, RigidTy, Ty, VariantsShape};
#[cfg(verus_keep_ghost)]
use ctmir::sem::layout;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{shift, EEnv, EFr, Er, Mem, Pl, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{elem_pl, fld_pl, one_var, pl_len, proj};
use ctmir::sem_eff_xe::x_is_union;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_arr_len, x_elem, x_fld_tys, x_is_enum, x_layout, x_rigid, x_row, x_szal, x_unsz, Cx as Dump};
use vstd::prelude::*;

verus! {

/// The place is `s`; with `num`, its metadata is a number, so the machine's word is MIR's.
pub open spec fn here(v: Vw, ns: Seq<Node>, q: Rho, s: SPl, num: bool, pl: Pl) -> bool { pl_ok(v, ns, q, s, pl) && pl_fits(pl) && (num ==> (pl.meta matches Some(d) ==> d.prov is None)) }

/// From a place `s0`, the projection `pe` leads to `s1` or is undefined.
#[verifier::opaque]
pub open spec fn plain(m: MirCrate, pe: ProjectionElem, n0: Seq<Node>, s0: SPl, k0: bool, n1: Seq<Node>, s1: SPl, k1: bool) -> bool {
    forall|v: Vw, q: Rho, pl: Pl, e: EEnv, b: Body, fr: EFr| #![trigger here(v, n0, q, s0, k0, pl), proj(m, e, b, v.mem, fr, pl, pe)]
        here(v, n0, q, s0, k0, pl) && sized(v) && firm(v.mem) && !e.strict ==> goes_to(v, n1, q, s1, k1, proj(m, e, b, v.mem, fr, pl, pe))
}

pub open spec fn goes_to(v: Vw, ns: Seq<Node>, q: Rho, s: SPl, k: bool, r: Result<Pl, Er>) -> bool { match r { Ok(x) => here(v, ns, q, s, k, x), Err(r) => r is Ub } }

/// Those that read nothing.
pub open spec fn reads_none(pe: ProjectionElem) -> bool { !(pe is Deref) && !(pe is Index) }

pub proof fn lemma_any_env(m: MirCrate, e: EEnv, u: EEnv, b: Body, mem: Mem, fr: EFr, pl: Pl, pe: ProjectionElem)
    requires reads_none(pe), !e.strict, !u.strict,
    ensures proj(m, e, b, mem, fr, pl, pe) == proj(m, u, b, mem, fr, pl, pe),
{
}

/// A shifted address is still one of 64 bits.
pub proof fn lemma_shift_fits(mem: Mem, p: PV, d: int)
    requires firm(mem), p.addr <= u64::MAX,
    ensures match shift(mem, p, d) { Ok(r) => r.addr <= u64::MAX, Err(r) => r is Ub },
{
    reveal(firm);
    if let Some(ctmir::sem_eff::Prov::Obj { id, .. }) = p.prov { if id < mem.objs.len() { assert(hale(mem.objs[id as int])); } }
}

fn x_one_var(c: &Dump, t: Ty) -> (r: bool)
    requires cx_ok(*c),
    ensures r == one_var(*c.m, t),
{
    match x_rigid(c, t) {
        Some(RigidTy::Adt(_, _)) => match x_row(c, t) { Some(a) => matches!(a.kind, AdtKind::Struct), None => false },
        Some(_) => true,
        None => false,
    }
}

/// Whether field `i` of type `ft` has a meaning in a place of type `s.ty`, for what `ef_place::field` does not ask.
fn field_means(c: &Dump, s: &SPl, i: usize, ft: Ty) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> forall|mem: Mem, pl: Pl| pl.ty == s.ty && crate::ef_state::opt_nat(s.var, pl.var) && (s.meta is Some <==> pl.meta is Some) ==> !(#[trigger] fld_pl(*c.m, mem, pl, i as nat, ft) matches Err(r) && !(r is Ub)),
        r ==> (layout(*c.m, ft) matches Some(l) && !ctmir::sem_eff_ty::unsz_lay(l)),
{
    let (Some(l), Some(fl)) = (x_layout(c, s.ty), x_layout(c, ft)) else { return false; };
    if x_unsz(fl) || fl.abi_align > l.abi_align { return false; }
    if s.meta.is_none() && x_szal(c, s.ty).is_none() { return false; }
    let off = match s.var {
        Some(k) => match ctmir::sem_eff_xt::x_var_offs(l, k) { Some(os) => ctmir::sem_eff_xt::x_off_at(os, i), None => None },
        None => match &l.fields {
            FieldsShape::Union(_) => if x_is_union(c, s.ty) { Some(0) } else { None },
            FieldsShape::Arbitrary { .. } => if x_one_var(c, s.ty) && matches!(l.variants, VariantsShape::Single { .. }) {
                match ctmir::sem_eff_xt::x_var_offs(l, 0) { Some(os) => ctmir::sem_eff_xt::x_off_at(os, i), None => None }
            } else { None },
            _ => None,
        },
    };
    if off.is_none() { return false; }
    match x_fld_tys(c, s.ty, match s.var { Some(k) => k, None => 0 }) { Some(ts) => i < ts.len() && ts[i] == ft, None => false }
}

/// **Field `i`, of type `ft`.** Refused: a field of an unsized type.
pub fn go_field(a: &mut Arena, c: &Dump, s: SPl, Ghost(k): Ghost<bool>, i: usize, ft: Ty) -> (r: Option<SPl>)
    requires old(a).wf(), cx_ok(*c), pl_in(old(a).ns@, s),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(z) ==> pl_in(final(a).ns@, z) && plain(*c.m, ProjectionElem::Field(i, ft), old(a).ns@, s, k, final(a).ns@, z, true),
{
    hide(pk_ok);
    hide(sized);
    hide(fld_pl);
    if !field_means(c, &s, i, ft) { return None; }
    let ghost a0 = *a;
    let z = field(a, c, s, i, ft)?;
    proof {
        reveal(plain);
        assert forall|v: Vw, q: Rho, pl: Pl, e: EEnv, b: Body, fr: EFr| #![trigger here(v, a0.ns@, q, s, k, pl), proj(*c.m, e, b, v.mem, fr, pl, ProjectionElem::Field(i, ft))]
            here(v, a0.ns@, q, s, k, pl) && sized(v) && firm(v.mem) && !e.strict implies goes_to(v, a.ns@, q, z, true, proj(*c.m, e, b, v.mem, fr, pl, ProjectionElem::Field(i, ft))) by {
            assert(pl_ok(v, a0.ns@, q, s, pl));
            assert(proj(*c.m, e, b, v.mem, fr, pl, ProjectionElem::Field(i, ft)) == fld_pl(*c.m, v.mem, pl, i as nat, ft));
            lemma_fld_fits(*c.m, v.mem, pl, i as nat, ft);
        }
    }
    Some(z)
}

proof fn lemma_fld_fits(m: MirCrate, mem: Mem, pl: Pl, i: nat, ft: Ty)
    requires firm(mem), pl_fits(pl),
    ensures fld_pl(m, mem, pl, i, ft) matches Ok(x) ==> x.p.addr <= u64::MAX && (layout(m, ft) matches Some(l) && (!ctmir::sem_eff_ty::unsz_lay(l) ==> x.meta is None)),
{
    hide(ctmir::sem_eff_ev::dsz);
    assert forall|p: PV, d: int| p.addr <= u64::MAX implies (#[trigger] shift(mem, p, d) matches Ok(r) ==> r.addr <= u64::MAX) by { lemma_shift_fits(mem, p, d); }
}

/// The machine's word for the length of an array or slice: a number, where the metadata is one.
fn length(a: &mut Arena, c: &Dump, s: &SPl, k: bool) -> (r: Option<usize>)
    requires old(a).wf(), cx_ok(*c), pl_in(old(a).ns@, *s),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && forall|v: Vw, q: Rho, pl: Pl| #[trigger] here(v, old(a).ns@, q, *s, k, pl) ==> pl_len(*c.m, pl) == Ok::<nat, Er>(val(final(a).ns@, q, t) as nat),
{
    match s.meta {
        Some(PK::Word(t)) => { proof { lemma_ext_refl(*a); } if k { Some(t) } else { None } },
        Some(_) => None,
        None => { let n = x_arr_len(c, s.ty)?; Some(konst(a, n)) },
    }
}

pub proof fn lemma_pl_in(a: Arena, b: Arena, s: SPl)
    requires ext(a, b), pl_in(a.ns@, s),
    ensures pl_in(b.ns@, s),
{
}

proof fn lemma_ext_refl(a: Arena)
    ensures ext(a, a),
{
}

/// Element `i` (a term), where the place has elements: `elem_pl`.
pub fn go_elem(a: &mut Arena, c: &Dump, s: SPl, k: bool, i: usize) -> (r: Option<SPl>)
    requires old(a).wf(), cx_ok(*c), pl_in(old(a).ns@, s), old(a).has(i),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> pl_in(final(a).ns@, z) && forall|v: Vw, q: Rho, pl: Pl| #[trigger] here(v, old(a).ns@, q, s, k, pl) && sized(v) && firm(v.mem)
            ==> goes_to(v, final(a).ns@, q, z, true, elem_pl(*c.m, v.mem, pl, val(old(a).ns@, q, i) as nat)),
{
    hide(pk_ok);
    hide(sized);
    if s.meta.is_none() && (x_szal(c, s.ty).is_none() || x_arr_len(c, s.ty).is_none()) { return None; }
    if x_elem(c, s.ty).is_none() { return None; }
    let ghost a0 = *a;
    let z = element(a, c, s, i)?;
    proof {
        assert forall|v: Vw, q: Rho, pl: Pl| #[trigger] here(v, a0.ns@, q, s, k, pl) && sized(v) && firm(v.mem)
            implies goes_to(v, a.ns@, q, z, true, elem_pl(*c.m, v.mem, pl, val(a0.ns@, q, i) as nat)) by {
            assert(pl_ok(v, a0.ns@, q, s, pl));
            let (e, n) = ctmir::sem_eff_ty::elem(*c.m, pl.ty)->Some_0;
            lemma_shift_fits(v.mem, pl.p, (val(a0.ns@, q, i) as nat * n) as int);
        }
    }
    Some(z)
}

/// **A constant index**, from the start or the end.
pub fn go_const(a: &mut Arena, c: &Dump, s: SPl, k: bool, offset: u64, min: u64, from_end: bool) -> (r: Option<SPl>)
    requires old(a).wf(), cx_ok(*c), pl_in(old(a).ns@, s),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> pl_in(final(a).ns@, z) && plain(*c.m, ProjectionElem::ConstantIndex { offset, min_length: min, from_end }, old(a).ns@, s, k, final(a).ns@, z, true),
{
    hide(pk_ok);
    hide(sized);
    hide(elem_pl);
    let ghost a0 = *a;
    let o = konst(a, offset);
    let ghost a1 = *a;
    let n = length(a, c, &s, k)?;
    let ghost a2 = *a;
    let i = if from_end { bin(a, Op::Sub, n, o, 8) } else { o };
    let ghost a3 = *a;
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext(a2, a3);
        lemma_ext(a1, a2);
        lemma_ext_trans(a0, a2, a3);
        lemma_pl_in(a0, a3, s);
    }
    let z = go_elem(a, c, s, k, i)?;
    proof {
        lemma_ext_trans(a0, a3, *a);
        reveal(plain);
        let pe = ProjectionElem::ConstantIndex { offset, min_length: min, from_end };
        assert forall|v: Vw, q: Rho, pl: Pl, e: EEnv, b: Body, fr: EFr| #![trigger here(v, a0.ns@, q, s, k, pl), proj(*c.m, e, b, v.mem, fr, pl, pe)]
            here(v, a0.ns@, q, s, k, pl) && sized(v) && firm(v.mem) && !e.strict implies goes_to(v, a.ns@, q, z, true, proj(*c.m, e, b, v.mem, fr, pl, pe)) by {
            lemma_here_ext(a0, a1, v, q, s, k, pl);
            lemma_here_ext(a0, a3, v, q, s, k, pl);
            let l = val(a2.ns@, q, n) as nat;
            assert(pl_len(*c.m, pl) == Ok::<nat, Er>(l));
            if !(l < min || (from_end && !(1 <= offset <= l))) {
                assert(val(a3.ns@, q, i) as nat == if from_end { (l - offset) as nat } else { offset as nat });
            }
        }
    }
    Some(z)
}

/// The same place in a larger arena.
pub proof fn lemma_here_ext(a: Arena, b: Arena, v: Vw, q: Rho, s: SPl, k: bool, pl: Pl)
    requires ext(a, b), pl_in(a.ns@, s),
    ensures here(v, b.ns@, q, s, k, pl) == here(v, a.ns@, q, s, k, pl),
{
    crate::ef_assign::lemma_pl_same(a, b, v, q, s, pl);
}

proof fn lemma_part_at(
    m: MirCrate, v: Vw, q: Rho, ns: Seq<Node>, s: SPl, r: SPl, u: usize, p: PK, pl: Pl, e: EEnv, b: Body, fr: EFr, from: u64, to: u64, from_end: bool, z: usize, o: int,
)
    requires
        r == (SPl { p, meta: Some(PK::Word(u)), ..s }), s.ty == pl.ty, crate::ef_state::opt_nat(s.var, pl.var), pl_fits(pl), firm(v.mem), ctmir::sem_eff_ty::elem(m, pl.ty) matches Some((_, y)) && y == z,
        o == from as int * z as int, o >= 0, pl.meta matches Some(d) && ({ let hi = if from_end { d.addr - to } else { to as int }; from <= hi <= d.addr ==> val(ns, q, u) == hi - from }),
        shift(v.mem, pl.p, o) is Ok ==> pk_ok(v, ns, q, p, shift(v.mem, pl.p, o)->Ok_0),
    ensures goes_to(v, ns, q, r, true, proj(m, e, b, v.mem, fr, pl, ProjectionElem::Subslice { from, to, from_end })),
{
    lemma_shift_fits(v.mem, pl.p, o);
    let l = pl.meta->Some_0;
    let hi = if from_end { l.addr - to } else { to as int };
    assert((from as nat * z as nat) as int == o);
    if from <= hi <= l.addr { assert(pk_ok(v, ns, q, PK::Word(u), ctmir::sem_eff::word((hi - from) as nat))); }
}

/// **A part of a slice.** Refused: a length that may be no number.
pub fn go_part(a: &mut Arena, c: &Dump, s: SPl, k: bool, from: u64, to: u64, from_end: bool) -> (r: Option<SPl>)
    requires old(a).wf(), cx_ok(*c), pl_in(old(a).ns@, s),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> pl_in(final(a).ns@, z) && plain(*c.m, ProjectionElem::Subslice { from, to, from_end }, old(a).ns@, s, k, final(a).ns@, z, true),
{
    hide(pk_ok);
    hide(sized);
    let (_, z) = x_elem(c, s.ty)?;
    let n = match s.meta { Some(PK::Word(t)) => t, _ => return None };
    if !k || (!from_end && from > to) || (from_end && to > u64::MAX - from) { return None; }
    let ghost a0 = *a;
    assert(0 <= from as int * z as int <= u64::MAX as int * u64::MAX as int) by (nonlinear_arith) requires from <= u64::MAX, z <= u64::MAX;
    let d = ((from as u128 * z as u128) % 0x1_0000_0000_0000_0000) as u64;
    let ghost o = from as int * z as int;
    assert(d == wrap(o));
    let w = konst(a, d);
    let ghost aw = *a;
    let x = konst(a, if from_end { from + to } else { to - from });
    let ghost ax = *a;
    let u = if from_end { bin(a, Op::Sub, n, x, 8) } else { x };
    let ghost a1 = *a;
    proof {
        lemma_ext(aw, ax);
        lemma_ext(ax, a1);
        lemma_ext(a0, a1);
        lemma_ext(a0, ax);
        lemma_pl_in(a0, a1, s);
        assert forall|q: Rho| #[trigger] val(a1.ns@, q, w) == d by { assert(val(aw.ns@, q, w) == d); }
        assert forall|q: Rho| #[trigger] val(a1.ns@, q, u) == if from_end { wrap(val(a0.ns@, q, n) - (from + to)) } else { (to - from) as u64 } by { assert(val(ax.ns@, q, x) == if from_end { from + to } else { to - from }); }
    }
    let p = moved(a, s.p, w);
    let r = SPl { p, meta: Some(PK::Word(u)), ..s };
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_ext(a1, *a);
        reveal(plain);
        let pe = ProjectionElem::Subslice { from, to, from_end };
        assert forall|v: Vw, q: Rho, pl: Pl, e: EEnv, b: Body, fr: EFr| #![trigger here(v, a0.ns@, q, s, k, pl), proj(*c.m, e, b, v.mem, fr, pl, pe)]
            here(v, a0.ns@, q, s, k, pl) && sized(v) && firm(v.mem) && !e.strict implies goes_to(v, a.ns@, q, r, true, proj(*c.m, e, b, v.mem, fr, pl, pe)) by {
            lemma_here_ext(a0, a1, v, q, s, k, pl);
            let l = pl.meta->Some_0;
            assert(l.addr == val(a0.ns@, q, n)) by { reveal(pk_ok); }
            assert(val(a1.ns@, q, w) == wrap(o));
            assert(pk_ok(v, a1.ns@, q, s.p, pl.p));
            let hi = if from_end { l.addr - to } else { to as int };
            if from <= hi <= l.addr { assert(val(a.ns@, q, u) == hi - from); }
            let ff = o as nat;
            assert(shift(v.mem, pl.p, ff as int) is Ok ==> pk_ok(v, a.ns@, q, p, shift(v.mem, pl.p, ff as int)->Ok_0));
            lemma_part_at(*c.m, v, q, a.ns@, s, r, u, p, pl, e, b, fr, from, to, from_end, z, o);
        }
    }
    Some(r)
}

/// **Into variant `x` of an enum**: the place stays.
pub fn go_down(c: &Dump, s: SPl, k: bool, x: usize, Ghost(ns): Ghost<Seq<Node>>) -> (r: Option<SPl>)
    requires cx_ok(*c), pl_in(ns, s),
    ensures r matches Some(z) ==> pl_in(ns, z) && plain(*c.m, ProjectionElem::Downcast(x), ns, s, k, ns, z, k),
{
    if s.var.is_some() || !x_is_enum(c, s.ty) { return None; }
    proof { reveal(plain); }
    Some(SPl { var: Some(x), ..s })
}

} // verus!
