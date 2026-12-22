//! Operands, for the proof of `sem_eff_agree`: types, bounds on pointers, and what the bytes of an operand hold.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{
    const_val, dec as vdec, dfuel, eval_op, eval_ops, eval_place, layout, op_ty, place_ty, places, pres_val, proj_step, proj_ty, read_place, rigid, root_val, tfuel, tys_along, ul_val,
};
#[allow(unused_imports)]
use crate::sem::PRes;
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_c::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_f::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_j::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_n::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[allow(unused_imports)]
use ctcore::sem::{Frame, Loc, Root, Val};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the type and the address of a place

/// The pointer and the metadata fit a word.
pub open spec fn small(pl: Pl) -> bool { pl.p.addr < cap(8) && (pl.meta matches Some(d) ==> d.addr < cap(8)) }

/// The bytes of a pointer are small numbers.
pub proof fn lemma_split_small(bs: Seq<AB>)
    ensures split_ptr(bs) matches Ok((p, d)) ==> p.addr < cap(8) && (d matches Some(c) ==> c.addr < cap(8)),
{
    lemma_dec(bs);
    lemma_dec(part(bs, 0, 8));
    lemma_dec(part(bs, 8, 8));
}

/// Moving a pointer keeps it in the address space.
pub proof fn lemma_shift_small(m: MirCrate, e: EEnv, mem: Mem, p: PV, d: int)
    requires mem_ok(m, e, mem), p.addr < cap(8),
    ensures shift(mem, p, d) matches Ok(q) ==> q.addr < cap(8),
{
    lemma_cap();
}

proof fn lemma_fld_small(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, i: nat, ft: Ty)
    requires mem_ok(m, e, mem), small(pl), fld_pl(m, mem, pl, i, ft) is Ok,
    ensures small(fld_pl(m, mem, pl, i, ft)->Ok_0),
{
    hide(mem_ok);
    hide(shift);
    let p1 = match pl.var { Some(k) => guard(mem, pl.p, pl.ty, k), None => pl.p };
    assert(p1.addr == pl.p.addr);
    let q = fld_pl(m, mem, pl, i, ft)->Ok_0;
    let fl = layout(m, ft)->Some_0;
    assert(exists|d: int| #[trigger] shift(mem, p1, d) == Ok::<PV, Er>(q.p));
    let d = choose|d: int| #[trigger] shift(mem, p1, d) == Ok::<PV, Er>(q.p);
    lemma_shift_small(m, e, mem, p1, d);
}

pub proof fn lemma_elem_small(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, i: nat)
    requires mem_ok(m, e, mem), small(pl), elem_pl(m, mem, pl, i) is Ok,
    ensures small(elem_pl(m, mem, pl, i)->Ok_0),
{
    lemma_shift_small(m, e, mem, pl.p, (i * elem(m, pl.ty)->Some_0.1) as int);
}

pub proof fn lemma_proj_small(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, pl: Pl, pe: ProjectionElem)
    requires mem_ok(m, e, mem), small(pl), proj(m, e, b, mem, f, pl, pe) is Ok,
    ensures small(proj(m, e, b, mem, f, pl, pe)->Ok_0),
{
    hide(mem_ok);
    hide(shift);
    hide(fld_pl);
    hide(elem_pl);
    hide(split_ptr);
    match pe {
        ProjectionElem::Deref => { lemma_split_small(get(m, e, mem, pl)->Ok_0.bs); },
        ProjectionElem::Field(i, ft) => { lemma_fld_small(m, e, mem, pl, i as nat, ft); },
        ProjectionElem::Index(x) => {
            let v = get(m, e, mem, loc_pl(b, mem, f, x as nat)->Ok_0)->Ok_0;
            lemma_elem_small(m, e, mem, pl, int_val(v.bs)->Ok_0 as nat);
        },
        ProjectionElem::ConstantIndex { offset, min_length, from_end } => {
            let n = pl_len(m, pl)->Ok_0;
            lemma_elem_small(m, e, mem, pl, if from_end { (n - offset) as nat } else { offset as nat });
        },
        ProjectionElem::Subslice { from, .. } => { lemma_shift_small(m, e, mem, pl.p, (from as nat * elem(m, pl.ty)->Some_0.1) as int); },
        _ => {},
    }
}

/// The type of a place is the one its projections name.
pub proof fn lemma_proj_ty(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, pl: Pl, pe: ProjectionElem)
    requires proj(m, e, b, mem, f, pl, pe) is Ok,
    ensures proj_ty(m, pl.ty, pe) matches Some(u) ==> proj(m, e, b, mem, f, pl, pe)->Ok_0.ty == u,
{
}

pub proof fn lemma_projs_ty(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, pl: Pl, ps: Seq<ProjectionElem>, n: nat)
    requires mem_ok(m, e, mem), small(pl), projs(m, e, b, mem, f, pl, ps, n) is Ok,
    ensures small(projs(m, e, b, mem, f, pl, ps, n)->Ok_0), tys_along(m, pl.ty, ps, n) matches Some(u) ==> projs(m, e, b, mem, f, pl, ps, n)->Ok_0.ty == u,
    decreases n,
{
    if n > 0 {
        lemma_projs_ty(m, e, b, mem, f, pl, ps, (n - 1) as nat);
        let q = projs(m, e, b, mem, f, pl, ps, (n - 1) as nat)->Ok_0;
        lemma_proj_small(m, e, b, mem, f, q, ps[n - 1]);
        lemma_proj_ty(m, e, b, mem, f, q, ps[n - 1]);
    }
}

pub proof fn lemma_place_ty(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, p: Place)
    requires mem_ok(m, e, mem), place(m, e, b, mem, f, p) is Ok,
    ensures small(place(m, e, b, mem, f, p)->Ok_0), place_ty(m, b, p) matches Some(u) ==> place(m, e, b, mem, f, p)->Ok_0.ty == u,
{
    lemma_cap();
    let base = loc_pl(b, mem, f, p.local as nat)->Ok_0;
    let o = mem.objs[f.locs[p.local as int] as int];
    assert(o.addr + o.size <= crate::sem_heap::HUSZ);
    lemma_projs_ty(m, e, b, mem, f, base, p.projection@, p.projection@.len());
}

// ------------------------------------------------------------------ operands

/// The facts the evaluation lemmas need.
pub open spec fn ctx(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat) -> bool {
    frel(m, e, mem, b, f, am, fr, lo) && lay_ok(m) && const_mem(m) && e.strict
}

/// `x` holds `v`, and is a pointer if its type is a reference.
pub open spec fn holds(m: MirCrate, mem: Mem, am: AMap, v: Val, x: EV) -> bool {
    (rigid(m, x.ty) is Some && rigid(m, x.ty)->Some_0 is Ref ==> split_ptr(x.bs) is Ok) && rep(m, mem, am, v, x.ty, x.bs, yes(x.bs.len())) && (szal(m, x.ty) matches Some((n, _)) && n == x.bs.len())
}

pub proof fn lemma_const(m: MirCrate, e: EEnv, mem: Mem, am: AMap, c: ConstOperand)
    requires mem_ok(m, e, mem), lay_ok(m), const_mem(m), const_val(m, c) is Some, const_ev(m, e, c) is Ok,
    ensures holds(m, mem, am, const_val(m, c)->Some_0.0, const_ev(m, e, c)->Ok_0), const_ev(m, e, c)->Ok_0.ty == c.const_.ty,
{
    let t = c.const_.ty;
    match c.const_.kind {
        ConstantKind::Allocated(a) => {
            let bs = alloc_bytes(m, e, a)->Ok_0;
            lemma_norm_len(m, t, bs, tfuel(m));
            lemma_vdec(m, e, mem, am, a, bs, t, 0, dfuel(m));
            lemma_part_all(bs);
            lemma_norm_rep(m, mem, am, const_val(m, c)->Some_0.0, t, bs, tfuel(m));
            if rigid(m, t) is Some && rigid(m, t)->Some_0 is Ref { lemma_norm_ref(m, t, bs, tfuel(m)); }
        },
        _ => { lemma_ul(m, mem, am, t, seq![], yes(0)); },
    }
}

/// A typed read of a place `sem` reads.
pub proof fn lemma_read_place(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, p: Place)
    requires
        ctx(m, e, mem, b, f, am, fr, lo), read_place(fr, p) is Some, place(m, e, b, mem, f, p) matches Ok(pl) && get(m, e, mem, pl) is Ok,
    ensures
        holds(m, mem, am, read_place(fr, p)->Some_0.0, get(m, e, mem, place(m, e, b, mem, f, p)->Ok_0)->Ok_0),
        place_ty(m, b, p) matches Some(u) ==> get(m, e, mem, place(m, e, b, mem, f, p)->Ok_0)->Ok_0.ty == u,
{
    let pl = place(m, e, b, mem, f, p)->Ok_0;
    lemma_place(m, e, mem, b, f, am, fr, lo, p);
    lemma_place_ty(m, e, b, mem, f, p);
    lemma_get(m, e, mem, b, f, am, fr, lo, eval_place(fr, p)->Some_0.0, pl);
    let (n, al) = szal(m, pl.ty)->Some_0;
    lemma_norm_len(m, pl.ty, load(true, mem, pl.p, n, al)->Ok_0, tfuel(m));
    if rigid(m, pl.ty) is Some && rigid(m, pl.ty)->Some_0 is Ref { lemma_norm_ref(m, pl.ty, load(true, mem, pl.p, n, al)->Ok_0, tfuel(m)); }
}

/// **An operand.**
pub proof fn lemma_oper(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, x: Operand)
    requires ctx(m, e, mem, b, f, am, fr, lo), eval_op(m, fr, x) is Some, oper(m, e, b, mem, f, x) is Ok,
    ensures
        holds(m, mem, am, eval_op(m, fr, x)->Some_0.0, oper(m, e, b, mem, f, x)->Ok_0),
        op_ty(m, b, x) matches Some(u) ==> oper(m, e, b, mem, f, x)->Ok_0.ty == u,
{
    match x {
        Operand::Copy(p) => { lemma_read_place(m, e, mem, b, f, am, fr, lo, p); },
        Operand::Move(p) => { lemma_read_place(m, e, mem, b, f, am, fr, lo, p); },
        Operand::Constant(c) => { lemma_const(m, e, mem, am, c); },
        _ => {},
    }
}

pub proof fn lemma_opers(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, xs: Seq<Operand>, n: nat)
    requires ctx(m, e, mem, b, f, am, fr, lo), eval_ops(m, fr, xs, n) is Some, opers(m, e, b, mem, f, xs, n) is Ok,
    ensures
        n <= xs.len(), eval_ops(m, fr, xs, n)->Some_0.0.len() == n, opers(m, e, b, mem, f, xs, n)->Ok_0.len() == n,
        forall|i: int| 0 <= i < n ==> holds(m, mem, am, eval_ops(m, fr, xs, n)->Some_0.0[i], #[trigger] opers(m, e, b, mem, f, xs, n)->Ok_0[i])
            && (op_ty(m, b, xs[i]) matches Some(u) ==> opers(m, e, b, mem, f, xs, n)->Ok_0[i].ty == u),
    decreases n,
{
    if n > 0 {
        lemma_opers(m, e, mem, b, f, am, fr, lo, xs, (n - 1) as nat);
        lemma_oper(m, e, mem, b, f, am, fr, lo, xs[n - 1]);
        let p = opers(m, e, b, mem, f, xs, (n - 1) as nat)->Ok_0;
        let vs = opers(m, e, b, mem, f, xs, n)->Ok_0;
        assert forall|i: int| 0 <= i < n implies holds(m, mem, am, eval_ops(m, fr, xs, n)->Some_0.0[i], #[trigger] vs[i])
            && (op_ty(m, b, xs[i]) matches Some(u) ==> vs[i].ty == u) by { if i < n - 1 { assert(vs[i] == p[i]); } }
    }
}

} // verus!
