//! References, lengths and discriminants, and every rvalue, for the proof of `sem_eff_agree`.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{
    adt_row, bin_ok, const_usize, core_bin, eval_op, eval_ops, eval_place, eval_rv, in_range, int_ty, layout, load as vload, offs_of, op_ty, path_ok, place_ok, place_ty, pres_val, proj_ok, proj_ty,
    read_place, rigid, root_val, rv_agg, rv_bin, rv_cast, rv_checked, rv_discr, rv_ok, rv_ref, rv_un, strip_pat, tfuel, tys_along, unit_like,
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
use crate::sem_eff_agree_e::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_f::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_i::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_j::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_n::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_o::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_p::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_r::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{binop, cast, ival, signed, unop};
#[allow(unused_imports)]
use ctcore::sem::{Frame, Loc, Val};
#[allow(unused_imports)]
use ctcore::syntax::{BinOp as COp, IntTy as CTy, UnOp as CUn};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ making references

pub open spec fn wd(d: Option<PV>) -> Option<nat> { match d { Some(c) => Some(c.addr), None => None } }

/// The bytes of a pointer.
pub open spec fn ptr_bs(p: PV, d: Option<PV>) -> Seq<AB> { match d { Some(c) => enc_pv(p) + enc_pv(c), None => enc_pv(p) } }

/// **A shared reference to memory that holds `v`, holds `Shr(v)`.**
pub proof fn lemma_mk_shr(m: MirCrate, mem: Mem, am: AMap, v: Val, dt: Ty, q: Ty, p: PV, d: Option<PV>)
    requires
        snap(m, mem, am, v, q, p, d, None), p.addr < cap(8), d matches Some(c) ==> c.addr < cap(8), rigid(m, dt) matches Some(RigidTy::Ref(_, q1, Mutability::Not)) && q1 == q,
        sized_mem(mem),
    ensures rep(m, mem, am, Val::Shr(Box::new(v)), dt, ptr_bs(p, d), yes(ptr_bs(p, d).len())),
{
    let bs = ptr_bs(p, d);
    lemma_split(p, d);
    if let Some(n) = rg_size(m, q, wd(d)) {
        if n == 0 {
            assert(part(seq![], 0, 0) =~= seq![]);
            assert(wpart(seq![], 0, 0) =~= seq![]);
        } else {
            let id = p.prov->Some_0->Obj_id;
            let t0 = p.prov->Some_0->Obj_since->Some_0;
            let off = (p.addr - mem.objs[id as int].addr) as nat;
            if off + n <= mem.objs[id as int].size { assert(wpart(omask(mem, id, t0), off, n) =~= mask(mem, id, off, n, t0)); }
        }
    }
}

/// What a location holds, as a shared reference made now shows it.
pub proof fn lemma_snap_at(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, l: Loc, pl: Pl)
    requires ctx(m, e, mem, b, f, am, fr, lo), prel(m, mem, am, PRes::At(l), pl), pl.var is None, gd_ok(m, mem, pl.p),
    ensures
        ({
            let id = pl.p.prov->Some_0->Obj_id;
            vload(fr, l) is Some && snap(m, mem, am, vload(fr, l)->Some_0, pl.ty, PV { addr: pl.p.addr, prov: Some(Prov::Obj { id, since: Some(mem.log.len()), gd: seq![] }) }, pl.meta, None)
        }),
{
    let r = loc_at(m, am, l)->Some_0;
    lemma_loc_val(m, e, mem, b, f, am, fr, lo, l);
    let v = vload(fr, l)->Some_0;
    let bs = mem.objs[r.id as int].bytes;
    let w = omask(mem, r.id, mem.log.len());
    assert(w =~= yes(bs.len()));
    let q = pl.ty;
    if arr_len(m, r.ty) is Some { assert(rigid(m, r.ty) is Some && layout(m, r.ty) is Some); assert(arr_ok(m, r.ty)); }
    if let Some(n) = rg_size(m, q, wd(pl.meta)) {
        assert(rg_size(m, r.ty, r.len) == Some(n));
        if r.ty != q { lemma_arr_slice(m, mem, am, v, r.ty, q, part(bs, r.off, n), wpart(w, r.off, n)); }
        if n == 0 {
            assert(part(bs, r.off, 0) =~= seq![]);
            assert(wpart(w, r.off, 0) =~= seq![]);
            assert(part(seq![], 0, 0) =~= seq![]);
            assert(wpart(seq![], 0, 0) =~= seq![]);
        }
    } else if r.len is None && arr_len(m, r.ty) is Some { assert(false); }
}

pub proof fn lemma_ref_shr(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, q: PRes, pl: Pl, dt: Ty)
    requires
        ctx(m, e, mem, b, f, am, fr, lo), prel(m, mem, am, q, pl), pl.var is None, small(pl), pres_val(fr, q) is Some, frozen(m, pl.ty, tfuel(m)), rref(m, e, mem, pl, true, dt) is Ok,
    ensures ({ let bs = rref(m, e, mem, pl, true, dt)->Ok_0; rep(m, mem, am, Val::Shr(Box::new(pres_val(fr, q)->Some_0)), dt, bs, yes(bs.len())) }),
{
    lemma_frel_ok(m, e, mem, b, f, am, fr, lo);
    let v = pres_val(fr, q)->Some_0;
    let p = match pl.p.prov {
        Some(Prov::Obj { id, since: None, .. }) => PV { addr: pl.p.addr, prov: Some(Prov::Obj { id, since: Some(mem.log.len()), gd: seq![] }) },
        _ => pl.p,
    };
    match q {
        PRes::At(l) => { lemma_snap_at(m, e, mem, b, f, am, fr, lo, l, pl); },
        PRes::Snap(_) => {},
    }
    lemma_mk_shr(m, mem, am, v, dt, pl.ty, p, pl.meta);
}

pub proof fn lemma_ref_mut(m: MirCrate, e: EEnv, mem: Mem, am: AMap, l: Loc, pl: Pl, dt: Ty)
    requires e.strict, prel(m, mem, am, PRes::At(l), pl), pl.var is None, small(pl), rref(m, e, mem, pl, false, dt) is Ok,
    ensures ({ let bs = rref(m, e, mem, pl, false, dt)->Ok_0; rep(m, mem, am, Val::Mut(l), dt, bs, yes(bs.len())) }),
{
    lemma_split(pl.p, pl.meta);
}

/// `&[T; n]` as `&[T]`.
pub proof fn lemma_unsize(m: MirCrate, e: EEnv, mem: Mem, am: AMap, x: EV, v: Val, to: Ty)
    requires
        lay_ok(m), sized_mem(mem), holds(m, mem, am, v, x), same_mut(m, x.ty, to), rcast(m, e, CastKind::PointerCoercion(PointerCoercion::Unsize), x, to) is Ok,
        rigid(m, x.ty) matches Some(RigidTy::Ref(_, p, _)) && rigid(m, p) is Some && rigid(m, p)->Some_0 is Array,
        rigid(m, to) matches Some(RigidTy::Ref(_, q, _)) && rigid(m, q) is Some && rigid(m, q)->Some_0 is Slice,
        v is Unit || v is Shr || v is Mut,
    ensures ({ let bs = rcast(m, e, CastKind::PointerCoercion(PointerCoercion::Unsize), x, to)->Ok_0; rep(m, mem, am, v, to, bs, yes(bs.len())) }),
{
    let (p, q) = (rigid(m, x.ty)->Some_0->Ref_1, rigid(m, to)->Some_0->Ref_1);
    assert(inner_ptr(m, x.ty, tfuel(m)) == Some(p) && inner_ptr(m, to, tfuel(m)) == Some(q));
    let n = arr_len(m, p)->Some_0;
    assert(arr_ok(m, p));
    lemma_cap();
    let bs = x.bs + enc_pv(word(n));
    lemma_enc_pv(word(n));
    lemma_yes(bs.len(), 0, 0);
    lemma_yes(x.bs.len(), 0, 0);
    assert(part(bs, 0, 8) =~= x.bs);
    assert(part(bs, 8, 8) =~= enc_pv(word(n)));
    if split_ptr(bs) is Ok {
        assert(split_ptr(x.bs) == Ok::<(PV, Option<PV>), Er>((split_ptr(bs)->Ok_0.0, None)));
        let a = split_ptr(bs)->Ok_0.0;
        if let Val::Shr(y) = v {
            let z = rg_size(m, p, None)->Some_0;
            assert(rg_size(m, q, Some(n)) == Some(z));
            if z == 0 { lemma_arr_slice(m, mem, am, *y, p, q, seq![], seq![]); } else {
                let id = a.prov->Some_0->Obj_id;
                let t0 = a.prov->Some_0->Obj_since->Some_0;
                let off = (a.addr - mem.objs[id as int].addr) as nat;
                if mem.objs[id as int].addr <= a.addr && off + z <= mem.objs[id as int].size {
                    lemma_arr_slice(m, mem, am, *y, p, q, part(mem.objs[id as int].bytes, off, z), mask(mem, id, off, z, t0));
                }
            }
        }
    }
}

// ------------------------------------------------------------------ lengths and discriminants

/// The length of a place, checked or not.
pub proof fn lemma_len0(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, p: Place)
    requires
        ctx(m, e, mem, b, f, am, fr, lo), read_place(fr, p) matches Some((v, _)) && v is Arr, place(m, e, b, mem, f, p) matches Ok(pl) && pl_len(m, pl) is Ok,
    ensures read_place(fr, p)->Some_0.0->Arr_0.len() == pl_len(m, place(m, e, b, mem, f, p)->Ok_0)->Ok_0,
{
    let pl = place(m, e, b, mem, f, p)->Ok_0;
    let q = eval_place(fr, p)->Some_0.0;
    lemma_place(m, e, mem, b, f, am, fr, lo, p);
    let n = p.projection@.len();
    if pl.meta is None { assert(rigid(m, pl.ty) is Some && layout(m, pl.ty) is Some); assert(arr_ok(m, pl.ty)); }
    if n > 0 {
        lemma_projs(m, e, mem, b, f, am, fr, lo, PRes::At(Loc { root: ctcore::sem::Root::Local(p.local as nat), path: seq![] }), loc_pl(b, mem, f, p.local as nat)->Ok_0, p.projection@, n);
        lemma_len(m, e, mem, b, f, am, fr, lo, q, pl);
    } else {
        let r = ctcore::sem::Root::Local(p.local as nat);
        assert(root_at(am, r) is Some);
        assert(cell(m, mem, am, root_val(fr, r)->Some_0, root_at(am, r)->Some_0));
        assert(q == PRes::At(Loc { root: r, path: seq![] }));
        assert(rigid(m, pl.ty) is Some && layout(m, pl.ty) is Some);
        assert(arr_ok(m, pl.ty));
    }
}

pub proof fn lemma_meta(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, x: EV, v: Val, dt: Ty)
    requires
        ctx(m, e, mem, b, f, am, fr, lo), holds(m, mem, am, v, x), rigid(m, x.ty) matches Some(RigidTy::Ref(_, p, _)) && rigid(m, p) is Some && rigid(m, p)->Some_0 is Slice,
        runary(m, UnOp::PtrMetadata, x, dt) is Ok, split_ptr(x.bs) matches Ok((p, _)) ==> gd_ok(m, mem, p),
        v is Shr && *(v->Shr_0) is Arr || v is Mut && vload(fr, v->Mut_0) is Some && vload(fr, v->Mut_0)->Some_0 is Arr,
    ensures
        ({
            let vs = if v is Shr { (*(v->Shr_0))->Arr_0 } else { vload(fr, v->Mut_0)->Some_0->Arr_0 };
            let bs = runary(m, UnOp::PtrMetadata, x, dt)->Ok_0;
            rep(m, mem, am, Val::Int(vs.len() as u128), dt, bs, yes(bs.len()))
        }),
{
    let q = rigid(m, x.ty)->Some_0->Ref_1;
    let bs = part(x.bs, 8, 8);
    lemma_yes(x.bs.len(), 0, 0);
    lemma_cap();
    lemma_dec(bs);
    lemma_dec(part(x.bs, 0, 8));
    if dec(bs) is Some {
        let (p, d) = split_ptr(x.bs)->Ok_0;
        assert(d->Some_0.addr == dec(bs)->Some_0);
        if let Val::Mut(l) = v {
            let pl = Pl { p, meta: d, ty: q, var: None, bad: false };
            lemma_len(m, e, mem, b, f, am, fr, lo, PRes::At(l), pl);
        }
    }
}

pub proof fn lemma_discr(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, p: Place, dt: Ty)
    requires ctx(m, e, mem, b, f, am, fr, lo), rv_discr(m, b, fr, p) is Some, place(m, e, b, mem, f, p) matches Ok(pl) && rdiscr(m, e, mem, pl, dt) is Ok,
    ensures ({ let bs = rdiscr(m, e, mem, place(m, e, b, mem, f, p)->Ok_0, dt)->Ok_0; rep(m, mem, am, rv_discr(m, b, fr, p)->Some_0.0, dt, bs, yes(bs.len())) }),
{
    hide(frel); hide(lay_ok); hide(prel); hide(place); hide(eval_place); hide(pres_val); hide(load); hide(gd_ok); hide(active); hide(rep);
    let pl = place(m, e, b, mem, f, p)->Ok_0;
    let q = eval_place(fr, p)->Some_0.0;
    lemma_place(m, e, mem, b, f, am, fr, lo, p);
    assert(mem_ok(m, e, mem)) by { reveal(frel); }
    lemma_place_ty(m, e, b, mem, f, p);
    let it = prim(m, dt)->Some_0;
    assert(rigid(m, dt) is Some && prim(m, strip_pat(m, dt)) == Some(it));
    let row = adt_row(m, pl.ty)->Some_0;
    if row.kind is Enum {
        let (n, al) = szal(m, pl.ty)->Some_0;
        lemma_loaded(m, e, mem, b, f, am, fr, lo, q, pl, n, al);
        let bs = load(true, mem, pl.p, n, al)->Ok_0;
        if let Val::Adt(j, _) = pres_val(fr, q)->Some_0 {
            assert(layout(m, pl.ty) matches Some(l) && tag_rep(m, pl.ty, l, j, bs, yes(bs.len()))) by { reveal(rep); }
            lemma_tag_yes(m, pl.ty, j, bs);
        }
        reveal(rep);
    } else {
        reveal(rep);
        lemma_enc(0, pbytes(it), None);
        lemma_enc_mod(0, pbytes(it), None);
    }
}

// ------------------------------------------------------------------ all of them

/// A place of the subset has a type.
pub proof fn lemma_ok_ty(m: MirCrate, b: Body, p: Place, mutating: bool)
    requires place_ok(m, b, p, mutating),
    ensures place_ty(m, b, p) is Some,
{
}

/// The bytes of `rv` at type `dt` hold `sem`'s value.
pub open spec fn rv_rep(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, rv: Rvalue, dt: Ty) -> bool {
    let bs = rval(m, e, b, mem, f, rv, dt)->Ok_0;
    rep(m, mem, am, eval_rv(m, b, fr, rv)->Some_0.0, dt, bs, yes(bs.len()))
}

proof fn lemma_rv_bin(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, op: BinOp, x: Operand, y: Operand, dt: Ty)
    requires ctx(m, e, mem, b, f, am, fr, lo), eval_rv(m, b, fr, Rvalue::BinaryOp(op, x, y)) is Some, rval(m, e, b, mem, f, Rvalue::BinaryOp(op, x, y), dt) is Ok,
    ensures rv_rep(m, e, mem, b, f, am, fr, Rvalue::BinaryOp(op, x, y), dt),
{
    hide(oper); hide(opers); hide(place); hide(get); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(ragg); hide(rdiscr); hide(rref); hide(frozen); hide(split_ptr); hide(gd_ok); hide(eval_op); hide(eval_ops); hide(read_place); hide(eval_place); hide(rv_checked); hide(rv_un); hide(rv_cast); hide(rv_agg); hide(rv_discr); hide(rv_ref); hide(frel); hide(lay_ok); hide(rep);
    lemma_oper(m, e, mem, b, f, am, fr, lo, x);
    lemma_oper(m, e, mem, b, f, am, fr, lo, y);
    let (a, c) = (eval_op(m, fr, x)->Some_0.0->Int_0, eval_op(m, fr, y)->Some_0.0->Int_0);
    let (u, w) = (oper(m, e, b, mem, f, x)->Ok_0, oper(m, e, b, mem, f, y)->Ok_0);
    lemma_rbin(m, mem, am, op, u, w, a, c, int_ty(m, u.ty)->Some_0, int_ty(m, w.ty)->Some_0, dt);
}

proof fn lemma_rv_checked(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, op: BinOp, x: Operand, y: Operand, dt: Ty)
    requires ctx(m, e, mem, b, f, am, fr, lo), eval_rv(m, b, fr, Rvalue::CheckedBinaryOp(op, x, y)) is Some, rval(m, e, b, mem, f, Rvalue::CheckedBinaryOp(op, x, y), dt) is Ok,
    ensures rv_rep(m, e, mem, b, f, am, fr, Rvalue::CheckedBinaryOp(op, x, y), dt),
{
    hide(oper); hide(opers); hide(place); hide(get); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(ragg); hide(rdiscr); hide(rref); hide(frozen); hide(split_ptr); hide(gd_ok); hide(eval_op); hide(eval_ops); hide(read_place); hide(eval_place); hide(rv_bin); hide(rv_un); hide(rv_cast); hide(rv_agg); hide(rv_discr); hide(rv_ref); hide(frel); hide(lay_ok); hide(rep);
    lemma_oper(m, e, mem, b, f, am, fr, lo, x);
    lemma_oper(m, e, mem, b, f, am, fr, lo, y);
    let (a, c) = (eval_op(m, fr, x)->Some_0.0->Int_0, eval_op(m, fr, y)->Some_0.0->Int_0);
    let (u, w) = (oper(m, e, b, mem, f, x)->Ok_0, oper(m, e, b, mem, f, y)->Ok_0);
    lemma_rchecked(m, mem, am, op, u, w, a, c, int_ty(m, u.ty)->Some_0, dt);
}

/// `(a op c, overflow)`.
pub proof fn lemma_rchecked(m: MirCrate, mem: Mem, am: AMap, op: BinOp, x: EV, y: EV, a: u128, c: u128, it: CTy, dt: Ty)
    requires
        lay_ok(m), holds(m, mem, am, Val::Int(a), x), holds(m, mem, am, Val::Int(c), y), int_ty(m, x.ty) == Some(it), rchecked(m, op, x, y, dt) is Ok,
        op is Add || op is Sub || op is Mul,
    ensures
        ({
            let bs = rchecked(m, op, x, y, dt)->Ok_0;
            let (u, w) = (ival(it, a), ival(it, c));
            let (cop, exact) = match op { BinOp::Add => (COp::Add, u + w), BinOp::Sub => (COp::Sub, u - w), _ => (COp::Mul, u * w) };
            rep(m, mem, am, Val::Tup(seq![Val::Int(binop(cop, it, a, c)), Val::Int(if in_range(it, exact) { 0 } else { 1 })]), dt, bs, yes(bs.len()))
        }),
{
    hide(lay_ok); hide(rep); hide(in_range); hide(build); hide(ival);
    assert(prim(m, x.ty) == Some(it));
    lemma_int_of(m, mem, am, a, x.ty, x.bs);
    lemma_int_of(m, mem, am, c, y.ty, y.bs);
    lemma_cap();
    let (u, w) = (ival(it, a), ival(it, c));
    let (cop, exact) = match op { BinOp::Add => (COp::Add, u + w), BinOp::Sub => (COp::Sub, u - w), _ => (COp::Mul, u * w) };
    lemma_binop_fits(cop, it, a, c);
    let r = binop(cop, it, a, c);
    let o: u128 = if in_range(it, exact) { 0 } else { 1 };
    let ts = rigid(m, dt)->Some_0->Tuple_0@;
    let os = offs_of(layout(m, dt)->Some_0.fields)->Some_0;
    let n = szal(m, dt)->Some_0.0;
    let xs = seq![EV { ty: x.ty, bs: enc_int(it, r) }, EV { ty: x.ty, bs: enc(o as nat, 1, None) }];
    // the flag has the pair's second type, which `rchecked` does not write down
    let ys = seq![EV { ty: x.ty, bs: enc_int(it, r) }, EV { ty: ts[1], bs: enc(o as nat, 1, None) }];
    let vs = seq![Val::Int(r), Val::Int(o)];
    assert(build(os, xs, n, 2) == build(os, ys, n, 2)) by { reveal_with_fuel(build, 3); }
    lemma_int_rep(m, mem, am, x.ty, it, r);
    lemma_int_rep(m, mem, am, ts[1], CTy::Bool, o);
    assert(scalar_ok(m, x.ty) && scalar_ok(m, ts[1])) by { reveal(lay_ok); assert(rigid(m, x.ty) is Some && rigid(m, ts[1]) is Some); }
    assert(typed(m, dt, 0, ys));
    assert forall|i: int| 0 <= i < ys.len() implies holds(m, mem, am, vs[i], #[trigger] ys[i]) by {}
    lemma_tup(m, mem, am, dt, os, ys, vs, n);
}


proof fn lemma_rv_un(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, op: UnOp, x: Operand, dt: Ty)
    requires ctx(m, e, mem, b, f, am, fr, lo), eval_rv(m, b, fr, Rvalue::UnaryOp(op, x)) is Some, rval(m, e, b, mem, f, Rvalue::UnaryOp(op, x), dt) is Ok,
    ensures rv_rep(m, e, mem, b, f, am, fr, Rvalue::UnaryOp(op, x), dt),
{
    hide(oper); hide(opers); hide(place); hide(get); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(ragg); hide(rdiscr); hide(rref); hide(frozen); hide(gd_ok); hide(eval_op); hide(eval_ops); hide(read_place); hide(eval_place); hide(rv_bin); hide(rv_checked); hide(rv_cast); hide(rv_agg); hide(rv_discr); hide(rv_ref); hide(frel); hide(lay_ok); hide(rep);
    lemma_oper(m, e, mem, b, f, am, fr, lo, x);
    let v = eval_op(m, fr, x)->Some_0.0;
    let u = oper(m, e, b, mem, f, x)->Ok_0;
    if op is PtrMetadata { lemma_meta(m, e, mem, b, f, am, fr, lo, u, v, dt); } else { lemma_run_int(m, mem, am, op, u, v->Int_0, int_ty(m, u.ty)->Some_0, dt); }
}

proof fn lemma_rv_cast(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, ck: CastKind, x: Operand, to: Ty, dt: Ty)
    requires
        ctx(m, e, mem, b, f, am, fr, lo), eval_rv(m, b, fr, Rvalue::Cast(ck, x, to)) is Some, rval(m, e, b, mem, f, Rvalue::Cast(ck, x, to), dt) is Ok,
        plain_rv(m, b, Rvalue::Cast(ck, x, to)),
    ensures rv_rep(m, e, mem, b, f, am, fr, Rvalue::Cast(ck, x, to), dt),
{
    hide(oper); hide(opers); hide(place); hide(get); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(ragg); hide(rdiscr); hide(rref); hide(frozen); hide(split_ptr); hide(gd_ok); hide(eval_op); hide(eval_ops); hide(read_place); hide(eval_place); hide(rv_bin); hide(rv_checked); hide(rv_un); hide(rv_agg); hide(rv_discr); hide(rv_ref); hide(frel); hide(lay_ok); hide(rep);
    lemma_oper(m, e, mem, b, f, am, fr, lo, x);
    lemma_frel_ok(m, e, mem, b, f, am, fr, lo);
    let v = eval_op(m, fr, x)->Some_0.0;
    let u = oper(m, e, b, mem, f, x)->Ok_0;
    match ck {
        CastKind::IntToInt => { lemma_rcast_int(m, e, mem, am, u, v->Int_0, int_ty(m, u.ty)->Some_0, int_ty(m, to)->Some_0, to); },
        CastKind::PointerCoercion(PointerCoercion::Unsize) => {
            assert(v is Unit || v is Shr || v is Mut) by { reveal(rep); }
            lemma_unsize(m, e, mem, am, u, v, to);
        },
        CastKind::Subtype => { reveal(rcast); },
        _ => { assert(v is Unit); reveal(rep); },
    }
}

proof fn lemma_rv_agg(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, ak: AggregateKind, xs: Vec<Operand>, dt: Ty)
    requires ctx(m, e, mem, b, f, am, fr, lo), eval_rv(m, b, fr, Rvalue::Aggregate(ak, xs)) is Some, rval(m, e, b, mem, f, Rvalue::Aggregate(ak, xs), dt) is Ok,
    ensures rv_rep(m, e, mem, b, f, am, fr, Rvalue::Aggregate(ak, xs), dt),
{
    hide(oper); hide(opers); hide(place); hide(get); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rdiscr); hide(rref); hide(frozen); hide(split_ptr); hide(gd_ok); hide(eval_op); hide(eval_ops); hide(read_place); hide(eval_place); hide(rv_bin); hide(rv_checked); hide(rv_un); hide(rv_cast); hide(rv_discr); hide(rv_ref); hide(frel); hide(lay_ok); hide(rep); hide(build); hide(build_arr); hide(set_tag); hide(typed);
    lemma_opers(m, e, mem, b, f, am, fr, lo, xs@, xs@.len());
    let vs = eval_ops(m, fr, xs@, xs@.len())->Some_0.0;
    let us = opers(m, e, b, mem, f, xs@, xs@.len())->Ok_0;
    let n = szal(m, dt)->Some_0.0;
    let l = layout(m, dt)->Some_0;
    assert(all_hold(m, mem, am, vs, us));
    match ak {
        AggregateKind::Array(_) => { lemma_arr(m, mem, am, dt, us, vs, n); },
        AggregateKind::Tuple => { lemma_tup(m, mem, am, dt, offs_of(l.fields)->Some_0, us, vs, n); },
        AggregateKind::Adt(_, k, _, _, _) => { lemma_adt(m, mem, am, dt, k as nat, var_offs(l, k as nat)->Some_0, us, vs, n); },
        _ => {},
    }
}

proof fn lemma_rv_repeat(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, x: Operand, k: TyConst, dt: Ty)
    requires ctx(m, e, mem, b, f, am, fr, lo), eval_rv(m, b, fr, Rvalue::Repeat(x, k)) is Some, rval(m, e, b, mem, f, Rvalue::Repeat(x, k), dt) is Ok,
    ensures rv_rep(m, e, mem, b, f, am, fr, Rvalue::Repeat(x, k), dt),
{
    hide(oper); hide(opers); hide(place); hide(get); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(ragg); hide(rdiscr); hide(rref); hide(frozen); hide(split_ptr); hide(gd_ok); hide(eval_op); hide(eval_ops); hide(read_place); hide(eval_place); hide(rv_bin); hide(rv_checked); hide(rv_un); hide(rv_cast); hide(rv_agg); hide(rv_discr); hide(rv_ref); hide(frel); hide(lay_ok); hide(rep);
    lemma_oper(m, e, mem, b, f, am, fr, lo, x);
    let v = eval_op(m, fr, x)->Some_0.0;
    let u = oper(m, e, b, mem, f, x)->Ok_0;
    let c = arr_len(m, dt)->Some_0;
    lemma_repeat(m, mem, am, dt, u, v, c);
    let cn = const_usize(m, k.id)->Some_0;
    assert(cn as nat == c);
    assert(Seq::new(cn as nat, |_i: int| v) =~= Seq::new(c, |_i: int| v));
    assert(rval(m, e, b, mem, f, Rvalue::Repeat(x, k), dt)->Ok_0 =~= Seq::new((c * u.bs.len()) as nat, |i: int| u.bs[i % u.bs.len() as int]));
}

proof fn lemma_rv_ref(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, bk: BorrowKind, p: Place, dt: Ty)
    requires
        ctx(m, e, mem, b, f, am, fr, lo), rv_ref(fr, bk, p) is Some, place(m, e, b, mem, f, p) is Ok,
        bk is Shared ==> (place_ty(m, b, p) matches Some(t) && frozen(m, t, tfuel(m))) && rref(m, e, mem, place(m, e, b, mem, f, p)->Ok_0, true, dt) is Ok,
        bk is Mut ==> rref(m, e, mem, place(m, e, b, mem, f, p)->Ok_0, false, dt) is Ok,
    ensures ({ let bs = rref(m, e, mem, place(m, e, b, mem, f, p)->Ok_0, bk is Shared, dt)->Ok_0; rep(m, mem, am, rv_ref(fr, bk, p)->Some_0.0, dt, bs, yes(bs.len())) }),
{
    hide(rref); hide(frel); hide(lay_ok); hide(rep); hide(frozen); hide(place); hide(eval_place);
    let pl = place(m, e, b, mem, f, p)->Ok_0;
    let q = eval_place(fr, p)->Some_0.0;
    lemma_place(m, e, mem, b, f, am, fr, lo, p);
    lemma_frel_ok(m, e, mem, b, f, am, fr, lo);
    assert(mem_ok(m, e, mem)) by { reveal(frel); }
    lemma_place_ty(m, e, b, mem, f, p);
    match bk {
        BorrowKind::Shared => { lemma_ref_shr(m, e, mem, b, f, am, fr, lo, q, pl, dt); },
        BorrowKind::Mut { .. } => { lemma_ref_mut(m, e, mem, am, q->At_0, pl, dt); },
        _ => {},
    }
}

proof fn lemma_rv_len(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, p: Place, dt: Ty)
    requires ctx(m, e, mem, b, f, am, fr, lo), eval_rv(m, b, fr, Rvalue::Len(p)) is Some, rval(m, e, b, mem, f, Rvalue::Len(p), dt) is Ok,
    ensures rv_rep(m, e, mem, b, f, am, fr, Rvalue::Len(p), dt),
{
    hide(frel); hide(lay_ok); hide(rep); hide(place); hide(get); hide(rref); hide(rdiscr); hide(eval_place); hide(oper); hide(eval_op); hide(ragg); hide(rcast); hide(rbin);
    let pl = place(m, e, b, mem, f, p)->Ok_0;
    let vs = read_place(fr, p)->Some_0.0->Arr_0;
    assert(eval_rv(m, b, fr, Rvalue::Len(p))->Some_0.0 == Val::Int(vs.len() as u128));
    lemma_len0(m, e, mem, b, f, am, fr, lo, p);
    assert(mem_ok(m, e, mem)) by { reveal(frel); }
    lemma_place_ty(m, e, b, mem, f, p);
    lemma_cap();
    let n = pl_len(m, pl)->Ok_0;
    if pl.meta is None { assert(rigid(m, pl.ty) is Some && layout(m, pl.ty) is Some); assert(arr_ok(m, pl.ty)) by { reveal(lay_ok); } }
    assert(n < cap(8));
    lemma_int_rep(m, mem, am, dt, CTy::Usize, n as u128);
}

/// **An rvalue of the subset: the bytes hold the value.**
pub proof fn lemma_rval(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, rv: Rvalue, dt: Ty)
    requires ctx(m, e, mem, b, f, am, fr, lo), rv_ok(m, b, rv), plain_rv(m, b, rv), eval_rv(m, b, fr, rv) is Some, rval(m, e, b, mem, f, rv, dt) is Ok,
    ensures rv_rep(m, e, mem, b, f, am, fr, rv, dt),
{
    match rv {
        Rvalue::BinaryOp(op, x, y) => { lemma_rv_bin(m, e, mem, b, f, am, fr, lo, op, x, y, dt); },
        Rvalue::CheckedBinaryOp(op, x, y) => { lemma_rv_checked(m, e, mem, b, f, am, fr, lo, op, x, y, dt); },
        Rvalue::UnaryOp(op, x) => { lemma_rv_un(m, e, mem, b, f, am, fr, lo, op, x, dt); },
        Rvalue::Cast(ck, x, to) => { lemma_rv_cast(m, e, mem, b, f, am, fr, lo, ck, x, to, dt); },
        Rvalue::Aggregate(ak, xs) => { lemma_rv_agg(m, e, mem, b, f, am, fr, lo, ak, xs, dt); },
        Rvalue::Repeat(x, k) => { lemma_rv_repeat(m, e, mem, b, f, am, fr, lo, x, k, dt); },
        Rvalue::Len(p) => { lemma_rv_len(m, e, mem, b, f, am, fr, lo, p, dt); },
        _ => { lemma_rval2(m, e, mem, b, f, am, fr, lo, rv, dt); },
    }
}

proof fn lemma_rval2(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, rv: Rvalue, dt: Ty)
    requires
        ctx(m, e, mem, b, f, am, fr, lo), rv_ok(m, b, rv), plain_rv(m, b, rv), eval_rv(m, b, fr, rv) is Some, rval(m, e, b, mem, f, rv, dt) is Ok,
        rv is Use || rv is Ref || rv is Discriminant || rv is CopyForDeref || eval_rv(m, b, fr, rv) is None,
    ensures rv_rep(m, e, mem, b, f, am, fr, rv, dt),
{
    hide(eval_op); hide(oper); hide(frel); hide(lay_ok); hide(rep); hide(place); hide(get); hide(rref); hide(rdiscr); hide(rv_discr); hide(rv_ref); hide(frozen);
    match rv {
        Rvalue::Use(x, _) => {
            assert(!(x is RuntimeChecks)) by { reveal(eval_op); }
            lemma_oper(m, e, mem, b, f, am, fr, lo, x);
        },
        Rvalue::Ref(_, bk, p) => {
            if bk is Shared { lemma_ok_ty(m, b, p, false); }
            assert(bk is Shared || bk is Mut) by { reveal(rv_ref); }
            lemma_rv_ref(m, e, mem, b, f, am, fr, lo, bk, p, dt);
        },
        Rvalue::Discriminant(p) => { lemma_discr(m, e, mem, b, f, am, fr, lo, p, dt); },
        Rvalue::CopyForDeref(p) => { lemma_read_place(m, e, mem, b, f, am, fr, lo, p); },
        _ => {},
    }
}

} // verus!
