//! **Only a new object lacks an address**: no evaluation of a place, an operand or an rvalue, no store and no call's check of its arguments ends in
//! `Er::Env`. What is left are `new_obj`, the system calls and `compare_bytes` (`sem_eff_room` for bodies without the last two).
#[allow(unused_imports)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_leaf::*;
#[allow(unused_imports)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{layout, offs_of, rigid};
use vstd::prelude::*;

verus! {

/// The environment is not at fault.
pub open spec fn ne<T>(r: Result<T, Er>) -> bool { !(r matches Err(x) && x is Env) }

proof fn lemma_norm_flds(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, f: nat, n: nat)
    ensures ne(norm_flds(m, ts, os, bs, f, n)),
    decreases f, 1nat, n,
{
    if 0 < n <= ts.len() {
        lemma_norm_flds(m, ts, os, bs, f, (n - 1) as nat);
        if let (Some(o), Some((z, _))) = (off_at(os, (n - 1) as nat), szal(m, ts[n - 1])) { lemma_norm_at(m, ts[n - 1], part(bs, o, z), f); }
    }
}

proof fn lemma_norm_elems(m: MirCrate, e: Ty, z: nat, bs: Seq<AB>, f: nat, n: nat)
    ensures ne(norm_elems(m, e, z, bs, f, n)),
    decreases f, 1nat, n,
{
    if n > 0 {
        lemma_norm_elems(m, e, z, bs, f, (n - 1) as nat);
        lemma_norm_at(m, e, part(bs, ((n - 1) * z) as nat, z), f);
    }
}

proof fn lemma_active_v(m: MirCrate, t: Ty, bs: Seq<AB>)
    ensures ne(active(m, t, bs)),
{
}

proof fn lemma_norm_at(m: MirCrate, t: Ty, bs: Seq<AB>, fuel: nat)
    ensures ne(norm(m, t, bs, fuel)),
    decreases fuel, 0nat, 0nat,
{
    hide(active); hide(norm_ptr); hide(set_tag); hide(scalar_range);
    if fuel > 0 {
        let f = (fuel - 1) as nat;
        match rigid(m, t) {
            Some(RigidTy::Pat(b, _)) => { lemma_norm_at(m, b, bs, f); assert(ne(scalar_range(layout(m, t)->Some_0))) by { reveal(scalar_range); } },
            Some(RigidTy::Array(_, _)) => { if let (Some((e, z)), Some(c)) = (elem(m, t), arr_len(m, t)) { lemma_norm_elems(m, e, z, bs, f, c); } },
            Some(RigidTy::Tuple(_)) | Some(RigidTy::Closure(_, _)) => {
                if let (Some(ts), Some(os)) = (fld_tys(m, t, 0), offs_of(layout(m, t)->Some_0.fields)) { lemma_norm_flds(m, ts, os, bs, f, ts.len()); }
            },
            Some(RigidTy::Adt(_, _)) => {
                lemma_active_v(m, t, bs);
                if let Ok(k) = active(m, t, bs) {
                    if let (Some(ts), Some(os)) = (fld_tys(m, t, k), var_offs(layout(m, t)->Some_0, k)) {
                        lemma_norm_flds(m, ts, os, bs, f, ts.len());
                        if let Ok(x) = norm_flds(m, ts, os, bs, f, ts.len()) { lemma_set_tag(m, t, k, x); }
                    }
                }
            },
            _ => { assert(ne(norm_ptr(m, t, bs))) by { reveal(norm_ptr); } },
        }
    }
}

pub proof fn lemma_norm(m: MirCrate, t: Ty, bs: Seq<AB>)
    ensures ne(tnorm(m, t, bs)),
{
    lemma_norm_at(m, t, bs, crate::sem::tfuel(m));
}

pub proof fn lemma_get(m: MirCrate, e: EEnv, mem: Mem, pl: Pl)
    ensures ne(get(m, e, mem, pl)),
{
    hide(tnorm); hide(gd_ok);
    assert forall|bs: Seq<AB>| ne(#[trigger] tnorm(m, pl.ty, bs)) by { lemma_norm(m, pl.ty, bs); }
}

pub proof fn lemma_set(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, bs: Seq<AB>)
    ensures ne(set(m, e, mem, pl, bs)),
{
}

proof fn lemma_dsz(m: MirCrate, mem: Mem, t: Ty, meta: Option<PV>, fuel: nat)
    ensures ne(dsz(m, mem, t, meta, fuel)),
    decreases fuel,
{
    if fuel > 0 { if let Some(ts) = fld_tys(m, t, 0) { if ts.len() > 0 { lemma_dsz(m, mem, ts.last(), meta, (fuel - 1) as nat); } } }
}

proof fn lemma_active(m: MirCrate, e: EEnv, mem: Mem, pl: Pl)
    ensures ne(pl_active(m, e, mem, pl)),
{
    hide(gd_ok);
}

proof fn lemma_fld(m: MirCrate, mem: Mem, pl: Pl, i: nat, ft: Ty)
    ensures ne(fld_pl(m, mem, pl, i, ft)),
{
    hide(dsz);
    lemma_dsz(m, mem, ft, pl.meta, crate::sem::tfuel(m));
}

proof fn lemma_proj(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, pl: Pl, pe: ProjectionElem)
    ensures ne(proj(m, e, b, mem, f, pl, pe)),
{
    hide(get); hide(fld_pl); hide(pl_active); hide(covers);
    lemma_get(m, e, mem, pl);
    lemma_active(m, e, mem, pl);
    if let ProjectionElem::Field(i, ft) = pe { lemma_fld(m, mem, pl, i as nat, ft); }
    if let ProjectionElem::Index(x) = pe { if let Ok(ip) = loc_pl(b, mem, f, x as nat) { lemma_get(m, e, mem, ip); } }
}

proof fn lemma_projs(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, base: Pl, ps: Seq<ProjectionElem>, n: nat)
    ensures ne(projs(m, e, b, mem, f, base, ps, n)),
    decreases n,
{
    hide(proj); hide(gd_ok);
    if 0 < n <= ps.len() {
        lemma_projs(m, e, b, mem, f, base, ps, (n - 1) as nat);
        if let Ok(pl) = projs(m, e, b, mem, f, base, ps, (n - 1) as nat) { lemma_proj(m, e, b, mem, f, pl, ps[n - 1]); }
    }
}

pub proof fn lemma_place(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, p: Place)
    ensures ne(place(m, e, b, mem, f, p)),
{
    hide(projs);
    if let Ok(base) = loc_pl(b, mem, f, p.local as nat) { lemma_projs(m, e, b, mem, f, base, p.projection@, p.projection@.len()); }
}

pub proof fn lemma_oper(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, x: Operand)
    ensures ne(oper(m, e, b, mem, f, x)),
{
    hide(place); hide(get); hide(tnorm); hide(bool_ty);
    match x {
        Operand::Copy(p) | Operand::Move(p) => { lemma_place(m, e, b, mem, f, p); if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_get(m, e, mem, pl); } },
        Operand::Constant(c) => { assert forall|bs: Seq<AB>| ne(#[trigger] tnorm(m, c.const_.ty, bs)) by { lemma_norm(m, c.const_.ty, bs); } },
        _ => {},
    }
}

pub proof fn lemma_opers(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, xs: Seq<Operand>, n: nat)
    ensures ne(opers(m, e, b, mem, f, xs, n)),
    decreases n,
{
    hide(oper);
    if 0 < n <= xs.len() { lemma_opers(m, e, b, mem, f, xs, (n - 1) as nat); lemma_oper(m, e, b, mem, f, xs[n - 1]); }
}

// ------------------------------------------------------------------ rvalues

proof fn lemma_build(os: Seq<MachineSize>, vs: Seq<EV>, n: nat, k: nat)
    ensures ne(build(os, vs, n, k)),
    decreases k,
{
    if 0 < k <= vs.len() { lemma_build(os, vs, n, (k - 1) as nat); }
}

proof fn lemma_build_arr(z: nat, vs: Seq<EV>, n: nat, k: nat)
    ensures ne(build_arr(z, vs, n, k)),
    decreases k,
{
    if 0 < k <= vs.len() { lemma_build_arr(z, vs, n, (k - 1) as nat); }
}

proof fn lemma_set_tag(m: MirCrate, t: Ty, k: nat, bs: Seq<AB>)
    ensures ne(set_tag(m, t, k, bs)),
{
    hide(active);
}

proof fn lemma_ragg(m: MirCrate, ak: AggregateKind, vs: Seq<EV>, dt: Ty)
    ensures ne(ragg(m, ak, vs, dt)),
{
    hide(set_tag); hide(build); hide(build_arr); hide(typed); hide(agg_of);
    assert forall|os: Seq<MachineSize>, n: nat, k: nat| ne(#[trigger] build(os, vs, n, k)) by { lemma_build(os, vs, n, k); }
    assert forall|z: nat, n: nat, k: nat| ne(#[trigger] build_arr(z, vs, n, k)) by { lemma_build_arr(z, vs, n, k); }
    assert forall|k: nat, bs: Seq<AB>| ne(#[trigger] set_tag(m, dt, k, bs)) by { lemma_set_tag(m, dt, k, bs); }
}

proof fn lemma_rbin(m: MirCrate, mem: Mem, op: BinOp, x: EV, y: EV, dt: Ty)
    ensures ne(rbin(m, mem, op, x, y, dt)),
{
}

proof fn lemma_rchecked(m: MirCrate, op: BinOp, x: EV, y: EV, dt: Ty)
    ensures ne(rchecked(m, op, x, y, dt)),
{
    hide(build);
    assert forall|os: Seq<MachineSize>, vs: Seq<EV>, n: nat, k: nat| ne(#[trigger] build(os, vs, n, k)) by { lemma_build(os, vs, n, k); }
}

proof fn lemma_rcast(m: MirCrate, e: EEnv, ck: CastKind, x: EV, to: Ty)
    ensures ne(rcast(m, e, ck, x, to)),
{
    hide(tnorm);
    lemma_norm(m, to, x.bs);
}

proof fn lemma_rref(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, shared: bool, dt: Ty)
    ensures ne(rref(m, e, mem, pl, shared, dt)),
{
    hide(gd_ok); hide(dsz);
    assert forall|t: Ty, d: Option<PV>, n: nat| ne(#[trigger] dsz(m, mem, t, d, n)) by { lemma_dsz(m, mem, t, d, n); }
}

proof fn lemma_rdiscr(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, dt: Ty)
    ensures ne(rdiscr(m, e, mem, pl, dt)),
{
    hide(pl_active);
    lemma_active(m, e, mem, pl);
}

/// The rvalues that read operands.
proof fn lemma_rval_op(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, rv: Rvalue, dt: Ty)
    requires rv is Use || rv is UnaryOp || rv is Repeat || rv is Cast || rv is Aggregate,
    ensures ne(rval(m, e, b, mem, f, rv, dt)),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    match rv {
        Rvalue::Use(x, _) | Rvalue::UnaryOp(_, x) => lemma_oper(m, e, b, mem, f, x),
        Rvalue::Repeat(x, _) => {
            lemma_oper(m, e, b, mem, f, x);
            assert forall|z: nat, vs: Seq<EV>, n: nat, k: nat| ne(#[trigger] build_arr(z, vs, n, k)) by { lemma_build_arr(z, vs, n, k); }
        },
        Rvalue::Cast(ck, x, to) => { lemma_oper(m, e, b, mem, f, x); if let Ok(v) = oper(m, e, b, mem, f, x) { lemma_rcast(m, e, ck, v, to); } },
        Rvalue::Aggregate(ak, ops) => {
            lemma_opers(m, e, b, mem, f, ops@, ops@.len());
            if let Ok(vs) = opers(m, e, b, mem, f, ops@, ops@.len()) { lemma_ragg(m, ak, vs, dt); }
        },
        _ => {},
    }
}

proof fn lemma_rval_bin(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, op: BinOp, x: Operand, y: Operand, dt: Ty)
    ensures ne(rval(m, e, b, mem, f, Rvalue::BinaryOp(op, x, y), dt)),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    lemma_oper(m, e, b, mem, f, x);
    lemma_oper(m, e, b, mem, f, y);
    if let (Ok(u), Ok(v)) = (oper(m, e, b, mem, f, x), oper(m, e, b, mem, f, y)) { lemma_rbin(m, mem, op, u, v, dt); }
}

proof fn lemma_rval_chk(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, op: BinOp, x: Operand, y: Operand, dt: Ty)
    ensures ne(rval(m, e, b, mem, f, Rvalue::CheckedBinaryOp(op, x, y), dt)),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    lemma_oper(m, e, b, mem, f, x);
    lemma_oper(m, e, b, mem, f, y);
    if let (Ok(u), Ok(v)) = (oper(m, e, b, mem, f, x), oper(m, e, b, mem, f, y)) { lemma_rchecked(m, op, u, v, dt); }
}

proof fn lemma_rval_ref(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, r: crate::json::Json, k: BorrowKind, p: Place, dt: Ty)
    ensures ne(rval(m, e, b, mem, f, Rvalue::Ref(r, k, p), dt)),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    lemma_place(m, e, b, mem, f, p);
    if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_rref(m, e, mem, pl, true, dt); lemma_rref(m, e, mem, pl, false, dt); }
}

proof fn lemma_rval_rb(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, t: Ty, k: Mutability, p: Place, dt: Ty)
    ensures ne(rval(m, e, b, mem, f, Rvalue::Reborrow(t, k, p), dt)),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    lemma_place(m, e, b, mem, f, p);
    if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_rref(m, e, mem, pl, false, dt); }
}

proof fn lemma_rval_dsc(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, p: Place, dt: Ty)
    ensures ne(rval(m, e, b, mem, f, Rvalue::Discriminant(p), dt)),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    lemma_place(m, e, b, mem, f, p);
    if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_rdiscr(m, e, mem, pl, dt); }
}

proof fn lemma_rval_adr(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, k: crate::json::Json, p: Place, dt: Ty)
    ensures ne(rval(m, e, b, mem, f, Rvalue::AddressOf(k, p), dt)),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    lemma_place(m, e, b, mem, f, p);
}

proof fn lemma_rval_len(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, p: Place, dt: Ty)
    ensures ne(rval(m, e, b, mem, f, Rvalue::Len(p), dt)),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(arr_len); hide(elem);
    lemma_place(m, e, b, mem, f, p);
}

proof fn lemma_rval_cfd(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, p: Place, dt: Ty)
    ensures ne(rval(m, e, b, mem, f, Rvalue::CopyForDeref(p), dt)),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    lemma_place(m, e, b, mem, f, p);
    if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_get(m, e, mem, pl); }
}

pub proof fn lemma_rval(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, rv: Rvalue, dt: Ty)
    ensures ne(rval(m, e, b, mem, f, rv, dt)),
{
    match rv {
        Rvalue::BinaryOp(op, x, y) => lemma_rval_bin(m, e, b, mem, f, op, x, y, dt),
        Rvalue::CheckedBinaryOp(op, x, y) => lemma_rval_chk(m, e, b, mem, f, op, x, y, dt),
        Rvalue::Use(..) | Rvalue::UnaryOp(..) | Rvalue::Repeat(..) | Rvalue::Cast(..) | Rvalue::Aggregate(..) => lemma_rval_op(m, e, b, mem, f, rv, dt),
        Rvalue::Ref(r, k, p) => lemma_rval_ref(m, e, b, mem, f, r, k, p, dt),
        Rvalue::Reborrow(r, k, p) => lemma_rval_rb(m, e, b, mem, f, r, k, p, dt),
        Rvalue::Discriminant(p) => lemma_rval_dsc(m, e, b, mem, f, p, dt),
        Rvalue::AddressOf(k, p) => lemma_rval_adr(m, e, b, mem, f, k, p, dt),
        Rvalue::Len(p) => lemma_rval_len(m, e, b, mem, f, p, dt),
        Rvalue::CopyForDeref(p) => lemma_rval_cfd(m, e, b, mem, f, p, dt),
        Rvalue::ThreadLocalRef(_) | Rvalue::Unknown(_) => {},
    }
}

// ------------------------------------------------------------------ statements

proof fn lemma_set_discr(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, p: Place, k: nat)
    ensures ne(set_discr(m, e, b, mem, f, p, k)),
{
    hide(place); hide(set); hide(set_tag);
    lemma_place(m, e, b, mem, f, p);
    assert forall|t: Ty, bs: Seq<AB>| ne(#[trigger] set_tag(m, t, k, bs)) by { lemma_set_tag(m, t, k, bs); }
    assert forall|pl: Pl, bs: Seq<AB>| ne(#[trigger] set(m, e, mem, pl, bs)) by { lemma_set(m, e, mem, pl, bs); }
}

proof fn lemma_copy_no(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, c: CopyNonOverlapping)
    ensures ne(copy_no(m, e, b, mem, f, c)),
{
    hide(oper);
    lemma_oper(m, e, b, mem, f, c.src);
    lemma_oper(m, e, b, mem, f, c.dst);
    lemma_oper(m, e, b, mem, f, c.count);
}

proof fn lemma_assign(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, p: Place, rv: Rvalue)
    ensures ne(assign(m, e, b, mem, f, p, rv)),
{
    hide(place); hide(rval); hide(set);
    lemma_place(m, e, b, mem, f, p);
    if let Ok(pl) = place(m, e, b, mem, f, p) {
        lemma_rval(m, e, b, mem, f, rv, pl.ty);
        if let Ok(bs) = rval(m, e, b, mem, f, rv, pl.ty) { lemma_set(m, e, mem, pl, bs); }
    }
}

/// A statement that makes no object.
pub proof fn lemma_stmt(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, s: StatementKind)
    requires !(s is StorageLive),
    ensures ne(stmt(m, e, b, mem, f, s)),
{
    hide(assign); hide(copy_no); hide(set_discr); hide(oper); hide(live);
    match s {
        StatementKind::Assign(p, rv) => lemma_assign(m, e, b, mem, f, p, rv),
        StatementKind::SetDiscriminant { place, variant_index } => lemma_set_discr(m, e, b, mem, f, place, variant_index as nat),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) => lemma_oper(m, e, b, mem, f, x),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => lemma_copy_no(m, e, b, mem, f, c),
        _ => {},
    }
}

// ------------------------------------------------------------------ calls

pub proof fn lemma_params(m: MirCrate, b: Body, vs: Seq<EV>)
    ensures ne(params(m, b, vs)),
{
    hide(build);
    assert forall|os: Seq<MachineSize>, us: Seq<EV>, n: nat, k: nat| ne(#[trigger] build(os, us, n, k)) by { lemma_build(os, us, n, k); }
}

pub proof fn lemma_param_bytes(m: MirCrate, b: Body, vs: Seq<EV>, n: nat)
    ensures ne(param_bytes(m, b, vs, n)),
    decreases n,
{
    hide(tnorm);
    if 0 < n <= vs.len() && n < b.locals@.len() { lemma_param_bytes(m, b, vs, (n - 1) as nat); lemma_norm(m, b.locals@[n as int].ty, vs[n - 1].bs); }
}

pub proof fn lemma_target(m: MirCrate, e: EEnv, mem: Mem, func: EV, vs: Seq<EV>)
    ensures ne(target_of(m, e, mem, func, vs)),
{
    hide(crate::sem::find); hide(rust_call); hide(crate::sem::inst_idx);
}

} // verus!
