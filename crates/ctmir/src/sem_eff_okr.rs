//! `sem_eff_okp`'s claims for the global memory, constants, operands, rvalues and leaf calls.
#[allow(unused_imports)]
use crate::json::Json;
#[cfg(verus_keep_ghost)]
use crate::look::lemma_find_spec;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, bin_ok, core_bin, find, le, layout, offs_of, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ok::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_okp::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_sys::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{binop, cast, ival, trunc, unop};
#[allow(unused_imports)]
use ctcore::syntax::{BinOp as COp, IntTy as CTy, UnOp as CUn};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ global memory

pub proof fn lemma_alloc_pv(m: MirCrate, w: Wit, e: EEnv, id: AllocId)
    requires row_st(m, w, id),
    ensures alloc_pv(m, e, id) matches Some(p) && pok(m, w, p.prov),
{
}

proof fn lemma_abyte(m: MirCrate, w: Wit, e: EEnv, a: Allocation, i: nat)
    requires alloc_st(m, w, a), i < a.bytes@.len(),
    ensures abyte(m, e, a, i) matches Some(b) && bok(m, w, b),
{
    broadcast use lemma_find_spec;
    if let Some(k) = prov_row(a, i) {
        assert(prov_st(m, w, a, a.provenance.ptrs@[k as int]));
        let (o, id) = a.provenance.ptrs@[k as int];
        lemma_alloc_pv(m, w, e, id);
        let p = alloc_pv(m, e, id)->Some_0;
        let q = PV { addr: p.addr + le(a, o as nat, 8)->Some_0, prov: p.prov };
        lemma_cl_enc(m, w, q.addr, 8, q.prov);
        assert(bok(m, w, enc_pv(q)[i - o]));
    }
}

pub proof fn lemma_alloc_bytes(m: MirCrate, w: Wit, e: EEnv, a: Allocation)
    requires alloc_st(m, w, a),
    ensures alloc_bytes(m, e, a) matches Ok(bs) && bs.len() == a.bytes@.len() && cl(m, w, bs),
{
    assert forall|i: nat| i < a.bytes@.len() implies (#[trigger] abyte(m, e, a, i)) is Some && bok(m, w, abyte(m, e, a, i)->Some_0) by { lemma_abyte(m, w, e, a, i); }
}

/// The globals are clean before a run.
pub proof fn lemma_glob_mem(m: MirCrate, w: Wit, e: EEnv)
    requires ga_ok(m, w),
    ensures minv(m, w, glob_mem(m, e)),
{
    let g = glob_mem(m, e);
    assert forall|k: int| 0 <= k < g.objs.len() && known(m, w, k as nat) implies cl(m, w, (#[trigger] g.objs[k]).bytes) by {
        assert(on(w.ga@, k as nat));
        if let GlobalAlloc::Memory(a) = m.allocs@[k].alloc { lemma_alloc_bytes(m, w, e, a); }
    }
}

// ------------------------------------------------------------------ operands

pub proof fn lemma_oper(m: MirCrate, w: Wit, e: EEnv, b: Body, mem: Mem, fr: EFr, x: Operand)
    requires nd_ok(m, w), minv(m, w, mem), lg(m, b, mem, fr.locs), oper_st(m, w, b, x) is Some,
    ensures nu(oper(m, e, b, mem, fr, x)), oper(m, e, b, mem, fr, x) matches Ok(v) ==> vg(m, w, v, oper_st(m, w, b, x)->Some_0),
{
    match x {
        Operand::Copy(p) | Operand::Move(p) => { lemma_place(m, w, e, b, mem, fr, p); if let Ok(pl) = place(m, e, b, mem, fr, p) { lemma_get(m, w, e, mem, pl); } },
        Operand::Constant(c) => match c.const_.kind {
            ConstantKind::Allocated(a) => {
                lemma_alloc_bytes(m, w, e, a);
                assert(norm_st(m, w, c.const_.ty));
                lemma_norm(m, w, c.const_.ty, alloc_bytes(m, e, a)->Ok_0, tfuel(m));
            },
            _ => { lemma_nil(m, w, c.const_.ty); },
        },
        Operand::RuntimeChecks(_) => { lemma_cl_enc(m, w, 0, 1, None); },
        _ => {},
    }
}

proof fn lemma_nil(m: MirCrate, w: Wit, t: Ty)
    ensures cl(m, w, seq![]), nf(m, t, seq![]),
{
    assert(dec(seq![]) == Some(0nat));
}

/// The values of operands of types `ts`.
pub open spec fn vgs(m: MirCrate, w: Wit, vs: Seq<EV>, ts: Seq<Ty>) -> bool { vs.len() == ts.len() && forall|i: int| 0 <= i < vs.len() ==> vg(m, w, #[trigger] vs[i], ts[i]) }

pub proof fn lemma_opers(m: MirCrate, w: Wit, e: EEnv, b: Body, mem: Mem, fr: EFr, xs: Seq<Operand>, n: nat)
    requires nd_ok(m, w), minv(m, w, mem), lg(m, b, mem, fr.locs), opers_st(m, w, b, xs, n) is Some,
    ensures nu(opers(m, e, b, mem, fr, xs, n)), opers(m, e, b, mem, fr, xs, n) matches Ok(vs) ==> vgs(m, w, vs, opers_st(m, w, b, xs, n)->Some_0),
    decreases n,
{
    if n > 0 {
        lemma_opers(m, w, e, b, mem, fr, xs, (n - 1) as nat);
        lemma_oper(m, w, e, b, mem, fr, xs[n - 1]);
    }
}

// ------------------------------------------------------------------ operators

/// What an rvalue for a place of type `dt` answers.
pub open spec fn rg(m: MirCrate, w: Wit, dt: Ty, r: Result<Seq<AB>, Er>) -> bool { nu(r) && (r matches Ok(x) ==> bg(m, w, dt, x)) }

pub proof fn lemma_bin(m: MirCrate, w: Wit, mem: Mem, op: BinOp, x: EV, y: EV, dt: Ty)
    requires vg(m, w, x, x.ty), vg(m, w, y, y.ty), bin_st(m, op, x.ty, y.ty, dt),
    ensures rg(m, w, dt, rbin(m, mem, op, x, y, dt)),
{
    if op is Offset {
        let p = dec_pv(x.bs)->Some_0;
        let d = ival(prim(m, y.ty)->Some_0, int_val(y.bs)->Ok_0) * szal(m, pointee(m, x.ty)->Some_0)->Some_0.0;
        lemma_dec_pv(m, w, x.bs);
        lemma_shift(mem, p, d);
        if let Ok(r) = shift(mem, p, d) { lemma_cl_ptr(m, w, r, None); }
    } else {
        let (a, c) = (int_val(x.bs)->Ok_0, int_val(y.bs)->Ok_0);
        let it = cmp_prim(m, x.ty)->Some_0;
        match core_bin(op) {
            Some(cop) => { lemma_cl_enc(m, w, binop(cop, it, a, c) as nat, pbytes(if rel(cop) { CTy::Bool } else { it }), None); },
            None => { lemma_cl_enc(m, w, cmp_byte(ival(it, a), ival(it, c)) as nat, 1, None); },
        }
    }
}

/// `build` on fields that fit.
pub proof fn lemma_build(m: MirCrate, w: Wit, os: Seq<MachineSize>, vs: Seq<EV>, n: nat, k: nat)
    requires k <= vs.len(), forall|i: int| 0 <= i < vs.len() ==> cl(m, w, (#[trigger] vs[i]).bs) && (off_at(os, i as nat) matches Some(o) && o + vs[i].bs.len() <= n),
    ensures build(os, vs, n, k) matches Ok(x) && x.len() == n && cl(m, w, x),
    decreases k,
{
    if k > 0 {
        lemma_build(m, w, os, vs, n, (k - 1) as nat);
        let v = vs[k - 1];
        lemma_cl_over(m, w, build(os, vs, n, (k - 1) as nat)->Ok_0, off_at(os, (k - 1) as nat)->Some_0, v.bs);
    }
}

proof fn lemma_build_arr(m: MirCrate, w: Wit, z: nat, vs: Seq<EV>, n: nat, k: nat)
    requires k <= vs.len(), vs.len() * z <= n, forall|i: int| 0 <= i < vs.len() ==> cl(m, w, (#[trigger] vs[i]).bs) && vs[i].bs.len() == z,
    ensures build_arr(z, vs, n, k) matches Ok(x) && x.len() == n && cl(m, w, x),
    decreases k,
{
    if k > 0 {
        lemma_build_arr(m, w, z, vs, n, (k - 1) as nat);
        assert(k * z <= vs.len() * z) by (nonlinear_arith) requires k <= vs.len();
        let v = vs[k - 1];
        lemma_cl_over(m, w, build_arr(z, vs, n, (k - 1) as nat)->Ok_0, ((k - 1) * z) as nat, v.bs);
    }
}

pub proof fn lemma_checked(m: MirCrate, w: Wit, op: BinOp, x: EV, y: EV, dt: Ty)
    requires vg(m, w, x, x.ty), vg(m, w, y, y.ty), checked_st(m, op, x.ty, y.ty, dt),
    ensures rg(m, w, dt, rchecked(m, op, x, y, dt)),
{
    let it = prim(m, x.ty)->Some_0;
    let (a, c) = (int_val(x.bs)->Ok_0, int_val(y.bs)->Ok_0);
    let (u, v) = (ival(it, a), ival(it, c));
    let (cop, exact) = match op { BinOp::Add => (COp::Add, u + v), BinOp::Sub => (COp::Sub, u - v), _ => (COp::Mul, u * v) };
    let os = offs_of(layout(m, dt)->Some_0.fields)->Some_0;
    let n = sz(m, dt)->Some_0;
    let r = binop(cop, it, a, c) as nat;
    let f: nat = if crate::sem::in_range(it, exact) { 0 } else { 1 };
    lemma_cl_enc(m, w, r, pbytes(it), None);
    lemma_cl_enc(m, w, f, 1, None);
    let vs = seq![EV { ty: x.ty, bs: enc_int(it, binop(cop, it, a, c)) }, EV { ty: x.ty, bs: enc(f, 1, None) }];
    assert forall|i: int| 0 <= i < vs.len() implies cl(m, w, (#[trigger] vs[i]).bs) && (off_at(os, i as nat) matches Some(o) && o + vs[i].bs.len() <= n) by { if i == 0 {} else { assert(i == 1); } }
    lemma_build(m, w, os, vs, n, 2);
}

pub proof fn lemma_un(m: MirCrate, w: Wit, op: UnOp, x: EV, dt: Ty)
    requires vg(m, w, x, x.ty), un_st(m, op, x.ty, dt),
    ensures rg(m, w, dt, runary(m, op, x, dt)),
{
    if op is PtrMetadata { lemma_cl_part(m, w, x.bs, 8, 8); } else {
        let it = prim(m, x.ty)->Some_0;
        let a = int_val(x.bs)->Ok_0;
        lemma_cl_enc(m, w, unop(CUn::Not, it, a) as nat, pbytes(it), None);
        lemma_cl_enc(m, w, unop(CUn::Neg, it, a) as nat, pbytes(it), None);
    }
}

pub proof fn lemma_cast(m: MirCrate, w: Wit, e: EEnv, ck: CastKind, x: EV, to: Ty)
    requires nd_ok(m, w), vg(m, w, x, x.ty), cast_st(m, w, ck, x.ty, to),
    ensures rg(m, w, to, rcast(m, e, ck, x, to)),
{
    match ck {
        CastKind::IntToInt => { let t = prim(m, to)->Some_0; lemma_cl_enc(m, w, cast(prim(m, x.ty)->Some_0, t, int_val(x.bs)->Ok_0) as nat, pbytes(t), None); },
        CastKind::PtrToPtr => { lemma_cl_part(m, w, x.bs, 0, 8); },
        CastKind::PointerExposeAddress => { let t = prim(m, to)->Some_0; lemma_cl_enc(m, w, cast(CTy::Usize, t, dec_pv(x.bs)->Some_0.addr as u128) as nat, pbytes(t), None); },
        CastKind::Transmute => { assert(norm_st(m, w, to)); lemma_norm(m, w, to, x.bs, tfuel(m)); },
        CastKind::PointerCoercion(pc) => match pc {
            PointerCoercion::ReifyFnPointer(_) | PointerCoercion::ClosureFnPointer(_) => { let i = reified(m, x.ty)->Some_0; lemma_cl_ptr(m, w, PV { addr: (e.func)(i), prov: Some(Prov::Fun(i)) }, None); },
            PointerCoercion::Unsize => {
                let (p, q) = (inner_ptr(m, x.ty, tfuel(m))->Some_0, inner_ptr(m, to, tfuel(m))->Some_0);
                if let Some(RigidTy::Dynamic(_, _)) = rigid(m, q) { lemma_alloc_pv(m, w, e, m.allocs@[vtable_for(m, p, q)->Some_0 as int].id); }
                let d = unsize_meta(m, e, p, q)->Ok_0;
                lemma_cl_ptr(m, w, d, None);
                lemma_cl_cat(m, w, x.bs, enc_pv(d));
            },
            _ => {},
        },
        _ => {},
    }
}

/// Fields of types `ts` that fit are ones `build` takes.
proof fn lemma_fits(m: MirCrate, w: Wit, os: Seq<MachineSize>, vs: Seq<EV>, ts: Seq<Ty>, n: nat)
    requires vgs(m, w, vs, ts), fits(m, ts, os, n),
    ensures forall|i: int| 0 <= i < vs.len() ==> cl(m, w, (#[trigger] vs[i]).bs) && (off_at(os, i as nat) matches Some(o) && o + vs[i].bs.len() <= n),
{
    assert forall|i: int| 0 <= i < vs.len() implies cl(m, w, (#[trigger] vs[i]).bs) && (off_at(os, i as nat) matches Some(o) && o + vs[i].bs.len() <= n) by { assert(fit(m, ts[i], os, i as nat, n)); }
}

pub proof fn lemma_agg(m: MirCrate, w: Wit, ak: AggregateKind, vs: Seq<EV>, ts: Seq<Ty>, dt: Ty)
    requires vgs(m, w, vs, ts), agg_st(m, ak, ts, dt),
    ensures rg(m, w, dt, ragg(m, ak, vs, dt)),
{
    let n = sz(m, dt)->Some_0;
    let l = layout(m, dt)->Some_0;
    match ak {
        AggregateKind::Array(_) => {
            let (x, z) = elem(m, dt)->Some_0;
            assert forall|i: int| 0 <= i < vs.len() implies cl(m, w, (#[trigger] vs[i]).bs) && vs[i].bs.len() == z && vs[i].ty == x by { assert(ts[i] == x); }
            if vs.len() > 0 { lemma_build_arr(m, w, z, vs, n, vs.len()); }
        },
        AggregateKind::Tuple | AggregateKind::Closure(_, _) => { let os = offs_of(l.fields)->Some_0; lemma_fits(m, w, os, vs, ts, n); lemma_build(m, w, os, vs, n, vs.len()); },
        AggregateKind::Adt(_, k, _, _, act) => match act {
            Some(_) => { assert(vg(m, w, vs[0], ts[0])); lemma_cl_over(m, w, blank(n), 0, vs[0].bs); },
            None => if !absent(l, k as nat) {
                let os = var_offs(l, k as nat)->Some_0;
                lemma_fits(m, w, os, vs, ts, n);
                lemma_build(m, w, os, vs, n, vs.len());
                lemma_set_tag(m, w, dt, k as nat, build(os, vs, n, vs.len())->Ok_0);
            },
        },
        AggregateKind::RawPtr(_, _) => { assert(vg(m, w, vs[0], ts[0]) && vg(m, w, vs[1], ts[1])); lemma_cl_cat(m, w, vs[0].bs, vs[1].bs); },
        _ => {},
    }
}

pub proof fn lemma_ref(m: MirCrate, w: Wit, e: EEnv, mem: Mem, pl: Pl, q: SP, shared: bool, dt: Ty)
    requires minv(m, w, mem), pg(m, w, pl, q), ref_st(m, q, shared, dt),
    ensures rg(m, w, dt, rref(m, e, mem, pl, shared, dt)),
{
    let p = match pl.p.prov {
        Some(Prov::Obj { id, since: None, .. }) => if shared && frozen(m, pl.ty, tfuel(m)) { PV { addr: pl.p.addr, prov: Some(Prov::Obj { id, since: Some(mem.log.len()), gd: seq![] }) } } else { pl.p },
        _ => pl.p,
    };
    lemma_cl_ptr(m, w, p, pl.meta);
    lemma_dsz(m, mem, pl.ty, pl.meta, tfuel(m));
    if let Ok((n, al)) = dsz(m, mem, pl.ty, pl.meta, tfuel(m)) { lemma_load(m, w, e.strict, mem, pl.p, n, al); }
}

pub proof fn lemma_discr(m: MirCrate, w: Wit, e: EEnv, mem: Mem, pl: Pl, dt: Ty)
    requires minv(m, w, mem), pok(m, w, pl.p.prov), discr_st(m, pl.ty, dt),
    ensures rg(m, w, dt, rdiscr(m, e, mem, pl, dt)),
{
    let it = prim(m, dt)->Some_0;
    let row = adt_row(m, pl.ty)->Some_0;
    lemma_cl_enc(m, w, 0, pbytes(it), None);
    if row.kind is Enum {
        lemma_pl_active(m, w, e, mem, pl);
        if let Ok(k) = pl_active(m, e, mem, pl) {
            assert(discr_fit(it, row.variants@[k as int]));
            lemma_cl_enc(m, w, row.variants@[k as int].discr->Some_0 as nat, pbytes(it), None);
        }
    }
}

proof fn lemma_repeat(m: MirCrate, w: Wit, bs: Seq<AB>, n: nat, c: nat)
    requires cl(m, w, bs), n == c * bs.len(),
    ensures cl(m, w, Seq::new(n, |i: int| bs[i % bs.len() as int])),
{
    let r = Seq::new(n, |i: int| bs[i % bs.len() as int]);
    assert forall|i: int| 0 <= i < r.len() implies bok(m, w, #[trigger] r[i]) by {
        assert(bs.len() > 0) by (nonlinear_arith) requires n == c * bs.len(), n > 0;
        assert(bok(m, w, bs[i % bs.len() as int]));
    }
}

/// An rvalue of operands.
proof fn lemma_rval_ops(m: MirCrate, w: Wit, e: EEnv, b: Body, mem: Mem, fr: EFr, rv: Rvalue, dt: Ty)
    requires nd_ok(m, w), minv(m, w, mem), lg(m, b, mem, fr.locs), rval_st(m, w, b, rv, dt), !on_place(rv),
    ensures rg(m, w, dt, rval(m, e, b, mem, fr, rv, dt)),
{
    hide(cl);
    hide(minv);
    hide(nd_ok);
    hide(norm_st);
    hide(nf);
    hide(gd_ok);
    hide(place);
    hide(oper);
    hide(get);
    hide(opers);
    hide(rbin);
    hide(rchecked);
    hide(runary);
    hide(rcast);
    hide(ragg);
    hide(bin_st);
    hide(checked_st);
    hide(un_st);
    hide(cast_st);
    hide(agg_st);
    hide(split_ptr);
    hide(oper_st);
    hide(opers_st);
    match rv {
        Rvalue::Use(x, _) => { if x is RuntimeChecks { lemma_cl_enc(m, w, 0, 1, None); } else { lemma_oper(m, w, e, b, mem, fr, x); } },
        Rvalue::BinaryOp(op, x, y) => {
            lemma_oper(m, w, e, b, mem, fr, x);
            lemma_oper(m, w, e, b, mem, fr, y);
            if let (Ok(u), Ok(v)) = (oper(m, e, b, mem, fr, x), oper(m, e, b, mem, fr, y)) { lemma_bin(m, w, mem, op, u, v, dt); }
        },
        Rvalue::CheckedBinaryOp(op, x, y) => {
            lemma_oper(m, w, e, b, mem, fr, x);
            lemma_oper(m, w, e, b, mem, fr, y);
            if let (Ok(u), Ok(v)) = (oper(m, e, b, mem, fr, x), oper(m, e, b, mem, fr, y)) { lemma_checked(m, w, op, u, v, dt); }
        },
        Rvalue::UnaryOp(op, x) => { lemma_oper(m, w, e, b, mem, fr, x); if let Ok(v) = oper(m, e, b, mem, fr, x) { lemma_un(m, w, op, v, dt); } },
        Rvalue::Cast(ck, x, _) => { lemma_oper(m, w, e, b, mem, fr, x); if let Ok(v) = oper(m, e, b, mem, fr, x) { lemma_cast(m, w, e, ck, v, dt); } },
        Rvalue::Aggregate(ak, ops) => {
            lemma_opers(m, w, e, b, mem, fr, ops@, ops@.len());
            if let Ok(vs) = opers(m, e, b, mem, fr, ops@, ops@.len()) { lemma_agg(m, w, ak, vs, opers_st(m, w, b, ops@, ops@.len())->Some_0, dt); }
        },
        Rvalue::Repeat(x, _) => {
            lemma_oper(m, w, e, b, mem, fr, x);
            if let Ok(v) = oper(m, e, b, mem, fr, x) { lemma_repeat(m, w, v.bs, sz(m, dt)->Some_0, arr_len(m, dt)->Some_0); }
        },
        _ => {},
    }
}

/// An rvalue of a place.
proof fn lemma_rval_place(m: MirCrate, w: Wit, e: EEnv, b: Body, mem: Mem, fr: EFr, rv: Rvalue, dt: Ty)
    requires nd_ok(m, w), minv(m, w, mem), lg(m, b, mem, fr.locs), rval_st(m, w, b, rv, dt), on_place(rv),
    ensures rg(m, w, dt, rval(m, e, b, mem, fr, rv, dt)),
{
    hide(cl);
    hide(minv);
    hide(nd_ok);
    hide(norm_st);
    hide(nf);
    hide(gd_ok);
    hide(place);
    hide(oper);
    hide(get);
    hide(rref);
    hide(rdiscr);
    hide(ref_st);
    hide(discr_st);
    hide(place_st);
    hide(dsz_st);
    hide(elem_pl);
    match rv {
        Rvalue::Ref(_, bk, p) => {
            lemma_place(m, w, e, b, mem, fr, p);
            if let Ok(pl) = place(m, e, b, mem, fr, p) { lemma_ref(m, w, e, mem, pl, place_st(m, w, b, p)->Some_0, bk is Shared, dt); }
        },
        Rvalue::Reborrow(_, _, p) => {
            lemma_place(m, w, e, b, mem, fr, p);
            if let Ok(pl) = place(m, e, b, mem, fr, p) { lemma_ref(m, w, e, mem, pl, place_st(m, w, b, p)->Some_0, false, dt); }
        },
        Rvalue::AddressOf(_, p) => { lemma_place(m, w, e, b, mem, fr, p); if let Ok(pl) = place(m, e, b, mem, fr, p) { lemma_cl_ptr(m, w, pl.p, pl.meta); } },
        Rvalue::Len(p) => {
            lemma_place(m, w, e, b, mem, fr, p);
            if let Ok(pl) = place(m, e, b, mem, fr, p) {
                lemma_elem_pl(m, w, mem, pl, 0, place_st(m, w, b, p)->Some_0);
                if let Ok(n) = pl_len(m, pl) { lemma_cl_enc(m, w, (n as u128) as nat, 8, None); }
            }
        },
        Rvalue::Discriminant(p) => { lemma_place(m, w, e, b, mem, fr, p); if let Ok(pl) = place(m, e, b, mem, fr, p) { lemma_discr(m, w, e, mem, pl, dt); } },
        Rvalue::CopyForDeref(p) => { lemma_place(m, w, e, b, mem, fr, p); if let Ok(pl) = place(m, e, b, mem, fr, p) { lemma_get(m, w, e, mem, pl); } },
        _ => {},
    }
}

pub open spec fn on_place(rv: Rvalue) -> bool { rv is Ref || rv is Reborrow || rv is AddressOf || rv is Len || rv is Discriminant || rv is CopyForDeref }

/// **Rvalues.**
pub proof fn lemma_rval(m: MirCrate, w: Wit, e: EEnv, b: Body, mem: Mem, fr: EFr, rv: Rvalue, dt: Ty)
    requires nd_ok(m, w), minv(m, w, mem), lg(m, b, mem, fr.locs), rval_st(m, w, b, rv, dt),
    ensures rg(m, w, dt, rval(m, e, b, mem, fr, rv, dt)),
{
    if on_place(rv) { lemma_rval_place(m, w, e, b, mem, fr, rv, dt); } else { lemma_rval_ops(m, w, e, b, mem, fr, rv, dt); }
}

// ------------------------------------------------------------------ leaf calls

/// What a leaf call for a place of type `dt` answers.
pub open spec fn lr(m: MirCrate, w: Wit, mem: Mem, dt: Ty, r: LRes) -> bool {
    match r { LRes::Val(m1, _, bs) => minv(m, w, m1) && m1.objs.len() >= mem.objs.len() && bg(m, w, dt, bs), LRes::Exit(_) => true, LRes::Err(x) => !(x is Unsup) }
}

proof fn lemma_refused(m: MirCrate, w: Wit, mem: Mem)
    requires minv(m, w, mem),
    ensures minv(m, w, refused(mem)), refused(mem).objs.len() == mem.objs.len() + 1,
{
}

proof fn lemma_heap_alloc(m: MirCrate, w: Wit, e: EEnv, mem: Mem, n: nat, al: nat, fill: Seq<AB>)
    requires minv(m, w, mem), cl(m, w, fill),
    ensures nu(heap_alloc(e, mem, n, al, fill)),
        heap_alloc(e, mem, n, al, fill) matches Ok((m1, p)) ==> minv(m, w, m1) && m1.objs.len() >= mem.objs.len() && pok(m, w, p.prov),
{
    lemma_refused(m, w, mem);
    if let Some(a) = (e.heap)(mshape(mem), n, al) { lemma_new_obj(m, w, mem, Some(a), n, al, OKind::Heap, fill); }
}

proof fn lemma_heap_leaf(m: MirCrate, w: Wit, e: EEnv, mem: Mem, io: Io, l: Leaf, vs: Seq<EV>, ts: Seq<Ty>, dt: Ty)
    requires minv(m, w, mem), vgs(m, w, vs, ts), leaf_st(m, w, l, None, ts, dt), l is Alloc || l is AllocZ || l is Dealloc || l is Realloc,
    ensures lr(m, w, mem, dt, heap_leaf(e, mem, io, l, vs)),
{
    assert(vg(m, w, vs[0], ts[0]));
    lemma_cl_enc(m, w, 0, 0, None);
    match l {
        Leaf::Alloc | Leaf::AllocZ => if let (Ok(n), Ok(al)) = (num_arg(vs[0]), num_arg(vs[1])) {
            let fill = if l is Alloc { blank(n) } else { Seq::new(n, |_i: int| AB::By(0, None)) };
            lemma_heap_alloc(m, w, e, mem, n, al, fill);
            if let Ok((_, p)) = heap_alloc(e, mem, n, al, fill) { lemma_cl_ptr(m, w, p, None); }
        },
        Leaf::Dealloc => { lemma_split_ptr(m, w, vs[0].bs); if let (Ok(p), Ok(n), Ok(al)) = (ptr_arg(vs[0]), num_arg(vs[1]), num_arg(vs[2])) { if let Ok(id) = block_of(e, mem, p, n, al) { lemma_kill(m, w, mem, id); } } },
        _ => {
            lemma_split_ptr(m, w, vs[0].bs);
            if let (Ok(p), Ok(n), Ok(al), Ok(n2)) = (ptr_arg(vs[0]), num_arg(vs[1]), num_arg(vs[2]), num_arg(vs[3])) {
                if let Ok(id) = block_of(e, mem, p, n, al) {
                    let old = mem.objs[id as int].bytes;
                    assert(pok(m, w, p.prov) && known(m, w, id));
                    assert(cl(m, w, old));
                    lemma_kill(m, w, mem, id);
                    lemma_refused(m, w, mem);
                    let fill = Seq::new(n2, |i: int| if i < n { old[i] } else { AB::Un });
                    assert(old.len() == n);
                    lemma_heap_alloc(m, w, e, kill(mem, id), n2, al, fill);
                    if let Ok((_, q)) = heap_alloc(e, kill(mem, id), n2, al, fill) { lemma_cl_ptr(m, w, q, None); }
                }
            }
        },
    }
}

proof fn lemma_kwrite(m: MirCrate, w: Wit, mem: Mem, a: nat, n: nat, bs: Seq<u8>)
    requires minv(m, w, mem),
    ensures minv(m, w, kwrite(mem, a, n, bs)), kwrite(mem, a, n, bs).objs.len() == mem.objs.len(),
{
    broadcast use lemma_find_spec;
    if n > 0 {
        if let Some(k) = obj_at(mem, a, n, true) {
            let m1 = kwrite(mem, a, n, bs);
            let s = Seq::new(n, |i: int| if i < bs.len() { AB::By(bs[i], None) } else { AB::Un });
            let off = (a - mem.objs[k as int].addr) as nat;
            assert(cl(m, w, s));
            assert forall|j: int| 0 <= j < m1.objs.len() && known(m, w, j as nat) implies cl(m, w, (#[trigger] m1.objs[j]).bytes) by {
                assert(cl(m, w, mem.objs[j].bytes));
                if j == k { lemma_cl_over(m, w, mem.objs[j].bytes, off, s); }
            }
        }
    }
}

proof fn lemma_write_outs(m: MirCrate, w: Wit, mem: Mem, outs: Seq<(nat, nat)>, ns: Seq<nat>, got: Seq<u8>, k: nat)
    requires minv(m, w, mem),
    ensures minv(m, w, write_outs(mem, outs, ns, got, k)), write_outs(mem, outs, ns, got, k).objs.len() == mem.objs.len(),
    decreases k,
{
    if k == 0 || k > outs.len() || k > ns.len() {} else {
        lemma_write_outs(m, w, mem, outs, ns, got, (k - 1) as nat);
        let at = total(ns, (k - 1) as nat);
        lemma_kwrite(m, w, write_outs(mem, outs, ns, got, (k - 1) as nat), outs[k - 1].0, outs[k - 1].1, got.subrange(at as int, (at + ns[k - 1]) as int));
    }
}

proof fn lemma_sys_leaf(m: MirCrate, w: Wit, e: EEnv, mem: Mem, io: Io, vs: Seq<EV>, dt: Ty)
    requires minv(m, w, mem), sz(m, dt) == Some(8nat),
    ensures lr(m, w, mem, dt, sys_leaf(e, mem, io, vs)),
{
    let nr = num_arg(vs[0])->Ok_0;
    let a = Seq::new(6, |i: int| num_arg(vs[i + 1])->Ok_0);
    if nr == nr_mmap() { lemma_cl_enc(m, w, (e.map)(mem.maps, a[1]), 8, None); } else if let Some(c) = scall(mem, nr, a) {
        let r = (e.io)(io, IoCall { nr: nr as u64, args: c.args, sent: c.sent });
        lemma_cl_enc(m, w, r.ret as nat, 8, None);
        if let Some(ns) = delivered(nr, c.outs, r) { lemma_write_outs(m, w, mem, c.outs, ns, r.got, ns.len()); }
    }
}

proof fn lemma_int_leaf(m: MirCrate, w: Wit, l: Leaf, vs: Seq<EV>, ts: Seq<Ty>, dt: Ty)
    requires vgs(m, w, vs, ts), leaf_st(m, w, l, None, ts, dt), l is SatAdd || l is SatSub || l is Ctpop || l is Cttz || l is Ctlz || l is Bswap || l is ExactDiv,
    ensures rg(m, w, dt, int_leaf(m, l, vs)),
{
    assert(vg(m, w, vs[0], ts[0]));
    if vs.len() == 2 { assert(vg(m, w, vs[1], ts[1])); }
    let it = prim(m, vs[0].ty)->Some_0;
    if let (Ok(a), Ok(c)) = (int_val(vs[0].bs), if vs.len() == 2 { int_val(vs[1].bs) } else { Ok(0u128) }) {
        let (x, y) = (ival(it, a), ival(it, c));
        lemma_cl_enc(m, w, clamp(it, x + y) as nat, pbytes(it), None);
        lemma_cl_enc(m, w, clamp(it, x - y) as nat, pbytes(it), None);
        lemma_cl_enc(m, w, ones(a as nat, ctcore::sem::bits(it)), 4, None);
        lemma_cl_enc(m, w, zeros(a as nat, ctcore::sem::bits(it)), 4, None);
        lemma_cl_enc(m, w, leads(a as nat, ctcore::sem::bits(it)), 4, None);
        lemma_cl_enc(m, w, trunc(it, x / y) as nat, pbytes(it), None);
        let r = vs[0].bs.reverse();
        assert forall|i: int| 0 <= i < r.len() implies bok(m, w, #[trigger] r[i]) by { assert(bok(m, w, vs[0].bs[r.len() - 1 - i])); }
    }
}

pub proof fn lemma_copy_mem(m: MirCrate, w: Wit, e: EEnv, mem: Mem, t: Ty, src: PV, dst: PV, n: nat, ap: bool)
    requires minv(m, w, mem), pok(m, w, src.prov), szal(m, t) is Some,
    ensures nu(copy_mem(m, e, mem, t, src, dst, n, ap)), copy_mem(m, e, mem, t, src, dst, n, ap) matches Ok(m1) ==> minv(m, w, m1) && m1.objs.len() == mem.objs.len(),
{
    let (z, al) = szal(m, t)->Some_0;
    lemma_load(m, w, e.strict, mem, src, n * z, al);
    if let Ok(bs) = load(e.strict, mem, src, n * z, al) { lemma_store(m, w, e.strict, mem, dst, bs, al); }
}

proof fn lemma_swap(m: MirCrate, w: Wit, e: EEnv, mem: Mem, t: Ty, p: PV, q: PV)
    requires nd_ok(m, w), minv(m, w, mem), pok(m, w, p.prov), pok(m, w, q.prov), rank(w, t) > 0,
    ensures nu(swap(m, e, mem, t, p, q)), swap(m, e, mem, t, p, q) matches Ok(m1) ==> minv(m, w, m1) && m1.objs.len() == mem.objs.len(),
{
    lemma_get(m, w, e, mem, at_ty(p, t));
    lemma_get(m, w, e, mem, at_ty(q, t));
    if let (Ok(x), Ok(y)) = (get(m, e, mem, at_ty(p, t)), get(m, e, mem, at_ty(q, t))) {
        lemma_set(m, w, e, mem, at_ty(p, t), y.bs);
        if let Ok(m1) = set(m, e, mem, at_ty(p, t), y.bs) { lemma_set(m, w, e, m1, at_ty(q, t), x.bs); }
    }
}

proof fn lemma_cxchg(m: MirCrate, w: Wit, e: EEnv, mem: Mem, t: Ty, p: PV, old: EV, new: EV, dt: Ty)
    requires nd_ok(m, w), minv(m, w, mem), pok(m, w, p.prov), rank(w, t) > 0, bg(m, w, t, new.bs), sz(m, dt) is Some,
        layout(m, dt) matches Some(y) && (offs_of(y.fields) matches Some(os) && os.len() == 2 && fit(m, t, os, 0, sz(m, dt)->Some_0) && (off_at(os, 1) matches Some(o) && o + 1 <= sz(m, dt)->Some_0)),
    ensures nu(cxchg(m, e, mem, t, p, old, new, dt)), cxchg(m, e, mem, t, p, old, new, dt) matches Ok((m1, bs)) ==> minv(m, w, m1) && m1.objs.len() == mem.objs.len() && bg(m, w, dt, bs),
{
    let pl = at_ty(p, t);
    lemma_get(m, w, e, mem, pl);
    lemma_set(m, w, e, mem, pl, new.bs);
    if let Ok(x) = get(m, e, mem, pl) {
        let os = offs_of(layout(m, dt)->Some_0.fields)->Some_0;
        let n = sz(m, dt)->Some_0;
        if let (Some(a), Some(c)) = (dec(x.bs), dec(old.bs)) {
            let f: nat = if a == c { 1 } else { 0 };
            lemma_cl_enc(m, w, f, 1, None);
            let vs = seq![x, EV { ty: t, bs: enc(f, 1, None) }];
            assert forall|i: int| 0 <= i < vs.len() implies cl(m, w, (#[trigger] vs[i]).bs) && (off_at(os, i as nat) matches Some(o) && o + vs[i].bs.len() <= n) by { if i == 0 {} else { assert(i == 1); } }
            lemma_build(m, w, os, vs, n, 2);
        }
    }
}

proof fn lemma_prim_sz(m: MirCrate, w: Wit, t: Ty)
    requires nd_ok(m, w), rank(w, t) > 0, prim(m, t) is Some,
    ensures sz(m, t) == Some(pbytes(prim(m, t)->Some_0)),
{
    assert(norm_st(m, w, t));
}

proof fn lemma_int(m: MirCrate, w: Wit, v: EV, t: Ty)
    requires vg(m, w, v, t), prim(m, t) is Some,
    ensures int_val(v.bs) is Ok,
{
}

/// An argument as a number or a pointer.
proof fn lemma_arg(m: MirCrate, w: Wit, v: EV, t: Ty)
    requires vg(m, w, v, t),
    ensures prim(m, t) is Some ==> int_val(v.bs) is Ok, psz(m, t) ==> nu(ptr_arg(v)) && (ptr_arg(v) matches Ok(p) ==> pok(m, w, p.prov)),
{
    if psz(m, t) { lemma_split_ptr(m, w, v.bs); }
}

proof fn lemma_fill(m: MirCrate, w: Wit, n: nat, b: u8)
    ensures cl(m, w, Seq::new(n, |_i: int| AB::By(b, None))),
{
}

// What `leaf_st` says of a leaf that takes a pointer, one lemma for each: its cases and `ptr_leaf`'s together are too many
// for one query.

proof fn lemma_f_swap(m: MirCrate, w: Wit, t: Ty, ts: Seq<Ty>, dt: Ty, n: nat)
    requires leaf_st(m, w, Leaf::Swap, Some(t), ts, dt), sz(m, dt) == Some(n),
    ensures ts.len() == 2, szal(m, t) is Some, rank(w, t) > 0, psz(m, ts[1]), n == 0,
{
}

proof fn lemma_f_writebytes(m: MirCrate, w: Wit, t: Ty, ts: Seq<Ty>, dt: Ty, n: nat)
    requires leaf_st(m, w, Leaf::WriteBytes, Some(t), ts, dt), sz(m, dt) == Some(n),
    ensures ts.len() == 3, szal(m, t) is Some, prim(m, ts[1]) is Some, n == 0,
{
}

proof fn lemma_f_copy(m: MirCrate, w: Wit, t: Ty, ts: Seq<Ty>, dt: Ty, n: nat)
    requires leaf_st(m, w, Leaf::Copy, Some(t), ts, dt), sz(m, dt) == Some(n),
    ensures ts.len() == 3, szal(m, t) is Some, psz(m, ts[1]), n == 0,
{
}

proof fn lemma_f_store(m: MirCrate, w: Wit, t: Ty, ts: Seq<Ty>, dt: Ty, n: nat)
    requires leaf_st(m, w, Leaf::Store, Some(t), ts, dt), sz(m, dt) == Some(n),
    ensures ts.len() == 2, szal(m, t) is Some, sz(m, ts[1]) == sz(m, t), n == 0,
{
}

proof fn lemma_f_xchg(m: MirCrate, w: Wit, t: Ty, ts: Seq<Ty>, dt: Ty, n: nat)
    requires leaf_st(m, w, Leaf::Xchg, Some(t), ts, dt), sz(m, dt) == Some(n),
    ensures ts.len() == 2, szal(m, t) is Some, rank(w, t) > 0, sz(m, ts[1]) == sz(m, t), sz(m, t) == Some(n),
{
}

proof fn lemma_f_cxchg(m: MirCrate, w: Wit, t: Ty, ts: Seq<Ty>, dt: Ty, n: nat)
    requires leaf_st(m, w, Leaf::Cxchg, Some(t), ts, dt), sz(m, dt) == Some(n),
    ensures ts.len() == 3, szal(m, t) is Some, rank(w, t) > 0, sz(m, ts[2]) == sz(m, t), layout(m, dt) matches Some(y) && (offs_of(y.fields) matches Some(os) && os.len() == 2 && fit(m, t, os, 0, n) && (off_at(os, 1) matches Some(o) && o + 1 <= n)),
{
}

proof fn lemma_f_xsub(m: MirCrate, w: Wit, t: Ty, ts: Seq<Ty>, dt: Ty, n: nat)
    requires leaf_st(m, w, Leaf::Xsub, Some(t), ts, dt), sz(m, dt) == Some(n),
    ensures ts.len() == 2, szal(m, t) is Some, rank(w, t) > 0, prim(m, t) is Some, prim(m, ts[1]) is Some, sz(m, t) == Some(n),
{
}

proof fn lemma_f_ptrdist(m: MirCrate, w: Wit, t: Ty, ts: Seq<Ty>, dt: Ty, n: nat)
    requires leaf_st(m, w, Leaf::PtrDist, Some(t), ts, dt), sz(m, dt) == Some(n),
    ensures ts.len() == 2, szal(m, t) is Some, psz(m, ts[1]), n == 8,
{
}

proof fn lemma_f_arithoffset(m: MirCrate, w: Wit, t: Ty, ts: Seq<Ty>, dt: Ty, n: nat)
    requires leaf_st(m, w, Leaf::ArithOffset, Some(t), ts, dt), sz(m, dt) == Some(n),
    ensures ts.len() == 2, szal(m, t) is Some, prim(m, ts[1]) is Some, n == 8,
{
}

proof fn lemma_f_raweq(m: MirCrate, w: Wit, t: Ty, ts: Seq<Ty>, dt: Ty, n: nat)
    requires leaf_st(m, w, Leaf::RawEq, Some(t), ts, dt), sz(m, dt) == Some(n),
    ensures ts.len() == 2, szal(m, t) is Some, psz(m, ts[1]), n == 1,
{
}

proof fn lemma_f_load(m: MirCrate, w: Wit, t: Ty, ts: Seq<Ty>, dt: Ty, n: nat)
    requires leaf_st(m, w, Leaf::Load, Some(t), ts, dt), sz(m, dt) == Some(n),
    ensures ts.len() == 1, szal(m, t) is Some, rank(w, t) > 0, sz(m, t) == Some(n),
{
}

proof fn lemma_l_swap(m: MirCrate, w: Wit, e: EEnv, mem: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, ts: Seq<Ty>, dt: Ty, n: nat)
    requires nd_ok(m, w), minv(m, w, mem), pok(m, w, p.prov), vgs(m, w, vs, ts), ts.len() == 2, szal(m, t) is Some, sz(m, dt) == Some(n), rank(w, t) > 0, psz(m, ts[1]), n == 0,
    ensures lr(m, w, mem, dt, ptr_leaf(m, e, mem, io, Leaf::Swap, t, p, vs, dt)),
{
    lemma_arg(m, w, vs[1], ts[1]);
    lemma_cl_enc(m, w, 0, 0, None);
    let (z, al) = szal(m, t)->Some_0;
    let pl = at_ty(p, t);
    if let Ok(q) = ptr_arg(vs[1]) { lemma_swap(m, w, e, mem, t, p, q); }
}

proof fn lemma_l_writebytes(m: MirCrate, w: Wit, e: EEnv, mem: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, ts: Seq<Ty>, dt: Ty, n: nat)
    requires nd_ok(m, w), minv(m, w, mem), pok(m, w, p.prov), vgs(m, w, vs, ts), ts.len() == 3, szal(m, t) is Some, sz(m, dt) == Some(n), prim(m, ts[1]) is Some, n == 0,
    ensures lr(m, w, mem, dt, ptr_leaf(m, e, mem, io, Leaf::WriteBytes, t, p, vs, dt)),
{
    lemma_arg(m, w, vs[1], ts[1]);
    lemma_arg(m, w, vs[2], ts[2]);
    lemma_cl_enc(m, w, 0, 0, None);
    let (z, al) = szal(m, t)->Some_0;
    let pl = at_ty(p, t);
    if let (Ok(b), Ok(k)) = (int_val(vs[1].bs), num_arg(vs[2])) { lemma_fill(m, w, k * z, b as u8); lemma_store(m, w, e.strict, mem, p, Seq::new(k * z, |_i: int| AB::By(b as u8, None)), al); }
}

proof fn lemma_l_copy(m: MirCrate, w: Wit, e: EEnv, mem: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, ts: Seq<Ty>, dt: Ty, n: nat)
    requires nd_ok(m, w), minv(m, w, mem), pok(m, w, p.prov), vgs(m, w, vs, ts), ts.len() == 3, szal(m, t) is Some, sz(m, dt) == Some(n), psz(m, ts[1]), n == 0,
    ensures lr(m, w, mem, dt, ptr_leaf(m, e, mem, io, Leaf::Copy, t, p, vs, dt)),
{
    lemma_arg(m, w, vs[1], ts[1]);
    lemma_arg(m, w, vs[2], ts[2]);
    lemma_cl_enc(m, w, 0, 0, None);
    let (z, al) = szal(m, t)->Some_0;
    let pl = at_ty(p, t);
    if let (Ok(q), Ok(k)) = (ptr_arg(vs[1]), num_arg(vs[2])) { lemma_copy_mem(m, w, e, mem, t, p, q, k, false); }
}

proof fn lemma_l_store(m: MirCrate, w: Wit, e: EEnv, mem: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, ts: Seq<Ty>, dt: Ty, n: nat)
    requires nd_ok(m, w), minv(m, w, mem), pok(m, w, p.prov), vgs(m, w, vs, ts), ts.len() == 2, szal(m, t) is Some, sz(m, dt) == Some(n), sz(m, ts[1]) == sz(m, t), n == 0,
    ensures lr(m, w, mem, dt, ptr_leaf(m, e, mem, io, Leaf::Store, t, p, vs, dt)),
{
    lemma_arg(m, w, vs[1], ts[1]);
    lemma_cl_enc(m, w, 0, 0, None);
    let (z, al) = szal(m, t)->Some_0;
    let pl = at_ty(p, t);
    lemma_set(m, w, e, mem, pl, vs[1].bs);
}

proof fn lemma_l_xchg(m: MirCrate, w: Wit, e: EEnv, mem: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, ts: Seq<Ty>, dt: Ty, n: nat)
    requires nd_ok(m, w), minv(m, w, mem), pok(m, w, p.prov), vgs(m, w, vs, ts), ts.len() == 2, szal(m, t) is Some, sz(m, dt) == Some(n), rank(w, t) > 0, sz(m, ts[1]) == sz(m, t), sz(m, t) == Some(n),
    ensures lr(m, w, mem, dt, ptr_leaf(m, e, mem, io, Leaf::Xchg, t, p, vs, dt)),
{
    lemma_arg(m, w, vs[1], ts[1]);
    lemma_cl_enc(m, w, 0, 0, None);
    let (z, al) = szal(m, t)->Some_0;
    let pl = at_ty(p, t);
    lemma_get(m, w, e, mem, pl); lemma_set(m, w, e, mem, pl, vs[1].bs);
}

proof fn lemma_l_cxchg(m: MirCrate, w: Wit, e: EEnv, mem: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, ts: Seq<Ty>, dt: Ty, n: nat)
    requires nd_ok(m, w), minv(m, w, mem), pok(m, w, p.prov), vgs(m, w, vs, ts), ts.len() == 3, szal(m, t) is Some, sz(m, dt) == Some(n), rank(w, t) > 0, sz(m, ts[2]) == sz(m, t), layout(m, dt) matches Some(y) && (offs_of(y.fields) matches Some(os) && os.len() == 2 && fit(m, t, os, 0, n) && (off_at(os, 1) matches Some(o) && o + 1 <= n)),
    ensures lr(m, w, mem, dt, ptr_leaf(m, e, mem, io, Leaf::Cxchg, t, p, vs, dt)),
{
    lemma_arg(m, w, vs[1], ts[1]);
    lemma_arg(m, w, vs[2], ts[2]);
    lemma_cl_enc(m, w, 0, 0, None);
    let (z, al) = szal(m, t)->Some_0;
    let pl = at_ty(p, t);
    lemma_cxchg(m, w, e, mem, t, p, vs[1], vs[2], dt);
}

proof fn lemma_l_xsub(m: MirCrate, w: Wit, e: EEnv, mem: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, ts: Seq<Ty>, dt: Ty, n: nat)
    requires nd_ok(m, w), minv(m, w, mem), pok(m, w, p.prov), vgs(m, w, vs, ts), ts.len() == 2, szal(m, t) is Some, sz(m, dt) == Some(n), rank(w, t) > 0, prim(m, t) is Some, prim(m, ts[1]) is Some, sz(m, t) == Some(n),
    ensures lr(m, w, mem, dt, ptr_leaf(m, e, mem, io, Leaf::Xsub, t, p, vs, dt)),
{
    lemma_arg(m, w, vs[1], ts[1]);
    lemma_cl_enc(m, w, 0, 0, None);
    let (z, al) = szal(m, t)->Some_0;
    let pl = at_ty(p, t);
    lemma_get(m, w, e, mem, pl);
    lemma_prim_sz(m, w, t);
    if let Ok(v) = get(m, e, mem, pl) { lemma_int(m, w, v, t); }
    if let (Ok(v), Ok(c)) = (get(m, e, mem, pl), int_val(vs[1].bs)) {
        let it = prim(m, t)->Some_0;
        let r = trunc(it, int_val(v.bs)->Ok_0 - c);
        lemma_cl_enc(m, w, r as nat, pbytes(it), None);
        lemma_set(m, w, e, mem, pl, enc_int(it, r));
    }
}

proof fn lemma_l_ptrdist(m: MirCrate, w: Wit, e: EEnv, mem: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, ts: Seq<Ty>, dt: Ty, n: nat)
    requires nd_ok(m, w), minv(m, w, mem), pok(m, w, p.prov), vgs(m, w, vs, ts), ts.len() == 2, szal(m, t) is Some, sz(m, dt) == Some(n), psz(m, ts[1]), n == 8,
    ensures lr(m, w, mem, dt, ptr_leaf(m, e, mem, io, Leaf::PtrDist, t, p, vs, dt)),
{
    lemma_arg(m, w, vs[1], ts[1]);
    lemma_cl_enc(m, w, 0, 0, None);
    let (z, al) = szal(m, t)->Some_0;
    let pl = at_ty(p, t);
    if let Ok(q) = ptr_arg(vs[1]) { lemma_cl_enc(m, w, 0, 8, None); lemma_cl_enc(m, w, ((p.addr - q.addr) / z as int) as nat, 8, None); }
}

proof fn lemma_l_arithoffset(m: MirCrate, w: Wit, e: EEnv, mem: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, ts: Seq<Ty>, dt: Ty, n: nat)
    requires nd_ok(m, w), minv(m, w, mem), pok(m, w, p.prov), vgs(m, w, vs, ts), ts.len() == 2, szal(m, t) is Some, sz(m, dt) == Some(n), prim(m, ts[1]) is Some, n == 8,
    ensures lr(m, w, mem, dt, ptr_leaf(m, e, mem, io, Leaf::ArithOffset, t, p, vs, dt)),
{
    lemma_arg(m, w, vs[1], ts[1]);
    lemma_cl_enc(m, w, 0, 0, None);
    let (z, al) = szal(m, t)->Some_0;
    let pl = at_ty(p, t);
    if let Ok(i) = int_val(vs[1].bs) {
        lemma_cl_ptr(m, w, PV { addr: ((p.addr + ival(CTy::Isize, i) * z) % 0x1_0000_0000_0000_0000) as nat, prov: p.prov }, None);
    }
}

proof fn lemma_l_raweq(m: MirCrate, w: Wit, e: EEnv, mem: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, ts: Seq<Ty>, dt: Ty, n: nat)
    requires nd_ok(m, w), minv(m, w, mem), pok(m, w, p.prov), vgs(m, w, vs, ts), ts.len() == 2, szal(m, t) is Some, sz(m, dt) == Some(n), psz(m, ts[1]), n == 1,
    ensures lr(m, w, mem, dt, ptr_leaf(m, e, mem, io, Leaf::RawEq, t, p, vs, dt)),
{
    lemma_arg(m, w, vs[1], ts[1]);
    lemma_cl_enc(m, w, 0, 0, None);
    let (z, al) = szal(m, t)->Some_0;
    let pl = at_ty(p, t);
    if let Ok(q) = ptr_arg(vs[1]) {
        lemma_load(m, w, e.strict, mem, p, z, al);
        lemma_load(m, w, e.strict, mem, q, z, al);
        lemma_cl_enc(m, w, 0, 1, None);
        lemma_cl_enc(m, w, 1, 1, None);
    }
}

proof fn lemma_l_load(m: MirCrate, w: Wit, e: EEnv, mem: Mem, io: Io, t: Ty, p: PV, vs: Seq<EV>, ts: Seq<Ty>, dt: Ty, n: nat)
    requires nd_ok(m, w), minv(m, w, mem), pok(m, w, p.prov), vgs(m, w, vs, ts), ts.len() == 1, szal(m, t) is Some, sz(m, dt) == Some(n), rank(w, t) > 0, sz(m, t) == Some(n),
    ensures lr(m, w, mem, dt, ptr_leaf(m, e, mem, io, Leaf::Load, t, p, vs, dt)),
{
    lemma_cl_enc(m, w, 0, 0, None);
    let (z, al) = szal(m, t)->Some_0;
    let pl = at_ty(p, t);
    lemma_get(m, w, e, mem, pl);
}

proof fn lemma_l_cmp(m: MirCrate, w: Wit, e: EEnv, mem: Mem, vs: Seq<EV>, ts: Seq<Ty>)
    requires nd_ok(m, w), minv(m, w, mem), vgs(m, w, vs, ts), ts.len() == 3, psz(m, ts[0]), psz(m, ts[1]),
    ensures nu(cmp_mem(e, mem, vs[0], vs[1], vs[2])), cmp_mem(e, mem, vs[0], vs[1], vs[2]) matches Ok(bs) ==> bs.len() == 4 && cl(m, w, bs),
{
    lemma_arg(m, w, vs[0], ts[0]);
    lemma_arg(m, w, vs[1], ts[1]);
    if let (Ok(p), Ok(q), Ok(n)) = (ptr_arg(vs[0]), ptr_arg(vs[1]), num_arg(vs[2])) {
        lemma_load(m, w, e.strict, mem, p, n, 1);
        lemma_load(m, w, e.strict, mem, q, n, 1);
        if let (Ok(x), Ok(y)) = (load(e.strict, mem, p, n, 1), load(e.strict, mem, q, n, 1)) { lemma_cl_enc(m, w, (e.cmp)(nums(x), nums(y)), 4, None); }
    }
}

/// **Leaf calls.**
pub proof fn lemma_leaf(m: MirCrate, w: Wit, e: EEnv, mem: Mem, io: Io, l: Leaf, g: Option<GenericArgs>, vs: Seq<EV>, ts: Seq<Ty>, dt: Ty)
    requires nd_ok(m, w), minv(m, w, mem), vgs(m, w, vs, ts), leaf_st(m, w, l, ty_arg(g), ts, dt),
    ensures lr(m, w, mem, dt, leaf(m, e, mem, io, l, g, vs, dt)),
{
    lemma_cl_enc(m, w, 0, 0, None);
    if vs.len() > 0 { assert(vg(m, w, vs[0], ts[0])); if vs[0].bs.len() == 8 || vs[0].bs.len() == 16 { lemma_split_ptr(m, w, vs[0].bs); } }
    match l {
        Leaf::Nop => {},
        Leaf::Syscall => { lemma_sys_leaf(m, w, e, mem, io, vs, dt); },
        Leaf::Alloc | Leaf::AllocZ | Leaf::Dealloc | Leaf::Realloc => { lemma_heap_leaf(m, w, e, mem, io, l, vs, ts, dt); },
        Leaf::SatAdd | Leaf::SatSub | Leaf::Ctpop | Leaf::Cttz | Leaf::Ctlz | Leaf::Bswap | Leaf::ExactDiv => { lemma_int_leaf(m, w, l, vs, ts, dt); },
        Leaf::Select => { assert(vg(m, w, vs[1], ts[1]) && vg(m, w, vs[2], ts[2])); },
        Leaf::Known => { lemma_cl_enc(m, w, 0, 1, None); },
        Leaf::Cmp => { lemma_l_cmp(m, w, e, mem, vs, ts); },
        Leaf::Exit => {},
        Leaf::Inhabited => {},
        Leaf::ZeroValid => {
            let t = ty_arg(g)->Some_0;
            assert(norm_st(m, w, t));
            lemma_norm(m, w, t, Seq::new(sz(m, t)->Some_0, |_i: int| AB::By(0, None)), tfuel(m));
        },
        Leaf::SizeOf | Leaf::AlignOf => {
            let t = ty_arg(g)->Some_0;
            if let Ok((_, d)) = split_ptr(vs[0].bs) {
                lemma_dsz(m, mem, t, d, tfuel(m));
                if let Ok((n, al)) = dsz(m, mem, t, d, tfuel(m)) { lemma_cl_enc(m, w, if l is SizeOf { n } else { al }, 8, None); }
            }
        },
        _ => { if let Ok(p) = ptr_arg(vs[0]) {
            let t = ty_arg(g)->Some_0;
            let n = sz(m, dt)->Some_0;
            match l {
                Leaf::Swap => { lemma_f_swap(m, w, t, ts, dt, n); lemma_l_swap(m, w, e, mem, io, t, p, vs, ts, dt, n); },
                Leaf::WriteBytes => { lemma_f_writebytes(m, w, t, ts, dt, n); lemma_l_writebytes(m, w, e, mem, io, t, p, vs, ts, dt, n); },
                Leaf::Copy => { lemma_f_copy(m, w, t, ts, dt, n); lemma_l_copy(m, w, e, mem, io, t, p, vs, ts, dt, n); },
                Leaf::Store => { lemma_f_store(m, w, t, ts, dt, n); lemma_l_store(m, w, e, mem, io, t, p, vs, ts, dt, n); },
                Leaf::Xchg => { lemma_f_xchg(m, w, t, ts, dt, n); lemma_l_xchg(m, w, e, mem, io, t, p, vs, ts, dt, n); },
                Leaf::Cxchg => { lemma_f_cxchg(m, w, t, ts, dt, n); lemma_l_cxchg(m, w, e, mem, io, t, p, vs, ts, dt, n); },
                Leaf::Xsub => { lemma_f_xsub(m, w, t, ts, dt, n); lemma_l_xsub(m, w, e, mem, io, t, p, vs, ts, dt, n); },
                Leaf::PtrDist => { lemma_f_ptrdist(m, w, t, ts, dt, n); lemma_l_ptrdist(m, w, e, mem, io, t, p, vs, ts, dt, n); },
                Leaf::ArithOffset => { lemma_f_arithoffset(m, w, t, ts, dt, n); lemma_l_arithoffset(m, w, e, mem, io, t, p, vs, ts, dt, n); },
                Leaf::RawEq => { lemma_f_raweq(m, w, t, ts, dt, n); lemma_l_raweq(m, w, e, mem, io, t, p, vs, ts, dt, n); },
                Leaf::Load => { lemma_f_load(m, w, t, ts, dt, n); lemma_l_load(m, w, e, mem, io, t, p, vs, ts, dt, n); },
                _ => {},
            }
        } },
    }
}

} // verus!
