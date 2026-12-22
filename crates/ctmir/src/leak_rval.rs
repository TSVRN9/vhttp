//! **The rule of an rvalue**, all of them in one (`rval_to`), and its lemma. The pieces are in `leak_rv`.
#[allow(unused_imports)]
use crate::leak_ev::*;
#[allow(unused_imports)]
use crate::leak_mem::*;
#[allow(unused_imports)]
use crate::leak_rv::*;
#[allow(unused_imports)]
use crate::leak_val::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, const_usize, in_range, layout, offs_of, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::lemma_enc;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{binop, ival};
#[allow(unused_imports)]
use ctcore::syntax::{BinOp as COp, IntTy as CTy};
use vstd::prelude::*;

verus! {

pub open spec fn pbs(ks: Seq<Seq<Cb>>) -> bool { forall|i: int| 0 <= i < ks.len() ==> pb(#[trigger] ks[i]) }

pub proof fn lemma_vls_pub(ks: Seq<Seq<Cb>>, us: Seq<EV>, vs: Seq<EV>)
    requires
        vls(ks, us, vs),
        pbs(ks),
    ensures
        us == vs,
{
    assert forall|i: int| 0 <= i < us.len() implies us[i] == vs[i] by {
        assert(us[i].ty == vs[i].ty);
        assert(pb(ks[i]));
        lemma_lo_pub(ks[i], us[i].bs, vs[i].bs);
    }
    assert(us =~= vs);
}

// ------------------------------------------------------------------ aggregates

/// Where the parts of an aggregate go.
pub open spec fn agg_at(m: MirCrate, ak: AggregateKind, n: nat, dt: Ty) -> Option<Seq<Option<nat>>> {
    match ak {
        AggregateKind::Array(_) => match elem(m, dt) { Some((_, z)) => Some(strides(z, n)), None => None },
        AggregateKind::Tuple | AggregateKind::Closure(_, _) => match offs_of(layout(m, dt)->Some_0.fields) { Some(os) => Some(offs(os, n)), None => None },
        AggregateKind::Adt(_, k, _, _, act) => match act {
            Some(_) => Some(strides(0, n)),
            None => match var_offs(layout(m, dt)->Some_0, k as nat) { Some(os) => Some(offs(os, n)), None => None },
        },
        _ => None,
    }
}

/// The tag of a `t` lies in `n` bytes.
pub open spec fn tag_in(m: MirCrate, t: Ty, n: nat) -> bool { layout(m, t) matches Some(l) ==> (tag_at(l) matches Some((off, z, _)) ==> off + z <= n) }

pub open spec fn agg_to(m: MirCrate, ak: AggregateKind, ks: Seq<Seq<Cb>>, k: Seq<Cb>, dt: Ty) -> bool {
    pbs(ks) || !(ak is RawPtr) && tag_in(m, dt, k.len()) && (agg_at(m, ak, ks.len(), dt) matches Some(os) ==> parts_to(os, ks, k))
}

proof fn lemma_typed(m: MirCrate, t: Ty, j: nat, ks: Seq<Seq<Cb>>, us: Seq<EV>, vs: Seq<EV>)
    requires
        vls(ks, us, vs),
    ensures
        typed(m, t, j, us) == typed(m, t, j, vs),
        forall|i: int| #![trigger us[i]] #![trigger vs[i]] 0 <= i < us.len() ==> us[i].ty == vs[i].ty,
{
    assert forall|i: int| #![trigger us[i]] #![trigger vs[i]] 0 <= i < us.len() implies us[i].ty == vs[i].ty by { }
}

pub proof fn lemma_ragg(m: MirCrate, ak: AggregateKind, us: Seq<EV>, vs: Seq<EV>, dt: Ty, ks: Seq<Seq<Cb>>, k: Seq<Cb>)
    requires
        vls(ks, us, vs),
        agg_to(m, ak, ks, k, dt),
        szal(m, dt) matches Some((n, _)) ==> k.len() == n,
        out_to(k, ragg(m, ak, us, dt)),
    ensures
        rb(k, ragg(m, ak, us, dt), ragg(m, ak, vs, dt)),
{
    if pbs(ks) { lemma_vls_pub(ks, us, vs); } else if szal(m, dt) is Some && layout(m, dt) is Some {
        let l = layout(m, dt)->Some_0;
        match ak {
            AggregateKind::Array(_) => if let Some((x, z)) = elem(m, dt) {
                lemma_typed(m, dt, 0, ks, us, vs);
                lemma_build_arr(z, ks, k, us, vs, us.len());
            },
            AggregateKind::Tuple | AggregateKind::Closure(_, _) => if let Some(os) = offs_of(l.fields) {
                lemma_typed(m, dt, 0, ks, us, vs);
                lemma_build(os, ks, k, us, vs, us.len());
            },
            AggregateKind::Adt(_, v, _, _, act) => match act {
                Some(_) => if us.len() == 1 { lemma_union(ks, k, us, vs); },
                None => if let Some(os) = var_offs(l, v as nat) {
                    lemma_typed(m, dt, v as nat, ks, us, vs);
                    lemma_build(os, ks, k, us, vs, us.len());
                    if let (Ok(x), Ok(y)) = (build(os, us, k.len(), us.len()), build(os, vs, k.len(), us.len())) { lemma_set_tag(m, dt, k, v as nat, x, y); }
                },
            },
            _ => {},
        }
    }
}

proof fn lemma_union(ks: Seq<Seq<Cb>>, k: Seq<Cb>, us: Seq<EV>, vs: Seq<EV>)
    requires
        vls(ks, us, vs),
        us.len() == 1,
        parts_to(strides(0, 1), ks, k),
    ensures
        us[0].ty == vs[0].ty,
        us[0].bs.len() == vs[0].bs.len(),
        us[0].bs.len() <= k.len() ==> lo(k, over(blank(k.len()), 0, us[0].bs), over(blank(k.len()), 0, vs[0].bs)),
{
    assert(us[0].ty == vs[0].ty);
    assert(strides(0, 1)[0] == Some(0nat));
    if us[0].bs.len() <= k.len() {
        lemma_lo_le(ks[0], cpart(k, 0, ks[0].len()), us[0].bs, vs[0].bs);
        lemma_lo_blank(k, k.len());
        lemma_lo_over(k, blank(k.len()), blank(k.len()), 0, ks[0].len(), us[0].bs, vs[0].bs);
    }
}

// ------------------------------------------------------------------ checked arithmetic

/// Classes of `n` secret bytes.
pub open spec fn sec(n: nat) -> Seq<Cb> { Seq::new(n, |_i: int| Cb::S) }

pub proof fn lemma_rchecked(m: MirCrate, op: BinOp, x: EV, y: EV, x2: EV, y2: EV, dt: Ty, l: Seq<Cb>, r: Seq<Cb>, k: Seq<Cb>)
    requires
        x.ty == x2.ty && lo(l, x.bs, x2.bs),
        y.ty == y2.ty && lo(r, y.bs, y2.bs),
        pb(l) && pb(r) || alls(k),
        szal(m, dt) matches Some((n, _)) ==> k.len() == n,
        out_to(k, rchecked(m, op, x, y, dt)),
    ensures
        rb(k, rchecked(m, op, x, y, dt), rchecked(m, op, x2, y2, dt)),
{
    if pb(l) && pb(r) {
        lemma_lo_pub(l, x.bs, x2.bs);
        lemma_lo_pub(r, y.bs, y2.bs);
    } else {
        lemma_int_val(l, x.bs, x2.bs);
        lemma_int_val(r, y.bs, y2.bs);
        if let (Some(it), Ok(u), Ok(w), Ok(u2), Ok(w2), Some(lay)) = (prim(m, x.ty), int_val(x.bs), int_val(y.bs), int_val(x2.bs), int_val(y2.bs), layout(m, dt)) {
            if let Some(os) = offs_of(lay.fields) {
                lemma_pair(m, COp::Add, x.ty, it, os, k, u, w, u2, w2, ival(it, u) + ival(it, w), ival(it, u2) + ival(it, w2));
                lemma_pair(m, COp::Sub, x.ty, it, os, k, u, w, u2, w2, ival(it, u) - ival(it, w), ival(it, u2) - ival(it, w2));
                lemma_pair(m, COp::Mul, x.ty, it, os, k, u, w, u2, w2, ival(it, u) * ival(it, w), ival(it, u2) * ival(it, w2));
            }
        }
    }
}

/// A result and its overflow flag.
pub open spec fn pair(cop: COp, t: Ty, it: CTy, a: u128, c: u128, exact: int) -> Seq<EV> {
    seq![EV { ty: t, bs: enc_int(it, binop(cop, it, a, c)) }, EV { ty: t, bs: enc(if in_range(it, exact) { 0 } else { 1 }, 1, None) }]
}

proof fn lemma_pair(m: MirCrate, cop: COp, t: Ty, it: CTy, os: Seq<MachineSize>, k: Seq<Cb>, a: u128, c: u128, a2: u128, c2: u128, x: int, x2: int)
    requires
        alls(k),
    ensures
        rb(k, build(os, pair(cop, t, it, a, c, x), k.len(), 2), build(os, pair(cop, t, it, a2, c2, x2), k.len(), 2)),
{
    let ks = seq![sec(pbytes(it)), sec(1)];
    let (us, vs) = (pair(cop, t, it, a, c, x), pair(cop, t, it, a2, c2, x2));
    lemma_lo_enc(ks[0], binop(cop, it, a, c) as nat, binop(cop, it, a2, c2) as nat, pbytes(it));
    lemma_lo_enc(ks[1], if in_range(it, x) { 0 } else { 1 }, if in_range(it, x2) { 0 } else { 1 }, 1);
    assert(vls(ks, us, vs));
    assert forall|i: int| 0 <= i < 2 implies ((#[trigger] offs(os, 2)[i]) matches Some(o) ==> (o + ks[i].len() <= k.len() ==> lle(ks[i], cpart(k, o, ks[i].len())))) by { }
    lemma_build(os, ks, k, us, vs, 2);
}

// ------------------------------------------------------------------ pointers, tags, repeats

/// A reference: the same in both runs.
pub proof fn lemma_rref(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, pl: Pl, shared: bool, dt: Ty)
    requires
        ml(lm, a, c),
        ee(e, f),
        meta_pub(lm, a, pl.meta),
    ensures
        rref(m, e, a, pl, shared, dt) == rref(m, f, c, pl, shared, dt),
{
    lemma_dsz(m, lm, a, c, pl.ty, pl.meta, tfuel(m));
    if let Ok((n, al)) = dsz(m, a, pl.ty, pl.meta, tfuel(m)) { lemma_load(lm, a, c, pl.p, n, al); }
}

/// The tag of the enum at `pl` is public.
pub open spec fn pl_tag(m: MirCrate, lm: Lm, mem: Mem, pl: Pl) -> bool {
    szal(m, pl.ty) matches Some((n, _)) ==> (n > 0 && target(mem, pl.p, n) is Some ==> tag_pub(m, pl.ty, cl_at(lm, mem, pl.p, n)))
}

pub proof fn lemma_pl_active(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, pl: Pl)
    requires
        ml(lm, a, c),
        ee(e, f),
        pl_tag(m, lm, a, pl),
    ensures
        pl_active(m, e, a, pl) == pl_active(m, f, c, pl),
{
    if let Some((n, al)) = szal(m, pl.ty) {
        lemma_load(lm, a, c, pl.p, n, al);
        if n > 0 && load(false, a, pl.p, n, al) is Ok { lemma_active(m, pl.ty, cl_at(lm, a, pl.p, n), load(false, a, pl.p, n, al)->Ok_0, load(false, c, pl.p, n, al)->Ok_0); }
    }
}

/// Every element of `z` bytes of classes `l`.
pub open spec fn rep_to(l: Seq<Cb>, k: Seq<Cb>) -> bool { l.len() > 0 ==> forall|i: int| 0 <= i < k.len() ==> cle(l[i % l.len() as int], #[trigger] k[i]) }

proof fn lemma_repeat(l: Seq<Cb>, k: Seq<Cb>, x: Seq<AB>, y: Seq<AB>, c: nat)
    requires
        lo(l, x, y),
        rep_to(l, k),
        k.len() == c * l.len(),
    ensures
        lo(k, Seq::new(k.len(), |i: int| x[i % l.len() as int]), Seq::new(k.len(), |i: int| y[i % l.len() as int])),
{
    if l.len() == 0 { assert(c * 0 == 0) by (nonlinear_arith); } else {
        assert forall|i: int| 0 <= i < k.len() implies bg(#[trigger] k[i], x[i % l.len() as int], y[i % l.len() as int]) by {
            assert(0 <= i % l.len() as int && (i % l.len() as int) < l.len()) by (nonlinear_arith) requires 0 <= i, l.len() > 0;
            assert(bg(l[i % l.len() as int], x[i % l.len() as int], y[i % l.len() as int]));
        }
    }
}

// ------------------------------------------------------------------ the rule

/// Classes for the operands of an rvalue under which it goes to classes `k`.
pub open spec fn rval_by(m: MirCrate, e: EEnv, lm: Lm, b: Body, mem: Mem, fr: EFr, rv: Rvalue, dt: Ty, ks: Seq<Seq<Cb>>, k: Seq<Cb>) -> bool {
    match rv {
        Rvalue::Use(Operand::RuntimeChecks(_), _) => true,
        Rvalue::Use(x, _) => oper_to(m, e, lm, b, mem, fr, x, k),
        Rvalue::BinaryOp(op, x, y) => ks.len() == 2 && oper_to(m, e, lm, b, mem, fr, x, ks[0]) && oper_to(m, e, lm, b, mem, fr, y, ks[1]) && bin_to(op, ks[0], ks[1], k),
        Rvalue::CheckedBinaryOp(_, x, y) => ks.len() == 2 && oper_to(m, e, lm, b, mem, fr, x, ks[0]) && oper_to(m, e, lm, b, mem, fr, y, ks[1]) && (pb(ks[0]) && pb(ks[1]) || alls(k)),
        Rvalue::UnaryOp(op, x) => ks.len() == 1 && oper_to(m, e, lm, b, mem, fr, x, ks[0]) && un_to(op, ks[0], k),
        Rvalue::Cast(ck, x, to) => ks.len() == 1 && oper_to(m, e, lm, b, mem, fr, x, ks[0]) && cast_to(m, ck, to, ks[0], k),
        Rvalue::Aggregate(ak, ops) => opers_to(m, e, lm, b, mem, fr, ops@, ks) && agg_to(m, ak, ks, k, dt),
        Rvalue::Repeat(x, _) => ks.len() == 1 && oper_to(m, e, lm, b, mem, fr, x, ks[0]) && rep_to(ks[0], k),
        Rvalue::Ref(_, _, p) => ref_pub(m, e, lm, b, mem, fr, p),
        Rvalue::Reborrow(_, _, p) => ref_pub(m, e, lm, b, mem, fr, p),
        Rvalue::AddressOf(_, p) => place_pub(m, e, lm, b, mem, fr, p),
        Rvalue::Len(p) => place_pub(m, e, lm, b, mem, fr, p),
        Rvalue::Discriminant(p) => place_pub(m, e, lm, b, mem, fr, p) && (place(m, e, b, mem, fr, p) matches Ok(pl) ==> pl_tag(m, lm, mem, pl)),
        Rvalue::CopyForDeref(p) => oper_to(m, e, lm, b, mem, fr, Operand::Copy(p), k),
        _ => true,
    }
}

pub open spec fn ref_pub(m: MirCrate, e: EEnv, lm: Lm, b: Body, mem: Mem, fr: EFr, p: Place) -> bool {
    place_pub(m, e, lm, b, mem, fr, p) && (place(m, e, b, mem, fr, p) matches Ok(pl) ==> meta_pub(lm, mem, pl.meta))
}

/// **The rule of an rvalue** for a place of type `dt`, whose bytes take classes `k`.
pub open spec fn rval_to(m: MirCrate, e: EEnv, lm: Lm, b: Body, mem: Mem, fr: EFr, rv: Rvalue, dt: Ty, ks: Seq<Seq<Cb>>, k: Seq<Cb>) -> bool {
    &&& szal(m, dt) matches Some((n, _)) ==> k.len() == n
    &&& rval_by(m, e, lm, b, mem, fr, rv, dt, ks, k)
    &&& out_to(k, rval(m, e, b, mem, fr, rv, dt))
}

/// `AddressOf` and `Len`: what `rval` says once the place is known.
pub open spec fn raddr(m: MirCrate, pl: Pl, dt: Ty) -> Result<Seq<AB>, Er> {
    if pointee(m, dt) == Some(pl.ty) { Ok(match pl.meta { Some(d) => enc_pv(pl.p) + enc_pv(d), None => enc_pv(pl.p) }) } else { Err(Er::Unsup) }
}

pub open spec fn rlen(m: MirCrate, pl: Pl, dt: Ty) -> Result<Seq<AB>, Er> { match pl_len(m, pl) { Ok(n) => int_res(m, dt, CTy::Usize, n as u128), Err(r) => Err(r) } }

// ------------------------------------------------------------------ what `rval` is at each rvalue

pub proof fn lemma_open_use(m: MirCrate, e: EEnv, b: Body, a: Mem, fr: EFr, x: Operand, j: crate::json::Json, dt: Ty)
    ensures
        rval(m, e, b, a, fr, Rvalue::Use(x, j), dt) == (if let Operand::RuntimeChecks(q) = x { if q matches crate::json::Json::Str(s) && s@ == b"UbChecks"@ { Ok::<Seq<AB>, Er>(enc(0, 1, None)) } else { Err(Er::Unsup) } } else { same(oper(m, e, b, a, fr, x), dt) }),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal);
}

pub proof fn lemma_open_bin(m: MirCrate, e: EEnv, b: Body, a: Mem, fr: EFr, op: BinOp, x: Operand, y: Operand, dt: Ty)
    ensures
        rval(m, e, b, a, fr, Rvalue::BinaryOp(op, x, y), dt) == (match (oper(m, e, b, a, fr, x), oper(m, e, b, a, fr, y)) {
            (Ok(u), Ok(w)) => rbin(m, a, op, u, w, dt),
            (Err(r), _) => Err(r),
            (_, Err(r)) => Err(r),
        }),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal);
}

pub proof fn lemma_open_chk(m: MirCrate, e: EEnv, b: Body, a: Mem, fr: EFr, op: BinOp, x: Operand, y: Operand, dt: Ty)
    ensures
        rval(m, e, b, a, fr, Rvalue::CheckedBinaryOp(op, x, y), dt) == (match (oper(m, e, b, a, fr, x), oper(m, e, b, a, fr, y)) {
            (Ok(u), Ok(w)) => rchecked(m, op, u, w, dt),
            (Err(r), _) => Err(r),
            (_, Err(r)) => Err(r),
        }),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal);
}

pub proof fn lemma_open_un(m: MirCrate, e: EEnv, b: Body, a: Mem, fr: EFr, op: UnOp, x: Operand, dt: Ty)
    requires
        !e.strict,
    ensures
        rval(m, e, b, a, fr, Rvalue::UnaryOp(op, x), dt) == (match oper(m, e, b, a, fr, x) { Ok(v) => runary(m, op, v, dt), Err(r) => Err(r) }),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal);
}

pub proof fn lemma_open_cast(m: MirCrate, e: EEnv, b: Body, a: Mem, fr: EFr, ck: CastKind, x: Operand, to: Ty, dt: Ty)
    ensures
        rval(m, e, b, a, fr, Rvalue::Cast(ck, x, to), dt) == (if to != dt { Err(Er::Unsup) } else {match oper(m, e, b, a, fr, x) { Ok(v) => rcast(m, e, ck, v, to), Err(r) => Err(r) }}),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal);
}

pub proof fn lemma_open_rep(m: MirCrate, e: EEnv, b: Body, a: Mem, fr: EFr, x: Operand, n: TyConst, dt: Ty)
    ensures
        rval(m, e, b, a, fr, Rvalue::Repeat(x, n), dt) == (match oper(m, e, b, a, fr, x) { Ok(v) => rrep(m, v, n, dt), Err(r) => Err(r) }),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal);
}

pub proof fn lemma_open_agg(m: MirCrate, e: EEnv, b: Body, a: Mem, fr: EFr, ak: AggregateKind, ops: Vec<Operand>, dt: Ty)
    ensures
        rval(m, e, b, a, fr, Rvalue::Aggregate(ak, ops), dt) == (match opers(m, e, b, a, fr, ops@, ops@.len()) { Ok(vs) => ragg(m, ak, vs, dt), Err(r) => Err(r) }),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal);
}

pub proof fn lemma_open_ref(m: MirCrate, e: EEnv, b: Body, a: Mem, fr: EFr, j: crate::json::Json, bk: BorrowKind, p: Place, dt: Ty)
    ensures
        rval(m, e, b, a, fr, Rvalue::Ref(j, bk, p), dt) == (match place(m, e, b, a, fr, p) { Ok(pl) => match bk { BorrowKind::Shared => rref(m, e, a, pl, true, dt), BorrowKind::Mut { .. } => rref(m, e, a, pl, false, dt), _ => Err(Er::Unsup) }, Err(r) => Err(r) }),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal);
}

pub proof fn lemma_open_reborrow(m: MirCrate, e: EEnv, b: Body, a: Mem, fr: EFr, t: Ty, mu: Mutability, p: Place, dt: Ty)
    ensures
        rval(m, e, b, a, fr, Rvalue::Reborrow(t, mu, p), dt) == (match place(m, e, b, a, fr, p) { Ok(pl) => rref(m, e, a, pl, false, dt), Err(r) => Err(r) }),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal);
}

pub proof fn lemma_open_addr(m: MirCrate, e: EEnv, b: Body, a: Mem, fr: EFr, j: crate::json::Json, p: Place, dt: Ty)
    ensures
        rval(m, e, b, a, fr, Rvalue::AddressOf(j, p), dt) == (match place(m, e, b, a, fr, p) { Ok(pl) => raddr(m, pl, dt), Err(r) => Err(r) }),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal);
}

pub proof fn lemma_open_len(m: MirCrate, e: EEnv, b: Body, a: Mem, fr: EFr, p: Place, dt: Ty)
    ensures
        rval(m, e, b, a, fr, Rvalue::Len(p), dt) == (match place(m, e, b, a, fr, p) { Ok(pl) => rlen(m, pl, dt), Err(r) => Err(r) }),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal);
}

pub proof fn lemma_open_discr(m: MirCrate, e: EEnv, b: Body, a: Mem, fr: EFr, p: Place, dt: Ty)
    ensures
        rval(m, e, b, a, fr, Rvalue::Discriminant(p), dt) == (match place(m, e, b, a, fr, p) { Ok(pl) => rdiscr(m, e, a, pl, dt), Err(r) => Err(r) }),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal);
}

pub proof fn lemma_open_deref(m: MirCrate, e: EEnv, b: Body, a: Mem, fr: EFr, p: Place, dt: Ty)
    ensures
        rval(m, e, b, a, fr, Rvalue::CopyForDeref(p), dt) == (match place(m, e, b, a, fr, p) { Ok(pl) => same(get(m, e, a, pl), dt), Err(r) => Err(r) }),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal);
}

/// `Repeat` of a value: what `rval` says once its operand is evaluated.
pub open spec fn rrep(m: MirCrate, v: EV, k: TyConst, dt: Ty) -> Result<Seq<AB>, Er> {
    match (arr_len(m, dt), elem(m, dt), szal(m, dt)) {
        (Some(c), Some((x, z)), Some((n, _))) => if v.ty == x && v.bs.len() == z && n == c * z && const_usize(m, k.id) == Some(c as u64) && c <= crate::sem::USZ {
            Ok(Seq::new(n, |i: int| v.bs[i % z as int]))
        } else { Err(Er::Unsup) },
        _ => Err(Er::Unsup),
    }
}

proof fn lemma_rrep(m: MirCrate, u: EV, v: EV, n: TyConst, dt: Ty, l: Seq<Cb>, k: Seq<Cb>)
    requires
        u.ty == v.ty,
        lo(l, u.bs, v.bs),
        rep_to(l, k),
        szal(m, dt) matches Some((n, _)) ==> k.len() == n,
    ensures
        rb(k, rrep(m, u, n, dt), rrep(m, v, n, dt)),
{
    if rrep(m, u, n, dt) is Ok { lemma_repeat(l, k, u.bs, v.bs, arr_len(m, dt)->Some_0); }
}

// ------------------------------------------------------------------ each rvalue in two runs

proof fn lemma_rval_use(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, x: Operand, j: crate::json::Json, dt: Ty, ks: Seq<Seq<Cb>>, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        rval_to(m, e, lm, b, a, fr, Rvalue::Use(x, j), dt, ks, k),
    ensures
        rb(k, rval(m, e, b, a, fr, Rvalue::Use(x, j), dt), rval(m, f, b, c, fr, Rvalue::Use(x, j), dt)),
{
    hide(rval);
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal); hide(oper_to); hide(opers_to); hide(place_pub); hide(ml); hide(lo); hide(bin_to); hide(un_to); hide(cast_to);
    hide(rep_to); hide(rrep); hide(agg_to); hide(vls); hide(pl_active); hide(pl_tag);
    lemma_open_use(m, e, b, a, fr, x, j, dt);
    lemma_open_use(m, f, b, c, fr, x, j, dt);
    if !(x is RuntimeChecks) { lemma_oper(m, e, f, lm, b, a, c, fr, x, k); }
}

proof fn lemma_rval_bin(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, op: BinOp, x: Operand, y: Operand, dt: Ty, ks: Seq<Seq<Cb>>, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        rval_to(m, e, lm, b, a, fr, Rvalue::BinaryOp(op, x, y), dt, ks, k),
    ensures
        rb(k, rval(m, e, b, a, fr, Rvalue::BinaryOp(op, x, y), dt), rval(m, f, b, c, fr, Rvalue::BinaryOp(op, x, y), dt)),
{
    hide(rval);
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal); hide(oper_to); hide(opers_to); hide(place_pub); hide(ml); hide(lo); hide(bin_to); hide(un_to); hide(cast_to);
    hide(rep_to); hide(rrep); hide(agg_to); hide(vls); hide(pl_active); hide(pl_tag);
    lemma_open_bin(m, e, b, a, fr, op, x, y, dt);
    lemma_open_bin(m, f, b, c, fr, op, x, y, dt);
    lemma_oper(m, e, f, lm, b, a, c, fr, x, ks[0]);
    lemma_oper(m, e, f, lm, b, a, c, fr, y, ks[1]);
    if let (Ok(u), Ok(w), Ok(u2), Ok(w2)) = (oper(m, e, b, a, fr, x), oper(m, e, b, a, fr, y), oper(m, f, b, c, fr, x), oper(m, f, b, c, fr, y)) {
        lemma_rbin(m, lm, a, c, op, u, w, u2, w2, dt, ks[0], ks[1], k);
    }
}

proof fn lemma_rval_chk(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, op: BinOp, x: Operand, y: Operand, dt: Ty, ks: Seq<Seq<Cb>>, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        rval_to(m, e, lm, b, a, fr, Rvalue::CheckedBinaryOp(op, x, y), dt, ks, k),
    ensures
        rb(k, rval(m, e, b, a, fr, Rvalue::CheckedBinaryOp(op, x, y), dt), rval(m, f, b, c, fr, Rvalue::CheckedBinaryOp(op, x, y), dt)),
{
    hide(rval);
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal); hide(oper_to); hide(opers_to); hide(place_pub); hide(ml); hide(lo); hide(bin_to); hide(un_to); hide(cast_to);
    hide(rep_to); hide(rrep); hide(agg_to); hide(vls); hide(pl_active); hide(pl_tag);
    lemma_open_chk(m, e, b, a, fr, op, x, y, dt);
    lemma_open_chk(m, f, b, c, fr, op, x, y, dt);
    lemma_oper(m, e, f, lm, b, a, c, fr, x, ks[0]);
    lemma_oper(m, e, f, lm, b, a, c, fr, y, ks[1]);
    if let (Ok(u), Ok(w), Ok(u2), Ok(w2)) = (oper(m, e, b, a, fr, x), oper(m, e, b, a, fr, y), oper(m, f, b, c, fr, x), oper(m, f, b, c, fr, y)) {
        lemma_rchecked(m, op, u, w, u2, w2, dt, ks[0], ks[1], k);
    }
}

proof fn lemma_rval_un(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, op: UnOp, x: Operand, dt: Ty, ks: Seq<Seq<Cb>>, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        rval_to(m, e, lm, b, a, fr, Rvalue::UnaryOp(op, x), dt, ks, k),
    ensures
        rb(k, rval(m, e, b, a, fr, Rvalue::UnaryOp(op, x), dt), rval(m, f, b, c, fr, Rvalue::UnaryOp(op, x), dt)),
{
    hide(rval);
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal); hide(oper_to); hide(opers_to); hide(place_pub); hide(ml); hide(lo); hide(bin_to); hide(un_to); hide(cast_to);
    hide(rep_to); hide(rrep); hide(agg_to); hide(vls); hide(pl_active); hide(pl_tag);
    lemma_open_un(m, e, b, a, fr, op, x, dt);
    lemma_open_un(m, f, b, c, fr, op, x, dt);
    lemma_oper(m, e, f, lm, b, a, c, fr, x, ks[0]);
    if let (Ok(u), Ok(v)) = (oper(m, e, b, a, fr, x), oper(m, f, b, c, fr, x)) { lemma_runary(m, op, u, v, dt, ks[0], k); }
}

proof fn lemma_rval_cast(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, ck: CastKind, x: Operand, to: Ty, dt: Ty, ks: Seq<Seq<Cb>>, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        rval_to(m, e, lm, b, a, fr, Rvalue::Cast(ck, x, to), dt, ks, k),
    ensures
        rb(k, rval(m, e, b, a, fr, Rvalue::Cast(ck, x, to), dt), rval(m, f, b, c, fr, Rvalue::Cast(ck, x, to), dt)),
{
    hide(rval);
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal); hide(oper_to); hide(opers_to); hide(place_pub); hide(ml); hide(lo); hide(bin_to); hide(un_to); hide(cast_to);
    hide(rep_to); hide(rrep); hide(agg_to); hide(vls); hide(pl_active); hide(pl_tag);
    lemma_open_cast(m, e, b, a, fr, ck, x, to, dt);
    lemma_open_cast(m, f, b, c, fr, ck, x, to, dt);
    lemma_oper(m, e, f, lm, b, a, c, fr, x, ks[0]);
    if let (Ok(u), Ok(v)) = (oper(m, e, b, a, fr, x), oper(m, f, b, c, fr, x)) { if to == dt { lemma_rcast(m, e, f, ck, u, v, to, ks[0], k); } }
}

proof fn lemma_rval_rep(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, x: Operand, n: TyConst, dt: Ty, ks: Seq<Seq<Cb>>, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        rval_to(m, e, lm, b, a, fr, Rvalue::Repeat(x, n), dt, ks, k),
    ensures
        rb(k, rval(m, e, b, a, fr, Rvalue::Repeat(x, n), dt), rval(m, f, b, c, fr, Rvalue::Repeat(x, n), dt)),
{
    hide(rval);
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal); hide(oper_to); hide(opers_to); hide(place_pub); hide(ml); hide(lo); hide(bin_to); hide(un_to); hide(cast_to);
    hide(rep_to); hide(rrep); hide(agg_to); hide(vls); hide(pl_active); hide(pl_tag);
    lemma_open_rep(m, e, b, a, fr, x, n, dt);
    lemma_open_rep(m, f, b, c, fr, x, n, dt);
    lemma_oper(m, e, f, lm, b, a, c, fr, x, ks[0]);
    if let (Ok(u), Ok(v)) = (oper(m, e, b, a, fr, x), oper(m, f, b, c, fr, x)) { lemma_rrep(m, u, v, n, dt, ks[0], k); }
}

/// The classes of all operands.
proof fn lemma_all(m: MirCrate, e: EEnv, lm: Lm, b: Body, a: Mem, fr: EFr, xs: Seq<Operand>, ks: Seq<Seq<Cb>>)
    requires
        opers_to(m, e, lm, b, a, fr, xs, ks),
    ensures
        ks.take(xs.len() as int) == ks,
{
    assert(ks.take(xs.len() as int) =~= ks);
}

/// What `oper_to` says of a copy.
proof fn lemma_copy_to(m: MirCrate, e: EEnv, lm: Lm, b: Body, a: Mem, fr: EFr, p: Place, k: Seq<Cb>)
    requires
        oper_to(m, e, lm, b, a, fr, Operand::Copy(p), k),
    ensures
        place_pub(m, e, lm, b, a, fr, p),
        place(m, e, b, a, fr, p) matches Ok(pl) ==> get_to(m, lm, a, pl, k),
{
}

/// A discriminant.
proof fn lemma_rdiscr(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, pl: Pl, dt: Ty)
    requires
        ml(lm, a, c),
        ee(e, f),
        pl_tag(m, lm, a, pl),
    ensures
        rdiscr(m, e, a, pl, dt) == rdiscr(m, f, c, pl, dt),
{
    lemma_pl_active(m, e, f, lm, a, c, pl);
}

proof fn lemma_rval_agg(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, ak: AggregateKind, ops: Vec<Operand>, dt: Ty, ks: Seq<Seq<Cb>>, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        rval_to(m, e, lm, b, a, fr, Rvalue::Aggregate(ak, ops), dt, ks, k),
    ensures
        rb(k, rval(m, e, b, a, fr, Rvalue::Aggregate(ak, ops), dt), rval(m, f, b, c, fr, Rvalue::Aggregate(ak, ops), dt)),
{
    hide(rval);
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal); hide(oper_to); hide(opers_to); hide(place_pub); hide(ml); hide(lo); hide(bin_to); hide(un_to); hide(cast_to);
    hide(rep_to); hide(rrep); hide(agg_to); hide(vls); hide(pl_active); hide(pl_tag);
    lemma_open_agg(m, e, b, a, fr, ak, ops, dt);
    lemma_open_agg(m, f, b, c, fr, ak, ops, dt);
    lemma_opers(m, e, f, lm, b, a, c, fr, ops@, ks, ops@.len());
    lemma_all(m, e, lm, b, a, fr, ops@, ks);
    if let (Ok(u), Ok(v)) = (opers(m, e, b, a, fr, ops@, ops@.len()), opers(m, f, b, c, fr, ops@, ops@.len())) { lemma_ragg(m, ak, u, v, dt, ks, k); }
}

proof fn lemma_rval_ref(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, j: crate::json::Json, bk: BorrowKind, p: Place, dt: Ty, ks: Seq<Seq<Cb>>, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        rval_to(m, e, lm, b, a, fr, Rvalue::Ref(j, bk, p), dt, ks, k),
    ensures
        rb(k, rval(m, e, b, a, fr, Rvalue::Ref(j, bk, p), dt), rval(m, f, b, c, fr, Rvalue::Ref(j, bk, p), dt)),
{
    hide(rval);
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal); hide(oper_to); hide(opers_to); hide(place_pub); hide(ml); hide(lo); hide(bin_to); hide(un_to); hide(cast_to);
    hide(rep_to); hide(rrep); hide(agg_to); hide(vls); hide(pl_active); hide(pl_tag);
    lemma_open_ref(m, e, b, a, fr, j, bk, p, dt);
    lemma_open_ref(m, f, b, c, fr, j, bk, p, dt);
    lemma_place(m, e, f, lm, b, a, c, fr, p);
    if let Ok(pl) = place(m, e, b, a, fr, p) { lemma_rref(m, e, f, lm, a, c, pl, true, dt); lemma_rref(m, e, f, lm, a, c, pl, false, dt); }
}

proof fn lemma_rval_reborrow(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, t: Ty, mu: Mutability, p: Place, dt: Ty, ks: Seq<Seq<Cb>>, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        rval_to(m, e, lm, b, a, fr, Rvalue::Reborrow(t, mu, p), dt, ks, k),
    ensures
        rb(k, rval(m, e, b, a, fr, Rvalue::Reborrow(t, mu, p), dt), rval(m, f, b, c, fr, Rvalue::Reborrow(t, mu, p), dt)),
{
    hide(rval);
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal); hide(oper_to); hide(opers_to); hide(place_pub); hide(ml); hide(lo); hide(bin_to); hide(un_to); hide(cast_to);
    hide(rep_to); hide(rrep); hide(agg_to); hide(vls); hide(pl_active); hide(pl_tag);
    lemma_open_reborrow(m, e, b, a, fr, t, mu, p, dt);
    lemma_open_reborrow(m, f, b, c, fr, t, mu, p, dt);
    lemma_place(m, e, f, lm, b, a, c, fr, p);
    if let Ok(pl) = place(m, e, b, a, fr, p) { lemma_rref(m, e, f, lm, a, c, pl, false, dt); }
}

proof fn lemma_rval_addr(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, j: crate::json::Json, p: Place, dt: Ty, ks: Seq<Seq<Cb>>, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        rval_to(m, e, lm, b, a, fr, Rvalue::AddressOf(j, p), dt, ks, k),
    ensures
        rb(k, rval(m, e, b, a, fr, Rvalue::AddressOf(j, p), dt), rval(m, f, b, c, fr, Rvalue::AddressOf(j, p), dt)),
{
    hide(rval);
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal); hide(oper_to); hide(opers_to); hide(place_pub); hide(ml); hide(lo); hide(bin_to); hide(un_to); hide(cast_to);
    hide(rep_to); hide(rrep); hide(agg_to); hide(vls); hide(pl_active); hide(pl_tag);
    lemma_open_addr(m, e, b, a, fr, j, p, dt);
    lemma_open_addr(m, f, b, c, fr, j, p, dt);
    lemma_place(m, e, f, lm, b, a, c, fr, p);
}

proof fn lemma_rval_len(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, p: Place, dt: Ty, ks: Seq<Seq<Cb>>, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        rval_to(m, e, lm, b, a, fr, Rvalue::Len(p), dt, ks, k),
    ensures
        rb(k, rval(m, e, b, a, fr, Rvalue::Len(p), dt), rval(m, f, b, c, fr, Rvalue::Len(p), dt)),
{
    hide(rval);
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal); hide(oper_to); hide(opers_to); hide(place_pub); hide(ml); hide(lo); hide(bin_to); hide(un_to); hide(cast_to);
    hide(rep_to); hide(rrep); hide(agg_to); hide(vls); hide(pl_active); hide(pl_tag);
    lemma_open_len(m, e, b, a, fr, p, dt);
    lemma_open_len(m, f, b, c, fr, p, dt);
    lemma_place(m, e, f, lm, b, a, c, fr, p);
}

proof fn lemma_rval_discr(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, p: Place, dt: Ty, ks: Seq<Seq<Cb>>, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        rval_to(m, e, lm, b, a, fr, Rvalue::Discriminant(p), dt, ks, k),
    ensures
        rb(k, rval(m, e, b, a, fr, Rvalue::Discriminant(p), dt), rval(m, f, b, c, fr, Rvalue::Discriminant(p), dt)),
{
    hide(rval);
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal); hide(oper_to); hide(opers_to); hide(place_pub); hide(ml); hide(lo); hide(bin_to); hide(un_to); hide(cast_to);
    hide(rep_to); hide(rrep); hide(agg_to); hide(vls); hide(pl_active); hide(pl_tag);
    lemma_open_discr(m, e, b, a, fr, p, dt);
    lemma_open_discr(m, f, b, c, fr, p, dt);
    lemma_place(m, e, f, lm, b, a, c, fr, p);
    if let Ok(pl) = place(m, e, b, a, fr, p) { lemma_rdiscr(m, e, f, lm, a, c, pl, dt); }
}

proof fn lemma_rval_deref(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, p: Place, dt: Ty, ks: Seq<Seq<Cb>>, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        rval_to(m, e, lm, b, a, fr, Rvalue::CopyForDeref(p), dt, ks, k),
    ensures
        rb(k, rval(m, e, b, a, fr, Rvalue::CopyForDeref(p), dt), rval(m, f, b, c, fr, Rvalue::CopyForDeref(p), dt)),
{
    hide(rval);
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal); hide(oper_to); hide(opers_to); hide(place_pub); hide(ml); hide(lo); hide(bin_to); hide(un_to); hide(cast_to);
    hide(rep_to); hide(rrep); hide(agg_to); hide(vls); hide(pl_active); hide(pl_tag);
    lemma_open_deref(m, e, b, a, fr, p, dt);
    lemma_open_deref(m, f, b, c, fr, p, dt);
    lemma_copy_to(m, e, lm, b, a, fr, p, k);
    lemma_place(m, e, f, lm, b, a, c, fr, p);
    if let Ok(pl) = place(m, e, b, a, fr, p) { lemma_get_to(m, e, f, lm, a, c, pl, k); }
}

/// The rvalues without a meaning.
proof fn lemma_rval_none(m: MirCrate, e: EEnv, f: EEnv, b: Body, a: Mem, c: Mem, fr: EFr, rv: Rvalue, dt: Ty)
    requires
        rv is ThreadLocalRef || rv is Unknown,
    ensures
        rval(m, e, b, a, fr, rv, dt) == Err::<Seq<AB>, Er>(Er::Unsup),
        rval(m, f, b, c, fr, rv, dt) == Err::<Seq<AB>, Er>(Er::Unsup),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr);
    hide(build_arr); hide(get); hide(gd_ok); hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    hide(norm); hide(szal);
}

/// **An rvalue in two runs.**
pub proof fn lemma_rval(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, rv: Rvalue, dt: Ty, ks: Seq<Seq<Cb>>, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        rval_to(m, e, lm, b, a, fr, rv, dt, ks, k),
    ensures
        rb(k, rval(m, e, b, a, fr, rv, dt), rval(m, f, b, c, fr, rv, dt)),
{
    hide(rval);
    hide(rval_to);
    match rv {
        Rvalue::Use(x, j) => lemma_rval_use(m, e, f, lm, b, a, c, fr, x, j, dt, ks, k),
        Rvalue::BinaryOp(op, x, y) => lemma_rval_bin(m, e, f, lm, b, a, c, fr, op, x, y, dt, ks, k),
        Rvalue::CheckedBinaryOp(op, x, y) => lemma_rval_chk(m, e, f, lm, b, a, c, fr, op, x, y, dt, ks, k),
        Rvalue::UnaryOp(op, x) => lemma_rval_un(m, e, f, lm, b, a, c, fr, op, x, dt, ks, k),
        Rvalue::Cast(ck, x, to) => lemma_rval_cast(m, e, f, lm, b, a, c, fr, ck, x, to, dt, ks, k),
        Rvalue::Repeat(x, n) => lemma_rval_rep(m, e, f, lm, b, a, c, fr, x, n, dt, ks, k),
        Rvalue::Aggregate(ak, ops) => lemma_rval_agg(m, e, f, lm, b, a, c, fr, ak, ops, dt, ks, k),
        Rvalue::Ref(j, bk, p) => lemma_rval_ref(m, e, f, lm, b, a, c, fr, j, bk, p, dt, ks, k),
        Rvalue::Reborrow(t, mu, p) => lemma_rval_reborrow(m, e, f, lm, b, a, c, fr, t, mu, p, dt, ks, k),
        Rvalue::AddressOf(j, p) => lemma_rval_addr(m, e, f, lm, b, a, c, fr, j, p, dt, ks, k),
        Rvalue::Len(p) => lemma_rval_len(m, e, f, lm, b, a, c, fr, p, dt, ks, k),
        Rvalue::Discriminant(p) => lemma_rval_discr(m, e, f, lm, b, a, c, fr, p, dt, ks, k),
        Rvalue::CopyForDeref(p) => lemma_rval_deref(m, e, f, lm, b, a, c, fr, p, dt, ks, k),
        Rvalue::ThreadLocalRef(_) | Rvalue::Unknown(_) => lemma_rval_none(m, e, f, b, a, c, fr, rv, dt),
    }
}

} // verus!
