//! **`sem_eff_ok`'s set has no construct without a meaning**: the evaluation layers, bottom up. Each lemma says of one
//! function of `sem_eff` that, where the predicate holds, it does not answer `Unsup`, and what its answer keeps: every
//! pointer in memory, in a place or in a value names something the witness has (`pok`), and a value has its type's size.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, find, layout, offs_of, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ok::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[allow(unused_imports)]
use ctcore::syntax::IntTy as CTy;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ what evaluation keeps

pub open spec fn nu<T>(r: Result<T, Er>) -> bool { !(r matches Err(x) && x is Unsup) }

/// Object `id` is no global, or one the witness has.
pub open spec fn known(m: MirCrate, w: Wit, id: nat) -> bool { id >= m.allocs@.len() || on(w.ga@, id) }

/// A pointer of provenance `p` names something the witness has.
pub open spec fn pok(m: MirCrate, w: Wit, p: Option<Prov>) -> bool {
    match p { Some(Prov::Obj { id, .. }) => known(m, w, id), Some(Prov::Fun(i)) => on(w.fp@, i as nat), None => true }
}

pub open spec fn bok(m: MirCrate, w: Wit, b: AB) -> bool { match b { AB::By(_, p) => pok(m, w, p), AB::Un => true } }

pub open spec fn cl(m: MirCrate, w: Wit, bs: Seq<AB>) -> bool { forall|i: int| 0 <= i < bs.len() ==> bok(m, w, #[trigger] bs[i]) }

/// The bytes of every object the witness knows are clean.
pub open spec fn minv(m: MirCrate, w: Wit, mem: Mem) -> bool {
    mem.objs.len() >= m.allocs@.len() && forall|k: int| 0 <= k < mem.objs.len() && known(m, w, k as nat) ==> cl(m, w, (#[trigger] mem.objs[k]).bytes)
}

/// What the bytes of a value of type `t` decode to.
pub open spec fn nf(m: MirCrate, t: Ty, bs: Seq<AB>) -> bool {
    &&& cmp_prim(m, t) is Some ==> int_val(bs) is Ok
    &&& (pointee(m, t) is Some || rigid(m, t) matches Some(RigidTy::FnPtr(_))) && bs.len() == 8 ==> dec_pv(bs) is Some
}

/// Bytes that a place of type `t` can hold.
pub open spec fn bg(m: MirCrate, w: Wit, t: Ty, bs: Seq<AB>) -> bool { sz(m, t) == Some(bs.len()) && cl(m, w, bs) }

/// A value of type `t`.
pub open spec fn vg(m: MirCrate, w: Wit, v: EV, t: Ty) -> bool { v.ty == t && bg(m, w, t, v.bs) && nf(m, t, v.bs) }

/// `pl` is as `q` says.
pub open spec fn pg(m: MirCrate, w: Wit, pl: Pl, q: SP) -> bool {
    pl.ty == q.ty && (pl.meta is Some) == q.meta && pl.var == q.var && pok(m, w, pl.p.prov) && (pl.meta matches Some(d) ==> pok(m, w, d.prov))
}

/// The locals of a frame of `b` are objects past the globals.
pub open spec fn lg(m: MirCrate, b: Body, mem: Mem, locs: Seq<nat>) -> bool {
    locs.len() == b.locals@.len() && forall|i: int| 0 <= i < locs.len() ==> m.allocs@.len() <= #[trigger] locs[i] < mem.objs.len()
}

// ------------------------------------------------------------------ bytes

pub proof fn lemma_cl_enc(m: MirCrate, w: Wit, v: nat, n: nat, p: Option<Prov>)
    ensures pok(m, w, p) ==> cl(m, w, enc(v, n, p)), enc(v, n, p).len() == n, dec(enc(v, n, p)) is Some, n == 8 ==> dec_pv(enc(v, n, p)) is Some,
{
    lemma_enc(v, n, p);
    lemma_dec(enc(v, n, p));
    if pok(m, w, p) { assert forall|i: int| 0 <= i < n implies bok(m, w, #[trigger] enc(v, n, p)[i]) by {} }
}

pub proof fn lemma_cl_part(m: MirCrate, w: Wit, bs: Seq<AB>, o: nat, n: nat)
    ensures cl(m, w, bs) ==> cl(m, w, part(bs, o, n)), part(bs, o, n).len() == n,
{
}

pub proof fn lemma_cl_over(m: MirCrate, w: Wit, d: Seq<AB>, o: nat, s: Seq<AB>)
    ensures cl(m, w, d) && cl(m, w, s) ==> cl(m, w, over(d, o, s)), over(d, o, s).len() == d.len(),
{
}

pub proof fn lemma_cl_cat(m: MirCrate, w: Wit, a: Seq<AB>, b: Seq<AB>)
    requires cl(m, w, a), cl(m, w, b),
    ensures cl(m, w, a + b),
{
}

/// A decoded pointer names what its bytes do.
pub proof fn lemma_dec_pv(m: MirCrate, w: Wit, bs: Seq<AB>)
    ensures dec_pv(bs) matches Some(p) ==> (cl(m, w, bs) ==> pok(m, w, p.prov)) && bs.len() == 8,
{
    if bs.len() == 8 && cl(m, w, bs) { assert(bok(m, w, bs[0])); }
}

pub proof fn lemma_split_ptr(m: MirCrate, w: Wit, bs: Seq<AB>)
    requires cl(m, w, bs), bs.len() == 8 || bs.len() == 16,
    ensures nu(split_ptr(bs)), split_ptr(bs) matches Ok((p, d)) ==> pok(m, w, p.prov) && (d is Some) == (bs.len() == 16) && (d matches Some(c) ==> pok(m, w, c.prov)),
{
    lemma_cl_part(m, w, bs, 0, 8);
    lemma_cl_part(m, w, bs, 8, 8);
    lemma_dec_pv(m, w, bs);
    lemma_dec_pv(m, w, part(bs, 0, 8));
    lemma_dec_pv(m, w, part(bs, 8, 8));
}

/// The two words of a pointer.
pub proof fn lemma_cl_ptr(m: MirCrate, w: Wit, p: PV, d: Option<PV>)
    ensures ({ let e = match d { Some(c) => enc_pv(p) + enc_pv(c), None => enc_pv(p) }; (pok(m, w, p.prov) && (d matches Some(c) ==> pok(m, w, c.prov)) ==> cl(m, w, e)) && e.len() == if d is Some { 16nat } else { 8 } }), dec_pv(enc_pv(p)) is Some,
{
    lemma_cl_enc(m, w, p.addr, 8, p.prov);
    if d is Some { lemma_cl_enc(m, w, d->Some_0.addr, 8, d->Some_0.prov); if pok(m, w, p.prov) && pok(m, w, d->Some_0.prov) { lemma_cl_cat(m, w, enc_pv(p), enc_pv(d->Some_0)); } }
}

// ------------------------------------------------------------------ enums

pub proof fn lemma_active(m: MirCrate, t: Ty, bs: Seq<AB>)
    requires act_st(m, t),
    ensures nu(active(m, t, bs)), active(m, t, bs) matches Ok(k) ==> k < adt_row(m, t)->Some_0.variants@.len() && !absent(layout(m, t)->Some_0, k),
{
}

pub proof fn lemma_set_tag(m: MirCrate, w: Wit, t: Ty, k: nat, bs: Seq<AB>)
    requires act_st(m, t), k < adt_row(m, t)->Some_0.variants@.len(),
    ensures nu(set_tag(m, t, k, bs)), set_tag(m, t, k, bs) matches Ok(x) ==> x.len() == bs.len() && (cl(m, w, bs) ==> cl(m, w, x)),
{
    let row = adt_row(m, t)->Some_0;
    if tag_at(layout(m, t)->Some_0) matches Some((_, _, TagEncoding::Direct)) { assert(row.variants@[k as int].discr is Some); }
    if let Ok(Some((off, n, v))) = tag_of(m, t, k) { lemma_cl_enc(m, w, v, n, None); lemma_cl_over(m, w, bs, off, enc(v, n, None)); }
}

// ------------------------------------------------------------------ values

/// What `norm` answers: never `Unsup`, and clean bytes for clean ones.
pub open spec fn ng(m: MirCrate, w: Wit, bs: Seq<AB>, r: Result<Seq<AB>, Er>) -> bool { nu(r) && (r matches Ok(x) ==> x.len() == bs.len() && (cl(m, w, bs) ==> cl(m, w, x))) }

pub proof fn lemma_norm_ptr(m: MirCrate, w: Wit, t: Ty, bs: Seq<AB>)
    requires norm_st(m, w, t), pointee(m, t) is Some, sz(m, t) == Some(bs.len()),
    ensures ng(m, w, bs, norm_ptr(m, t, bs)), norm_ptr(m, t, bs) matches Ok(x) ==> nf(m, t, x),
{
    lemma_cl_part(m, w, bs, 0, 8);
    lemma_cl_part(m, w, bs, 8, 8);
    lemma_dec_pv(m, w, part(bs, 0, 8));
    lemma_dec_pv(m, w, part(bs, 8, 8));
    if let Some(a) = dec_pv(part(bs, 0, 8)) {
        lemma_cl_ptr(m, w, a, None);
        if let Some(d) = dec_pv(part(bs, 8, 8)) { lemma_cl_ptr(m, w, a, Some(d)); }
    }
}

pub proof fn lemma_norm(m: MirCrate, w: Wit, t: Ty, bs: Seq<AB>, fuel: nat)
    requires nd_ok(m, w), 0 < rank(w, t) <= fuel, sz(m, t) == Some(bs.len()),
    ensures ng(m, w, bs, norm(m, t, bs, fuel)), norm(m, t, bs, fuel) matches Ok(x) ==> nf(m, t, x),
    decreases fuel, 2nat, 0nat,
{
    let f = (fuel - 1) as nat;
    let n = bs.len();
    let r = rigid(m, t)->Some_0;
    let l = layout(m, t)->Some_0;
    let z = norm(m, t, bs, fuel);
    assert(norm_st(m, w, t));
    if let Some(it) = prim(m, t) {
        assert(n == pbytes(it) && n <= 16);
        if let Some(v) = dec(bs) { lemma_cl_enc(m, w, v, n, None); }
        assert(ng(m, w, bs, z));
    } else if r is Ref || r is RawPtr {
        lemma_norm_ptr(m, w, t, bs);
    } else if r is FnPtr {
        lemma_dec_pv(m, w, bs);
        if let Some(p) = dec_pv(bs) { lemma_cl_ptr(m, w, p, None); }
        assert(ng(m, w, bs, z));
    } else if let RigidTy::Pat(base, _) = r {
        lemma_norm(m, w, base, bs, f);
        assert(ng(m, w, bs, z));
    } else if r is Array {
        let (e, k) = elem(m, t)->Some_0;
        let c = arr_len(m, t)->Some_0;
        if c > 0 { lemma_norm_elems(m, w, e, k, bs, f, c, c); }
        assert(z == norm_elems(m, e, k, bs, f, c));
        assert(ng(m, w, bs, z));
    } else if r is Tuple || r is Closure {
        let ts = fld_tys(m, t, 0)->Some_0;
        lemma_norm_flds(m, w, ts, offs_of(l.fields)->Some_0, bs, f, ts.len());
        assert(ng(m, w, bs, z));
    } else if r is Adt {
        lemma_norm_adt(m, w, t, bs, fuel);
    } else {
        assert(ng(m, w, bs, z));
    }
}

proof fn lemma_norm_adt(m: MirCrate, w: Wit, t: Ty, bs: Seq<AB>, fuel: nat)
    requires nd_ok(m, w), 0 < rank(w, t) <= fuel, sz(m, t) == Some(bs.len()), rigid(m, t)->Some_0 is Adt,
    ensures ng(m, w, bs, norm(m, t, bs, fuel)),
    decreases fuel, 1nat, 0nat,
{
    let f = (fuel - 1) as nat;
    let n = bs.len();
    let l = layout(m, t)->Some_0;
    assert(norm_st(m, w, t));
    let row = adt_row(m, t)->Some_0;
    if !(row.kind is Union) {
        lemma_active(m, t, bs);
        if let Ok(k) = active(m, t, bs) {
            assert(var_st(m, w, t, l, k, n, rank(w, t)));
            let (ts, os) = (fld_tys(m, t, k)->Some_0, var_offs(l, k)->Some_0);
            lemma_norm_flds(m, w, ts, os, bs, f, ts.len());
            if let Ok(x) = norm_flds(m, ts, os, bs, f, ts.len()) { lemma_set_tag(m, w, t, k, x); }
        }
    }
}

proof fn lemma_norm_flds(m: MirCrate, w: Wit, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, fuel: nat, n: nat)
    requires nd_ok(m, w), fits(m, ts, os, bs.len()), below(w, ts, fuel + 1), n <= ts.len(),
    ensures ng(m, w, bs, norm_flds(m, ts, os, bs, fuel, n)),
    decreases fuel, 3nat, n,
{
    if n > 0 {
        lemma_norm_flds(m, w, ts, os, bs, fuel, (n - 1) as nat);
        let t = ts[n - 1];
        assert(fit(m, t, os, (n - 1) as nat, bs.len()));
        assert(0 < rank(w, t) < fuel + 1);
        let (o, z) = (off_at(os, (n - 1) as nat)->Some_0, sz(m, t)->Some_0);
        lemma_cl_part(m, w, bs, o, z);
        lemma_norm(m, w, t, part(bs, o, z), fuel);
        if let (Ok(a), Ok(x)) = (norm_flds(m, ts, os, bs, fuel, (n - 1) as nat), norm(m, t, part(bs, o, z), fuel)) { lemma_cl_over(m, w, a, o, x); }
    }
}

proof fn lemma_norm_elems(m: MirCrate, w: Wit, e: Ty, z: nat, bs: Seq<AB>, fuel: nat, n: nat, c: nat)
    requires nd_ok(m, w), sz(m, e) == Some(z), 0 < rank(w, e) <= fuel, n <= c, c * z <= bs.len(),
    ensures ng(m, w, bs, norm_elems(m, e, z, bs, fuel, n)),
    decreases fuel, 3nat, n,
{
    if n > 0 {
        lemma_norm_elems(m, w, e, z, bs, fuel, (n - 1) as nat, c);
        let o = ((n - 1) * z) as nat;
        assert(n * z <= c * z) by (nonlinear_arith) requires n <= c;
        assert(o + z == n * z) by (nonlinear_arith) requires o == (n - 1) * z;
        lemma_cl_part(m, w, bs, o, z);
        lemma_norm(m, w, e, part(bs, o, z), fuel);
        if let (Ok(a), Ok(x)) = (norm_elems(m, e, z, bs, fuel, (n - 1) as nat), norm(m, e, part(bs, o, z), fuel)) { lemma_cl_over(m, w, a, o, x); }
    }
}

// ------------------------------------------------------------------ memory

pub proof fn lemma_load(m: MirCrate, w: Wit, strict: bool, mem: Mem, p: PV, n: nat, al: nat)
    requires minv(m, w, mem), pok(m, w, p.prov),
    ensures nu(load(strict, mem, p, n, al)), load(strict, mem, p, n, al) matches Ok(bs) ==> bs.len() == n && cl(m, w, bs),
{
    if let Some((id, off)) = target(mem, p, n) {
        let o = mem.objs[id as int];
        assert(cl(m, w, o.bytes));
        if off + n <= o.bytes.len() { assert forall|i: int| 0 <= i < n implies bok(m, w, #[trigger] o.bytes.subrange(off as int, (off + n) as int)[i]) by { assert(bok(m, w, o.bytes[off + i])); } }
    }
}

pub proof fn lemma_store(m: MirCrate, w: Wit, strict: bool, mem: Mem, p: PV, bs: Seq<AB>, al: nat)
    requires minv(m, w, mem), cl(m, w, bs),
    ensures nu(store(strict, mem, p, bs, al)), store(strict, mem, p, bs, al) matches Ok(m1) ==> minv(m, w, m1) && m1.objs.len() == mem.objs.len(),
{
    if let Some((id, off)) = target(mem, p, bs.len()) {
        let m1 = put_bytes(mem, id, off, bs);
        assert forall|k: int| 0 <= k < m1.objs.len() && known(m, w, k as nat) implies cl(m, w, (#[trigger] m1.objs[k]).bytes) by {
            assert(cl(m, w, mem.objs[k].bytes));
            if k == id { lemma_cl_over(m, w, mem.objs[k].bytes, off, bs); }
        }
    }
}

pub proof fn lemma_get(m: MirCrate, w: Wit, e: EEnv, mem: Mem, pl: Pl)
    requires nd_ok(m, w), minv(m, w, mem), pok(m, w, pl.p.prov), rank(w, pl.ty) > 0,
    ensures nu(get(m, e, mem, pl)), get(m, e, mem, pl) matches Ok(v) ==> vg(m, w, v, pl.ty),
{
    assert(norm_st(m, w, pl.ty));
    let (n, al) = szal(m, pl.ty)->Some_0;
    lemma_load(m, w, e.strict, mem, pl.p, n, al);
    if let Ok(bs) = load(e.strict, mem, pl.p, n, al) {
        lemma_norm(m, w, pl.ty, bs, tfuel(m));
        if let (Ok(x), Some(f)) = (tnorm(m, pl.ty, bs), e.num) {
            let u = as_nums(bs, x, f(mem, pl.p));
            assert forall|i: int| 0 <= i < u.len() implies bok(m, w, #[trigger] u[i]) by { assert(bok(m, w, bs[i])); }
            lemma_norm(m, w, pl.ty, u, tfuel(m));
        }
    }
}

/// **A read at a type the witness has is never `Unsup`**, whatever the memory holds.
pub proof fn lemma_get_means(m: MirCrate, w: Wit, e: EEnv, mem: Mem, pl: Pl)
    requires nd_ok(m, w), rank(w, pl.ty) > 0,
    ensures nu(get(m, e, mem, pl)),
{
    assert(norm_st(m, w, pl.ty));
    let (n, al) = szal(m, pl.ty)->Some_0;
    if let Ok(bs) = load(e.strict, mem, pl.p, n, al) {
        if bs.len() == n {
            lemma_norm(m, w, pl.ty, bs, tfuel(m));
            if let (Ok(x), Some(f)) = (tnorm(m, pl.ty, bs), e.num) { lemma_norm(m, w, pl.ty, as_nums(bs, x, f(mem, pl.p)), tfuel(m)); }
        }
    }
}

pub proof fn lemma_set(m: MirCrate, w: Wit, e: EEnv, mem: Mem, pl: Pl, bs: Seq<AB>)
    requires minv(m, w, mem), bg(m, w, pl.ty, bs), pl.meta is None,
    ensures nu(set(m, e, mem, pl, bs)), set(m, e, mem, pl, bs) matches Ok(m1) ==> minv(m, w, m1) && m1.objs.len() == mem.objs.len(),
{
    lemma_store(m, w, e.strict, mem, pl.p, bs, szal(m, pl.ty)->Some_0.1);
}

pub proof fn lemma_kill(m: MirCrate, w: Wit, mem: Mem, id: nat)
    requires minv(m, w, mem),
    ensures minv(m, w, kill(mem, id)), kill(mem, id).objs.len() == mem.objs.len(),
{
    let m1 = kill(mem, id);
    assert forall|k: int| 0 <= k < m1.objs.len() && known(m, w, k as nat) implies cl(m, w, (#[trigger] m1.objs[k]).bytes) by { assert(cl(m, w, mem.objs[k].bytes)); }
}

pub proof fn lemma_new_obj(m: MirCrate, w: Wit, mem: Mem, a: Option<nat>, n: nat, al: nat, kind: OKind, bytes: Seq<AB>)
    requires minv(m, w, mem), cl(m, w, bytes),
    ensures nu(new_obj(mem, a, n, al, kind, bytes)),
        new_obj(mem, a, n, al, kind, bytes) matches Ok((id, m1)) ==> id == mem.objs.len() && minv(m, w, m1) && m1.objs.len() == id + 1,
{
    if let Ok((id, m1)) = new_obj(mem, a, n, al, kind, bytes) {
        assert forall|k: int| 0 <= k < m1.objs.len() && known(m, w, k as nat) implies cl(m, w, (#[trigger] m1.objs[k]).bytes) by { if k < id { assert(cl(m, w, mem.objs[k].bytes)); } }
    }
}

pub proof fn lemma_vt_word(m: MirCrate, w: Wit, mem: Mem, vt: PV, i: nat)
    requires minv(m, w, mem), pok(m, w, vt.prov),
    ensures nu(vt_word(mem, vt, i)), vt_word(mem, vt, i) matches Ok(p) ==> pok(m, w, p.prov),
{
    let p = PV { addr: vt.addr + 8 * i, prov: vt.prov };
    lemma_load(m, w, false, mem, p, 8, 8);
    if let Ok(bs) = load(false, mem, p, 8, 8) { lemma_dec_pv(m, w, bs); }
}

/// `load` answers no `Unsup`, whatever the pointer.
pub proof fn lemma_dsz(m: MirCrate, mem: Mem, t: Ty, meta: Option<PV>, fuel: nat)
    requires dsz_st(m, t, meta is Some, fuel),
    ensures nu(dsz(m, mem, t, meta, fuel)),
    decreases fuel,
{
    if meta is Some {
        if let Some(r) = rigid(m, t) {
            if r is Tuple || r is Adt { lemma_dsz(m, mem, fld_tys(m, t, 0)->Some_0.last(), meta, (fuel - 1) as nat); }
        }
    }
}

// ------------------------------------------------------------------ places

pub proof fn lemma_shift(mem: Mem, p: PV, d: int)
    ensures nu(shift(mem, p, d)), shift(mem, p, d) matches Ok(q) ==> q.prov == p.prov,
{
}

pub proof fn lemma_fld_pl(m: MirCrate, w: Wit, mem: Mem, pl: Pl, i: nat, ft: Ty, q: SP)
    requires pg(m, w, pl, q), fld_st(m, q, i, ft) is Some,
    ensures nu(fld_pl(m, mem, pl, i, ft)), fld_pl(m, mem, pl, i, ft) matches Ok(r) ==> pg(m, w, r, fld_st(m, q, i, ft)->Some_0),
{
    let l = layout(m, pl.ty)->Some_0;
    let fl = layout(m, ft)->Some_0;
    if q.var matches Some(k) && absent(l, k) {} else {
        let o = fld_off(m, l, q, i)->Some_0;
        assert(fld_is(m, pl, i, ft));
        if unsz_lay(fl) { lemma_dsz(m, mem, ft, pl.meta, tfuel(m)); }
        let p = match pl.var { Some(k) => guard(mem, pl.p, pl.ty, k), None => pl.p };
        assert(pok(m, w, p.prov));
        if let Ok((_, al)) = if unsz_lay(fl) { dsz(m, mem, ft, pl.meta, tfuel(m)) } else { Ok((0nat, 1nat)) } { lemma_shift(mem, p, round(o, al) as int); }
    }
}

pub proof fn lemma_elem_pl(m: MirCrate, w: Wit, mem: Mem, pl: Pl, i: nat, q: SP)
    requires pg(m, w, pl, q), len_st(m, q),
    ensures nu(pl_len(m, pl)), nu(elem_pl(m, mem, pl, i)), elem_pl(m, mem, pl, i) matches Ok(r) ==> pg(m, w, r, SP { ty: elem(m, q.ty)->Some_0.0, meta: false, var: None }),
{
    let z = elem(m, pl.ty)->Some_0.1;
    lemma_shift(mem, pl.p, (i * z) as int);
}

pub proof fn lemma_pl_active(m: MirCrate, w: Wit, e: EEnv, mem: Mem, pl: Pl)
    requires minv(m, w, mem), pok(m, w, pl.p.prov), act_st(m, pl.ty), szal(m, pl.ty) is Some,
    ensures nu(pl_active(m, e, mem, pl)), pl_active(m, e, mem, pl) matches Ok(k) ==> k < adt_row(m, pl.ty)->Some_0.variants@.len(),
{
    let (n, al) = szal(m, pl.ty)->Some_0;
    lemma_load(m, w, e.strict, mem, pl.p, n, al);
    if let Ok(bs) = load(e.strict, mem, pl.p, n, al) { lemma_active(m, pl.ty, bs); }
}

pub proof fn lemma_loc(m: MirCrate, w: Wit, b: Body, mem: Mem, fr: EFr, x: nat)
    requires lg(m, b, mem, fr.locs), x < b.locals@.len(),
    ensures loc_pl(b, mem, fr, x) matches Ok(pl) && pg(m, w, pl, SP { ty: b.locals@[x as int].ty, meta: false, var: None }),
{
    assert(m.allocs@.len() <= fr.locs[x as int] < mem.objs.len());
}

pub proof fn lemma_proj(m: MirCrate, w: Wit, e: EEnv, b: Body, mem: Mem, fr: EFr, pl: Pl, pe: ProjectionElem, q: SP)
    requires nd_ok(m, w), minv(m, w, mem), lg(m, b, mem, fr.locs), pg(m, w, pl, q), proj_st(m, w, b, q, pe) is Some,
    ensures nu(proj(m, e, b, mem, fr, pl, pe)), proj(m, e, b, mem, fr, pl, pe) matches Ok(r) ==> pg(m, w, r, proj_st(m, w, b, q, pe)->Some_0),
{
    match pe {
        ProjectionElem::Deref => { lemma_get(m, w, e, mem, pl); if let Ok(v) = get(m, e, mem, pl) { lemma_split_ptr(m, w, v.bs); } },
        ProjectionElem::Field(i, ft) => { lemma_fld_pl(m, w, mem, pl, i as nat, ft, q); },
        ProjectionElem::Index(x) => {
            lemma_loc(m, w, b, mem, fr, x as nat);
            let ip = loc_pl(b, mem, fr, x as nat)->Ok_0;
            lemma_get(m, w, e, mem, ip);
            if let Ok(v) = get(m, e, mem, ip) { lemma_elem_pl(m, w, mem, pl, int_val(v.bs)->Ok_0 as nat, q); }
        },
        ProjectionElem::ConstantIndex { offset, min_length: _, from_end } => {
            lemma_elem_pl(m, w, mem, pl, 0, q);
            if let Ok(n) = pl_len(m, pl) { lemma_elem_pl(m, w, mem, pl, if from_end { (n - offset) as nat } else { offset as nat }, q); }
        },
        ProjectionElem::Subslice { from, to: _, from_end: _ } => { lemma_shift(mem, pl.p, (from as nat * elem(m, pl.ty)->Some_0.1) as int); },
        ProjectionElem::Downcast(_) => { lemma_pl_active(m, w, e, mem, pl); },
        _ => {},
    }
}

pub proof fn lemma_projs(m: MirCrate, w: Wit, e: EEnv, b: Body, mem: Mem, fr: EFr, base: Pl, ps: Seq<ProjectionElem>, n: nat, q: SP)
    requires nd_ok(m, w), minv(m, w, mem), lg(m, b, mem, fr.locs), pg(m, w, base, q), projs_st(m, w, b, q, ps, n) is Some,
    ensures nu(projs(m, e, b, mem, fr, base, ps, n)), projs(m, e, b, mem, fr, base, ps, n) matches Ok(r) ==> pg(m, w, r, projs_st(m, w, b, q, ps, n)->Some_0),
    decreases n,
{
    if n > 0 {
        lemma_projs(m, w, e, b, mem, fr, base, ps, (n - 1) as nat, q);
        if let Ok(pl) = projs(m, e, b, mem, fr, base, ps, (n - 1) as nat) { lemma_proj(m, w, e, b, mem, fr, pl, ps[n - 1], projs_st(m, w, b, q, ps, (n - 1) as nat)->Some_0); }
    }
}

pub proof fn lemma_place(m: MirCrate, w: Wit, e: EEnv, b: Body, mem: Mem, fr: EFr, p: Place)
    requires nd_ok(m, w), minv(m, w, mem), lg(m, b, mem, fr.locs), place_st(m, w, b, p) is Some,
    ensures nu(place(m, e, b, mem, fr, p)), place(m, e, b, mem, fr, p) matches Ok(pl) ==> pg(m, w, pl, place_st(m, w, b, p)->Some_0),
{
    lemma_loc(m, w, b, mem, fr, p.local as nat);
    let base = loc_pl(b, mem, fr, p.local as nat)->Ok_0;
    lemma_projs(m, w, e, b, mem, fr, base, p.projection@, p.projection@.len(), SP { ty: b.locals@[p.local as int].ty, meta: false, var: None });
}

} // verus!
