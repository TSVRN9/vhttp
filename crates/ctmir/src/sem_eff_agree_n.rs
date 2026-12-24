//! A typed copy (`norm`) keeps `rep`: for the proof of `sem_eff_agree`.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, int_of, layout, offs_of, rigid, strip_pat, vec_elem};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[allow(unused_imports)]
use ctcore::sem::Val;
use vstd::prelude::*;

verus! {

/// `norm` keeps the length, never panics, and gives a scalar's bytes back with the same integer.
pub proof fn lemma_norm_len(m: MirCrate, t: Ty, bs: Seq<AB>, fuel: nat)
    ensures
        norm(m, t, bs, fuel) matches Ok(x) ==> x.len() == bs.len() && (szal(m, t) matches Some((n, _)) && n == bs.len()),
        !(norm(m, t, bs, fuel) matches Err(Er::Panic)),
    decreases fuel, 0nat, 0nat,
{
    if fuel > 0 && szal(m, t) is Some && rigid(m, t) is Some && bs.len() == szal(m, t)->Some_0.0 {
        let f = (fuel - 1) as nat;
        let n = bs.len();
        if let Some(it) = prim(m, t) {
            if let Some(v) = dec(bs) { lemma_enc(v, n, None); }
        } else {
            match rigid(m, t)->Some_0 {
                RigidTy::Ref(_, _, _) | RigidTy::RawPtr(_, _) => {
                    if let Some(a) = dec_pv(part(bs, 0, 8)) { lemma_enc(a.addr, 8, a.prov); }
                    if let Some(a) = dec_pv(part(bs, 8, 8)) { lemma_enc(a.addr, 8, a.prov); lemma_enc(a.addr, 8, None); }
                    lemma_part_all(bs);
                },
                RigidTy::FnPtr(_) => { if let Some(a) = dec_pv(bs) { lemma_enc(a.addr, 8, a.prov); } },
                RigidTy::Pat(base, _) => { lemma_norm_len(m, base, bs, f); },
                RigidTy::Array(_, _) => {
                    if let (Some((e, z)), Some(c)) = (elem(m, t), arr_len(m, t)) { lemma_norm_elems_len(m, e, z, bs, f, c); }
                },
                RigidTy::Tuple(_) | RigidTy::Closure(_, _) => {
                    if let (Some(ts), Some(os)) = (fld_tys(m, t, 0), offs_of(layout(m, t)->Some_0.fields)) { lemma_norm_flds_len(m, ts, os, bs, f, ts.len()); }
                },
                RigidTy::Adt(_, _) => {
                    if let Ok(k) = active(m, t, bs) {
                        if let (Some(ts), Some(os)) = (fld_tys(m, t, k), var_offs(layout(m, t)->Some_0, k)) { lemma_norm_flds_len(m, ts, os, bs, f, ts.len()); }
                    }
                },
                _ => {},
            }
        }
    }
}

pub proof fn lemma_norm_flds_len(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, fuel: nat, n: nat)
    ensures
        norm_flds(m, ts, os, bs, fuel, n) matches Ok(x) ==> x.len() == bs.len(),
        !(norm_flds(m, ts, os, bs, fuel, n) matches Err(Er::Panic)),
    decreases fuel, 1nat, n,
{
    if n > 0 && n <= ts.len() {
        lemma_norm_flds_len(m, ts, os, bs, fuel, (n - 1) as nat);
        if let (Some(o), Some((z, _))) = (off_at(os, (n - 1) as nat), szal(m, ts[n - 1])) { lemma_norm_len(m, ts[n - 1], part(bs, o, z), fuel); }
    }
}

pub proof fn lemma_norm_elems_len(m: MirCrate, e: Ty, z: nat, bs: Seq<AB>, fuel: nat, n: nat)
    ensures
        norm_elems(m, e, z, bs, fuel, n) matches Ok(x) ==> x.len() == bs.len(),
        !(norm_elems(m, e, z, bs, fuel, n) matches Err(Er::Panic)),
    decreases fuel, 1nat, n,
{
    if n > 0 {
        lemma_norm_elems_len(m, e, z, bs, fuel, (n - 1) as nat);
        lemma_norm_len(m, e, part(bs, ((n - 1) * z) as nat, z), fuel);
    }
}

/// Field `i` of the normal form is the normal form of field `i`.
pub proof fn lemma_norm_flds_at(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, fuel: nat, n: nat, i: nat)
    requires norm_flds(m, ts, os, bs, fuel, n) is Ok, i < n <= ts.len(), flds_ok(m, ts, os, bs.len()),
    ensures
        off_at(os, i) matches Some(o) && szal(m, ts[i as int]) matches Some((z, _)) && o + z <= bs.len()
            && norm(m, ts[i as int], part(bs, o, z), fuel) == Ok::<Seq<AB>, Er>(part(norm_flds(m, ts, os, bs, fuel, n)->Ok_0, o, z)),
    decreases n,
{
    lemma_norm_flds_len(m, ts, os, bs, fuel, (n - 1) as nat);
    let acc = norm_flds(m, ts, os, bs, fuel, (n - 1) as nat)->Ok_0;
    let (o, z) = (off_at(os, (n - 1) as nat)->Some_0, szal(m, ts[n - 1])->Some_0.0);
    lemma_norm_len(m, ts[n - 1], part(bs, o, z), fuel);
    let x = norm(m, ts[n - 1], part(bs, o, z), fuel)->Ok_0;
    if i == n - 1 {
        lemma_over(acc, o, x, o, z);
        lemma_part_all(x);
    } else {
        lemma_norm_flds_at(m, ts, os, bs, fuel, (n - 1) as nat, i);
        let (o1, z1) = (off_at(os, i)->Some_0, szal(m, ts[i as int])->Some_0.0);
        assert(szal(m, ts[n - 1]) is Some);
        assert(off_range(o1, z1, o, z));
        lemma_over(acc, o, x, o1, z1);
    }
}

pub proof fn lemma_norm_elems_at(m: MirCrate, e: Ty, z: nat, bs: Seq<AB>, fuel: nat, n: nat, i: nat)
    requires norm_elems(m, e, z, bs, fuel, n) is Ok, i < n,
    ensures
        i * z + z <= bs.len(), n * z <= bs.len(),
        norm(m, e, part(bs, (i * z) as nat, z), fuel) == Ok::<Seq<AB>, Er>(part(norm_elems(m, e, z, bs, fuel, n)->Ok_0, (i * z) as nat, z)),
    decreases n,
{
    lemma_norm_elems_len(m, e, z, bs, fuel, (n - 1) as nat);
    let acc = norm_elems(m, e, z, bs, fuel, (n - 1) as nat)->Ok_0;
    let o = ((n - 1) * z) as nat;
    assert(n * z == (n - 1) * z + z) by (nonlinear_arith);
    lemma_norm_len(m, e, part(bs, o, z), fuel);
    let x = norm(m, e, part(bs, o, z), fuel)->Ok_0;
    if i == n - 1 {
        lemma_over(acc, o, x, o, z);
        lemma_part_all(x);
    } else {
        lemma_norm_elems_at(m, e, z, bs, fuel, (n - 1) as nat, i);
        assert(i * z + z <= (n - 1) * z) by (nonlinear_arith) requires i < n - 1;
        lemma_over(acc, o, x, (i * z) as nat, z);
    }
}

/// The integer in a scalar's bytes, patterns stripped.
pub proof fn lemma_norm_int(m: MirCrate, t: Ty, bs: Seq<AB>, fuel: nat)
    requires norm(m, t, bs, fuel) is Ok, prim(m, strip_pat(m, t)) is Some,
    ensures dec(norm(m, t, bs, fuel)->Ok_0) == dec(bs), dec(bs) is Some,
{
    let u = strip_pat(m, t);
    let f: nat = if u == t && !(rigid(m, t)->Some_0 is Pat) { fuel } else { (fuel - 1) as nat };
    assert(norm(m, u, bs, f) == norm(m, t, bs, fuel));
    lemma_dec(bs);
    lemma_enc(dec(bs)->Some_0, bs.len(), None);
}

/// A tag that is written and then read back lies in the bytes.
pub proof fn lemma_tag_in(m: MirCrate, t: Ty, k: nat, x: Seq<AB>)
    requires set_tag(m, t, k, x) is Ok, tag_of(m, t, k) matches Ok(Some(_)),
    ensures tag_of(m, t, k) matches Ok(Some((o, n, _))) && o + n <= x.len(),
{
    let (o, n, v) = tag_of(m, t, k)->Ok_0->Some_0;
    lemma_enc(v, n, None);
    let y = over(x, o, enc(v, n, None));
    if o + n > x.len() {
        lemma_dec(part(y, o, n));
        assert(n > 0);
        assert(part(y, o, n)[0] is Un);
    }
}

/// A pointer keeps its words, a length only its number.
pub proof fn lemma_norm_ref(m: MirCrate, t: Ty, bs: Seq<AB>, fuel: nat)
    requires norm(m, t, bs, fuel) is Ok, rigid(m, t) is Some, rigid(m, t)->Some_0 is Ref,
    ensures
        split_ptr(bs) is Ok, pointee(m, t) is Some,
        split_ptr(norm(m, t, bs, fuel)->Ok_0) == Ok::<(PV, Option<PV>), Er>((split_ptr(bs)->Ok_0.0, match split_ptr(bs)->Ok_0.1 { Some(d) => Some(md_of(m, pointee(m, t)->Some_0, d)), None => None })),
{
    assert(prim(m, t) is None);
    let a = dec_pv(part(bs, 0, 8))->Some_0;
    lemma_dec(part(bs, 0, 8));
    if wide(m, t) == Some(true) {
        lemma_dec(part(bs, 8, 8));
        lemma_split(a, Some(md_of(m, pointee(m, t)->Some_0, dec_pv(part(bs, 8, 8))->Some_0)));
    } else {
        lemma_part_all(bs);
        lemma_split(a, None);
    }
}

/// Field `i` of the normal form, when field `i` of `bs` holds `v`.
pub proof fn lemma_norm_rep_at(m: MirCrate, mem: Mem, am: AMap, v: Val, t: Ty, o: nat, bs: Seq<AB>, out: Seq<AB>, f: nat)
    requires
        rep_at(m, mem, am, v, t, Some(o), bs, yes(bs.len())), lay_ok(m), bs.len() == out.len(),
        szal(m, t) matches Some((z, _)) ==> o + z <= bs.len() && norm(m, t, part(bs, o, z), f) == Ok::<Seq<AB>, Er>(part(out, o, z)),
    ensures rep_at(m, mem, am, v, t, Some(o), out, yes(bs.len())),
    decreases v, 4nat,
{
    if let Some((z, _)) = szal(m, t) {
        lemma_yes(bs.len(), o, z);
        lemma_norm_rep(m, mem, am, v, t, part(bs, o, z), f);
    }
}

/// The variant a rep'd ADT has is the active one.
pub proof fn lemma_tag_yes(m: MirCrate, t: Ty, k: nat, bs: Seq<AB>)
    requires layout(m, t) matches Some(l) && tag_rep(m, t, l, k, bs, yes(bs.len())),
    ensures active(m, t, bs) matches Ok(j) ==> j == k,
{
    let l = layout(m, t)->Some_0;
    let n = bs.len();
    if let Some((o, z, _)) = tag_at(l) {
        if o + z <= n { lemma_yes(n, o, z); } else {
            assert(part(bs, o, z) =~= blank(z));
            lemma_dec(blank(z));
            if z > 0 { assert(blank(z)[0] is Un); } else { assert(all(wpart(yes(n), o, z))); }
        }
    }
}

proof fn lemma_norm_tup(m: MirCrate, mem: Mem, am: AMap, v: Val, t: Ty, bs: Seq<AB>, fuel: nat)
    requires rep(m, mem, am, v, t, bs, yes(bs.len())), norm(m, t, bs, fuel) is Ok, lay_ok(m), v is Tup,
    ensures rep(m, mem, am, v, t, norm(m, t, bs, fuel)->Ok_0, yes(bs.len())),
    decreases v, 2nat,
{
    let out = norm(m, t, bs, fuel)->Ok_0;
    let n = bs.len();
    let w = yes(n);
    lemma_norm_len(m, t, bs, fuel);
    let f = (fuel - 1) as nat;
    assert(all(w));
    assert(prim(m, t) is None);
    let vs = v->Tup_0;
    if fld_tys(m, t, 0) is None || rg_offs(m, t, None) is None { return; }
    let ts = fld_tys(m, t, 0)->Some_0;
    let os = rg_offs(m, t, None)->Some_0;
    assert(var_offs(layout(m, t)->Some_0, 0) == Some(os));
    assert forall|i: int| 0 <= i < vs.len() && i < ts.len() implies rep_at(m, mem, am, #[trigger] vs[i], ts[i], off_at(os, i as nat), out, w) by {
        lemma_norm_flds_at(m, ts, os, bs, f, ts.len(), i as nat);
        assert(rep_at(m, mem, am, vs[i], ts[i], off_at(os, i as nat), bs, w));
        lemma_norm_rep_at(m, mem, am, vs[i], ts[i], off_at(os, i as nat)->Some_0, bs, out, f);
    }
}

proof fn lemma_norm_adt(m: MirCrate, mem: Mem, am: AMap, v: Val, t: Ty, bs: Seq<AB>, fuel: nat)
    requires rep(m, mem, am, v, t, bs, yes(bs.len())), norm(m, t, bs, fuel) is Ok, lay_ok(m), v is Adt,
    ensures rep(m, mem, am, v, t, norm(m, t, bs, fuel)->Ok_0, yes(bs.len())),
    decreases v, 2nat,
{
    let out = norm(m, t, bs, fuel)->Ok_0;
    let n = bs.len();
    let w = yes(n);
    lemma_norm_len(m, t, bs, fuel);
    let f = (fuel - 1) as nat;
    assert(all(w));
    assert(prim(m, t) is None);
    let (k, vs) = (v->Adt_0, v->Adt_1);
    let l = layout(m, t)->Some_0;
    lemma_tag_yes(m, t, k, bs);
    let ts = fld_tys(m, t, k)->Some_0;
    let os = var_offs(l, k)->Some_0;
    let x = norm_flds(m, ts, os, bs, f, ts.len())->Ok_0;
    lemma_norm_flds_len(m, ts, os, bs, f, ts.len());
    assert(set_tag(m, t, k, x) == Ok::<Seq<AB>, Er>(out));
    assert(active(m, t, out) == Ok::<nat, Er>(k));
    assert(flds_ok(m, ts, os, n) && tag_ok(m, t, k, ts, os));
    assert forall|i: int| 0 <= i < vs.len() && i < ts.len() implies rep_at(m, mem, am, #[trigger] vs[i], ts[i], off_at(os, i as nat), out, w) by {
        lemma_norm_flds_at(m, ts, os, bs, f, ts.len(), i as nat);
        assert(rep_at(m, mem, am, vs[i], ts[i], off_at(os, i as nat), bs, w));
        let (o, z) = (off_at(os, i as nat)->Some_0, szal(m, ts[i])->Some_0.0);
        lemma_set_tag_part(m, t, k, ts, os, x, i);
        lemma_norm_rep_at(m, mem, am, vs[i], ts[i], o, bs, out, f);
    }
}

/// Writing the tag of `k` leaves `k`'s fields.
pub proof fn lemma_set_tag_part(m: MirCrate, t: Ty, k: nat, ts: Seq<Ty>, os: Seq<MachineSize>, x: Seq<AB>, i: int)
    requires set_tag(m, t, k, x) is Ok, tag_ok(m, t, k, ts, os), 0 <= i < ts.len(), szal(m, ts[i]) is Some, off_at(os, i as nat) is Some,
        off_at(os, i as nat)->Some_0 + szal(m, ts[i])->Some_0.0 <= x.len(),
    ensures
        part(set_tag(m, t, k, x)->Ok_0, off_at(os, i as nat)->Some_0, szal(m, ts[i])->Some_0.0) == part(x, off_at(os, i as nat)->Some_0, szal(m, ts[i])->Some_0.0),
        set_tag(m, t, k, x)->Ok_0.len() == x.len(),
{
    if let Ok(Some((to, tn, tv))) = tag_of(m, t, k) {
        lemma_enc(tv, tn, None);
        lemma_tag_in(m, t, k, x);
        lemma_over(x, to, enc(tv, tn, None), off_at(os, i as nat)->Some_0, szal(m, ts[i])->Some_0.0);
    }
}

proof fn lemma_norm_arr(m: MirCrate, mem: Mem, am: AMap, v: Val, t: Ty, bs: Seq<AB>, fuel: nat)
    requires rep(m, mem, am, v, t, bs, yes(bs.len())), norm(m, t, bs, fuel) is Ok, lay_ok(m), v is Arr,
    ensures rep(m, mem, am, v, t, norm(m, t, bs, fuel)->Ok_0, yes(bs.len())),
    decreases v, 2nat,
{
    let out = norm(m, t, bs, fuel)->Ok_0;
    let n = bs.len();
    let w = yes(n);
    lemma_norm_len(m, t, bs, fuel);
    let f = (fuel - 1) as nat;
    assert(all(w));
    assert(prim(m, t) is None);
    let vs = v->Arr_0;
    if vec_elem(m, t) is None && elem(m, t) is Some {
        let (x, z) = elem(m, t)->Some_0;
        assert forall|i: int| 0 <= i < vs.len() implies rep_at(m, mem, am, #[trigger] vs[i], x, Some((i * z) as nat), out, w) by {
            lemma_norm_elems_at(m, x, z, bs, f, vs.len(), i as nat);
            assert(rep_at(m, mem, am, vs[i], x, Some((i * z) as nat), bs, w));
            lemma_norm_rep_at(m, mem, am, vs[i], x, (i * z) as nat, bs, out, f);
        }
    }
}

/// **A typed copy holds the value the bytes did.**
pub proof fn lemma_norm_rep(m: MirCrate, mem: Mem, am: AMap, v: Val, t: Ty, bs: Seq<AB>, fuel: nat)
    requires rep(m, mem, am, v, t, bs, yes(bs.len())), norm(m, t, bs, fuel) is Ok, lay_ok(m),
    ensures rep(m, mem, am, v, t, norm(m, t, bs, fuel)->Ok_0, yes(bs.len())),
    decreases v, 3nat,
{
    match v {
        Val::Unit => {},
        Val::Int(_) => { lemma_norm_int(m, t, bs, fuel); },
        Val::Tup(_) => { lemma_norm_tup(m, mem, am, v, t, bs, fuel); },
        Val::Adt(_, _) => { lemma_norm_adt(m, mem, am, v, t, bs, fuel); },
        Val::Arr(_) => { if vec_elem(m, t) is None { lemma_norm_arr(m, mem, am, v, t, bs, fuel); } },
        Val::Shr(_) | Val::Mut(_) => { lemma_norm_ref(m, t, bs, fuel); },
    }
}

} // verus!
