//! Labels of one run: where everything is public, as in a fn called through a pointer.
#[allow(unused_imports)]
use crate::leak_ca::*;
#[allow(unused_imports)]
use crate::leak_cm::*;
#[allow(unused_imports)]
use crate::leak_cp::*;
#[allow(unused_imports)]
use crate::leak_cr::*;
#[allow(unused_imports)]
use crate::leak_ct::*;
#[allow(unused_imports)]
use crate::leak_cv::*;
#[allow(unused_imports)]
use crate::leak_cw::*;
#[allow(unused_imports)]
use crate::leak_ev::*;
#[cfg(verus_keep_ghost)]
use crate::leak_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::leak_leaves::store_to;
#[allow(unused_imports)]
use crate::leak_mem::*;
#[cfg(verus_keep_ghost)]
use crate::leak_rval::*;
#[cfg(verus_keep_ghost)]
use crate::leak_stm::*;
#[allow(unused_imports)]
use crate::leak_val::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{layout, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[allow(unused_imports)]
use crate::leak_cn::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::lemma_enc;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, offs_of};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ values

/// Bytes that hold no pointer out of the world.
pub open spec fn wbs(rm: Rm, bs: Seq<AB>) -> bool { forall|i: int| 0 <= i < bs.len() ==> bok(rm, Cell::W, #[trigger] bs[i]) }

pub proof fn lemma_wbs_vok(c: Cert, rm: Rm, mem: Mem, bs: Seq<AB>)
    requires
        wbs(rm, bs),
    ensures
        vok(c, rm, mem, fill(Cell::W, bs.len()), bs),
{
    assert forall|i: int| 0 <= i < bs.len() implies ((#[trigger] bs[i]) matches AB::By(_, p) ==> (p matches Some(Prov::Obj { id, .. }) ==> id < rm.len() && rm[id as int] == 0)) by { assert(bok(rm, Cell::W, bs[i])); }
    lemma_w_raw(c, rm, mem, bs);
}

pub proof fn lemma_vok_wbs(c: Cert, rm: Rm, mem: Mem, l: Cs, bs: Seq<AB>)
    requires
        raw(c, rm, mem, l, bs),
        pubw(l),
    ensures
        wbs(rm, bs),
{
    assert forall|i: int| 0 <= i < bs.len() implies bok(rm, Cell::W, #[trigger] bs[i]) by { assert(bok(rm, l[i], bs[i]) && (isn(l[i]) || l[i] is W)); }
}

pub proof fn lemma_wover(rm: Rm, a: Seq<AB>, o: nat, b: Seq<AB>)
    requires
        wbs(rm, a),
        wbs(rm, b),
    ensures
        wbs(rm, over(a, o, b)),
{
    let x = over(a, o, b);
    assert forall|i: int| 0 <= i < x.len() implies bok(rm, Cell::W, #[trigger] x[i]) by { if o <= i < o + b.len() { assert(x[i] == b[i - o]); } else { assert(x[i] == a[i]); } }
}

pub proof fn lemma_wpart(rm: Rm, a: Seq<AB>, o: nat, n: nat)
    requires
        wbs(rm, a),
    ensures
        wbs(rm, part(a, o, n)),
{
    let x = part(a, o, n);
    assert forall|i: int| 0 <= i < x.len() implies bok(rm, Cell::W, #[trigger] x[i]) by { if o + n <= a.len() { assert(x[i] == a[o + i]); } }
}

proof fn lemma_wenc(rm: Rm, v: nat, n: nat, p: Option<Prov>)
    requires
        p matches Some(Prov::Obj { id, .. }) ==> id < rm.len() && rm[id as int] == 0,
    ensures
        wbs(rm, enc(v, n, p)),
{
    lemma_enc(v, n, p);
}

/// The word in world bytes goes to the world.
pub proof fn lemma_wword(rm: Rm, bs: Seq<AB>)
    requires
        wbs(rm, bs),
    ensures
        dec_pv(bs) matches Some(p) ==> wptr(rm, p) && wbs(rm, enc_pv(p)),
{
    if let Some(p) = dec_pv(bs) {
        if p.prov is Some { assert(bok(rm, Cell::W, bs[0])); }
        lemma_wenc(rm, p.addr, 8, p.prov);
    }
}

proof fn lemma_wcat(rm: Rm, a: Seq<AB>, b: Seq<AB>)
    requires
        wbs(rm, a),
        wbs(rm, b),
    ensures
        wbs(rm, a + b),
{
    let x = a + b;
    assert forall|i: int| 0 <= i < x.len() implies bok(rm, Cell::W, #[trigger] x[i]) by { if i < a.len() { assert(x[i] == a[i]); } else { assert(x[i] == b[i - a.len()]); } }
}

/// A typed copy of world bytes.
pub proof fn lemma_wnorm(rm: Rm, m: MirCrate, t: Ty, bs: Seq<AB>, fuel: nat)
    requires
        wbs(rm, bs),
    ensures
        norm(m, t, bs, fuel) matches Ok(x) ==> wbs(rm, x),
    decreases fuel, 0nat, 0nat,
{
    hide(szal); hide(layout); hide(prim); hide(prim_ok); hide(scalar_range); hide(in_wrap); hide(wbs); hide(active); hide(tag_of); hide(enc); hide(enc_pv); hide(dec_pv); hide(part); hide(over); hide(al_of); hide(stride); hide(elem);
    hide(fld_tys); hide(var_offs); hide(offs_of); hide(arr_len); hide(dec);
    if fuel > 0 && norm(m, t, bs, fuel) is Ok {
        let f = (fuel - 1) as nat;
        let n = szal(m, t)->Some_0.0;
        if prim(m, t) is Some { lemma_wenc(rm, dec(bs)->Some_0, n, None); } else {
            lemma_wpart(rm, bs, 0, 8);
            lemma_wpart(rm, bs, 8, 8);
            match rigid(m, t)->Some_0 {
                RigidTy::Ref(_, _, _) | RigidTy::RawPtr(_, _) => {
                    lemma_wword(rm, part(bs, 0, 8));
                    lemma_wword(rm, part(bs, 8, 8));
                    if let (Some(a), Some(d)) = (dec_pv(part(bs, 0, 8)), dec_pv(part(bs, 8, 8))) { lemma_wcat(rm, enc_pv(a), enc_pv(d)); }
                },
                RigidTy::FnPtr(_) => lemma_wword(rm, bs),
                RigidTy::Pat(base, _) => lemma_wnorm(rm, m, base, bs, f),
                RigidTy::Array(_, _) => if let (Some((e, z)), Some(c)) = (elem(m, t), arr_len(m, t)) { lemma_wnorm_elems(rm, m, e, z, bs, f, c); },
                RigidTy::Tuple(_) | RigidTy::Closure(_, _) => if let (Some(ts), Some(os)) = (fld_tys(m, t, 0), offs_of(layout(m, t)->Some_0.fields)) { lemma_wnorm_flds(rm, m, ts, os, bs, f, ts.len()); },
                RigidTy::Adt(_, _) => if let Ok(k) = active(m, t, bs) {
                    if let (Some(ts), Some(os)) = (fld_tys(m, t, k), var_offs(layout(m, t)->Some_0, k)) {
                        lemma_wnorm_flds(rm, m, ts, os, bs, f, ts.len());
                        if let (Ok(x), Ok(Some((off, z, v)))) = (norm_flds(m, ts, os, bs, f, ts.len()), tag_of(m, t, k)) {
                            lemma_wenc(rm, v, z, None);
                            lemma_wover(rm, x, off, enc(v, z, None));
                        }
                    }
                },
                _ => {},
            }
        }
    }
}

proof fn lemma_wblank(rm: Rm, n: nat)
    ensures
        wbs(rm, blank(n)),
{
}

proof fn lemma_wnorm_flds(rm: Rm, m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, fuel: nat, n: nat)
    requires
        wbs(rm, bs),
    ensures
        norm_flds(m, ts, os, bs, fuel, n) matches Ok(x) ==> wbs(rm, x),
    decreases fuel, 1nat, n,
{
    hide(wbs); hide(szal); hide(over); hide(part); hide(blank);
    lemma_wblank(rm, bs.len());
    if n > 0 && n <= ts.len() {
        lemma_wnorm_flds(rm, m, ts, os, bs, fuel, (n - 1) as nat);
        if let (Ok(a), Some(o), Some((z, _))) = (norm_flds(m, ts, os, bs, fuel, (n - 1) as nat), off_at(os, (n - 1) as nat), szal(m, ts[n - 1])) {
            lemma_wpart(rm, bs, o, z);
            lemma_wnorm(rm, m, ts[n - 1], part(bs, o, z), fuel);
            if let Ok(x) = norm(m, ts[n - 1], part(bs, o, z), fuel) { lemma_wover(rm, a, o, x); }
        }
    }
}

proof fn lemma_wnorm_elems(rm: Rm, m: MirCrate, e: Ty, z: nat, bs: Seq<AB>, fuel: nat, n: nat)
    requires
        wbs(rm, bs),
    ensures
        norm_elems(m, e, z, bs, fuel, n) matches Ok(x) ==> wbs(rm, x),
    decreases fuel, 1nat, n,
{
    hide(wbs); hide(over); hide(part); hide(blank);
    lemma_wblank(rm, bs.len());
    if n > 0 {
        lemma_wnorm_elems(rm, m, e, z, bs, fuel, (n - 1) as nat);
        if let Ok(a) = norm_elems(m, e, z, bs, fuel, (n - 1) as nat) {
            let o = ((n - 1) * z) as nat;
            lemma_wpart(rm, bs, o, z);
            lemma_wnorm(rm, m, e, part(bs, o, z), fuel);
            if let Ok(x) = norm(m, e, part(bs, o, z), fuel) { lemma_wover(rm, a, o, x); }
        }
    }
}

// ------------------------------------------------------------------ classes

pub open spec fn wcl(n: nat) -> Seq<Cb> { Seq::new(n, |_i: int| Cb::D) }

proof fn lemma_wcl_part(n: nat, o: nat, z: nat)
    requires
        o + z <= n,
    ensures
        cpart(wcl(n), o, z) == wcl(z),
{
    assert(cpart(wcl(n), o, z) =~= wcl(z));
}

pub proof fn lemma_pb_part(l: Seq<Cb>, o: nat, z: nat)
    requires
        pb(l),
        o + z <= l.len(),
    ensures
        pb(cpart(l, o, z)),
{
    let k = cpart(l, o, z);
    assert forall|i: int| 0 <= i < k.len() implies !((#[trigger] k[i]) is S) by { assert(k[i] == l[o + i]); }
}

/// A typed copy of public bytes may go to the world.
pub proof fn lemma_wnl(m: MirCrate, t: Ty, l: Seq<Cb>, fuel: nat)
    requires
        pb(l),
    ensures
        nl(m, t, l, wcl(l.len()), fuel),
    decreases fuel, 0nat, 0nat,
{
    hide(szal); hide(layout); hide(prim); hide(elem); hide(fld_tys); hide(var_offs); hide(offs_of); hide(arr_len); hide(tag_at);
    let k = wcl(l.len());
    if fuel > 0 && szal(m, t) is Some && rigid(m, t) is Some && szal(m, t)->Some_0.0 == l.len() {
        let f = (fuel - 1) as nat;
        if prim(m, t) is None {
            if 8 <= l.len() { lemma_pb_part(l, 0, 8); lemma_wcl_part(l.len(), 0, 8); }
            if 16 <= l.len() { lemma_pb_part(l, 8, 8); lemma_wcl_part(l.len(), 8, 8); }
            match rigid(m, t)->Some_0 {
                RigidTy::Pat(base, _) => lemma_wnl(m, base, l, f),
                RigidTy::Array(_, _) => if let (Some((e, z)), Some(c)) = (elem(m, t), arr_len(m, t)) { lemma_wnl_elems(m, e, z, l, f, c); },
                RigidTy::Tuple(_) | RigidTy::Closure(_, _) => if let (Some(ts), Some(os)) = (fld_tys(m, t, 0), offs_of(layout(m, t)->Some_0.fields)) { lemma_wnl_flds(m, ts, os, l, f, ts.len()); },
                RigidTy::Adt(_, _) => if let Some(row) = adt_row(m, t) {
                    if row.kind is Union { assert forall|i: int| 0 <= i < l.len() implies cle(#[trigger] l[i], k[i]) by { } } else {
                        if let Some(y) = layout(m, t) { if let Some((off, n, _)) = tag_at(y) { if off + n <= l.len() { lemma_pb_part(l, off, n); } } }
                        assert forall|v: nat| v < row.variants@.len() implies match (#[trigger] fld_tys(m, t, v), var_offs(layout(m, t)->Some_0, v)) {
                            (Some(ts), Some(os)) => ts.len() == os.len() ==> nl_flds(m, ts, os, l, k, f, ts.len()),
                            _ => true,
                        } by { if let (Some(ts), Some(os)) = (fld_tys(m, t, v), var_offs(layout(m, t)->Some_0, v)) { lemma_wnl_flds(m, ts, os, l, f, ts.len()); } }
                    }
                },
                _ => {},
            }
        }
    }
}

proof fn lemma_wnl_flds(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, l: Seq<Cb>, fuel: nat, n: nat)
    requires
        pb(l),
    ensures
        nl_flds(m, ts, os, l, wcl(l.len()), fuel, n),
    decreases fuel, 1nat, n,
{
    hide(szal); hide(pb);
    if n > 0 && n <= ts.len() {
        lemma_wnl_flds(m, ts, os, l, fuel, (n - 1) as nat);
        if let (Some(o), Some((z, _))) = (off_at(os, (n - 1) as nat), szal(m, ts[n - 1])) {
            if o + z <= l.len() { lemma_pb_part(l, o, z); lemma_wcl_part(l.len(), o, z); lemma_wnl(m, ts[n - 1], cpart(l, o, z), fuel); }
        }
    }
}

proof fn lemma_wnl_elems(m: MirCrate, e: Ty, z: nat, l: Seq<Cb>, fuel: nat, n: nat)
    requires
        pb(l),
    ensures
        nl_elems(m, e, z, l, wcl(l.len()), fuel, n),
    decreases fuel, 1nat, n,
{
    hide(pb);
    if n > 0 {
        lemma_wnl_elems(m, e, z, l, fuel, (n - 1) as nat);
        let o = ((n - 1) * z) as nat;
        if n * z <= l.len() {
            assert(o + z == n * z) by (nonlinear_arith) requires o == (n - 1) * z;
            lemma_pb_part(l, o, z);
            lemma_wcl_part(l.len(), o, z);
            lemma_wnl(m, e, cpart(l, o, z), fuel);
        }
    }
}

} // verus!
