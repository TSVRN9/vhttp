//! **Types whose values of eight bytes have one provenance** (docs/x86/calls.md §2.5): an integer, a pointer, and what wraps one, such as `NonNull<u8>` or `Alignment`. An argument of a
//! leaf that is one register must be such a value (`ef_toleaf::whole_args`), since a word of the machine stands for one pointer (`ef_val::lemma_word_ptr`).
use crate::ef_val::*;
use ctmir::mir::{AdtKind, MachineSize, RigidTy, Ty, VariantsShape};
#[cfg(verus_keep_ghost)]
use ctmir::mir::{Adt, LayoutShape, MirCrate};
#[cfg(verus_keep_ghost)]
use ctmir::sem::{adt_row, layout, offs_of, rigid, tfuel};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_idem::normal;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_fld_tys, x_layout, x_off_at, x_prim, x_rigid, x_row, x_szal, x_tag_at, x_var_offs, Cx as Dump};
use vstd::prelude::*;

verus! {

/// Eight bytes that hold a value of the type `t` have one provenance.
#[verifier::opaque]
pub open spec fn scalar(m: MirCrate, t: Ty) -> bool { forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) is Ok && bs.len() == 8 ==> one_prov(norm(m, t, bs, f)->Ok_0) }

pub proof fn lemma_scalar_normal(m: MirCrate, t: Ty, bs: Seq<AB>)
    requires scalar(m, t), normal(m, t, bs), bs.len() == 8,
    ensures one_prov(bs),
{
    reveal(scalar);
    assert(norm(m, t, bs, tfuel(m)) is Ok);
}

proof fn lemma_enc_one(v: nat, p: Option<Prov>)
    ensures enc(v, 8, p).len() == 8, one_prov(enc(v, 8, p)),
{
    ctmir::sem_eff_agree_b::lemma_enc(v, 8, p);
}

proof fn lemma_plain(m: MirCrate, t: Ty)
    requires prim(m, t) is Some || (rigid(m, t) matches Some(r) && (r is Ref || r is RawPtr || r is FnPtr)),
    ensures scalar(m, t),
{
    reveal(scalar);
    assert forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) is Ok && bs.len() == 8 implies one_prov(norm(m, t, bs, f)->Ok_0) by {
        if prim(m, t) is Some { lemma_enc_one(dec(bs)->Some_0, None); } else {
            let a = dec_pv(part(bs, 0, 8))->Some_0;
            lemma_enc_one(a.addr, a.prov);
            let b = dec_pv(bs)->Some_0;
            lemma_enc_one(b.addr, b.prov);
        }
    }
}

proof fn lemma_pat(m: MirCrate, t: Ty, b: Ty)
    requires prim(m, t) is None, rigid(m, t) matches Some(RigidTy::Pat(x, _)) && x == b, scalar(m, b),
    ensures scalar(m, t),
{
    reveal(scalar);
    assert forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) is Ok && bs.len() == 8 implies one_prov(norm(m, t, bs, f)->Ok_0) by { assert(norm(m, b, bs, (f - 1) as nat) is Ok); }
}

/// A field of no bytes, or one that is all of the value.
pub open spec fn fld_one(m: MirCrate, t: Ty, o: Option<nat>) -> bool { szal(m, t) matches Some((z, _)) && (z == 0 || (z == 8 && o == Some(0nat) && scalar(m, t))) }

pub open spec fn flds_one(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>) -> bool { forall|i: int| 0 <= i < ts.len() ==> fld_one(m, #[trigger] ts[i], off_at(os, i as nat)) }

proof fn lemma_flds(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, f: nat, n: nat)
    requires flds_one(m, ts, os), n <= ts.len(), bs.len() == 8, norm_flds(m, ts, os, bs, f, n) is Ok,
    ensures norm_flds(m, ts, os, bs, f, n) matches Ok(x) && x.len() == 8 && one_prov(x),
    decreases n,
{
    if n > 0 {
        let k = (n - 1) as nat;
        lemma_flds(m, ts, os, bs, f, k);
        let acc = norm_flds(m, ts, os, bs, f, k)->Ok_0;
        assert(fld_one(m, ts[k as int], off_at(os, k)));
        let (o, z) = (off_at(os, k)->Some_0, szal(m, ts[k as int])->Some_0.0);
        let x = norm(m, ts[k as int], part(bs, o, z), f)->Ok_0;
        ctmir::sem_eff_agree_n::lemma_norm_len(m, ts[k as int], part(bs, o, z), f);
        if z == 0 { assert(over(acc, o, x) =~= acc); } else { reveal(scalar); assert(over(acc, o, x) =~= x); }
    }
}

/// A tag, if there is one, is all of the value.
pub open spec fn tag_one(l: LayoutShape) -> bool { tag_at(l) matches Some((o, n, _)) ==> o == 0 && n == 8 }

pub open spec fn vars_one(m: MirCrate, t: Ty, a: Adt, l: LayoutShape) -> bool {
    forall|k: nat| k < a.variants@.len() ==> (#[trigger] fld_tys(m, t, k) matches Some(ts) && (var_offs(l, k) matches Some(os) ==> flds_one(m, ts, os)))
}

proof fn lemma_adt(m: MirCrate, t: Ty, a: Adt, l: LayoutShape)
    requires rigid(m, t) matches Some(RigidTy::Adt(_, _)), prim(m, t) is None, adt_row(m, t) == Some(a), layout(m, t) == Some(l), !(a.kind is Union), tag_one(l), vars_one(m, t, a, l),
    ensures scalar(m, t),
{
    reveal(scalar);
    assert forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) is Ok && bs.len() == 8 implies one_prov(norm(m, t, bs, f)->Ok_0) by {
        let k = active(m, t, bs)->Ok_0;
        assert(active(m, t, bs) is Ok);
        assert(k < a.variants@.len());
        let (ts, os) = (fld_tys(m, t, k)->Some_0, var_offs(l, k)->Some_0);
        lemma_flds(m, ts, os, bs, (f - 1) as nat, ts.len());
        let x = norm_flds(m, ts, os, bs, (f - 1) as nat, ts.len())->Ok_0;
        if let Ok(Some((o, n, v))) = tag_of(m, t, k) {
            lemma_enc_one(v, None);
            assert(over(x, o, enc(v, n, None)) =~= enc(v, 8, None));
        }
    }
}

proof fn lemma_tuple(m: MirCrate, t: Ty)
    requires rigid(m, t) matches Some(r) && (r is Tuple || r is Closure), prim(m, t) is None, layout(m, t) matches Some(l) && fld_tys(m, t, 0) matches Some(ts) && offs_of(l.fields) matches Some(os) && flds_one(m, ts, os),
    ensures scalar(m, t),
{
    reveal(scalar);
    let (ts, os) = (fld_tys(m, t, 0)->Some_0, offs_of(layout(m, t)->Some_0.fields)->Some_0);
    assert forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) is Ok && bs.len() == 8 implies one_prov(norm(m, t, bs, f)->Ok_0) by { lemma_flds(m, ts, os, bs, (f - 1) as nat, ts.len()); }
}

fn flds_x(c: &Dump, ts: &Vec<Ty>, os: &Vec<MachineSize>, f: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> flds_one(*c.m, ts@, os@),
    decreases f, 0nat,
{
    let mut i: usize = 0;
    while i < ts.len()
        invariant i <= ts@.len(), cx_ok(*c), forall|k: int| 0 <= k < i ==> fld_one(*c.m, #[trigger] ts@[k], off_at(os@, k as nat)),
        decreases ts@.len() - i,
    {
        match x_szal(c, ts[i]) {
            Some((0, _)) => {},
            Some((8, _)) => { if !matches!(x_off_at(os, i), Some(0)) || f == 0 || !scalar_x(c, ts[i], f - 1) { return false; } },
            _ => return false,
        }
        i += 1;
    }
    true
}

fn adt_x(c: &Dump, t: Ty, f: usize) -> (r: bool)
    requires cx_ok(*c), rigid(*c.m, t) matches Some(RigidTy::Adt(_, _)), prim(*c.m, t) is None,
    ensures r ==> scalar(*c.m, t),
    decreases f, 1nat,
{
    let (a, l) = match (x_row(c, t), x_layout(c, t)) { (Some(a), Some(l)) => (a, l), _ => return false };
    if matches!(a.kind, AdtKind::Union) { return false; }
    if let Some((o, n, _)) = x_tag_at(l) { if o != 0 || n != 8 { return false; } }
    let mut k: usize = 0;
    while k < a.variants.len()
        invariant
            k <= a.variants@.len(), cx_ok(*c),
            forall|j: nat| j < k ==> (#[trigger] fld_tys(*c.m, t, j) matches Some(ts) && (var_offs(*l, j) matches Some(os) ==> flds_one(*c.m, ts, os))),
        decreases a.variants@.len() - k,
    {
        let ts = match x_fld_tys(c, t, k) { Some(ts) => ts, None => return false };
        if let Some(os) = x_var_offs(l, k) { if !flds_x(c, ts, os, f) { return false; } }
        k += 1;
    }
    proof { lemma_adt(*c.m, t, *a, *l); }
    true
}

/// `scalar`, looking at most `f` wrappers deep.
pub fn scalar_x(c: &Dump, t: Ty, f: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> scalar(*c.m, t),
    decreases f, 2nat,
{
    if x_prim(c, t).is_some() { proof { lemma_plain(*c.m, t); } return true; }
    match x_rigid(c, t) {
        Some(RigidTy::Ref(..)) | Some(RigidTy::RawPtr(..)) | Some(RigidTy::FnPtr(_)) => { proof { lemma_plain(*c.m, t); } true },
        Some(RigidTy::Pat(b, _)) => {
            if f == 0 || !scalar_x(c, *b, f - 1) { return false; }
            proof { lemma_pat(*c.m, t, *b); }
            true
        },
        Some(RigidTy::Adt(_, _)) => adt_x(c, t, f),
        Some(RigidTy::Tuple(_)) | Some(RigidTy::Closure(_, _)) => {
            let (ts, l) = match (x_fld_tys(c, t, 0), x_layout(c, t)) { (Some(ts), Some(l)) => (ts, l), _ => return false };
            let os = match ctmir::sem_eff_xt::x_offs_of(&l.fields) { Some(os) => os, None => return false };
            if !flds_x(c, ts, os, f) { return false; }
            proof { lemma_tuple(*c.m, t); }
            true
        },
        _ => false,
    }
}

} // verus!
