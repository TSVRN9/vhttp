//! **A typed copy of a value that a typed copy made changes nothing** (`thm_idem`): `sem_eff_ty::norm` at a type `t` gives a string that is `normal` at `t`. So a value
//! that an operand gave (`thm_oper_normal`) begins a parameter of the same type with the same bytes, which is what `x86::ef_way`'s call uses.
//!
//! It holds because no two fields of a variant meet, nor the tag that a variant writes one of its fields (`sem_eff_agree::lay_ok`, and `tup_ok` for tuples and
//! closures); both are checked on the dump (`x_fit`).
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::look::lemma_find_spec;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, find, layout, offs_of, rigid, tfuel};
#[cfg(verus_keep_ghost)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree::{arr_ok, flds_ok, lay_ok, off_range, scalar_ok, tag_ok};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::{lemma_dec, lemma_enc, lemma_over, lemma_part_all};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_n::{lemma_norm_elems_len, lemma_norm_flds_len, lemma_norm_len};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::{param_bytes, params, untuple};
use crate::sem_eff_xb::XB;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_xb::vbs;
use crate::sem_eff_lay::{x_flds_ok, x_lay};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use crate::sem_eff_xt::*;
use vstd::prelude::*;

verus! {

/// The fields of the tuple or closure `t` do not meet.
pub open spec fn tup1(m: MirCrate, t: Ty) -> bool {
    (rigid(m, t) matches Some(r) && (r is Tuple || r is Closure)) && fld_tys(m, t, 0) is Some && szal(m, t) is Some
        ==> (offs_of(layout(m, t)->Some_0.fields) matches Some(os) ==> flds_ok(m, fld_tys(m, t, 0)->Some_0, os, szal(m, t)->Some_0.0))
}

pub open spec fn tup_ok(m: MirCrate) -> bool { forall|t: Ty| #[trigger] tup1(m, t) }

/// What this file needs of a dump.
pub open spec fn fit(m: MirCrate) -> bool { lay_ok(m) && tup_ok(m) }

/// `bs` is a value of type `t` as a typed copy leaves it.
pub open spec fn normal(m: MirCrate, t: Ty, bs: Seq<AB>) -> bool { tnorm(m, t, bs) == Ok::<Seq<AB>, Er>(bs) }

// ---- scalars and pointers ----

proof fn lemma_enc_again(v: nat, n: nat, p: Option<Prov>)
    requires v < crate::sem_eff_agree_b::cap(n),
    ensures enc(v, n, p).len() == n, dec(enc(v, n, p)) == Some(v), n > 0 ==> prov_of(enc(v, n, p)) == p,
{
    lemma_enc(v, n, p);
    if n > 0 {
        let y = enc(v, n, p);
        assert(y[0] is By && y[0]->By_1 == p);
        assert forall|i: int| 0 <= i < y.len() implies (#[trigger] y[i]) is By && y[i]->By_1 == y[0]->By_1 by {}
    }
}

/// The bytes of a pointer that eight bytes hold hold it.
proof fn lemma_pv_again(bs: Seq<AB>)
    requires dec_pv(bs) is Some,
    ensures ({ let y = enc_pv(dec_pv(bs)->Some_0); y.len() == 8 && dec_pv(y) == dec_pv(bs) }),
{
    lemma_dec(bs);
    lemma_enc_again(dec(bs)->Some_0, 8, prov_of(bs));
}

proof fn lemma_ptr_again(m: MirCrate, t: Ty, bs: Seq<AB>)
    ensures norm_ptr(m, t, bs) matches Ok(y) ==> norm_ptr(m, t, y) == Ok::<Seq<AB>, Er>(y) && y.len() == bs.len() && dec(part(y, 0, 8)) == dec(part(bs, 0, 8)),
{
    if let Ok(y) = norm_ptr(m, t, bs) {
        let (a, b) = (part(bs, 0, 8), part(bs, 8, 8));
        lemma_pv_again(a);
        let x = enc_pv(dec_pv(a)->Some_0);
        if wide(m, t) == Some(true) {
            lemma_pv_again(b);
            let z = enc_pv(dec_pv(b)->Some_0);
            assert(part(y, 0, 8) =~= x && part(y, 8, 8) =~= z);
        } else { assert(part(y, 0, 8) =~= x); }
    }
}

// ---- fields ----

/// What the copy makes of field `i` of `bs`.
spec fn fld(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, fuel: nat, i: int) -> Result<Seq<AB>, Er> {
    norm(m, ts[i], part(bs, off_at(os, i as nat)->Some_0, szal(m, ts[i])->Some_0.0), fuel)
}

/// Field `i` of `y` is what the copy made of that of `bs`.
spec fn has(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, fuel: nat, y: Seq<AB>, i: int) -> bool {
    fld(m, ts, os, bs, fuel, i) == Ok::<Seq<AB>, Er>(part(y, off_at(os, i as nat)->Some_0, szal(m, ts[i])->Some_0.0))
}

/// The copy of `n` fields has them all, and they are in `bs`.
proof fn lemma_flds_has(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, fuel: nat, n: nat)
    requires flds_ok(m, ts, os, bs.len()), norm_flds(m, ts, os, bs, fuel, n) is Ok,
    ensures
        norm_flds(m, ts, os, bs, fuel, n)->Ok_0.len() == bs.len(), n <= ts.len(),
        forall|i: int| 0 <= i < n ==> off_at(os, i as nat) is Some && (#[trigger] szal(m, ts[i])) is Some && has(m, ts, os, bs, fuel, norm_flds(m, ts, os, bs, fuel, n)->Ok_0, i),
    decreases n,
{
    hide(szal);
    lemma_norm_flds_len(m, ts, os, bs, fuel, n);
    if n > 0 {
        let k = (n - 1) as nat;
        lemma_flds_has(m, ts, os, bs, fuel, k);
        let (acc, y) = (norm_flds(m, ts, os, bs, fuel, k)->Ok_0, norm_flds(m, ts, os, bs, fuel, n)->Ok_0);
        let (o, z) = (off_at(os, k)->Some_0, szal(m, ts[k as int])->Some_0.0);
        let x = fld(m, ts, os, bs, fuel, k as int)->Ok_0;
        lemma_norm_len(m, ts[k as int], part(bs, o, z), fuel);
        lemma_part_all(x);
        lemma_over(acc, o, x, o, z);
        assert forall|i: int| 0 <= i < n implies off_at(os, i as nat) is Some && (#[trigger] szal(m, ts[i])) is Some && has(m, ts, os, bs, fuel, y, i) by {
            if i < k {
                assert(szal(m, ts[k as int]) is Some);
                lemma_over(acc, o, x, off_at(os, i as nat)->Some_0, szal(m, ts[i])->Some_0.0);
            }
        }
    }
}

/// Bytes that have the fields, each normal, are copied to the same.
proof fn lemma_flds_same(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, u: Seq<AB>, fuel: nat, n: nat)
    requires
        norm_flds(m, ts, os, bs, fuel, n) is Ok, u.len() == bs.len(), n <= ts.len(),
        forall|i: int| 0 <= i < n ==> (#[trigger] szal(m, ts[i])) is Some && has(m, ts, os, bs, fuel, u, i) && fld(m, ts, os, u, fuel, i) == fld(m, ts, os, bs, fuel, i),
    ensures norm_flds(m, ts, os, u, fuel, n) == norm_flds(m, ts, os, bs, fuel, n),
    decreases n,
{
    hide(szal);
    if n > 0 {
        let k = (n - 1) as nat;
        lemma_flds_same(m, ts, os, bs, u, fuel, k);
        assert(szal(m, ts[k as int]) is Some);
        assert(fld(m, ts, os, u, fuel, k as int) == fld(m, ts, os, bs, fuel, k as int));
    }
}

/// The fields once more: `u` has them all.
proof fn lemma_flds_again(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, u: Seq<AB>, fuel: nat)
    requires
        fit(m), norm_flds(m, ts, os, bs, fuel, ts.len()) is Ok, u.len() == bs.len(),
        forall|i: int| 0 <= i < ts.len() ==> (#[trigger] szal(m, ts[i])) is Some && has(m, ts, os, bs, fuel, u, i),
    ensures norm_flds(m, ts, os, u, fuel, ts.len()) == norm_flds(m, ts, os, bs, fuel, ts.len()),
    decreases fuel, 1nat,
{
    hide(szal);
    hide(fit);
    assert forall|i: int| 0 <= i < ts.len() implies (#[trigger] szal(m, ts[i])) is Some && has(m, ts, os, bs, fuel, u, i) && fld(m, ts, os, u, fuel, i) == fld(m, ts, os, bs, fuel, i) by {
        lemma_idem(m, ts[i], part(bs, off_at(os, i as nat)->Some_0, szal(m, ts[i])->Some_0.0), fuel);
    }
    lemma_flds_same(m, ts, os, bs, u, fuel, ts.len());
}

// ---- elements ----

spec fn has_el(m: MirCrate, e: Ty, z: nat, bs: Seq<AB>, fuel: nat, y: Seq<AB>, i: int) -> bool {
    norm(m, e, part(bs, (i * z) as nat, z), fuel) == Ok::<Seq<AB>, Er>(part(y, (i * z) as nat, z))
}

proof fn lemma_mul(i: int, k: int, z: nat)
    requires 0 <= i < k,
    ensures 0 <= i * z, i * z + z <= k * z, (k - 1) * z + z == k * z,
{
    assert(0 <= i * z && i * z + z <= k * z && (k - 1) * z + z == k * z) by (nonlinear_arith) requires 0 <= i < k, z >= 0;
}

proof fn lemma_els_has(m: MirCrate, e: Ty, z: nat, bs: Seq<AB>, fuel: nat, n: nat)
    requires norm_elems(m, e, z, bs, fuel, n) is Ok,
    ensures norm_elems(m, e, z, bs, fuel, n)->Ok_0.len() == bs.len(), forall|i: int| 0 <= i < n ==> #[trigger] has_el(m, e, z, bs, fuel, norm_elems(m, e, z, bs, fuel, n)->Ok_0, i),
    decreases n,
{
    lemma_norm_elems_len(m, e, z, bs, fuel, n);
    if n > 0 {
        let k = (n - 1) as nat;
        lemma_els_has(m, e, z, bs, fuel, k);
        lemma_mul(k as int, n as int, z);
        let (acc, y, o) = (norm_elems(m, e, z, bs, fuel, k)->Ok_0, norm_elems(m, e, z, bs, fuel, n)->Ok_0, (k * z) as nat);
        let x = norm(m, e, part(bs, o, z), fuel)->Ok_0;
        lemma_norm_len(m, e, part(bs, o, z), fuel);
        lemma_part_all(x);
        lemma_over(acc, o, x, o, z);
        assert forall|i: int| 0 <= i < n implies #[trigger] has_el(m, e, z, bs, fuel, y, i) by {
            if i < k {
                lemma_mul(i, k as int, z);
                assert(has_el(m, e, z, bs, fuel, acc, i));
                lemma_over(acc, o, x, (i * z) as nat, z);
            }
        }
    }
}

proof fn lemma_els_same(m: MirCrate, e: Ty, z: nat, bs: Seq<AB>, u: Seq<AB>, fuel: nat, n: nat)
    requires norm_elems(m, e, z, bs, fuel, n) is Ok, u.len() == bs.len(), forall|i: int| 0 <= i < n ==> #[trigger] has_el(m, e, z, bs, fuel, u, i) && has_el(m, e, z, u, fuel, u, i),
    ensures norm_elems(m, e, z, u, fuel, n) == norm_elems(m, e, z, bs, fuel, n),
    decreases n,
{
    if n > 0 {
        let k = (n - 1) as nat;
        lemma_els_same(m, e, z, bs, u, fuel, k);
        assert(has_el(m, e, z, bs, fuel, u, k as int));
    }
}

/// The elements once more.
proof fn lemma_els_again(m: MirCrate, e: Ty, z: nat, bs: Seq<AB>, fuel: nat, n: nat)
    requires fit(m), norm_elems(m, e, z, bs, fuel, n) is Ok,
    ensures norm_elems(m, e, z, norm_elems(m, e, z, bs, fuel, n)->Ok_0, fuel, n) == norm_elems(m, e, z, bs, fuel, n),
    decreases fuel, 1nat,
{
    hide(fit);
    let y = norm_elems(m, e, z, bs, fuel, n)->Ok_0;
    lemma_els_has(m, e, z, bs, fuel, n);
    assert forall|i: int| 0 <= i < n implies #[trigger] has_el(m, e, z, bs, fuel, y, i) && has_el(m, e, z, y, fuel, y, i) by { lemma_idem(m, e, part(bs, (i * z) as nat, z), fuel); }
    lemma_els_same(m, e, z, bs, y, fuel, n);
}

// ---- values ----

/// **A typed copy of what a typed copy made is the same.**
pub proof fn lemma_idem(m: MirCrate, t: Ty, bs: Seq<AB>, fuel: nat)
    requires fit(m),
    ensures norm(m, t, bs, fuel) matches Ok(y) ==> norm(m, t, y, fuel) == Ok::<Seq<AB>, Er>(y),
    decreases fuel, 0nat,
{
    hide(fit);
    hide(norm_ptr);
    hide(set_tag);
    hide(active);
    lemma_norm_len(m, t, bs, fuel);
    if norm(m, t, bs, fuel) is Ok {
        let f = (fuel - 1) as nat;
        let y = norm(m, t, bs, fuel)->Ok_0;
        if prim(m, t) is Some { lemma_dec(bs); lemma_enc_again(dec(bs)->Some_0, bs.len(), None); } else {
            match rigid(m, t)->Some_0 {
                RigidTy::Ref(_, _, _) | RigidTy::RawPtr(_, _) => { lemma_ptr_again(m, t, bs); },
                RigidTy::FnPtr(_) => { lemma_pv_again(bs); },
                RigidTy::Pat(base, _) => { lemma_pat_again(m, t, base, bs, f); },
                RigidTy::Array(_, _) => {
                    let ((e, z), c) = (elem(m, t)->Some_0, arr_len(m, t)->Some_0);
                    lemma_els_again(m, e, z, bs, f, c);
                },
                RigidTy::Tuple(_) | RigidTy::Closure(_, _) => {
                    let (ts, os) = (fld_tys(m, t, 0)->Some_0, offs_of(layout(m, t)->Some_0.fields)->Some_0);
                    assert(flds_ok(m, ts, os, bs.len())) by { reveal(fit); assert(tup1(m, t)); }
                    lemma_flds_has(m, ts, os, bs, f, ts.len());
                    lemma_flds_again(m, ts, os, bs, y, f);
                },
                RigidTy::Adt(_, _) => { if !(adt_row(m, t)->Some_0.kind is Union) { lemma_adt_again(m, t, bs, f); } },
                _ => {},
            }
        }
    }
}

/// A pattern type: a scalar or a raw pointer in a range.
proof fn lemma_pat_again(m: MirCrate, t: Ty, base: Ty, bs: Seq<AB>, f: nat)
    requires fit(m), rigid(m, t) == Some(RigidTy::Pat(base, rigid(m, t)->Some_0->Pat_1)), norm(m, t, bs, f + 1) is Ok, prim(m, t) is None,
    ensures norm(m, t, norm(m, t, bs, f + 1)->Ok_0, f + 1) == norm(m, t, bs, f + 1),
    decreases f, 2nat,
{
    hide(norm_ptr);
    hide(scalar_range);
    hide(in_wrap);
    hide(fit);
    hide(szal);
    let y = norm(m, base, bs, f)->Ok_0;
    assert(prim(m, base) is Some || (rigid(m, base) matches Some(RigidTy::RawPtr(_, _)))) by { reveal(fit); assert(rigid(m, t) is Some); assert(scalar_ok(m, t)); }
    lemma_norm_len(m, base, bs, f);
    lemma_idem(m, base, bs, f);
    lemma_base_same(m, base, bs, f);
    let n = szal(m, t)->Some_0.0;
    let w = if n == 16 && rigid(m, base) is Some && rigid(m, base)->Some_0 is RawPtr { 8 } else { n };
    assert(dec(part(y, 0, w)) == dec(part(bs, 0, w)));
}

/// The copy of such a base type holds the same number.
proof fn lemma_base_same(m: MirCrate, base: Ty, bs: Seq<AB>, f: nat)
    requires norm(m, base, bs, f) is Ok, prim(m, base) is Some || (rigid(m, base) matches Some(RigidTy::RawPtr(_, _))),
    ensures ({ let y = norm(m, base, bs, f)->Ok_0; let p = rigid(m, base)->Some_0 is RawPtr; (!p || bs.len() == 8 ==> dec(part(y, 0, bs.len())) == dec(part(bs, 0, bs.len()))) && (p ==> dec(part(y, 0, 8)) == dec(part(bs, 0, 8)) && (bs.len() == 8 || bs.len() == 16)) }),
{
    hide(norm_ptr);
    let y = norm(m, base, bs, f)->Ok_0;
    lemma_part_all(bs);
    if prim(m, base) is Some {
        lemma_dec(bs);
        lemma_enc_again(dec(bs)->Some_0, bs.len(), None);
        lemma_part_all(y);
    } else {
        lemma_ptr_again(m, base, bs);
        assert(bs.len() == 8 || bs.len() == 16) by { reveal(norm_ptr); }
    }
}

/// A struct or an enum: the fields of the variant, and its tag.
proof fn lemma_adt_again(m: MirCrate, t: Ty, bs: Seq<AB>, f: nat)
    requires fit(m), rigid(m, t) is Some, rigid(m, t)->Some_0 is Adt, prim(m, t) is None, !(adt_row(m, t)->Some_0.kind is Union), norm(m, t, bs, f + 1) is Ok,
    ensures norm(m, t, norm(m, t, bs, f + 1)->Ok_0, f + 1) == norm(m, t, bs, f + 1),
    decreases f, 2nat,
{
    hide(active);
    hide(tag_of);
    hide(szal);
    let y = norm(m, t, bs, f + 1)->Ok_0;
    let k = active(m, t, bs)->Ok_0;
    let (ts, os) = (fld_tys(m, t, k)->Some_0, var_offs(layout(m, t)->Some_0, k)->Some_0);
    let x = norm_flds(m, ts, os, bs, f, ts.len())->Ok_0;
    assert(flds_ok(m, ts, os, bs.len()) && tag_ok(m, t, k, ts, os)) by { assert(fld_tys(m, t, k) is Some && szal(m, t) is Some); }
    lemma_flds_has(m, ts, os, bs, f, ts.len());
    assert(y.len() == bs.len());
    assert forall|i: int| 0 <= i < ts.len() implies (#[trigger] szal(m, ts[i])) is Some && has(m, ts, os, bs, f, y, i) by {
        if let Ok(Some((o, n, v))) = tag_of(m, t, k) { lemma_tag_off(m, t, k, ts, os, bs, x, f, i); }
    }
    lemma_flds_again(m, ts, os, bs, y, f);
}

/// The tag meets no field.
proof fn lemma_tag_off(m: MirCrate, t: Ty, k: nat, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, x: Seq<AB>, f: nat, i: int)
    requires tag_ok(m, t, k, ts, os), tag_of(m, t, k) matches Ok(Some(_)), 0 <= i < ts.len(), szal(m, ts[i]) is Some, off_at(os, i as nat) is Some, has(m, ts, os, bs, f, x, i), x.len() == bs.len(), flds_ok(m, ts, os, bs.len()),
    ensures ({ let (o, n, v) = tag_of(m, t, k)->Ok_0->Some_0; has(m, ts, os, bs, f, over(x, o, enc(v, n, None)), i) }),
{
    hide(tag_of);
    hide(szal);
    let (o, n, v) = tag_of(m, t, k)->Ok_0->Some_0;
    let (a, z) = (off_at(os, i as nat)->Some_0, szal(m, ts[i])->Some_0.0);
    let w = enc(v, n, None);
    lemma_enc(v, n, None);
    assert(off_range(a, z, o, n));
    assert(part(over(x, o, w), a, z) =~= part(x, a, z));
}

/// **So a value read, or a constant, is normal.**
pub proof fn thm_idem(m: MirCrate, t: Ty, bs: Seq<AB>)
    requires fit(m),
    ensures tnorm(m, t, bs) matches Ok(y) ==> normal(m, t, y),
{
    lemma_idem(m, t, bs, tfuel(m));
}

/// **What an operand gives is normal at its type.** `RuntimeChecks` gives a `bool`; a constant without bytes has none.
pub proof fn thm_oper_normal(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, x: Operand)
    requires fit(m), x is Copy || x is Move || (x matches Operand::Constant(c) && c.const_.kind is Allocated),
    ensures oper(m, e, b, mem, fr, x) matches Ok(v) ==> normal(m, v.ty, v.bs),
{
    hide(tnorm);
    hide(place);
    hide(load);
    hide(alloc_bytes);
    hide(stripped);
    hide(as_nums);
    hide(fit);
    if let Ok(v) = oper(m, e, b, mem, fr, x) {
        match x {
            Operand::Copy(p) | Operand::Move(p) => { lemma_get_normal(m, e, mem, place(m, e, b, mem, fr, p)->Ok_0); },
            Operand::Constant(c) => { if let ConstantKind::Allocated(a) = c.const_.kind { thm_idem(m, c.const_.ty, alloc_bytes(m, e, a)->Ok_0); } },
            _ => {},
        }
    }
}

pub proof fn lemma_get_normal(m: MirCrate, e: EEnv, mem: Mem, pl: Pl)
    requires fit(m),
    ensures get(m, e, mem, pl) matches Ok(v) ==> v.ty == pl.ty && normal(m, pl.ty, v.bs),
{
    hide(tnorm);
    hide(load);
    hide(stripped);
    hide(as_nums);
    hide(fit);
    if get(m, e, mem, pl) is Ok {
        let (n, al) = szal(m, pl.ty)->Some_0;
        let bs = load(e.strict, mem, pl.p, n, al)->Ok_0;
        let x = tnorm(m, pl.ty, bs)->Ok_0;
        thm_idem(m, pl.ty, bs);
        if let Some(f) = e.num { thm_idem(m, pl.ty, as_nums(bs, x, f(mem, pl.p))); }
    }
}

// ---- the operands of a call ----

/// The operands' values one by one.
pub proof fn lemma_opers(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, xs: Seq<Operand>, n: nat)
    ensures opers(m, e, b, mem, fr, xs, n) matches Ok(vs) ==> vs.len() == n <= xs.len() && forall|i: int| 0 <= i < n ==> oper(m, e, b, mem, fr, #[trigger] xs[i]) == Ok::<EV, Er>(vs[i]),
    decreases n,
{
    hide(oper);
    if n > 0 { lemma_opers(m, e, b, mem, fr, xs, (n - 1) as nat); }
}

/// What operand `x` gives is normal at its type.
pub open spec fn tidy(m: MirCrate, x: Operand) -> bool { forall|e: EEnv, b: Body, mem: Mem, fr: EFr| #[trigger] oper(m, e, b, mem, fr, x) matches Ok(v) ==> normal(m, v.ty, v.bs) }

/// The value of a type without bytes is normal.
fn x_empty(c: &Cx, t: Ty) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> normal(*c.m, t, seq![]),
{
    let e: Vec<XB> = Vec::new();
    let r = x_tnorm(c, t, &e);
    proof { if let Ok(ref y) = r { assert(vbs(e@) =~= seq![] && vbs(y@) =~= seq![]); } }
    r.is_ok()
}

/// **`tidy`, checked**, in a dump that is `fit`. `RuntimeChecks` is refused.
pub fn x_tidy(c: &Cx, x: &Operand) -> (r: bool)
    requires cx_ok(*c), fit(*c.m),
    ensures r ==> tidy(*c.m, *x),
{
    hide(oper);
    hide(tnorm);
    hide(fit);
    let r = match x {
        Operand::Copy(_) | Operand::Move(_) => true,
        Operand::Constant(k) => match &k.const_.kind { ConstantKind::Allocated(_) => true, ConstantKind::ZeroSized => x_empty(c, k.const_.ty), _ => false },
        _ => false,
    };
    proof {
        if r {
            assert forall|e: EEnv, b: Body, mem: Mem, fr: EFr| (#[trigger] oper(*c.m, e, b, mem, fr, *x) matches Ok(v) ==> normal(*c.m, v.ty, v.bs)) by {
                if x is Copy || x is Move || (x matches Operand::Constant(k) && k.const_.kind is Allocated) { thm_oper_normal(*c.m, e, b, mem, fr, *x); } else { reveal(oper); }
            }
        }
    }
    r
}

// ---- a tuple's fields ----

/// More fuel changes no copy that succeeds.
proof fn lemma_fuel(m: MirCrate, t: Ty, bs: Seq<AB>, fuel: nat)
    ensures norm(m, t, bs, fuel) is Ok ==> norm(m, t, bs, fuel + 1) == norm(m, t, bs, fuel),
    decreases fuel, 0nat, 0nat,
{
    hide(norm_ptr);
    hide(set_tag);
    hide(active);
    if fuel > 0 && norm(m, t, bs, fuel) is Ok && prim(m, t) is None {
        let f = (fuel - 1) as nat;
        match rigid(m, t)->Some_0 {
            RigidTy::Pat(base, _) => { lemma_fuel(m, base, bs, f); },
            RigidTy::Array(_, _) => { lemma_fuel_els(m, elem(m, t)->Some_0.0, elem(m, t)->Some_0.1, bs, f, arr_len(m, t)->Some_0); },
            RigidTy::Tuple(_) | RigidTy::Closure(_, _) => { let ts = fld_tys(m, t, 0)->Some_0; lemma_fuel_flds(m, ts, offs_of(layout(m, t)->Some_0.fields)->Some_0, bs, f, ts.len()); },
            RigidTy::Adt(_, _) => {
                if !(adt_row(m, t)->Some_0.kind is Union) {
                    let k = active(m, t, bs)->Ok_0;
                    let ts = fld_tys(m, t, k)->Some_0;
                    lemma_fuel_flds(m, ts, var_offs(layout(m, t)->Some_0, k)->Some_0, bs, f, ts.len());
                }
            },
            _ => {},
        }
    }
}

proof fn lemma_fuel_flds(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, fuel: nat, n: nat)
    ensures norm_flds(m, ts, os, bs, fuel, n) is Ok ==> norm_flds(m, ts, os, bs, fuel + 1, n) == norm_flds(m, ts, os, bs, fuel, n),
    decreases fuel, 1nat, n,
{
    if n > 0 && norm_flds(m, ts, os, bs, fuel, n) is Ok {
        let k = (n - 1) as nat;
        lemma_fuel_flds(m, ts, os, bs, fuel, k);
        lemma_fuel(m, ts[k as int], part(bs, off_at(os, k)->Some_0, szal(m, ts[k as int])->Some_0.0), fuel);
    }
}

proof fn lemma_fuel_els(m: MirCrate, e: Ty, z: nat, bs: Seq<AB>, fuel: nat, n: nat)
    ensures norm_elems(m, e, z, bs, fuel, n) is Ok ==> norm_elems(m, e, z, bs, fuel + 1, n) == norm_elems(m, e, z, bs, fuel, n),
    decreases fuel, 1nat, n,
{
    if n > 0 && norm_elems(m, e, z, bs, fuel, n) is Ok {
        let k = (n - 1) as nat;
        lemma_fuel_els(m, e, z, bs, fuel, k);
        lemma_fuel(m, e, part(bs, (k * z) as nat, z), fuel);
    }
}

/// The fields put together again, where each is what the copy makes of it, are the copy.
proof fn lemma_build_back(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, y: Seq<AB>, vs: Seq<EV>, fuel: nat, n: nat)
    requires
        flds_ok(m, ts, os, y.len()), n <= ts.len(), vs.len() == ts.len(), norm_flds(m, ts, os, y, fuel, n) is Ok,
        forall|i: int| 0 <= i < n ==> (#[trigger] szal(m, ts[i])) is Some && off_at(os, i as nat) is Some && vs[i].bs == part(y, off_at(os, i as nat)->Some_0, szal(m, ts[i])->Some_0.0)
            && fld(m, ts, os, y, fuel, i) == Ok::<Seq<AB>, Er>(vs[i].bs),
    ensures build(os, vs, y.len(), n) == norm_flds(m, ts, os, y, fuel, n),
    decreases n,
{
    hide(szal);
    if n > 0 {
        let k = (n - 1) as nat;
        lemma_build_back(m, ts, os, y, vs, fuel, k);
        assert(szal(m, ts[k as int]) is Some);
        lemma_norm_len(m, ts[k as int], vs[k as int].bs, fuel);
        assert(off_at(os, k)->Some_0 + szal(m, ts[k as int])->Some_0.0 <= y.len());
        assert(vs[k as int].bs.len() == szal(m, ts[k as int])->Some_0.0);
    }
}

/// **A normal tuple's fields are normal, and put together again they are the tuple.**
pub proof fn thm_untuple(m: MirCrate, v: EV)
    requires fit(m), normal(m, v.ty, v.bs), untuple(m, v) is Ok,
    ensures ({
        let fs = untuple(m, v)->Ok_0;
        &&& forall|i: int| 0 <= i < fs.len() ==> normal(m, (#[trigger] fs[i]).ty, fs[i].bs)
        &&& szal(m, v.ty) matches Some((n, _)) && layout(m, v.ty) matches Some(y) && offs_of(y.fields) matches Some(os) && os.len() == fs.len() && build(os, fs, n, fs.len()) == Ok::<Seq<AB>, Er>(v.bs)
    }),
{
    hide(norm);
    hide(szal);
    let (t, y, fs, f) = (v.ty, v.bs, untuple(m, v)->Ok_0, (tfuel(m) - 1) as nat);
    let (ts, os) = (rigid(m, t)->Some_0->Tuple_0@, offs_of(layout(m, t)->Some_0.fields)->Some_0);
    assert(prim(m, t) is None && fld_tys(m, t, 0) == Some(ts) && (szal(m, t) matches Some((n, _)) && n == y.len()) && norm_flds(m, ts, os, y, f, ts.len()) == Ok::<Seq<AB>, Er>(y)) by { reveal(norm); }
    assert(flds_ok(m, ts, os, y.len())) by { assert(tup1(m, t)); }
    lemma_flds_has(m, ts, os, y, f, ts.len());
    assert forall|i: int| 0 <= i < fs.len() implies normal(m, (#[trigger] fs[i]).ty, fs[i].bs) by {
        assert(szal(m, ts[i]) is Some);
        assert(has(m, ts, os, y, f, y, i));
        lemma_fuel(m, ts[i], fs[i].bs, f);
    }
    assert forall|i: int| 0 <= i < ts.len() implies (#[trigger] szal(m, ts[i])) is Some && off_at(os, i as nat) is Some && fs[i].bs == part(y, off_at(os, i as nat)->Some_0, szal(m, ts[i])->Some_0.0)
        && fld(m, ts, os, y, f, i) == Ok::<Seq<AB>, Er>(fs[i].bs) by { assert(has(m, ts, os, y, f, y, i)); }
    lemma_build_back(m, ts, os, y, fs, f, ts.len());
}

/// **A body that takes its last arguments as one tuple** (`spread_arg`) gets the tuple that its caller passed.
pub proof fn thm_spread(m: MirCrate, b: Body, vs: Seq<EV>)
    requires
        fit(m), vs.len() > 0, vs.len() == b.arg_count, b.arg_count < b.locals@.len(), b.spread_arg == Some(b.arg_count), b.locals@[b.arg_count as int].ty == vs.last().ty,
        normal(m, vs.last().ty, vs.last().bs), untuple(m, vs.last()) is Ok,
    ensures params(m, b, vs.drop_last() + untuple(m, vs.last())->Ok_0) == Ok::<Seq<EV>, Er>(vs),
{
    hide(tnorm);
    hide(szal);
    hide(untuple);
    hide(fit);
    let fs = untuple(m, vs.last())->Ok_0;
    let us = vs.drop_last() + fs;
    thm_untuple(m, vs.last());
    assert(us.subrange(vs.len() - 1, us.len() as int) =~= fs);
    assert(us.take(vs.len() - 1).push(vs.last()) =~= vs);
}

/// Normal arguments, each of its parameter's type, are what the parameters begin with.
pub proof fn thm_param_bytes(m: MirCrate, b: Body, vs: Seq<EV>, n: nat)
    requires n <= vs.len() < b.locals@.len(), forall|i: int| 0 <= i < vs.len() ==> b.locals@[i + 1].ty == (#[trigger] vs[i]).ty && normal(m, vs[i].ty, vs[i].bs),
    ensures param_bytes(m, b, vs, n) == Ok::<Seq<Seq<AB>>, Er>(Seq::new(n, |i: int| vs[i].bs)),
    decreases n,
{
    hide(norm);
    let s = |k: nat| Seq::new(k, |i: int| vs[i].bs);
    if n == 0 { assert(s(0) =~= seq![]); } else {
        let k = (n - 1) as nat;
        thm_param_bytes(m, b, vs, k);
        assert(normal(m, vs[k as int].ty, vs[k as int].bs));
        assert(szal(m, vs[k as int].ty) matches Some((z, _)) && z == vs[k as int].bs.len()) by { reveal(norm); }
        assert(s(n) =~= s(k).push(vs[k as int].bs));
    }
}

// ---- the argument of drop glue ----

/// `b` takes one raw pointer, with metadata if `w`.
pub open spec fn raw_param(m: MirCrate, b: Body, w: bool) -> bool {
    b.spread_arg is None && b.arg_count == 1 && b.locals@.len() > 1 && (rigid(m, b.locals@[1].ty) matches Some(RigidTy::RawPtr(_, _))) && wide(m, b.locals@[1].ty) == Some(w)
}

pub fn x_raw_param(c: &Cx, b: &Body, w: bool) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> raw_param(*c.m, *b, w),
{
    if b.spread_arg.is_some() || b.arg_count != 1 || b.locals.len() < 2 { return false; }
    let t = b.locals[1].ty;
    matches!(x_rigid(c, t), Some(RigidTy::RawPtr(_, _))) && (match x_szal(c, t) { Some((n, _)) => n == (if w { 16 } else { 8 }), None => false })
}

/// **A place's address begins the glue's parameter as it is**, whatever type it is said to have: a raw pointer asks nothing of its bytes.
pub proof fn thm_raw_param(m: MirCrate, b: Body, ty: Ty, p: PV, d: Option<PV>)
    requires raw_param(m, b, d is Some), p.addr <= u64::MAX, d matches Some(x) ==> x.addr <= u64::MAX,
    ensures ({
        let vs = seq![EV { ty, bs: match d { Some(x) => enc_pv(p) + enc_pv(x), None => enc_pv(p) } }];
        params(m, b, vs) == Ok::<Seq<EV>, Er>(vs) && param_bytes(m, b, vs, 1) == Ok::<Seq<Seq<AB>>, Er>(seq![vs[0].bs])
    }),
{
    let t = b.locals@[1].ty;
    let bs = match d { Some(x) => enc_pv(p) + enc_pv(x), None => enc_pv(p) };
    let vs = seq![EV { ty, bs }];
    assert(crate::sem_eff_agree_b::cap(8) == 0x1_0000_0000_0000_0000) by (compute_only);
    crate::sem_eff_agree_b::lemma_enc_pv(p);
    assert(part(bs, 0, 8) =~= enc_pv(p));
    if let Some(x) = d {
        crate::sem_eff_agree_b::lemma_enc_pv(x);
        assert(part(bs, 8, 8) =~= enc_pv(x));
    }
    assert(norm_ptr(m, t, bs) == Ok::<Seq<AB>, Er>(bs));
    assert(tfuel(m) > 0);
    assert(tnorm(m, t, bs) == Ok::<Seq<AB>, Er>(bs));
    assert(param_bytes(m, b, vs, 0) == Ok::<Seq<Seq<AB>>, Er>(seq![]));
    assert(Seq::<Seq<AB>>::empty().push(bs) =~= seq![bs]);
}

// ---- the check ----

fn x_tup1(c: &Cx, t: Ty) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> tup1(*c.m, t),
{
    match x_rigid(c, t) { Some(RigidTy::Tuple(_)) | Some(RigidTy::Closure(_, _)) => {}, _ => return true }
    match (x_fld_tys(c, t, 0), x_layout(c, t), x_szal(c, t)) {
        (Some(ts), Some(l), Some((n, _))) => match x_offs_of(&l.fields) { Some(os) => x_flds_ok(c, ts, os, n), None => true },
        _ => true,
    }
}

/// **`fit`, checked.**
pub fn x_fit(c: &Cx) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> fit(*c.m),
{
    if !x_lay(c) { return false; }
    for i in 0..c.m.tys.len()
        invariant cx_ok(*c), forall|j: int| 0 <= j < i ==> tup1(*c.m, (#[trigger] c.m.tys@[j]).id),
    {
        if !x_tup1(c, c.m.tys[i].id) { return false; }
    }
    proof {
        let m = *c.m;
        assert forall|t: Ty| #[trigger] tup1(m, t) by {
            if rigid(m, t) is Some {
                lemma_find_spec(m.tys@, |r: TyRow| r.id == t);
                let i = find(m.tys@, |r: TyRow| r.id == t)->Some_0;
                assert(m.tys@[i as int].id == t);
            }
        }
    }
    true
}

} // verus!
