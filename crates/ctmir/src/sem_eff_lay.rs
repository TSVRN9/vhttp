//! The hypotheses of `sem_eff_agree` on a dump's types and constants, checked: `x_lay` for `lay_ok`, `x_const_mem` for `const_mem`.
use crate::look::{x_const_usize, x_unit_like};
#[cfg(verus_keep_ghost)]
use crate::look::lemma_find_spec;
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, const_usize, find, layout, rigid, strip_pat, tfuel, unit_like};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::is_union;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use crate::sem_eff_xe::x_is_union;
use crate::sem_eff_xt::*;
use vstd::prelude::*;

verus! {

fn x_off_range(a: usize, n: usize, b: usize, k: usize) -> (r: bool)
    ensures r == off_range(a as nat, n as nat, b as nat, k as nat),
{
    n == 0 || k == 0 || a as u128 + n as u128 <= b as u128 || b as u128 + k as u128 <= a as u128
}

/// Where a field with a size and an offset is.
fn x_fld_at(c: &Cx, ts: &Vec<Ty>, os: &Vec<MachineSize>, i: usize) -> (r: Option<(usize, usize)>)
    requires cx_ok(*c), i < ts@.len(),
    ensures match r {
        Some((o, z)) => off_at(os@, i as nat) == Some(o as nat) && (szal(*c.m, ts@[i as int]) matches Some((y, _)) && y == z),
        None => off_at(os@, i as nat) is None || szal(*c.m, ts@[i as int]) is None,
    },
{
    match (x_off_at(os, i), x_szal(c, ts[i])) { (Some(o), Some((z, _))) => Some((o, z)), _ => None }
}

pub fn x_flds_ok(c: &Cx, ts: &Vec<Ty>, os: &Vec<MachineSize>, n: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> flds_ok(*c.m, ts@, os@, n as nat),
{
    for j in 0..ts.len()
        invariant cx_ok(*c),
            forall|i: int| 0 <= i < j && (#[trigger] szal(*c.m, ts@[i])) is Some && off_at(os@, i as nat) is Some ==> off_at(os@, i as nat)->Some_0 + szal(*c.m, ts@[i])->Some_0.0 <= n,
            forall|i: int, k: int| 0 <= i < k < j && (#[trigger] szal(*c.m, ts@[i])) is Some && (#[trigger] szal(*c.m, ts@[k])) is Some && off_at(os@, i as nat) is Some && off_at(os@, k as nat) is Some
                ==> off_range(off_at(os@, i as nat)->Some_0, szal(*c.m, ts@[i])->Some_0.0, off_at(os@, k as nat)->Some_0, szal(*c.m, ts@[k])->Some_0.0),
    {
        if let Some((o, z)) = x_fld_at(c, ts, os, j) {
            if o as u128 + z as u128 > n as u128 { return false; }
            for i in 0..j
                invariant cx_ok(*c), j < ts@.len(), off_at(os@, j as nat) == Some(o as nat), szal(*c.m, ts@[j as int]) matches Some((y, _)) && y == z,
                    forall|k: int| 0 <= k < i && (#[trigger] szal(*c.m, ts@[k])) is Some && off_at(os@, k as nat) is Some
                        ==> off_range(off_at(os@, k as nat)->Some_0, szal(*c.m, ts@[k])->Some_0.0, o as nat, z as nat),
            {
                if let Some((p, y)) = x_fld_at(c, ts, os, i) { if !x_off_range(p, y, o, z) { return false; } }
            }
        }
    }
    true
}

fn x_tag_ok(c: &Cx, t: Ty, k: usize, ts: &Vec<Ty>, os: &Vec<MachineSize>) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> tag_ok(*c.m, t, k as nat, ts@, os@),
{
    match x_tag_of(c, t, k) {
        Ok(Some((o, n, _))) => {
            for i in 0..ts.len()
                invariant cx_ok(*c), forall|j: int| 0 <= j < i && (#[trigger] szal(*c.m, ts@[j])) is Some && off_at(os@, j as nat) is Some
                    ==> off_range(off_at(os@, j as nat)->Some_0, szal(*c.m, ts@[j])->Some_0.0, o as nat, n as nat),
            {
                if let Some((p, y)) = x_fld_at(c, ts, os, i) { if !x_off_range(p, y, o, n) { return false; } }
            }
            true
        },
        Ok(None) => true,
        // an error of `tag_of`, or a discriminant the twin does not compute: only the first is no tag
        Err(crate::sem_eff_xb::Halt::E(_)) => true,
        Err(crate::sem_eff_xb::Halt::Gave) => false,
    }
}

/// `lay_ok`'s claim of the type `t`.
pub open spec fn ty_lay(m: MirCrate, t: Ty) -> bool {
    &&& forall|k: nat| (#[trigger] fld_tys(m, t, k)) is Some && szal(m, t) is Some && !(rigid(m, t)->Some_0 is Adt && adt_row(m, t)->Some_0.kind is Union) ==> var_lay(m, t, k)
    &&& is_union(m, t) && szal(m, t) is Some && fld_tys(m, t, 0) is Some ==> forall|i: int| 0 <= i < fld_tys(m, t, 0)->Some_0.len()
        && (#[trigger] szal(m, fld_tys(m, t, 0)->Some_0[i])) is Some ==> szal(m, fld_tys(m, t, 0)->Some_0[i])->Some_0.0 <= szal(m, t)->Some_0.0
    &&& rigid(m, t) is Some && rigid(m, t)->Some_0 is Array && layout(m, t) is Some ==> arr_ok(m, t)
    &&& rigid(m, t) is Some && rigid(m, t)->Some_0 is Slice && elem(m, t) is Some ==> (szal(m, elem(m, t)->Some_0.0) matches Some((y, _)) ==> y == elem(m, t)->Some_0.1)
    &&& rigid(m, t) is Some ==> scalar_ok(m, t)
    &&& unit_like(m, t, tfuel(m), true) is Some && layout(m, t) is Some ==> szal(m, t) is Some
}

pub open spec fn var_lay(m: MirCrate, t: Ty, k: nat) -> bool {
    var_offs(layout(m, t)->Some_0, k) matches Some(os) ==> flds_ok(m, fld_tys(m, t, k)->Some_0, os, szal(m, t)->Some_0.0) && tag_ok(m, t, k, fld_tys(m, t, k)->Some_0, os)
}

fn x_var_lay(c: &Cx, t: Ty, k: usize, n: usize, l: &LayoutShape) -> (r: bool)
    requires cx_ok(*c), layout(*c.m, t) == Some(*l), szal(*c.m, t) matches Some((z, _)) && z == n,
    ensures r && fld_tys(*c.m, t, k as nat) is Some ==> var_lay(*c.m, t, k as nat),
{
    match (x_fld_tys(c, t, k), x_var_offs(l, k)) { (Some(ts), Some(os)) => x_flds_ok(c, ts, os, n) && x_tag_ok(c, t, k, ts, os), _ => true }
}

/// The number of variants of a type: those past it have no fields.
fn x_vars(c: &Cx, t: Ty) -> (r: usize)
    requires cx_ok(*c),
    ensures forall|k: nat| k >= r ==> (#[trigger] fld_tys(*c.m, t, k)) is None,
{
    match x_rigid(c, t) { Some(RigidTy::Adt(_, _)) => match x_row(c, t) { Some(a) => a.variants.len(), None => 0 }, _ => 1 }
}

fn x_union_lay(c: &Cx, t: Ty, n: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r && fld_tys(*c.m, t, 0) is Some ==> forall|i: int| 0 <= i < fld_tys(*c.m, t, 0)->Some_0.len()
        && (#[trigger] szal(*c.m, fld_tys(*c.m, t, 0)->Some_0[i])) is Some ==> szal(*c.m, fld_tys(*c.m, t, 0)->Some_0[i])->Some_0.0 <= n,
{
    match x_fld_tys(c, t, 0) {
        Some(ts) => {
            for i in 0..ts.len()
                invariant cx_ok(*c), forall|j: int| 0 <= j < i && (#[trigger] szal(*c.m, ts@[j])) is Some ==> szal(*c.m, ts@[j])->Some_0.0 <= n,
            {
                if let Some((z, _)) = x_szal(c, ts[i]) { if z > n { return false; } }
            }
            true
        },
        None => true,
    }
}

fn x_arr_ok(c: &Cx, t: Ty) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> arr_ok(*c.m, t),
{
    let id = match x_rigid(c, t) { Some(RigidTy::Array(_, k)) => k.id, _ => return false };
    match (x_szal(c, t), x_elem(c, t), x_arr_len(c, t)) {
        (Some((n, _)), Some((x, z)), Some(k)) => {
            proof { assert(k as nat * z as nat <= 0xffff_ffff_ffff_ffff * 0xffff_ffff_ffff_ffff) by (nonlinear_arith) requires k <= 0xffff_ffff_ffff_ffff, z <= 0xffff_ffff_ffff_ffff; }
            n as u128 == k as u128 * z as u128 && matches!(x_const_usize(c.m, id), Some(q) if q == k) && match x_szal(c, x) { Some((y, _)) => y == z, None => true }
        },
        _ => false,
    }
}

fn x_strip(c: &Cx, t: Ty) -> (r: Ty)
    requires cx_ok(*c),
    ensures r == strip_pat(*c.m, t),
{
    match x_rigid(c, t) { Some(RigidTy::Pat(b, _)) => *b, _ => t }
}

fn x_scalar_ok(c: &Cx, t: Ty) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> scalar_ok(*c.m, t),
{
    let n = match x_szal(c, t) { Some((n, _)) => Some(n), None => None };
    if let Some(it) = x_prim(c, x_strip(c, t)) { if let Some(n) = n { if n != x_pbytes(&it) { return false; } } }
    match x_rigid(c, t) {
        Some(RigidTy::Pat(b, _)) => x_prim(c, *b).is_some() || matches!(x_rigid(c, *b), Some(RigidTy::RawPtr(_, _))),
        Some(RigidTy::Ref(_, q, _)) => match n { Some(n) => n == 8 || !matches!(x_rigid(c, *q), Some(RigidTy::Array(_, _))) && !x_unit_like(c.m, *q, c.fuel, true), None => true },
        _ => true,
    }
}

fn x_ty_lay(c: &Cx, t: Ty) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> ty_lay(*c.m, t),
{
    let ghost m = *c.m;
    if !x_scalar_ok(c, t) { return false; }
    match x_rigid(c, t) {
        Some(RigidTy::Array(_, _)) => if x_layout(c, t).is_some() && !x_arr_ok(c, t) { return false; },
        Some(RigidTy::Slice(_)) => if let Some((x, z)) = x_elem(c, t) { if let Some((y, _)) = x_szal(c, x) { if y != z { return false; } } },
        _ => {},
    }
    let l = match x_layout(c, t) { Some(l) => l, None => return true };
    let n = match x_szal(c, t) { Some((n, _)) => n, None => return !x_unit_like(c.m, t, c.fuel, true) };
    if x_is_union(c, t) { return x_union_lay(c, t, n); }
    let v = x_vars(c, t);
    for k in 0..v
        invariant cx_ok(*c), layout(*c.m, t) == Some(*l), szal(*c.m, t) matches Some((z, _)) && z == n,
            forall|j: nat| j < k && (#[trigger] fld_tys(*c.m, t, j)) is Some ==> var_lay(*c.m, t, j),
    {
        if !x_var_lay(c, t, k, n, l) { return false; }
    }
    true
}

/// A type without a row has none of what `lay_ok` speaks of.
proof fn lemma_no_row(m: MirCrate, t: Ty)
    requires rigid(m, t) is None,
    ensures ty_lay(m, t),
{
}

proof fn lemma_lay(m: MirCrate)
    requires forall|i: int| 0 <= i < m.tys@.len() ==> ty_lay(m, (#[trigger] m.tys@[i]).id),
    ensures lay_ok(m),
{
    hide(ty_lay); hide(flds_ok); hide(tag_ok); hide(scalar_ok); hide(arr_ok); hide(unit_like); hide(szal); hide(elem); hide(var_offs);
    assert forall|t: Ty| #[trigger] ty_lay(m, t) by {
        if rigid(m, t) is Some {
            lemma_find_spec(m.tys@, |r: TyRow| r.id == t);
            let i = find(m.tys@, |r: TyRow| r.id == t)->Some_0;
            assert(m.tys@[i as int].id == t);
        } else { lemma_no_row(m, t); }
    }
    assert forall|t: Ty, k: nat| (#[trigger] fld_tys(m, t, k)) is Some && szal(m, t) is Some && !(rigid(m, t)->Some_0 is Adt && adt_row(m, t)->Some_0.kind is Union) implies ({
        let ts = fld_tys(m, t, k)->Some_0;
        var_offs(layout(m, t)->Some_0, k) matches Some(os) ==> flds_ok(m, ts, os, szal(m, t)->Some_0.0) && tag_ok(m, t, k, ts, os)
    }) by { lemma_ty_var(m, t, k); }
    assert forall|t: Ty, i: int| is_union(m, t) && szal(m, t) is Some && fld_tys(m, t, 0) is Some && 0 <= i < fld_tys(m, t, 0)->Some_0.len()
        && (#[trigger] szal(m, #[trigger] fld_tys(m, t, 0)->Some_0[i])) is Some implies szal(m, fld_tys(m, t, 0)->Some_0[i])->Some_0.0 <= szal(m, t)->Some_0.0 by { reveal(ty_lay); assert(ty_lay(m, t)); }
    assert forall|t: Ty| (#[trigger] rigid(m, t)) is Some && rigid(m, t)->Some_0 is Array && layout(m, t) is Some implies arr_ok(m, t) by { reveal(ty_lay); assert(ty_lay(m, t)); }
    assert forall|t: Ty| (#[trigger] rigid(m, t)) is Some && rigid(m, t)->Some_0 is Slice && elem(m, t) is Some implies
        (szal(m, elem(m, t)->Some_0.0) matches Some((y, _)) ==> y == elem(m, t)->Some_0.1) by { reveal(ty_lay); assert(ty_lay(m, t)); }
    assert forall|t: Ty| (#[trigger] rigid(m, t)) is Some implies scalar_ok(m, t) by { reveal(ty_lay); assert(ty_lay(m, t)); }
    assert forall|t: Ty| (#[trigger] unit_like(m, t, tfuel(m), true)) is Some && layout(m, t) is Some implies szal(m, t) is Some by { reveal(ty_lay); assert(ty_lay(m, t)); }
}

proof fn lemma_ty_var(m: MirCrate, t: Ty, k: nat)
    requires ty_lay(m, t), fld_tys(m, t, k) is Some, szal(m, t) is Some, !(rigid(m, t)->Some_0 is Adt && adt_row(m, t)->Some_0.kind is Union),
    ensures var_lay(m, t, k),
{
}

/// **`lay_ok`, checked.**
pub fn x_lay(c: &Cx) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> lay_ok(*c.m),
{
    for i in 0..c.m.tys.len()
        invariant cx_ok(*c), forall|j: int| 0 <= j < i ==> ty_lay(*c.m, (#[trigger] c.m.tys@[j]).id),
    {
        if !x_ty_lay(c, c.m.tys[i].id) { return false; }
    }
    proof { lemma_lay(*c.m); }
    true
}

/// **`const_mem`, checked.**
pub fn x_const_mem(m: &MirCrate) -> (r: bool)
    ensures r ==> const_mem(*m),
{
    for i in 0..m.allocs.len()
        invariant forall|k: int| 0 <= k < i ==> ((#[trigger] m.allocs@[k]).alloc matches GlobalAlloc::Memory(a) ==> a.mutability is Not),
    {
        if let GlobalAlloc::Memory(a) = &m.allocs[i].alloc { if !matches!(a.mutability, Mutability::Not) { return false; } }
    }
    true
}

} // verus!
