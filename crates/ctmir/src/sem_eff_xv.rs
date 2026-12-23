//! The executable twin of `sem_eff`, part five: operators, casts and rvalues (`sem_eff_ev`). Integer operations are
//! `interp_arith`'s, proved equal to `ctcore::sem`'s.
use crate::eval::x_bin_ok;
use crate::eval_tab::*;
use crate::interp_arith::*;
use crate::json::{bytes_eq, Json};
#[cfg(verus_keep_ghost)]
use crate::look::{lemma_find, lemma_find_spec};
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, bin_ok, const_usize, core_bin, find, in_range, layout, offs_of, rigid, tfuel};
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use crate::sem_eff_xb::*;
use crate::sem_eff_xe::*;
use crate::sem_eff_xm::*;
use crate::sem_eff_xt::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{bits, ival, signed};
use ctcore::syntax::{BinOp as COp, IntTy as CTy, UnOp as CUn};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ integers

fn ity_code(t: &CTy) -> (r: u8)
    ensures r == (match *t { CTy::U8 => 0u8, CTy::U16 => 1, CTy::U32 => 2, CTy::U64 => 3, CTy::U128 => 4, CTy::Usize => 5, CTy::I8 => 6, CTy::I16 => 7, CTy::I32 => 8,
        CTy::I64 => 9, CTy::I128 => 10, CTy::Isize => 11, CTy::Bool => 12 }),
{
    match t {
        CTy::U8 => 0, CTy::U16 => 1, CTy::U32 => 2, CTy::U64 => 3, CTy::U128 => 4, CTy::Usize => 5, CTy::I8 => 6, CTy::I16 => 7, CTy::I32 => 8,
        CTy::I64 => 9, CTy::I128 => 10, CTy::Isize => 11, CTy::Bool => 12,
    }
}

pub fn eq_ity(a: &CTy, b: &CTy) -> (r: bool)
    ensures r == (*a == *b),
{
    ity_code(a) == ity_code(b)
}

/// `ival` of a signed type.
pub fn x_ival(it: &CTy, a: u128) -> (r: i128)
    requires signed(*it),
    ensures r as int == ival(*it, a), -(md(*it) / 2) <= r < md(*it) / 2,
{
    proof { lemma_read(*it, a); lemma_md(*it); }
    let u = uval_exec(it, a);
    let h = half_exec(it);
    if u < h { u as i128 } else {
        // u - 2h = (u - h) - h
        ((u - h) as i128 - (h - 1) as i128) - 1
    }
}

/// `x` is a value of the signed type `it`.
fn x_in_signed(it: &CTy, x: Option<i128>) -> (r: bool)
    requires signed(*it),
    ensures r == (x matches Some(v) && in_range(*it, v as int)),
{
    proof { lemma_md(*it); }
    let h = (half_exec(it) - 1) as i128;
    match x { Some(v) => -h - 1 <= v && v <= h, None => false }
}

/// Whether the exact sum, difference (`op` 1) or product (`op` 2) of two readings is a value of the type.
pub fn x_exact(op: u8, it: &CTy, a: u128, c: u128) -> (r: bool)
    ensures r == in_range(*it, if op == 0 { ival(*it, a) + ival(*it, c) } else if op == 1 { ival(*it, a) - ival(*it, c) } else { ival(*it, a) * ival(*it, c) }),
{
    proof { lemma_md(*it); lemma_read(*it, a); lemma_read(*it, c); }
    if is_signed(it) {
        let (x, y) = (x_ival(it, a), x_ival(it, c));
        x_in_signed(it, if op == 0 { x.checked_add(y) } else if op == 1 { x.checked_sub(y) } else { x.checked_mul(y) })
    } else {
        let (x, y) = (uval_exec(it, a), uval_exec(it, c));
        if op == 1 { return x >= y; }
        proof { if op != 0 { assert(0 <= x * y) by (nonlinear_arith) requires 0 <= x, 0 <= y; } }
        match if op == 0 { x.checked_add(y) } else { x.checked_mul(y) } { Some(v) => is_wide(it) || v < md_exec(it), None => false }
    }
}

/// `bin_ok`.
pub fn x_ok(op: &BinOp, it: &CTy, rt: &CTy, a: u128, c: u128) -> (r: bool)
    ensures r == bin_ok(*op, *it, *rt, a, c),
{
    match op {
        BinOp::AddUnchecked => x_exact(0, it, a, c),
        BinOp::SubUnchecked => x_exact(1, it, a, c),
        BinOp::MulUnchecked => x_exact(2, it, a, c),
        BinOp::ShlUnchecked | BinOp::ShrUnchecked => {
            proof { lemma_read(*rt, c); }
            if is_signed(rt) { let v = x_ival(rt, c); 0 <= v && v < bits_exec(it) as i128 } else { uval_exec(rt, c) < bits_exec(it) as u128 }
        },
        _ => x_bin_ok(op, it, rt, a, c),
    }
}

fn x_core_bin(op: &BinOp) -> (r: Option<COp>)
    ensures r == core_bin(*op),
{
    match op {
        BinOp::Add | BinOp::AddUnchecked => Some(COp::Add),
        BinOp::Sub | BinOp::SubUnchecked => Some(COp::Sub),
        BinOp::Mul | BinOp::MulUnchecked => Some(COp::Mul),
        BinOp::Div => Some(COp::Div),
        BinOp::Rem => Some(COp::Rem),
        BinOp::BitXor => Some(COp::BitXor),
        BinOp::BitAnd => Some(COp::BitAnd),
        BinOp::BitOr => Some(COp::BitOr),
        BinOp::Shl | BinOp::ShlUnchecked => Some(COp::Shl),
        BinOp::Shr | BinOp::ShrUnchecked => Some(COp::Shr),
        BinOp::Eq => Some(COp::Eq),
        BinOp::Lt => Some(COp::Lt),
        BinOp::Le => Some(COp::Le),
        BinOp::Ne => Some(COp::Ne),
        BinOp::Ge => Some(COp::Ge),
        BinOp::Gt => Some(COp::Gt),
        _ => None,
    }
}

pub fn x_enc_int(it: &CTy, v: u128) -> (r: Vec<XB>)
    ensures vbs(r@) == enc_int(*it, v),
{
    x_enc(v, x_pbytes(it), &None)
}

/// A number in `n` bytes, without provenance.
pub fn x_num(v: u64, n: usize) -> (r: Vec<XB>)
    ensures vbs(r@) == enc(v as nat, n as nat, None),
{
    x_enc(v as u128, n, &None)
}

pub fn x_int_res(c: &Cx, dt: Ty, it: &CTy, v: u128) -> (r: X<Vec<XB>>)
    requires cx_ok(*c),
    ensures r_bs(r, int_res(*c.m, dt, *it, v)),
{
    match x_prim(c, dt) { Some(p) => if eq_ity(&p, it) { Ok(x_enc_int(it, v)) } else { unsup() }, None => unsup() }
}

pub fn x_same(v: XEV, dt: Ty) -> (r: X<Vec<XB>>)
    ensures r_bs(r, same(Ok(vev(v)), dt)),
{
    if v.ty == dt { Ok(v.bs) } else { unsup() }
}

// ------------------------------------------------------------------ binary and unary operators

/// `ival(it, i) * z`, when it is an `isize`.
fn x_scaled(it: &CTy, i: u128, z: usize) -> (r: Option<i128>)
    requires *it is Usize || *it is Isize,
    ensures match r { Some(d) => d == ival(*it, i) * z && in_range(CTy::Isize, d as int), None => !in_range(CTy::Isize, ival(*it, i) * z) },
{
    proof { lemma_md(CTy::Isize); lemma_read(*it, i); }
    let ghost (v, w) = (ival(*it, i), z as int);
    if is_signed(it) {
        let x = x_ival(it, i);
        proof { assert(-0x8000_0000_0000_0000 * 0xffff_ffff_ffff_ffff <= v * w <= 0x8000_0000_0000_0000 * 0xffff_ffff_ffff_ffff) by (nonlinear_arith) requires -0x8000_0000_0000_0000 <= v < 0x8000_0000_0000_0000, 0 <= w <= 0xffff_ffff_ffff_ffff; }
        let d = x * z as i128;
        if -0x8000_0000_0000_0000 <= d && d <= 0x7fff_ffff_ffff_ffff { Some(d) } else { None }
    } else {
        let x = uval_exec(it, i);
        proof { assert(0 <= v * w <= 0xffff_ffff_ffff_ffff * 0xffff_ffff_ffff_ffff) by (nonlinear_arith) requires 0 <= v <= 0xffff_ffff_ffff_ffff, 0 <= w <= 0xffff_ffff_ffff_ffff; }
        let d = x * z as u128;
        if d <= 0x7fff_ffff_ffff_ffff { Some(d as i128) } else { None }
    }
}

pub fn x_bin_offset(c: &Cx, mem: &XMem, x: &XEV, y: &XEV) -> (r: X<Vec<XB>>)
    requires cx_ok(*c), mem_ok(*mem),
    ensures r_bs(r, bin_offset(*c.m, mem.g@, vev(*x), vev(*y))),
{
    let raw = matches!(x_rigid(c, x.ty), Some(RigidTy::RawPtr(_, _)));
    if !raw { return unsup(); }
    let (q, it, p, i) = match (x_pointee(c, x.ty), x_prim(c, y.ty), x_dec_pv_all(&x.bs), x_int_val(&y.bs)) {
        (Some(q), Some(it), Some(p), Ok(i)) => (q, it, p, i),
        (_, _, _, Err(Halt::Gave)) => return Err(Halt::Gave),
        _ => return unsup(),
    };
    let (z, _) = match x_szal(c, q) { Some(s) => s, None => return unsup() };
    if !matches!(it, CTy::Usize | CTy::Isize) { return unsup(); }
    match x_scaled(&it, i, z) { Some(d) => { let r = x_shift(mem, &p, d)?; Ok(x_enc_pv(&r)) }, None => ub(Uk::Arith) }
}

/// `cmp_byte`.
fn x_cmp_byte(it: &CTy, a: u128, c: u128) -> (r: u8)
    ensures r as nat == cmp_byte(ival(*it, a), ival(*it, c)) as nat,
{
    proof { lemma_read(*it, a); lemma_read(*it, c); }
    if is_signed(it) {
        let (x, y) = (x_ival(it, a), x_ival(it, c));
        if x < y { 0xff } else if x == y { 0 } else { 1 }
    } else {
        let (x, y) = (uval_exec(it, a), uval_exec(it, c));
        if x < y { 0xff } else if x == y { 0 } else { 1 }
    }
}

pub fn x_rbin(c: &Cx, mem: &XMem, op: &BinOp, x: &XEV, y: &XEV, dt: Ty) -> (r: X<Vec<XB>>)
    requires cx_ok(*c), mem_ok(*mem),
    ensures r_bs(r, rbin(*c.m, mem.g@, *op, vev(*x), vev(*y), dt)),
{
    if matches!(op, BinOp::Offset) { return if x.ty == dt { x_bin_offset(c, mem, x, y) } else { unsup() }; }
    let (it, rt) = match (x_cmp_prim(c, x.ty), x_cmp_prim(c, y.ty)) { (Some(it), Some(rt)) => (it, rt), _ => return unsup() };
    let a = x_int_val(&x.bs)?;
    let b = x_int_val(&y.bs)?;
    match x_core_bin(op) {
        Some(cop) => {
            let rel = matches!(cop, COp::Eq | COp::Lt | COp::Le | COp::Ne | COp::Ge | COp::Gt);
            if !rel && (x_prim(c, x.ty).is_none() || x_prim(c, y.ty).is_none()) { return unsup(); }
            if !x_ok(op, &it, &rt, a, b) { return ub(Uk::Arith); }
            let v = binop_exec(&cop, &it, a, b);
            x_int_res(c, dt, if rel { &CTy::Bool } else { &it }, v)
        },
        None => if matches!(op, BinOp::Cmp) { Ok(x_enc(x_cmp_byte(&it, a, b) as u128, 1, &None)) } else { unsup() },
    }
}

pub fn x_pair_of(c: &Cx, dt: Ty, t: Ty) -> (r: bool)
    requires cx_ok(*c),
    ensures r == pair_of(*c.m, dt, t),
{
    match x_rigid(c, dt) { Some(RigidTy::Tuple(ts)) => ts.len() == 2 && ts[0] == t && matches!(x_prim(c, ts[1]), Some(CTy::Bool)) && x_szal(c, ts[1]).is_some(), _ => false }
}

/// `build` of two values.
pub fn x_build2(os: &Vec<MachineSize>, x: XEV, y: XEV, n: usize) -> (r: X<Vec<XB>>)
    ensures r_bs(r, build(os@, seq![vev(x), vev(y)], n as nat, 2)),
{
    let mut vs: Vec<XEV> = Vec::with_capacity(2);
    vs.push(x);
    vs.push(y);
    proof { assert(vevs(vs@) =~= seq![vev(x), vev(y)]); }
    x_build_all(os, &vs, n)
}

pub fn x_rchecked(c: &Cx, op: &BinOp, x: &XEV, y: &XEV, dt: Ty) -> (r: X<Vec<XB>>)
    requires cx_ok(*c),
    ensures r_bs(r, rchecked(*c.m, *op, vev(*x), vev(*y), dt)),
{
    let a = x_int_val(&x.bs)?;
    let b = x_int_val(&y.bs)?;
    let (it, n, l) = match (x_prim(c, x.ty), x_szal(c, dt), x_layout(c, dt)) { (Some(it), Some((n, _)), Some(l)) => (it, n, l), _ => return unsup() };
    let (k, cop) = match op { BinOp::Add => (0, COp::Add), BinOp::Sub => (1, COp::Sub), BinOp::Mul => (2, COp::Mul), _ => return unsup() };
    let os = match x_offs_of(&l.fields) { Some(os) => os, None => return unsup() };
    if os.len() != 2 || !x_pair_of(c, dt, x.ty) { return unsup(); }
    let v = x_enc_int(&it, binop_exec(&cop, &it, a, b));
    let o = x_num(if x_exact(k, &it, a, b) { 0 } else { 1 }, 1);
    x_build2(os, XEV { ty: x.ty, bs: v }, XEV { ty: x.ty, bs: o }, n)
}

/// `x` is a pointer, of 16 bytes and with a `usize` for its metadata if it is to a slice or `str`.
fn x_meta_ok(c: &Cx, x: &XEV, dt: Ty) -> (r: bool)
    requires cx_ok(*c),
    ensures r == (pointee(*c.m, x.ty) matches Some(q) && (has_len(*c.m, q) ==> x.bs@.len() == 16 && prim(*c.m, dt) == Some(CTy::Usize))),
{
    match x_pointee(c, x.ty) {
        Some(q) => !matches!(x_rigid(c, q), Some(RigidTy::Slice(_) | RigidTy::Str)) || (x.bs.len() == 16 && matches!(x_prim(c, dt), Some(CTy::Usize))),
        None => false,
    }
}

pub fn x_runary(c: &Cx, op: &UnOp, x: &XEV, dt: Ty) -> (r: X<Vec<XB>>)
    requires cx_ok(*c),
    ensures r_bs(r, runary(*c.m, *op, vev(*x), dt)),
{
    match op {
        UnOp::Not => match x_prim(c, x.ty) {
            Some(it) => { let a = x_int_val(&x.bs)?; x_int_res(c, dt, &it, unop_exec(&CUn::Not, &it, a)) },
            None => unsup(),
        },
        UnOp::Neg => match x_prim(c, x.ty) {
            Some(it) => { let a = x_int_val(&x.bs)?; if is_signed(&it) { x_int_res(c, dt, &it, unop_exec(&CUn::Neg, &it, a)) } else { unsup() } },
            None => unsup(),
        },
        UnOp::PtrMetadata => if !x_meta_ok(c, x, dt) { unsup() } else if x.bs.len() == 16 { Ok(x_part(&x.bs, 8, 8)) }
            else if x.bs.len() == 8 { let e: Vec<XB> = Vec::new(); proof { assert(vbs(e@) =~= seq![]); } Ok(e) } else { unsup() },
        UnOp::Unknown(_) => unsup(),
    }
}

// ------------------------------------------------------------------ casts

pub open spec fn is_vt(r: AllocRow, c: Ty, d: Ty) -> bool { r.alloc matches GlobalAlloc::VTable(t, u) && t == Json::Num(false, c as u128) && u == Json::Num(false, d as u128) }

pub fn x_vtable_for(c: &Cx, t: Ty, d: Ty) -> (r: Option<usize>)
    requires cx_ok(*c),
    ensures onat(r) == vtable_for(*c.m, t, d), r matches Some(k) ==> k < c.m.allocs@.len(),
{
    let ghost p = |r: AllocRow| r.alloc matches GlobalAlloc::VTable(a, u) && a == Json::Num(false, t as u128) && u == Json::Num(false, d as u128);
    let ghost al = c.m.allocs@;
    proof { reveal(vts_ok); }
    let mut i: usize = 0;
    while i < c.vts.len()
        invariant i <= c.vts@.len(), cx_ok(*c), al == c.m.allocs@, vts_ok(*c.m, c.vts@), p == (|r: AllocRow| r.alloc matches GlobalAlloc::VTable(a, u) && a == Json::Num(false, t as u128) && u == Json::Num(false, d as u128)),
            forall|j: int| 0 <= j < i ==> !((#[trigger] c.vts@[j]).0 == t && c.vts@[j].1 == d),
        decreases c.vts.len() - i,
    {
        let (a, u, k) = c.vts[i];
        if a == t as u128 && u == d as u128 {
            proof {
                reveal(vts_ok);
                assert(p(al[k as int]));
                assert forall|l: int| 0 <= l < k implies !p(#[trigger] al[l]) by {
                    if p(al[l]) {
                        let j = choose|j: int| 0 <= j < c.vts@.len() && (#[trigger] c.vts@[j]).2 == l;
                        if j > i { assert(c.vts@[i as int].2 < c.vts@[j].2); } else if j < i { assert(!(c.vts@[j].0 == t && c.vts@[j].1 == d)); }
                    }
                };
                lemma_find(al, p, k as nat);
            }
            return Some(k);
        }
        i += 1;
    }
    proof {
        reveal(vts_ok);
        assert forall|l: int| 0 <= l < al.len() implies !p(#[trigger] al[l]) by {
            if p(al[l]) { let j = choose|j: int| 0 <= j < c.vts@.len() && (#[trigger] c.vts@[j]).2 == l; assert(!(c.vts@[j].0 == t && c.vts@[j].1 == d)); }
        };
        lemma_find(al, p, al.len());
    }
    None
}

pub open spec fn r_pv(r: X<XPV>, s: Result<PV, Er>) -> bool { match r { Ok(p) => s == Ok::<PV, Er>(vpv(p)), Err(h) => herr(h, s) } }

pub fn x_unsize_meta(c: &Cx, p: Ty, q: Ty) -> (r: X<XPV>)
    requires cx_ok(*c),
    ensures r_pv(r, unsize_meta(*c.m, ev(c.env), p, q)),
{
    match x_rigid(c, q) {
        Some(RigidTy::Slice(_)) => match x_arr_len(c, p) {
            Some(n) => match (x_elem(c, p), x_elem(c, q)) {
                (Some((e, z)), Some((g, y))) => if e == g && z == y { Ok(x_word(n)) } else { unsup() },
                (None, None) => Ok(x_word(n)),
                _ => unsup(),
            },
            None => unsup(),
        },
        Some(RigidTy::Dynamic(_, _)) => match x_vtable_for(c, p, q) {
            Some(k) => match x_alloc_pv(c, c.m.allocs[k].id)? { Some(v) => Ok(v), None => unsup() },
            None => unsup(),
        },
        _ => unsup(),
    }
}

/// The first field that is not zero-sized.
fn x_first_sized(c: &Cx, fs: &Vec<Ty>) -> (r: Option<usize>)
    requires cx_ok(*c),
    ensures onat(r) == find(fs@, |f: Ty| !(szal(*c.m, f) matches Some((n, _)) && n == 0)), r matches Some(k) ==> k < fs@.len(),
{
    let ghost p = |f: Ty| !(szal(*c.m, f) matches Some((n, _)) && n == 0);
    let mut k: usize = 0;
    while k < fs.len()
        invariant k <= fs@.len(), cx_ok(*c), p == (|f: Ty| !(szal(*c.m, f) matches Some((n, _)) && n == 0)), forall|j: int| 0 <= j < k ==> !p(#[trigger] fs@[j]),
        decreases fs.len() - k,
    {
        let z = match x_szal(c, fs[k]) { Some((n, _)) => n == 0, None => false };
        if !z { proof { lemma_find(fs@, p, k as nat); } return Some(k); }
        k += 1;
    }
    proof { lemma_find(fs@, p, k as nat); }
    None
}

pub fn x_inner_ptr(c: &Cx, t: Ty, fuel: usize) -> (r: Option<Ty>)
    requires cx_ok(*c),
    ensures r == inner_ptr(*c.m, t, fuel as nat),
    decreases fuel,
{
    if fuel == 0 { return None; }
    match x_rigid(c, t) {
        Some(RigidTy::Pat(b, _)) => x_inner_ptr(c, *b, fuel - 1),
        Some(RigidTy::Adt(_, _)) => match x_row(c, t) {
            Some(a) => if matches!(a.kind, AdtKind::Struct) && a.variants.len() == 1 {
                match x_first_sized(c, &a.variants[0].fields) { Some(k) => x_inner_ptr(c, a.variants[0].fields[k], fuel - 1), None => None }
            } else { None },
            None => None,
        },
        _ => x_pointee(c, t),
    }
}

/// The `calls` row of a type.
pub fn x_call_ix(c: &Cx, t: Ty) -> (r: Option<usize>)
    requires cx_ok(*c),
    ensures onat(r) == find(c.m.calls@, |r: Call| r.fn_ty == t), r matches Some(i) ==> i < c.m.calls@.len(),
{
    broadcast use lemma_find_spec;
    reveal(tab_calls);
    let r = if t < c.tb.calls.len() { c.tb.calls[t] } else { None };
    proof { if (t as int) >= c.tb.calls@.len() { lemma_find(c.m.calls@, |r: Call| r.fn_ty == t, c.m.calls@.len()); } }
    r
}

pub fn x_rcast(c: &Cx, ck: &CastKind, x: XEV, to: Ty) -> (r: X<Vec<XB>>)
    requires cx_ok(*c),
    ensures r_bs(r, rcast(*c.m, ev(c.env), *ck, vev(x), to)),
{
    match ck {
        CastKind::IntToInt => match (x_prim(c, x.ty), x_prim(c, to)) {
            (Some(f), Some(t)) => { let a = x_int_val(&x.bs)?; Ok(x_enc_int(&t, cast_exec(&f, &t, a))) },
            _ => unsup(),
        },
        CastKind::PtrToPtr => match (x_pointee(c, x.ty), x_pointee(c, to), x_wide(c, to)) {
            (Some(_), Some(_), Some(w)) => if x.bs.len() == 16 && !w { Ok(x_part(&x.bs, 0, 8)) } else if x.bs.len() == (if w { 16 } else { 8 }) { Ok(x.bs) } else { unsup() },
            _ => unsup(),
        },
        CastKind::FnPtrToPtr => if x.bs.len() == 8 { Ok(x.bs) } else { unsup() },
        CastKind::PointerExposeAddress => match (x_dec_pv_all(&x.bs), x_prim(c, to)) {
            (Some(p), Some(t)) => Ok(x_enc_int(&t, cast_exec(&CTy::Usize, &t, p.addr as u128))),
            _ => unsup(),
        },
        CastKind::PointerWithExposedProvenance => unsup(),
        CastKind::Transmute => x_tnorm(c, to, &x.bs),
        CastKind::Subtype => Ok(x.bs),
        CastKind::PointerCoercion(pc) => match pc {
            PointerCoercion::MutToConstPointer | PointerCoercion::ArrayToPointer | PointerCoercion::UnsafeFnPointer => Ok(x.bs),
            PointerCoercion::ReifyFnPointer(_) | PointerCoercion::ClosureFnPointer(_) => match x_call_ix(c, x.ty) {
                Some(k) => match c.m.calls[k].resolved {
                    Some(i) => match x_func(i) { Some(a) => Ok(x_enc_pv(&XPV { addr: a, prov: Some(XProv::Fun(i)) })), None => Err(Halt::Gave) },
                    None => unsup(),
                },
                None => unsup(),
            },
            PointerCoercion::Unsize => match (x_inner_ptr(c, x.ty, c.fuel), x_inner_ptr(c, to, c.fuel), x_szal(c, to)) {
                (Some(p), Some(q), Some((n, _))) => if x.bs.len() == 8 && n == 16 { let d = x_unsize_meta(c, p, q)?; let e = x_enc_pv(&d); Ok(x_cat(x.bs, e)) } else { unsup() },
                _ => unsup(),
            },
            PointerCoercion::Unknown(_) => unsup(),
        },
        _ => unsup(),
    }
}

// ------------------------------------------------------------------ rvalues

fn x_typed(c: &Cx, t: Ty, k: usize, vs: &Vec<XEV>) -> (r: bool)
    requires cx_ok(*c),
    ensures r == typed(*c.m, t, k as nat, vevs(vs@)),
{
    let ts = match x_fld_tys(c, t, k) { Some(ts) => ts, None => return false };
    if ts.len() != vs.len() { return false; }
    let mut i: usize = 0;
    while i < vs.len()
        invariant i <= vs@.len(), ts@.len() == vs@.len(), fld_tys(*c.m, t, k as nat) == Some(ts@), forall|j: int| 0 <= j < i ==> (#[trigger] vevs(vs@)[j]).ty == ts@[j],
        decreases vs.len() - i,
    {
        if vs[i].ty != ts[i] { proof { assert(vevs(vs@)[i as int].ty != ts@[i as int]); } return false; }
        i += 1;
    }
    true
}

pub fn x_agg_of(c: &Cx, ak: &AggregateKind, dt: Ty) -> (r: bool)
    requires cx_ok(*c),
    ensures r == agg_of(*c.m, *ak, dt),
{
    match x_rigid(c, dt) {
        Some(RigidTy::Tuple(_)) => matches!(ak, AggregateKind::Tuple),
        Some(RigidTy::Closure(_, _)) => matches!(ak, AggregateKind::Closure(_, _)),
        Some(RigidTy::Adt(_, _)) => matches!(ak, AggregateKind::Adt(_, _, _, _, _)) && !x_is_union(c, dt),
        _ => false,
    }
}

proof fn lemma_build_arr_err(z: nat, vs: Seq<EV>, n: nat, j: nat, k: nat)
    requires j <= k <= vs.len(), build_arr(z, vs, n, j) is Err,
    ensures build_arr(z, vs, n, k) == build_arr(z, vs, n, j),
    decreases k - j,
{
    if j < k { lemma_build_arr_err(z, vs, n, j, (k - 1) as nat); }
}

fn x_build_arr(z: usize, vs: &Vec<XEV>, n: usize) -> (r: X<Vec<XB>>)
    ensures r_bs(r, build_arr(z as nat, vevs(vs@), n as nat, vs@.len())),
{
    let ghost v = vevs(vs@);
    let mut out = x_blank(n);
    let mut k: usize = 0;
    let mut o: usize = 0;
    proof { assert(0 * z == 0) by (nonlinear_arith); }
    while k < vs.len()
        invariant k <= vs@.len(), o == k * z, o <= n, v == vevs(vs@), out@.len() == n, build_arr(z as nat, v, n as nat, k as nat) == Ok::<Seq<AB>, Er>(vbs(out@)),
        decreases vs.len() - k,
    {
        proof { assert((k + 1) * z == k * z + z) by (nonlinear_arith); assert(v[k as int] == vev(vs@[k as int])); }
        if vs[k].bs.len() != z || z > n - o {
            proof { assert(build_arr(z as nat, v, n as nat, (k + 1) as nat) is Err); lemma_build_arr_err(z as nat, v, n as nat, (k + 1) as nat, v.len()); }
            return unsup();
        }
        x_over(&mut out, o, &vs[k].bs);
        o += z;
        k += 1;
    }
    Ok(out)
}

fn x_all_ty(vs: &Vec<XEV>, t: Ty) -> (r: bool)
    ensures r == (forall|i: int| 0 <= i < vevs(vs@).len() ==> (#[trigger] vevs(vs@)[i]).ty == t),
{
    let mut i: usize = 0;
    while i < vs.len()
        invariant i <= vs@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] vevs(vs@)[j]).ty == t,
        decreases vs.len() - i,
    {
        if vs[i].ty != t { proof { assert(vevs(vs@)[i as int].ty != t); } return false; }
        i += 1;
    }
    true
}

pub fn x_ragg(c: &Cx, ak: &AggregateKind, vs: Vec<XEV>, dt: Ty) -> (r: X<Vec<XB>>)
    requires cx_ok(*c),
    ensures r_bs(r, ragg(*c.m, *ak, vevs(vs@), dt)),
{
    hide(build);
    hide(build_arr);
    hide(set_tag);
    hide(typed);
    hide(agg_of);
    let (n, l) = match (x_szal(c, dt), x_layout(c, dt)) { (Some((n, _)), Some(l)) => (n, l), _ => return unsup() };
    let k = vs.len();
    let ghost s = vevs(vs@);
    match ak {
        AggregateKind::Array(_) => match x_elem(c, dt) {
            Some((x, z)) => match x_arr_len(c, dt) { Some(q) => if q == k as u64 && x_all_ty(&vs, x) { x_build_arr(z, &vs, n) } else { unsup() }, None => unsup() },
            None => unsup(),
        },
        AggregateKind::Tuple | AggregateKind::Closure(_, _) => match x_offs_of(&l.fields) {
            Some(os) => if os.len() == k && x_typed(c, dt, 0, &vs) && x_agg_of(c, ak, dt) { x_build_all(os, &vs, n) } else { unsup() },
            None => unsup(),
        },
        AggregateKind::Adt(_, v, _, _, act) => match act {
            Some(i) => {
                if k != 1 || vs[0].bs.len() > n { return unsup(); }
                let ok = match x_fld_tys(c, dt, 0) { Some(ts) => *i < ts.len() && ts[*i] == vs[0].ty, None => false };
                proof { assert(s[0] == vev(vs@[0])); }
                if !ok { return unsup(); }
                let mut out = x_blank(n);
                x_over(&mut out, 0, &vs[0].bs);
                Ok(out)
            },
            None => match x_var_offs(l, *v) {
                Some(os) => if os.len() == k && x_typed(c, dt, *v, &vs) && x_agg_of(c, ak, dt) {
                    let mut out = x_build_all(os, &vs, n)?;
                    let ghost b = vbs(out@);
                    proof { assert(b.subrange(0, n as int) =~= b); }
                    x_set_tag(c, dt, *v, &mut out, 0, n)?;
                    proof { let y = set_tag(*c.m, dt, *v as nat, b)->Ok_0; assert(over(b, 0, y) =~= y); }
                    Ok(out)
                } else { unsup() },
                None => if x_absent(l, *v) { ub(Uk::Invalid) } else { unsup() },
            },
        },
        AggregateKind::RawPtr(_, _) => {
            if k != 2 || vs[0].bs.len() != 8 || n < 8 || vs[1].bs.len() != n - 8 { proof { if k == 2 { assert(s[0] == vev(vs@[0]) && s[1] == vev(vs@[1])); } } return unsup(); }
            let a = x_sub(&vs[0].bs, 0, 8);
            let b = x_sub(&vs[1].bs, 0, n - 8);
            proof {
                assert(s[0] == vev(vs@[0]) && s[1] == vev(vs@[1]));
                assert(vbs(a@) =~= s[0].bs);
                assert(vbs(b@) =~= s[1].bs);
            }
            Ok(x_cat(a, b))
        },
        _ => unsup(),
    }
}

/// No byte of the `n` at `off` has provenance.
fn x_no_prov(bs: &Vec<XB>, off: usize, n: usize) -> (r: bool)
    requires off + n <= bs@.len(),
    ensures r == (forall|i: int| 0 <= i < n ==> ((#[trigger] vbs(bs@).subrange(off as int, off + n)[i]) matches AB::By(_, p) ==> p is None)),
{
    let ghost y = vbs(bs@).subrange(off as int, off + n);
    let _ = bs.len();
    let mut i: usize = 0;
    while i < n
        invariant bs@.len() <= usize::MAX, i <= n, off + n <= bs@.len(), y == vbs(bs@).subrange(off as int, off + n), forall|j: int| 0 <= j < i ==> ((#[trigger] y[j]) matches AB::By(_, p) ==> p is None),
        decreases n - i,
    {
        if let XB::By(_, Some(_)) = &bs[off + i] { proof { assert(y[i as int] == vb(bs@[off + i])); } return false; }
        proof { assert(y[i as int] == vb(bs@[off + i])); }
        i += 1;
    }
    true
}

/// `clean_at`, once the variant is known.
fn x_tag_ok(c: &Cx, mem: &XMem, pl: &XPl) -> (r: X<bool>)
    requires st_ok(*c, *mem), pl_active(*c.m, ev(c.env), mem.g@, vpl(*pl)) is Ok,
    ensures match r { Ok(b) => b == clean_at(*c.m, ev(c.env), mem.g@, vpl(*pl)), Err(h) => h is Gave },
{
    let ((n, al), l) = match (x_szal(c, pl.ty), x_layout(c, pl.ty)) { (Some(x), Some(l)) => (x, l), _ => return Err(Halt::Gave) };
    let (o, k) = match x_tag_at(l) { Some((o, k, _)) => (o, k), None => { proof { reveal(clean_at); } return Ok(true) } };
    reveal(clean_at);
    let ptr = match &l.variants { VariantsShape::Multiple { tag: Scalar::Initialized { value: Primitive::Pointer(_), .. }, .. } => true, _ => false };
    let (id, off) = match x_loc(c.env.strict, mem, &pl.p, n as u64, al) { Ok(x) => x, Err(_) => return Err(Halt::Gave) };
    if o > n || k > n - o || n == 0 { return Err(Halt::Gave); }
    match &mem.objs[id as usize] {
        Some(b) => {
            let _ = b.bytes.len();
            let ghost bs = vbs(b.bytes@).subrange(off as int, off + n);
            proof { assert(part(bs, o as nat, k as nat) =~= vbs(b.bytes@).subrange(off + o, off + o + k)); }
            if x_no_prov(&b.bytes, off + o, k) { return Ok(true); }
            if !ptr { return Ok(false); }
            if k != 8 { return Err(Halt::Gave); }
            match x_dec_pv(&b.bytes, off + o) { Some(p) => Ok(p.prov.is_some()), None => Err(Halt::Gave) }
        },
        None => Err(Halt::Gave),
    }
}

pub fn x_rdiscr(c: &Cx, mem: &XMem, pl: &XPl, dt: Ty) -> (r: X<Vec<XB>>)
    requires st_ok(*c, *mem),
    ensures r_bs(r, rdiscr(*c.m, ev(c.env), mem.g@, vpl(*pl), dt)),
{
    let (it, row) = match (x_prim(c, dt), x_row(c, pl.ty)) { (Some(it), Some(row)) => (it, row), _ => return unsup() };
    if !matches!(x_rigid(c, pl.ty), Some(RigidTy::Adt(_, _))) { return unsup(); }
    if !matches!(row.kind, AdtKind::Enum) { return Ok(x_num(0, x_pbytes(&it))); }
    let k = x_pl_active(c, mem, pl)?;
    if !x_tag_ok(c, mem, pl)? { return ub(Uk::Invalid); }
    if k >= row.variants.len() { return unsup(); }
    let d = match row.variants[k].discr { Some(d) => d, None => return unsup() };
    let b = x_enc_int(&it, d);
    proof { broadcast use lemma_enc; assert(vbs(b@).len() == pbytes(it)); assert(vbs(b@).subrange(0, b@.len() as int) =~= vbs(b@)); }
    match x_dec(&b, 0, b.len()) { Some(v) => if v == d { Ok(b) } else { unsup() }, None => unsup() }
}

/// The pointer of `rref`: frozen from now on, or as it is.
fn x_ref_pv(c: &Cx, mem: &XMem, pl: &XPl, shared: bool) -> (r: X<XPV>)
    requires st_ok(*c, *mem),
    ensures r matches Err(h) ==> h is Gave, r matches Ok(p) ==> vpv(p) == match vpv(pl.p).prov {
        Some(Prov::Obj { id, since: None, .. }) => if shared && frozen(*c.m, pl.ty, tfuel(*c.m)) { PV { addr: pl.p.addr as nat, prov: Some(Prov::Obj { id, since: Some(mem.g@.log.len()), gd: seq![] }) } } else { vpv(pl.p) },
        _ => vpv(pl.p),
    },
{
    if let Some(XProv::Obj { id, since, .. }) = &pl.p.prov {
        if *since == 0 && shared && x_frozen(c, pl.ty, c.fuel) {
            if mem.n == u32::MAX { return Err(Halt::Gave); }
            return Ok(XPV { addr: pl.p.addr, prov: Some(XProv::Obj { id: *id, since: mem.n + 1, gd: None }) });
        }
    }
    Ok(cp_pv(&pl.p))
}

pub fn x_rref(c: &Cx, mem: &XMem, pl: &XPl, shared: bool, dt: Ty) -> (r: X<Vec<XB>>)
    requires st_ok(*c, *mem),
    ensures r_bs(r, rref(*c.m, ev(c.env), mem.g@, vpl(*pl), shared, dt)),
{
    let ok = match x_rigid(c, dt) { Some(RigidTy::Ref(_, q, mu)) => *q == pl.ty && if shared { matches!(mu, Mutability::Not) } else { matches!(mu, Mutability::Mut) }, _ => false };
    if !ok { return unsup(); }
    x_inactive(c, mem, &pl.p)?;
    let (n, al) = x_dsz(c, mem, pl.ty, &pl.meta, c.fuel)?;
    if pl.p.addr == 0 { return ub(Uk::Invalid); }
    x_loc(c.env.strict, mem, &pl.p, n, al)?;
    let p = x_ref_pv(c, mem, pl, shared)?;
    Ok(x_enc_pair(&p, &pl.meta))
}

fn x_repeat(c: &Cx, v: XEV, k: &TyConst, dt: Ty) -> (r: X<Vec<XB>>)
    requires cx_ok(*c),
    ensures r_bs(r, match (arr_len(*c.m, dt), elem(*c.m, dt), szal(*c.m, dt)) {
        (Some(q), Some((x, z)), Some((n, _))) => if v.ty == x && vbs(v.bs@).len() == z && n == q * z && const_usize(*c.m, k.id) == Some(q as u64) && q <= crate::sem::USZ {
            Ok(Seq::new(n, |i: int| vbs(v.bs@)[i % z as int]))
        } else { Err(Er::Unsup) },
        _ => Err(Er::Unsup),
    }),
{
    let (q, x, z, n) = match (x_arr_len(c, dt), x_elem(c, dt), x_szal(c, dt)) { (Some(q), Some((x, z)), Some((n, _))) => (q, x, z, n), _ => return unsup() };
    if v.ty != x || v.bs.len() != z { return unsup(); }
    match t_const_usize(c.m, &c.tb, k.id) { Some(w) => if w != q { return unsup(); }, None => return unsup() }
    proof { assert(q * z <= 0xffff_ffff_ffff_ffff * 0xffff_ffff_ffff_ffff) by (nonlinear_arith) requires q <= 0xffff_ffff_ffff_ffff, z <= 0xffff_ffff_ffff_ffff; }
    if n as u128 != q as u128 * z as u128 { return unsup(); }
    let mut out: Vec<XB> = Vec::with_capacity(n);
    let mut i: usize = 0;
    proof { if z == 0 { assert(q * z == 0) by (nonlinear_arith) requires z == 0; } }
    while i < n
        invariant i <= n, n > 0 ==> z > 0, z == v.bs@.len(), out@.len() == i, forall|j: int| 0 <= j < i ==> vb(#[trigger] out@[j]) == vbs(v.bs@)[j % z as int],
        decreases n - i,
    {
        out.push(cp_b(&v.bs[i % z]));
        i += 1;
    }
    proof { assert(vbs(out@) =~= Seq::new(n as nat, |i: int| vbs(v.bs@)[i % z as int])); }
    Ok(out)
}

/// `rval` of the rvalues that read at a place.
fn x_rval_at(c: &Cx, b: &Body, mem: &XMem, fr: &XFr, rv: &Rvalue, dt: Ty) -> (r: X<Vec<XB>>)
    requires st_ok(*c, *mem), rv is Len || rv is Discriminant || rv is CopyForDeref,
    ensures r_bs(r, rval(*c.m, ev(c.env), *b, mem.g@, vfr(*fr), *rv, dt)),
{
    hide(oper);
    hide(opers);
    hide(place);
    hide(rbin);
    hide(rchecked);
    hide(rcast);
    hide(ragg);
    hide(runary);
    hide(gd_ok);
    hide(rref);
    hide(get);
    hide(rdiscr);
    hide(clean);
    hide(ptr_tag);
    hide(prov_of);
    match rv {
        Rvalue::Len(p) => { let pl = x_place(c, b, mem, fr, p)?; let n = x_pl_len(c, &pl)?; x_int_res(c, dt, &CTy::Usize, n as u128) },
        Rvalue::Discriminant(p) => { let pl = x_place(c, b, mem, fr, p)?; x_rdiscr(c, mem, &pl, dt) },
        Rvalue::CopyForDeref(p) => { let pl = x_place(c, b, mem, fr, p)?; let v = x_get(c, mem, &pl)?; x_same(v, dt) },
        _ => unsup(),
    }
}

/// `rval` of the rvalues that make a pointer.
fn x_rval_pl(c: &Cx, b: &Body, mem: &XMem, fr: &XFr, rv: &Rvalue, dt: Ty) -> (r: X<Vec<XB>>)
    requires st_ok(*c, *mem), rv is Ref || rv is Reborrow || rv is AddressOf,
    ensures r_bs(r, rval(*c.m, ev(c.env), *b, mem.g@, vfr(*fr), *rv, dt)),
{
    hide(oper);
    hide(opers);
    hide(place);
    hide(rbin);
    hide(rchecked);
    hide(rcast);
    hide(ragg);
    hide(runary);
    hide(gd_ok);
    hide(rref);
    hide(get);
    hide(rdiscr);
    hide(clean);
    hide(ptr_tag);
    hide(prov_of);
    match rv {
        Rvalue::Ref(_, bk, p) => {
            let pl = x_place(c, b, mem, fr, p)?;
            match bk { BorrowKind::Shared => x_rref(c, mem, &pl, true, dt), BorrowKind::Mut { .. } => x_rref(c, mem, &pl, false, dt), _ => unsup() }
        },
        Rvalue::Reborrow(_, _, p) => { let pl = x_place(c, b, mem, fr, p)?; x_rref(c, mem, &pl, false, dt) },
        Rvalue::AddressOf(_, p) => {
            let pl = x_place(c, b, mem, fr, p)?;
            match x_pointee(c, dt) { Some(q) => if q == pl.ty { Ok(x_enc_pair(&pl.p, &pl.meta)) } else { unsup() }, None => unsup() }
        },
        _ => unsup(),
    }
}

/// `rval`.
pub fn x_rval(c: &Cx, b: &Body, mem: &XMem, fr: &XFr, rv: &Rvalue, dt: Ty) -> (r: X<Vec<XB>>)
    requires st_ok(*c, *mem),
    ensures r_bs(r, rval(*c.m, ev(c.env), *b, mem.g@, vfr(*fr), *rv, dt)),
{
    hide(oper);
    hide(place);
    hide(rbin);
    hide(rchecked);
    hide(rcast);
    hide(ragg);
    hide(rref);
    hide(runary);
    hide(gd_ok);
    hide(get);
    hide(rdiscr);
    hide(clean);
    hide(ptr_tag);
    hide(prov_of);
    match rv {
        Rvalue::Use(Operand::RuntimeChecks(j), _) => {
            let ok = match j { Json::Str(s) => bytes_eq(s.as_slice(), b"UbChecks"), _ => false };
            if ok { Ok(x_num(0, 1)) } else { unsup() }
        },
        Rvalue::Use(x, _) => { let v = x_oper(c, b, mem, fr, x)?; x_same(v, dt) },
        Rvalue::BinaryOp(op, x, y) => { let u = x_oper(c, b, mem, fr, x)?; let w = x_oper(c, b, mem, fr, y)?; x_rbin(c, mem, op, &u, &w, dt) },
        Rvalue::CheckedBinaryOp(op, x, y) => { let u = x_oper(c, b, mem, fr, x)?; let w = x_oper(c, b, mem, fr, y)?; x_rchecked(c, op, &u, &w, dt) },
        Rvalue::UnaryOp(op, x) => {
            let v = x_oper(c, b, mem, fr, x)?;
            if c.env.strict && matches!(op, UnOp::PtrMetadata) {
                match x_split(&v.bs) { Ok((p, _)) => x_inactive(c, mem, &p)?, Err(Halt::Gave) => return Err(Halt::Gave), Err(Halt::E(_)) => {} }
            }
            x_runary(c, op, &v, dt)
        },
        Rvalue::Cast(ck, x, to) => { if *to != dt { return unsup(); } let v = x_oper(c, b, mem, fr, x)?; x_rcast(c, ck, v, *to) },
        Rvalue::Aggregate(ak, ops) => { let vs = x_opers(c, b, mem, fr, ops)?; x_ragg(c, ak, vs, dt) },
        Rvalue::Repeat(x, k) => { let v = x_oper(c, b, mem, fr, x)?; x_repeat(c, v, k, dt) },
        Rvalue::ThreadLocalRef(_) | Rvalue::Unknown(_) => unsup(),
        Rvalue::Ref(_, _, _) | Rvalue::Reborrow(_, _, _) | Rvalue::AddressOf(_, _) => x_rval_pl(c, b, mem, fr, rv, dt),
        _ => x_rval_at(c, b, mem, fr, rv, dt),
    }
}

} // verus!
