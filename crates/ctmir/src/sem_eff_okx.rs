//! The check of `sem_eff_ok`'s predicate: each function answers only for what the predicate says (`Ok`, or no reason
//! pushed, implies it), and names what failed (`Why`), one reason for each statement and terminator that has one. The
//! witness comes from outside (tools/mir-subset) and is not trusted.
use crate::eval_tab::*;
use crate::json::{bytes_eq, obj_get, Json};
use crate::look::{x_int_of, x_tfuel};
#[cfg(verus_keep_ghost)]
use crate::look::{lemma_find, lemma_find_spec};
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::{cap, lemma_cap, lemma_enc};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
use crate::sem_eff_leaf::Leaf;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_leaf::*;
use crate::sem_eff_ok::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_okp::minv;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_oks::{cls, thm_eff_run_ok, thm_prog_ok};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use ctcore::syntax::IntTy as CTy;
use vstd::prelude::*;

verus! {

/// Why a construct has no meaning. A type or an instance is given by its id.
#[derive(Clone, Copy, Debug)]
pub enum Why {
    /// The body's frame: a local without a size, a parameter or result that cannot be copied, a bad `spread_arg`.
    Local(Ty), Value(Ty), Sig,
    /// A projection.
    Deref(Ty), Field(Ty), Tail(Ty), Index(Ty), Subslice(Ty), Downcast(Ty), Proj,
    /// An operand; `Global`: a constant that points at a `TypeId` or a static without a value.
    Global(Ty), Const(Ty), Checks, Oper,
    /// An rvalue, by its operand's or its destination's type.
    Use(Ty), Wide(Ty), Binary(Ty), Unary(Ty), IntCast(Ty), PtrCast(Ty), Transmute(Ty), Reify(Ty), Unsize(Ty, Ty), Cast(Ty), Aggregate(Ty), Repeat(Ty), Borrow(Ty), Address(Ty),
    Len(Ty), Discriminant(Ty), ThreadLocal, Rvalue,
    Stmt, SetDiscr(Ty), Copy(Ty),
    /// A call of an instance without a body; of a leaf at types it does not take; one that the dump does not resolve.
    NoBody(InstanceDef), Leaf(InstanceDef), Callee(Ty), Args(Ty),
    Drop(Ty), Switch(Ty), Asm, Term, Block,
}

/// The dump, its tables and the witness; `bt` is `bool`'s type, `tf` the bound on type nesting.
pub struct Cx<'a> { pub m: &'a MirCrate, pub tb: &'a Tabs, pub w: &'a Wit, pub bt: Option<Ty>, pub tf: usize }

pub open spec fn cx_ok(cx: Cx) -> bool { tabs_ok(*cx.m, *cx.tb) && cx.bt == bool_ty(*cx.m) && cx.tf as nat == tfuel(*cx.m) }

pub fn x_cx<'a>(m: &'a MirCrate, tb: &'a Tabs, w: &'a Wit) -> (r: Option<Cx<'a>>)
    requires tabs_ok(*m, *tb),
    ensures r matches Some(cx) ==> cx_ok(cx) && *cx.m == *m && *cx.w == *w,
{
    broadcast use lemma_find_spec;
    let tf = x_tfuel(m)?;
    let mut i: usize = 0;
    let ghost p = |r: TyRow| r.kind == TyKind::RigidTy(RigidTy::Bool);
    while i < m.tys.len()
        invariant i <= m.tys@.len(), p == (|r: TyRow| r.kind == TyKind::RigidTy(RigidTy::Bool)), forall|l: int| 0 <= l < i ==> !p(#[trigger] m.tys@[l]),
            tabs_ok(*m, *tb), tf as nat == tfuel(*m),
        decreases m.tys.len() - i,
    {
        if matches!(m.tys[i].kind, TyKind::RigidTy(RigidTy::Bool)) {
            proof { lemma_find(m.tys@, p, i as nat); }
            return Some(Cx { m, tb, w, bt: Some(m.tys[i].id), tf });
        }
        i += 1;
    }
    proof { lemma_find(m.tys@, p, i as nat); }
    Some(Cx { m, tb, w, bt: None, tf })
}

// ------------------------------------------------------------------ the witness

pub fn x_on(v: &Vec<bool>, k: usize) -> (r: bool) ensures r == on(v@, k as nat) { k < v.len() && v[k] }

pub fn x_rank(w: &Wit, t: Ty) -> (r: usize) ensures r as nat == rank(*w, t) { if t < w.nd.len() { w.nd[t] } else { 0 } }

pub fn x_rb(w: &Wit, j: usize, k: usize) -> (r: bool) ensures r == rb(*w, j as nat, k as nat) { j < w.rs.len() && x_on(&w.rs[j], k) }

// ------------------------------------------------------------------ types

pub fn x_jget<'a>(j: &'a Json, k: &[u8]) -> (r: Option<&'a Json>)
    ensures match r { Some(x) => jget(*j, k@) == Some(*x), None => jget(*j, k@) is None },
{
    match j { Json::Obj(f) => obj_get(f, k), _ => None }
}

pub fn x_unsz(l: &LayoutShape) -> (r: bool) ensures r == unsz_lay(*l) {
    match x_jget(&l.abi, b"Aggregate") { Some(a) => match x_jget(a, b"sized") { Some(Json::Bool(b)) => !*b, _ => false }, None => false }
}

pub fn x_szal(cx: &Cx, t: Ty) -> (r: Option<(usize, u64)>)
    requires cx_ok(*cx),
    ensures match r { Some((n, a)) => szal(*cx.m, t) == Some((n as nat, a as nat)), None => szal(*cx.m, t) is None },
{
    let l = t_layout(cx.m, cx.tb, t)?;
    if x_unsz(l) || l.size.num_bits % 8 != 0 || l.abi_align == 0 { None } else { Some((l.size.num_bits / 8, l.abi_align)) }
}

pub fn x_sz(cx: &Cx, t: Ty) -> (r: Option<usize>)
    requires cx_ok(*cx),
    ensures onat(r) == sz(*cx.m, t), r is Some <==> szal(*cx.m, t) is Some,
{
    match x_szal(cx, t) { Some((n, _)) => Some(n), None => None }
}

/// `t` has size `n`.
pub fn x_is(cx: &Cx, t: Ty, n: usize) -> (r: bool)
    requires cx_ok(*cx),
    ensures r == (sz(*cx.m, t) == Some(n as nat)),
{
    match x_sz(cx, t) { Some(k) => k == n, None => false }
}

/// The two types have one size.
pub fn x_eqsz(cx: &Cx, t: Ty, u: Ty) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> sz(*cx.m, t) is Some && sz(*cx.m, t) == sz(*cx.m, u),
{
    match (x_sz(cx, t), x_sz(cx, u)) { (Some(k), Some(n)) => k == n, _ => false }
}

pub fn x_psz(cx: &Cx, t: Ty) -> (r: bool)
    requires cx_ok(*cx),
    ensures r == psz(*cx.m, t),
{
    match x_sz(cx, t) { Some(k) => k == 8 || k == 16, None => false }
}

pub fn x_wide(cx: &Cx, t: Ty) -> (r: Option<bool>)
    requires cx_ok(*cx),
    ensures r == wide(*cx.m, t),
{
    match x_sz(cx, t) { Some(n) => if n == 8 { Some(false) } else if n == 16 { Some(true) } else { None }, None => None }
}

pub fn x_pointee(cx: &Cx, t: Ty) -> (r: Option<Ty>)
    requires cx_ok(*cx),
    ensures r == pointee(*cx.m, t),
{
    match t_rigid(cx.m, cx.tb, t) { Some(RigidTy::Ref(_, p, _)) => Some(*p), Some(RigidTy::RawPtr(p, _)) => Some(*p), _ => None }
}

pub fn x_stride(cx: &Cx, t: Ty) -> (r: Option<usize>)
    requires cx_ok(*cx),
    ensures onat(r) == stride(*cx.m, t),
{
    match (t_rigid(cx.m, cx.tb, t), t_layout(cx.m, cx.tb, t)) {
        (Some(r), Some(l)) => match &l.fields {
            FieldsShape::Array { stride, .. } => if stride.num_bits % 8 == 0 && matches!(r, RigidTy::Array(_, _) | RigidTy::Slice(_) | RigidTy::Str) { Some(stride.num_bits / 8) } else { None },
            _ => None,
        },
        _ => None,
    }
}

pub fn x_elem(cx: &Cx, t: Ty) -> (r: Option<(Ty, usize)>)
    requires cx_ok(*cx),
    ensures match r { Some((e, z)) => elem(*cx.m, t) == Some((e, z as nat)), None => elem(*cx.m, t) is None },
{
    match (t_rigid(cx.m, cx.tb, t), x_stride(cx, t)) {
        (Some(RigidTy::Array(e, _)), Some(z)) => Some((*e, z)),
        (Some(RigidTy::Slice(e)), Some(z)) => Some((*e, z)),
        _ => None,
    }
}

pub fn x_arr_len(cx: &Cx, t: Ty) -> (r: Option<u64>)
    requires cx_ok(*cx),
    ensures match r { Some(n) => arr_len(*cx.m, t) == Some(n as nat), None => arr_len(*cx.m, t) is None },
{
    match (t_rigid(cx.m, cx.tb, t), t_layout(cx.m, cx.tb, t)) {
        (Some(RigidTy::Array(_, _)), Some(l)) => match &l.fields { FieldsShape::Array { count, .. } => Some(*count), _ => None },
        _ => None,
    }
}

pub fn x_prim(cx: &Cx, t: Ty) -> (r: Option<CTy>)
    requires cx_ok(*cx),
    ensures r == prim(*cx.m, t),
{
    match t_rigid(cx.m, cx.tb, t) { Some(RigidTy::Char) => Some(CTy::U32), Some(r) => x_int_of(r), None => None }
}

pub fn x_cmp_prim(cx: &Cx, t: Ty) -> (r: bool)
    requires cx_ok(*cx),
    ensures r == (cmp_prim(*cx.m, t) is Some),
{
    x_prim(cx, t).is_some() || match t_rigid(cx.m, cx.tb, t) { Some(RigidTy::RawPtr(_, _)) => matches!(x_wide(cx, t), Some(false)), Some(RigidTy::FnPtr(_)) => true, _ => false }
}

pub fn x_pbytes(it: &CTy) -> (r: usize) ensures r as nat == pbytes(*it), 1 <= r <= 16 {
    match it {
        CTy::Bool | CTy::U8 | CTy::I8 => 1, CTy::U16 | CTy::I16 => 2, CTy::U32 | CTy::I32 => 4, CTy::U64 | CTy::I64 | CTy::Usize | CTy::Isize => 8,
        CTy::U128 | CTy::I128 => 16,
    }
}

pub fn x_same_int(a: &CTy, b: &CTy) -> (r: bool) ensures r ==> *a == *b {
    matches!((a, b), (CTy::Bool, CTy::Bool) | (CTy::U8, CTy::U8) | (CTy::I8, CTy::I8) | (CTy::U16, CTy::U16) | (CTy::I16, CTy::I16) | (CTy::U32, CTy::U32) | (CTy::I32, CTy::I32)
        | (CTy::U64, CTy::U64) | (CTy::I64, CTy::I64) | (CTy::Usize, CTy::Usize) | (CTy::Isize, CTy::Isize) | (CTy::U128, CTy::U128) | (CTy::I128, CTy::I128))
}

pub fn x_isp(cx: &Cx, t: Ty, it: &CTy) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> isp(*cx.m, t, *it),
{
    match x_prim(cx, t) { Some(u) => x_same_int(&u, it) && x_is(cx, t, x_pbytes(it)), None => false }
}

fn x_mul(a: u64, b: usize) -> (r: u128) ensures r as nat == a as nat * b as nat {
    proof { assert(a as nat * b as nat <= 0xffff_ffff_ffff_ffff * 0xffff_ffff_ffff_ffff) by (nonlinear_arith) requires a <= 0xffff_ffff_ffff_ffff, b <= 0xffff_ffff_ffff_ffff; }
    a as u128 * b as u128
}

/// An integer type at its size.
pub fn x_isp_any(cx: &Cx, t: Ty) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> (prim(*cx.m, t) matches Some(it) && isp(*cx.m, t, it)),
{
    match x_prim(cx, t) { Some(u) => x_is(cx, t, x_pbytes(&u)), None => false }
}

pub fn x_off_at(os: &Vec<MachineSize>, i: usize) -> (r: Option<usize>)
    ensures onat(r) == off_at(os@, i as nat),
{
    if i < os.len() && os[i].num_bits % 8 == 0 { Some(os[i].num_bits / 8) } else { None }
}

/// `n` bytes at offset `i` of `os` end by `k`.
pub fn x_room(os: &Vec<MachineSize>, i: usize, n: usize, k: usize) -> (r: bool)
    ensures r ==> (off_at(os@, i as nat) matches Some(o) && o + n <= k),
{
    match x_off_at(os, i) { Some(o) => o <= k && n <= k - o, None => false }
}

pub fn x_offs_of(f: &FieldsShape) -> (r: Option<&Vec<MachineSize>>)
    ensures match r { Some(o) => offs_of(*f) == Some(o@), None => offs_of(*f) is None },
{
    match f { FieldsShape::Arbitrary { offsets } => Some(offsets), _ => None }
}

pub fn x_fld_tys<'a>(cx: &Cx<'a>, t: Ty, k: usize) -> (r: Option<&'a Vec<Ty>>)
    requires cx_ok(*cx),
    ensures match r { Some(ts) => fld_tys(*cx.m, t, k as nat) == Some(ts@), None => fld_tys(*cx.m, t, k as nat) is None },
{
    match t_rigid(cx.m, cx.tb, t) {
        Some(RigidTy::Tuple(ts)) => if k == 0 { Some(ts) } else { None },
        Some(RigidTy::Closure(_, g)) => if k != 0 || g.0.len() == 0 { None } else {
            match &g.0[g.0.len() - 1] { GenericArgKind::Type(u) => match t_rigid(cx.m, cx.tb, *u) { Some(RigidTy::Tuple(ts)) => Some(ts), _ => None }, _ => None }
        },
        Some(RigidTy::Adt(_, _)) => match t_adt_row(cx.m, cx.tb, t) { Some(a) => if k < a.variants.len() { Some(&a.variants[k].fields) } else { None }, None => None },
        _ => None,
    }
}

pub fn x_var_offs(l: &LayoutShape, k: usize) -> (r: Option<&Vec<MachineSize>>)
    ensures match r { Some(o) => var_offs(*l, k as nat) == Some(o@), None => var_offs(*l, k as nat) is None },
{
    match &l.variants {
        VariantsShape::Single { index } => if *index == k { x_offs_of(&l.fields) } else { None },
        VariantsShape::Multiple { variants, .. } => if k < variants.len() { Some(&variants[k].offsets) } else { None },
        _ => None,
    }
}

pub fn x_absent(l: &LayoutShape, k: usize) -> (r: bool) ensures r == absent(*l, k as nat) {
    match &l.variants { VariantsShape::Single { index } => *index != k, VariantsShape::Empty => true, _ => false }
}

pub fn x_tag(l: &LayoutShape) -> (r: Option<&TagEncoding>)
    ensures r matches Some(e) ==> (tag_at(*l) matches Some((_, _, c)) && c == *e),
{
    match &l.variants {
        VariantsShape::Multiple { tag, tag_encoding, tag_field, .. } => match (tag, x_offs_of(&l.fields)) {
            (Scalar::Initialized { value, valid_range: _ }, Some(o)) => if x_off_at(o, *tag_field).is_some() && matches!(value, Primitive::Int { .. } | Primitive::Pointer(_)) { Some(tag_encoding) } else { None },
            _ => None,
        },
        _ => None,
    }
}

pub fn x_act_st(cx: &Cx, t: Ty) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> act_st(*cx.m, t),
{
    match (t_adt_row(cx.m, cx.tb, t), t_layout(cx.m, cx.tb, t)) {
        (Some(row), Some(l)) => match &l.variants {
            VariantsShape::Multiple { .. } => match x_tag(l) {
                Some(TagEncoding::Direct) => {
                    for k in 0..row.variants.len()
                        invariant forall|i: int| 0 <= i < k ==> (#[trigger] row.variants@[i]).discr is Some,
                    {
                        if row.variants[k].discr.is_none() { return false; }
                    }
                    true
                },
                Some(TagEncoding::Niche { .. }) => true,
                _ => false,
            },
            VariantsShape::Unknown(_) => false,
            _ => true,
        },
        _ => false,
    }
}

pub fn x_fits(cx: &Cx, ts: &Vec<Ty>, os: &Vec<MachineSize>, n: usize) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> fits(*cx.m, ts@, os@, n as nat),
{
    if os.len() != ts.len() { return false; }
    for i in 0..ts.len()
        invariant cx_ok(*cx), os@.len() == ts@.len(), forall|k: int| 0 <= k < i ==> fit(*cx.m, #[trigger] ts@[k], os@, k as nat, n as nat),
    {
        match x_sz(cx, ts[i]) { Some(z) => if !x_room(os, i, z, n) { return false; }, None => { return false; } }
    }
    true
}

pub fn x_below(w: &Wit, ts: &Vec<Ty>, r: usize) -> (b: bool) ensures b ==> below(*w, ts@, r as nat) {
    for i in 0..ts.len()
        invariant forall|k: int| 0 <= k < i ==> 0 < rank(*w, #[trigger] ts@[k]) < r,
    {
        let d = x_rank(w, ts[i]);
        if d == 0 || d >= r { return false; }
    }
    true
}

pub fn x_scalar_range(l: &LayoutShape) -> (r: bool) ensures r ==> scalar_range(*l) is Ok {
    let s = match x_jget(&l.abi, b"Scalar") {
        Some(s) => s,
        None => match x_jget(&l.abi, b"ScalarPair") { Some(Json::Arr(v)) => if v.len() == 2 { &v[0] } else { return false; }, _ => { return false; } },
    };
    match x_jget(s, b"Initialized") {
        Some(i) => match x_jget(i, b"valid_range") {
            Some(r) => matches!((x_jget(r, b"start"), x_jget(r, b"end")), (Some(Json::Num(false, _)), Some(Json::Num(false, _)))),
            None => false,
        },
        None => x_jget(s, b"Union").is_some(),
    }
}

/// `t` can be ranked `r`, given the ranks of what it holds.
pub fn x_norm(cx: &Cx, t: Ty, r: usize) -> (b: bool)
    requires cx_ok(*cx),
    ensures b && rank(*cx.w, t) == r ==> norm_st(*cx.m, *cx.w, t),
{
    let (m, w) = (cx.m, cx.w);
    let (n, y, l) = match (x_sz(cx, t), t_rigid(m, cx.tb, t), t_layout(m, cx.tb, t)) { (Some(n), Some(y), Some(l)) => (n, y, l), _ => { return false; } };
    if let Some(it) = x_prim(cx, t) { return n == x_pbytes(&it); }
    match y {
        RigidTy::Ref(_, p, _) => x_wide(cx, t).is_some() && match (t_rigid(m, cx.tb, *p), t_layout(m, cx.tb, *p)) {
            (Some(RigidTy::Dynamic(_, _)), _) => true,
            (Some(_), Some(q)) => q.abi_align != 0,
            _ => false,
        },
        RigidTy::RawPtr(_, _) => x_wide(cx, t).is_some(),
        RigidTy::FnPtr(_) => n == 8,
        RigidTy::FnDef(_, _) => n == 0,
        RigidTy::Never => true,
        RigidTy::Pat(base, _) => { let d = x_rank(w, *base); x_is(cx, *base, n) && 0 < d && d < r && x_scalar_range(l) },
        RigidTy::Array(_, _) => match (x_elem(cx, t), x_arr_len(cx, t)) {
            (Some((e, z)), Some(c)) => { let d = x_rank(w, e); c == 0 || (x_is(cx, e, z) && 0 < d && d < r && x_mul(c, z) <= n as u128) },
            _ => false,
        },
        RigidTy::Tuple(_) | RigidTy::Closure(_, _) => match (x_fld_tys(cx, t, 0), x_offs_of(&l.fields)) {
            (Some(ts), Some(os)) => x_fits(cx, ts, os, n) && x_below(w, ts, r),
            _ => false,
        },
        RigidTy::Adt(_, _) => match t_adt_row(m, cx.tb, t) {
            Some(row) => {
                if matches!(row.kind, AdtKind::Union) { return true; }
                if !x_act_st(cx, t) { return false; }
                for k in 0..row.variants.len()
                    invariant cx_ok(*cx), *m == *cx.m, *w == *cx.w, layout(*m, t) == Some(*l),
                        rank(*w, t) == r ==> forall|i: nat| i < k ==> #[trigger] var_st(*m, *w, t, *l, i, n as nat, rank(*w, t)),
                {
                    if !x_absent(l, k) {
                        match (x_fld_tys(cx, t, k), x_var_offs(l, k)) { (Some(ts), Some(os)) => if !x_fits(cx, ts, os, n) || !x_below(w, ts, r) { return false; }, _ => { return false; } }
                    }
                    assert(rank(*w, t) == r ==> var_st(*m, *w, t, *l, k as nat, n as nat, rank(*w, t)));
                }
                true
            },
            None => false,
        },
        _ => false,
    }
}

pub fn x_dsz(cx: &Cx, t: Ty, meta: bool, fuel: usize) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> dsz_st(*cx.m, t, meta, fuel as nat),
    decreases fuel,
{
    if !meta { return x_szal(cx, t).is_some(); }
    if fuel == 0 { return false; }
    match (t_rigid(cx.m, cx.tb, t), t_layout(cx.m, cx.tb, t)) {
        (Some(r), Some(l)) => l.abi_align != 0 && match r {
            RigidTy::Dynamic(_, _) => true,
            RigidTy::Slice(_) | RigidTy::Str => x_stride(cx, t).is_some(),
            RigidTy::Tuple(_) | RigidTy::Adt(_, _) => match (x_fld_tys(cx, t, 0), x_offs_of(&l.fields)) {
                (Some(ts), Some(os)) => ts.len() > 0 && os.len() == ts.len() && x_off_at(os, os.len() - 1).is_some() && x_dsz(cx, ts[ts.len() - 1], true, fuel - 1),
                _ => false,
            },
            _ => false,
        },
        _ => false,
    }
}

// ------------------------------------------------------------------ global memory

pub fn x_fn_alloc(j: &Json) -> (r: Option<InstanceDef>) ensures r == fn_alloc(*j) {
    match x_jget(j, b"def") { Some(Json::Num(false, d)) => if *d <= usize::MAX as u128 { Some(*d as usize) } else { None }, _ => None }
}

pub fn x_row_st(cx: &Cx, id: AllocId) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> row_st(*cx.m, *cx.w, id),
{
    match ix_allocs(cx.m, cx.tb, id) {
        Some(k) => match &cx.m.allocs[k].alloc {
            GlobalAlloc::Memory(_) => x_on(&cx.w.ga, k),
            GlobalAlloc::Function(j) => match x_fn_alloc(j) { Some(i) => x_on(&cx.w.fp, i), None => false },
            GlobalAlloc::VTable(_, _) => k < cx.m.allocs.len() - 1 && matches!(cx.m.allocs[k + 1].alloc, GlobalAlloc::Memory(_)) && x_on(&cx.w.ga, k + 1),
            _ => false,
        },
        None => false,
    }
}

/// The `n` bytes at `off` have a value.
pub fn x_le(a: &Allocation, off: usize, n: usize) -> (r: bool)
    ensures r ==> le(*a, off as nat, n as nat) is Some,
    decreases n,
{
    n == 0 || (off < a.bytes.len() && a.bytes[off].is_some() && x_le(a, off + 1, n - 1))
}

pub fn x_alloc_st(cx: &Cx, a: &Allocation) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> alloc_st(*cx.m, *cx.w, *a),
{
    let ps = &a.provenance.ptrs;
    for k in 0..ps.len()
        invariant cx_ok(*cx), ps@ == a.provenance.ptrs@, forall|i: int| 0 <= i < k ==> prov_st(*cx.m, *cx.w, *a, #[trigger] ps@[i]),
            forall|i: int, j: int| 0 <= i < j < k ==> (#[trigger] ps@[i]).0 + 8 <= (#[trigger] ps@[j]).0,
    {
        if k > 0 && (ps[k].0 < 8 || ps[k - 1].0 > ps[k].0 - 8) { return false; }
        if !x_row_st(cx, ps[k].1) || !x_le(a, ps[k].0, 8) { return false; }
        assert(prov_st(*cx.m, *cx.w, *a, ps@[k as int]));
    }
    true
}

// ------------------------------------------------------------------ places

/// `SP`.
#[derive(Clone, Copy)]
pub struct XP { pub ty: Ty, pub meta: bool, pub var: Option<usize> }

pub open spec fn sp(q: XP) -> SP { SP { ty: q.ty, meta: q.meta, var: onat(q.var) } }

pub fn x_thin(cx: &Cx, q: &XP) -> (r: bool)
    requires cx_ok(*cx),
    ensures r == thin_st(*cx.m, sp(*q)),
{
    q.meta || x_szal(cx, q.ty).is_some()
}

pub fn x_len_st(cx: &Cx, q: &XP) -> (r: Option<Ty>)
    requires cx_ok(*cx),
    ensures r matches Some(e) ==> len_st(*cx.m, sp(*q)) && elem(*cx.m, q.ty)->Some_0.0 == e,
{
    if !x_thin(cx, q) { return None; }
    match x_elem(cx, q.ty) { Some((e, _)) => if q.meta || x_arr_len(cx, q.ty).is_some() { Some(e) } else { None }, None => None }
}

pub fn x_is_enum(cx: &Cx, t: Ty) -> (r: bool)
    requires cx_ok(*cx),
    ensures r == is_enum(*cx.m, t),
{
    matches!(t_rigid(cx.m, cx.tb, t), Some(RigidTy::Adt(_, _))) && match t_adt_row(cx.m, cx.tb, t) { Some(a) => matches!(a.kind, AdtKind::Enum), None => false }
}

/// `Some(true)`: a union; `Some(false)`: a type whose fields are reached without a variant.
pub fn x_plain(cx: &Cx, t: Ty) -> (r: Option<bool>)
    requires cx_ok(*cx),
    ensures (r == Some(true)) == is_union(*cx.m, t), (r == Some(false)) == one_var(*cx.m, t),
{
    match t_rigid(cx.m, cx.tb, t) {
        Some(RigidTy::Adt(_, _)) => match t_adt_row(cx.m, cx.tb, t) { Some(a) => match a.kind { AdtKind::Union => Some(true), AdtKind::Struct => Some(false), _ => None }, None => None },
        Some(_) => Some(false),
        None => None,
    }
}

pub fn x_fld_off(cx: &Cx, l: &LayoutShape, q: &XP, i: usize) -> (r: bool)
    requires cx_ok(*cx),
    ensures r == (fld_off(*cx.m, *l, sp(*q), i as nat) is Some),
{
    match q.var {
        Some(k) => match x_var_offs(l, k) { Some(os) => x_off_at(os, i).is_some(), None => false },
        None => match &l.fields {
            FieldsShape::Union(_) => matches!(x_plain(cx, q.ty), Some(true)),
            FieldsShape::Arbitrary { .. } => matches!(x_plain(cx, q.ty), Some(false)) && matches!(l.variants, VariantsShape::Single { .. }) && match x_var_offs(l, 0) { Some(os) => x_off_at(os, i).is_some(), None => false },
            _ => false,
        },
    }
}

pub fn x_fld_st(cx: &Cx, q: &XP, i: usize, ft: Ty) -> (r: Result<XP, Why>)
    requires cx_ok(*cx),
    ensures r matches Ok(p) ==> fld_st(*cx.m, sp(*q), i as nat, ft) == Some(sp(p)),
{
    match (t_layout(cx.m, cx.tb, q.ty), t_layout(cx.m, cx.tb, ft)) {
        (Some(l), Some(fl)) => {
            let u = x_unsz(fl);
            let out = XP { ty: ft, meta: q.meta && u, var: None };
            if let Some(k) = q.var { if x_absent(l, k) { return Ok(out); } }
            if !x_fld_off(cx, l, q, i) || !x_thin(cx, q) || fl.abi_align > l.abi_align { return Err(Why::Field(q.ty)); }
            match x_fld_tys(cx, q.ty, match q.var { Some(k) => k, None => 0 }) { Some(ts) => if i >= ts.len() || ts[i] != ft { return Err(Why::Field(q.ty)); }, None => { return Err(Why::Field(q.ty)); } }
            if u && !(q.meta && x_dsz(cx, ft, true, cx.tf)) { return Err(Why::Tail(q.ty)); }
            Ok(out)
        },
        _ => Err(Why::Local(ft)),
    }
}

pub fn x_proj(cx: &Cx, b: &Body, q: &XP, pe: &ProjectionElem) -> (r: Result<XP, Why>)
    requires cx_ok(*cx),
    ensures r matches Ok(p) ==> proj_st(*cx.m, *cx.w, *b, sp(*q), *pe) == Some(sp(p)),
{
    match pe {
        ProjectionElem::Deref => match (x_pointee(cx, q.ty), x_wide(cx, q.ty)) {
            (Some(p), Some(d)) => if x_rank(cx.w, q.ty) > 0 { Ok(XP { ty: p, meta: d, var: None }) } else { Err(Why::Value(q.ty)) },
            _ => Err(Why::Deref(q.ty)),
        },
        ProjectionElem::Field(i, ft) => x_fld_st(cx, q, *i, *ft),
        ProjectionElem::Index(x) => if *x < b.locals.len() && matches!(x_prim(cx, b.locals[*x].ty), Some(CTy::Usize)) && x_rank(cx.w, b.locals[*x].ty) > 0 {
            match x_len_st(cx, q) { Some(e) => Ok(XP { ty: e, meta: false, var: None }), None => Err(Why::Index(q.ty)) }
        } else { Err(Why::Index(q.ty)) },
        ProjectionElem::ConstantIndex { .. } => match x_len_st(cx, q) { Some(e) => Ok(XP { ty: e, meta: false, var: None }), None => Err(Why::Index(q.ty)) },
        ProjectionElem::Subslice { .. } => if q.meta && x_elem(cx, q.ty).is_some() { Ok(*q) } else { Err(Why::Subslice(q.ty)) },
        ProjectionElem::Downcast(k) => if q.var.is_none() && x_is_enum(cx, q.ty) && x_act_st(cx, q.ty) && x_szal(cx, q.ty).is_some() { Ok(XP { ty: q.ty, meta: q.meta, var: Some(*k) }) } else { Err(Why::Downcast(q.ty)) },
        _ => Err(Why::Proj),
    }
}

pub fn x_place(cx: &Cx, b: &Body, p: &Place) -> (r: Result<XP, Why>)
    requires cx_ok(*cx),
    ensures r matches Ok(q) ==> place_st(*cx.m, *cx.w, *b, *p) == Some(sp(q)),
{
    if p.local >= b.locals.len() { return Err(Why::Proj); }
    let mut q = XP { ty: b.locals[p.local].ty, meta: false, var: None };
    let ghost q0 = sp(q);
    for i in 0..p.projection.len()
        invariant cx_ok(*cx), projs_st(*cx.m, *cx.w, *b, q0, p.projection@, i as nat) == Some(sp(q)),
    {
        q = x_proj(cx, b, &q, &p.projection[i])?;
    }
    if q.var.is_none() { Ok(q) } else { Err(Why::Proj) }
}

// ------------------------------------------------------------------ operands

pub fn x_ub_checks(j: &Json) -> (r: bool) ensures r == ub_checks(*j) { match j { Json::Str(s) => bytes_eq(s.as_slice(), b"UbChecks"), _ => false } }

pub fn x_oper(cx: &Cx, b: &Body, x: &Operand) -> (r: Result<Ty, Why>)
    requires cx_ok(*cx),
    ensures r matches Ok(t) ==> oper_st(*cx.m, *cx.w, *b, *x) == Some(t),
{
    match x {
        Operand::Copy(p) | Operand::Move(p) => { let q = x_place(cx, b, p)?; if x_rank(cx.w, q.ty) > 0 { Ok(q.ty) } else { Err(Why::Value(q.ty)) } },
        Operand::Constant(c) => {
            let t = c.const_.ty;
            match &c.const_.kind {
                ConstantKind::Allocated(a) => if !x_alloc_st(cx, a) { Err(Why::Global(t)) } else if x_rank(cx.w, t) > 0 && x_is(cx, t, a.bytes.len()) { Ok(t) } else { Err(Why::Const(t)) },
                ConstantKind::ZeroSized => if x_is(cx, t, 0) { Ok(t) } else { Err(Why::Const(t)) },
                _ => Err(Why::Const(t)),
            }
        },
        Operand::RuntimeChecks(j) => match cx.bt { Some(t) => if x_ub_checks(j) && x_is(cx, t, 1) { Ok(t) } else { Err(Why::Checks) }, None => Err(Why::Checks) },
        _ => Err(Why::Oper),
    }
}

pub fn x_opers(cx: &Cx, b: &Body, xs: &Vec<Operand>) -> (r: Result<Vec<Ty>, Why>)
    requires cx_ok(*cx),
    ensures r matches Ok(ts) ==> opers_st(*cx.m, *cx.w, *b, xs@, xs@.len()) == Some(ts@) && ts@.len() == xs@.len(),
{
    let mut ts: Vec<Ty> = Vec::new();
    assert(ts@ =~= seq![]);
    for i in 0..xs.len()
        invariant cx_ok(*cx), opers_st(*cx.m, *cx.w, *b, xs@, i as nat) == Some(ts@), ts@.len() == i,
    {
        let t = x_oper(cx, b, &xs[i])?;
        ts.push(t);
    }
    Ok(ts)
}

// ------------------------------------------------------------------ rvalues

/// 0: a relation; 1: arithmetic; 2: `Cmp`; 3: none of these.
pub fn x_op_kind(op: &BinOp) -> (r: u8)
    ensures r == 0 ==> (core_bin(*op) matches Some(c) && rel(c)), r == 1 ==> (core_bin(*op) matches Some(c) && !rel(c)), r == 2 ==> core_bin(*op) is None && op is Cmp,
{
    match op {
        BinOp::Eq | BinOp::Lt | BinOp::Le | BinOp::Ne | BinOp::Ge | BinOp::Gt => 0,
        BinOp::Cmp => 2,
        BinOp::Offset | BinOp::Unknown(_) => 3,
        _ => 1,
    }
}

pub fn x_bin(cx: &Cx, op: &BinOp, x: Ty, y: Ty, dt: Ty) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> bin_st(*cx.m, *op, x, y, dt),
{
    if matches!(op, BinOp::Offset) {
        return x == dt && match t_rigid(cx.m, cx.tb, x) { Some(RigidTy::RawPtr(q, _)) => x_szal(cx, *q).is_some(), _ => false }
            && matches!(x_wide(cx, x), Some(false)) && matches!(x_prim(cx, y), Some(CTy::Usize | CTy::Isize));
    }
    if !x_cmp_prim(cx, x) || !x_cmp_prim(cx, y) { return false; }
    match x_op_kind(op) {
        0 => x_isp(cx, dt, &CTy::Bool),
        1 => x_prim(cx, y).is_some() && match x_prim(cx, x) { Some(it) => x_isp(cx, dt, &it), None => false },
        2 => x_is(cx, dt, 1),
        _ => false,
    }
}

pub fn x_checked(cx: &Cx, op: &BinOp, x: Ty, y: Ty, dt: Ty) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> checked_st(*cx.m, *op, x, y, dt),
{
    match (x_prim(cx, x), x_sz(cx, dt), t_layout(cx.m, cx.tb, dt), t_rigid(cx.m, cx.tb, dt)) {
        (Some(it), Some(n), Some(l), Some(RigidTy::Tuple(ts))) => x_cmp_prim(cx, y) && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
            && ts.len() == 2 && ts[0] == x && matches!(x_prim(cx, ts[1]), Some(CTy::Bool)) && x_szal(cx, ts[1]).is_some()
            && match x_offs_of(&l.fields) { Some(os) => os.len() == 2 && x_room(os, 0, x_pbytes(&it), n) && x_room(os, 1, 1, n), None => false },
        _ => false,
    }
}

pub fn x_un(cx: &Cx, op: &UnOp, x: Ty, dt: Ty) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> un_st(*cx.m, *op, x, dt),
{
    match op {
        UnOp::Not => match x_prim(cx, x) { Some(it) => x_isp(cx, dt, &it), None => false },
        UnOp::Neg => match x_prim(cx, x) { Some(it) => x_isp(cx, dt, &it) && matches!(it, CTy::I8 | CTy::I16 | CTy::I32 | CTy::I64 | CTy::I128 | CTy::Isize), None => false },
        UnOp::PtrMetadata => (match x_pointee(cx, x) {
            Some(p) => !matches!(t_rigid(cx.m, cx.tb, p), Some(RigidTy::Slice(_) | RigidTy::Str)) || (x_is(cx, x, 16) && matches!(x_prim(cx, dt), Some(CTy::Usize))),
            None => false,
        }) && ((x_is(cx, x, 16) && x_is(cx, dt, 8)) || (x_is(cx, x, 8) && x_is(cx, dt, 0))),
        UnOp::Unknown(_) => false,
    }
}

/// Not a type of size 0 (`inner_ptr`'s field).
pub open spec fn nz(m: MirCrate, f: Ty) -> bool { !(szal(m, f) matches Some((n, _)) && n == 0) }

pub fn x_inner(cx: &Cx, t: Ty, fuel: usize) -> (r: Option<Ty>)
    requires cx_ok(*cx),
    ensures r matches Some(p) ==> inner_ptr(*cx.m, t, fuel as nat) == Some(p),
    decreases fuel,
{
    if fuel == 0 { return None; }
    match t_rigid(cx.m, cx.tb, t) {
        Some(RigidTy::Pat(b, _)) => x_inner(cx, *b, fuel - 1),
        Some(RigidTy::Adt(_, _)) => {
            let a = t_adt_row(cx.m, cx.tb, t)?;
            if !matches!(a.kind, AdtKind::Struct) || a.variants.len() != 1 { return None; }
            let fs = &a.variants[0].fields;
            let ghost p = |f: Ty| !(szal(*cx.m, f) matches Some((n, _)) && n == 0);
            for i in 0..fs.len()
                invariant cx_ok(*cx), fuel > 0, p == (|f: Ty| !(szal(*cx.m, f) matches Some((n, _)) && n == 0)), forall|k: int| 0 <= k < i ==> !p(#[trigger] fs@[k]),
                    rigid(*cx.m, t) matches Some(r) && r is Adt, adt_row(*cx.m, t) == Some(*a), a.kind is Struct, a.variants@.len() == 1, fs@ == a.variants@[0].fields@,
            {
                if !x_is(cx, fs[i], 0) {
                    proof {
                        assert(p(fs@[i as int]));
                        lemma_find(fs@, p, i as nat);
                        assert(find(a.variants@[0].fields@, |f: Ty| !(szal(*cx.m, f) matches Some((n, _)) && n == 0)) == Some(i as nat));
                    }
                    return x_inner(cx, fs[i], fuel - 1);
                }
            }
            None
        },
        _ => x_pointee(cx, t),
    }
}

fn is_num(j: &Json, n: usize) -> (r: bool) ensures r == (*j == Json::Num(false, n as u128)) { match j { Json::Num(false, k) => *k == n as u128, _ => false } }

pub fn x_vtable_for(cx: &Cx, c: Ty, d: Ty) -> (r: Option<usize>)
    ensures r matches Some(k) ==> vtable_for(*cx.m, c, d) == Some(k as nat) && k < cx.m.allocs@.len(),
{
    let al = &cx.m.allocs;
    let ghost p = |r: AllocRow| r.alloc matches GlobalAlloc::VTable(t, u) && t == Json::Num(false, c as u128) && u == Json::Num(false, d as u128);
    for i in 0..al.len()
        invariant *al == cx.m.allocs, p == (|r: AllocRow| r.alloc matches GlobalAlloc::VTable(t, u) && t == Json::Num(false, c as u128) && u == Json::Num(false, d as u128)),
            forall|k: int| 0 <= k < i ==> !p(#[trigger] al@[k]),
    {
        if let GlobalAlloc::VTable(t, u) = &al[i].alloc {
            if is_num(t, c) && is_num(u, d) {
                proof { assert(p(al@[i as int])); lemma_find(al@, p, i as nat); }
                return Some(i);
            }
        }
    }
    None
}

pub fn x_unsize(cx: &Cx, p: Ty, q: Ty) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> unsize_st(*cx.m, *cx.w, p, q),
{
    match t_rigid(cx.m, cx.tb, q) {
        Some(RigidTy::Slice(_)) => x_arr_len(cx, p).is_some() && match (x_elem(cx, p), x_elem(cx, q)) { (Some((e, z)), Some((f, y))) => e == f && z == y, _ => false },
        Some(RigidTy::Dynamic(_, _)) => match x_vtable_for(cx, p, q) { Some(k) => x_row_st(cx, cx.m.allocs[k].id), None => false },
        _ => false,
    }
}

pub fn x_reified(cx: &Cx, t: Ty) -> (r: Option<InstanceDef>)
    requires cx_ok(*cx),
    ensures r == reified(*cx.m, t),
{
    match ix_calls(cx.m, cx.tb, t) { Some(k) => cx.m.calls[k].resolved, None => None }
}

pub fn x_cast(cx: &Cx, ck: &CastKind, x: Ty, to: Ty) -> (r: Result<(), Why>)
    requires cx_ok(*cx),
    ensures r is Ok ==> cast_st(*cx.m, *cx.w, *ck, x, to),
{
    let (ok, why) = match ck {
        CastKind::IntToInt => (x_prim(cx, x).is_some() && x_isp_any(cx, to), Why::IntCast(x)),
        CastKind::PtrToPtr => (x_pointee(cx, x).is_some() && x_pointee(cx, to).is_some() && x_psz(cx, to) && (x_eqsz(cx, x, to) || x_is(cx, x, 16)), Why::PtrCast(x)),
        CastKind::FnPtrToPtr => (x_is(cx, x, 8) && x_is(cx, to, 8), Why::PtrCast(x)),
        CastKind::PointerExposeAddress => (x_is(cx, x, 8) && (x_pointee(cx, x).is_some() || matches!(t_rigid(cx.m, cx.tb, x), Some(RigidTy::FnPtr(_)))) && x_isp_any(cx, to), Why::PtrCast(x)),
        CastKind::PointerWithExposedProvenance => (matches!(x_prim(cx, x), Some(CTy::Usize)) && x_is(cx, to, 8), Why::PtrCast(to)),
        CastKind::Transmute => (x_eqsz(cx, x, to) && x_rank(cx.w, to) > 0, Why::Transmute(to)),
        CastKind::Subtype => (x_eqsz(cx, x, to), Why::Cast(to)),
        CastKind::PointerCoercion(pc) => match pc {
            PointerCoercion::MutToConstPointer | PointerCoercion::ArrayToPointer | PointerCoercion::UnsafeFnPointer => (x_eqsz(cx, x, to), Why::PtrCast(to)),
            PointerCoercion::ReifyFnPointer(_) | PointerCoercion::ClosureFnPointer(_) => (x_is(cx, to, 8) && match x_reified(cx, x) { Some(i) => x_on(&cx.w.fp, i), None => false }, Why::Reify(x)),
            PointerCoercion::Unsize => (x_is(cx, x, 8) && x_is(cx, to, 16) && match (x_inner(cx, x, cx.tf), x_inner(cx, to, cx.tf)) { (Some(p), Some(q)) => x_unsize(cx, p, q), _ => false },
                Why::Unsize(x, to)),
            PointerCoercion::Unknown(_) => (false, Why::Cast(to)),
        },
        _ => (false, Why::Cast(to)),
    };
    if ok { Ok(()) } else { Err(why) }
}

pub fn x_same_tys(a: &Vec<Ty>, b: &Vec<Ty>) -> (r: bool) ensures r ==> a@ == b@ {
    if a.len() != b.len() { return false; }
    for i in 0..a.len()
        invariant a@.len() == b@.len(), forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
    {
        if a[i] != b[i] { return false; }
    }
    assert(a@ =~= b@);
    true
}

pub fn x_agg_of(cx: &Cx, ak: &AggregateKind, dt: Ty) -> (r: bool)
    requires cx_ok(*cx),
    ensures r == agg_of(*cx.m, *ak, dt),
{
    match t_rigid(cx.m, cx.tb, dt) {
        Some(RigidTy::Tuple(_)) => matches!(ak, AggregateKind::Tuple),
        Some(RigidTy::Closure(_, _)) => matches!(ak, AggregateKind::Closure(_, _)),
        Some(RigidTy::Adt(_, _)) => matches!(ak, AggregateKind::Adt(_, _, _, _, _)) && !matches!(x_plain(cx, dt), Some(true)),
        _ => false,
    }
}

pub fn x_agg(cx: &Cx, ak: &AggregateKind, ts: &Vec<Ty>, dt: Ty) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> agg_st(*cx.m, *ak, ts@, dt),
{
    let (n, l) = match (x_sz(cx, dt), t_layout(cx.m, cx.tb, dt)) { (Some(n), Some(l)) => (n, l), _ => { return false; } };
    match ak {
        AggregateKind::Array(_) => match (x_elem(cx, dt), x_arr_len(cx, dt)) {
            (Some((x, z)), Some(c)) => {
                if c as u128 != ts.len() as u128 { return false; }
                for i in 0..ts.len()
                    invariant forall|k: int| 0 <= k < i ==> #[trigger] ts@[k] == x,
                {
                    if ts[i] != x { return false; }
                }
                ts.len() == 0 || (x_is(cx, x, z) && x_mul(ts.len() as u64, z) <= n as u128)
            },
            _ => false,
        },
        AggregateKind::Tuple | AggregateKind::Closure(_, _) => match (x_offs_of(&l.fields), x_fld_tys(cx, dt, 0)) {
            (Some(os), Some(fs)) => x_fits(cx, ts, os, n) && x_same_tys(fs, ts) && x_agg_of(cx, ak, dt),
            _ => false,
        },
        AggregateKind::Adt(_, k, _, _, act) => match act {
            Some(i) => ts.len() == 1 && (match x_sz(cx, ts[0]) { Some(z) => z <= n, None => false }) && match x_fld_tys(cx, dt, 0) { Some(fs) => *i < fs.len() && fs[*i] == ts[0], None => false },
            None => x_absent(l, *k) || match (x_var_offs(l, *k), x_fld_tys(cx, dt, *k)) {
                (Some(os), Some(fs)) => x_fits(cx, ts, os, n) && x_same_tys(fs, ts) && x_agg_of(cx, ak, dt) && x_act_st(cx, dt),
                _ => false,
            },
        },
        AggregateKind::RawPtr(_, _) => ts.len() == 2 && x_is(cx, ts[0], 8) && match x_sz(cx, ts[1]) { Some(z) => n >= 8 && z == n - 8, None => false },
        _ => false,
    }
}

pub fn x_addr(cx: &Cx, q: &XP, dt: Ty) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> addr_st(*cx.m, sp(*q), dt),
{
    (match x_pointee(cx, dt) { Some(p) => p == q.ty, None => false }) && x_is(cx, dt, if q.meta { 16 } else { 8 })
}

pub fn x_ref(cx: &Cx, q: &XP, shared: bool, dt: Ty) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> ref_st(*cx.m, sp(*q), shared, dt),
{
    x_addr(cx, q, dt) && x_dsz(cx, q.ty, q.meta, cx.tf) && match t_rigid(cx.m, cx.tb, dt) { Some(RigidTy::Ref(_, _, mu)) => if shared { matches!(mu, Mutability::Not) } else { matches!(mu, Mutability::Mut) }, _ => false }
}

/// `d` fits in `n` bytes.
fn x_fit(d: u128, n: usize) -> (r: bool)
    ensures r ==> d < cap(n as nat),
{
    proof { lemma_cap(); }
    match n { 1 => d < 0x100, 2 => d < 0x1_0000, 4 => d < 0x1_0000_0000, 8 => d < 0x1_0000_0000_0000_0000, 16 => true, _ => false }
}

pub fn x_discr(cx: &Cx, t: Ty, dt: Ty) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> discr_st(*cx.m, t, dt),
{
    match (x_prim(cx, dt), t_adt_row(cx.m, cx.tb, t)) {
        (Some(it), Some(row)) => {
            if !x_isp(cx, dt, &it) || !matches!(t_rigid(cx.m, cx.tb, t), Some(RigidTy::Adt(_, _))) { return false; }
            if !matches!(row.kind, AdtKind::Enum) { return true; }
            if x_szal(cx, t).is_none() || !x_act_st(cx, t) { return false; }
            for k in 0..row.variants.len()
                invariant forall|i: int| 0 <= i < k ==> discr_fit(it, #[trigger] row.variants@[i]),
            {
                match row.variants[k].discr {
                    Some(d) => { if !x_fit(d, x_pbytes(&it)) { return false; } proof { lemma_enc(d as nat, pbytes(it), None); } },
                    None => { return false; },
                }
            }
            true
        },
        _ => false,
    }
}

pub fn x_repeat(cx: &Cx, x: Ty, k: &TyConst, dt: Ty) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> repeat_st(*cx.m, x, *k, dt),
{
    match (x_arr_len(cx, dt), x_elem(cx, dt), x_sz(cx, dt), t_const_usize(cx.m, cx.tb, k.id)) {
        (Some(c), Some((e, z)), Some(n), Some(u)) => x == e && x_is(cx, x, z) && n as u128 == x_mul(c, z) && u == c,
        _ => false,
    }
}

fn yes(ok: bool, w: Why) -> (r: Result<(), Why>) ensures r is Ok <==> ok { if ok { Ok(()) } else { Err(w) } }

pub fn x_rval(cx: &Cx, b: &Body, rv: &Rvalue, dt: Ty) -> (r: Result<(), Why>)
    requires cx_ok(*cx),
    ensures r is Ok ==> rval_st(*cx.m, *cx.w, *b, *rv, dt),
{
    match rv {
        Rvalue::Use(x, _) => match x {
            Operand::RuntimeChecks(j) => yes(x_ub_checks(j) && x_is(cx, dt, 1), Why::Checks),
            _ => { let t = x_oper(cx, b, x)?; yes(t == dt, Why::Use(dt)) },
        },
        Rvalue::BinaryOp(op, x, y) => { let t = x_oper(cx, b, x)?; let u = x_oper(cx, b, y)?; yes(x_bin(cx, op, t, u, dt), Why::Binary(t)) },
        Rvalue::CheckedBinaryOp(op, x, y) => { let t = x_oper(cx, b, x)?; let u = x_oper(cx, b, y)?; yes(x_checked(cx, op, t, u, dt), Why::Binary(t)) },
        Rvalue::UnaryOp(op, x) => { let t = x_oper(cx, b, x)?; yes(x_un(cx, op, t, dt), Why::Unary(t)) },
        Rvalue::Cast(ck, x, to) => { let t = x_oper(cx, b, x)?; if *to != dt { Err(Why::Cast(dt)) } else { x_cast(cx, ck, t, *to) } },
        Rvalue::Aggregate(ak, ops) => { let ts = x_opers(cx, b, ops)?; yes(x_agg(cx, ak, &ts, dt), Why::Aggregate(dt)) },
        Rvalue::Repeat(x, k) => { let t = x_oper(cx, b, x)?; yes(x_repeat(cx, t, k, dt), Why::Repeat(dt)) },
        Rvalue::Ref(_, bk, p) => {
            let q = x_place(cx, b, p)?;
            let sh = matches!(bk, BorrowKind::Shared);
            yes((sh || matches!(bk, BorrowKind::Mut { .. })) && x_ref(cx, &q, sh, dt), Why::Borrow(q.ty))
        },
        Rvalue::Reborrow(_, _, p) => { let q = x_place(cx, b, p)?; yes(x_ref(cx, &q, false, dt), Why::Borrow(q.ty)) },
        Rvalue::AddressOf(_, p) => { let q = x_place(cx, b, p)?; yes(x_addr(cx, &q, dt), Why::Address(q.ty)) },
        Rvalue::Len(p) => { let q = x_place(cx, b, p)?; yes(x_len_st(cx, &q).is_some() && x_isp(cx, dt, &CTy::Usize), Why::Len(q.ty)) },
        Rvalue::Discriminant(p) => { let q = x_place(cx, b, p)?; yes(x_discr(cx, q.ty, dt), Why::Discriminant(q.ty)) },
        Rvalue::CopyForDeref(p) => { let q = x_place(cx, b, p)?; if x_rank(cx.w, q.ty) == 0 { Err(Why::Value(q.ty)) } else { yes(q.ty == dt, Why::Use(dt)) } },
        Rvalue::ThreadLocalRef(_) => Err(Why::ThreadLocal),
        Rvalue::Unknown(_) => Err(Why::Rvalue),
    }
}

// ------------------------------------------------------------------ statements

pub fn x_stmt(cx: &Cx, b: &Body, s: &StatementKind) -> (r: Result<(), Why>)
    requires cx_ok(*cx),
    ensures r is Ok ==> stmt_st(*cx.m, *cx.w, *b, *s),
{
    match s {
        StatementKind::Assign(p, rv) => { let q = x_place(cx, b, p)?; if x_szal(cx, q.ty).is_none() { Err(Why::Local(q.ty)) } else if q.meta { Err(Why::Wide(q.ty)) } else { x_rval(cx, b, rv, q.ty) } },
        StatementKind::SetDiscriminant { place, variant_index } => {
            let q = x_place(cx, b, place)?;
            yes(!q.meta && x_szal(cx, q.ty).is_some() && x_act_st(cx, q.ty) && match t_adt_row(cx.m, cx.tb, q.ty) { Some(row) => *variant_index < row.variants.len(), None => false }, Why::SetDiscr(q.ty))
        },
        StatementKind::StorageLive(x) | StatementKind::StorageDead(x) => yes(*x < b.locals.len(), Why::Stmt),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) => { let _ = x_oper(cx, b, x)?; Ok(()) },
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => {
            let s = x_oper(cx, b, &c.src)?;
            let d = x_oper(cx, b, &c.dst)?;
            let _ = x_oper(cx, b, &c.count)?;
            yes(x_psz(cx, s) && x_psz(cx, d) && match x_pointee(cx, s) { Some(t) => x_szal(cx, t).is_some(), None => false }, Why::Copy(s))
        },
        StatementKind::FakeRead(_, _) | StatementKind::PlaceMention(_) | StatementKind::AscribeUserType { .. } | StatementKind::Coverage(_)
        | StatementKind::ConstEvalCounter | StatementKind::Nop => Ok(()),
        _ => Err(Why::Stmt),
    }
}

// ------------------------------------------------------------------ calls

pub fn x_intrinsic(p: &[u8]) -> (r: Option<Leaf>) ensures r == intrinsic(p@) {
    if bytes_eq(p, b"::intrinsics::typed_swap_nonoverlapping") { Some(Leaf::Swap) }
    else if bytes_eq(p, b"::intrinsics::size_of_val") { Some(Leaf::SizeOf) }
    else if bytes_eq(p, b"::intrinsics::align_of_val") { Some(Leaf::AlignOf) }
    else if bytes_eq(p, b"::intrinsics::assert_inhabited") { Some(Leaf::Inhabited) }
    else if bytes_eq(p, b"::intrinsics::assert_zero_valid") { Some(Leaf::ZeroValid) }
    else if bytes_eq(p, b"::intrinsics::write_bytes") { Some(Leaf::WriteBytes) }
    else if bytes_eq(p, b"::intrinsics::copy") { Some(Leaf::Copy) }
    else if bytes_eq(p, b"::intrinsics::ptr_offset_from_unsigned") { Some(Leaf::PtrDist) }
    else if bytes_eq(p, b"::intrinsics::arith_offset") { Some(Leaf::ArithOffset) }
    else if bytes_eq(p, b"::intrinsics::saturating_add") { Some(Leaf::SatAdd) }
    else if bytes_eq(p, b"::intrinsics::saturating_sub") { Some(Leaf::SatSub) }
    else if bytes_eq(p, b"::intrinsics::ctpop") { Some(Leaf::Ctpop) }
    else if bytes_eq(p, b"::intrinsics::cttz_nonzero") { Some(Leaf::Cttz) }
    else if bytes_eq(p, b"::intrinsics::ctlz") { Some(Leaf::Ctlz) }
    else if bytes_eq(p, b"::intrinsics::select_unpredictable") { Some(Leaf::Select) }
    else if bytes_eq(p, b"::intrinsics::bswap") { Some(Leaf::Bswap) }
    else if bytes_eq(p, b"::intrinsics::exact_div") { Some(Leaf::ExactDiv) }
    else if bytes_eq(p, b"::intrinsics::is_val_statically_known") { Some(Leaf::Known) }
    else if bytes_eq(p, b"::intrinsics::cold_path") || bytes_eq(p, b"::intrinsics::atomic_fence") { Some(Leaf::Nop) }
    else if bytes_eq(p, b"::intrinsics::raw_eq") { Some(Leaf::RawEq) }
    else if bytes_eq(p, b"::intrinsics::compare_bytes") { Some(Leaf::Cmp) }
    else if bytes_eq(p, b"::intrinsics::atomic_load") { Some(Leaf::Load) }
    else if bytes_eq(p, b"::intrinsics::atomic_store") { Some(Leaf::Store) }
    else if bytes_eq(p, b"::intrinsics::atomic_xchg") { Some(Leaf::Xchg) }
    else if bytes_eq(p, b"::intrinsics::atomic_cxchg") || bytes_eq(p, b"::intrinsics::atomic_cxchgweak") { Some(Leaf::Cxchg) }
    else if bytes_eq(p, b"::intrinsics::atomic_xsub") { Some(Leaf::Xsub) }
    else { None }
}

pub fn x_extern_leaf(k: &[u8]) -> (r: Option<Leaf>) ensures r == extern_leaf(k@) {
    if bytes_eq(k, b"alloc::alloc::__rust_alloc") { Some(Leaf::Alloc) }
    else if bytes_eq(k, b"alloc::alloc::__rust_alloc_zeroed") { Some(Leaf::AllocZ) }
    else if bytes_eq(k, b"alloc::alloc::__rust_realloc") { Some(Leaf::Realloc) }
    else if bytes_eq(k, b"alloc::alloc::__rust_dealloc") { Some(Leaf::Dealloc) }
    else if bytes_eq(k, b"alloc::alloc::__rust_no_alloc_shim_is_unstable_v2") || bytes_eq(k, b"core::core_arch::x86::sse2::pause") { Some(Leaf::Nop) }
    else if bytes_eq(k, b"os_static::glue::rt_sys6") { Some(Leaf::Syscall) }
    else if bytes_eq(k, b"os_static::glue::rt_exit") { Some(Leaf::Exit) }
    else { None }
}

pub fn x_leaf_of(x: &Inst) -> (r: Option<Leaf>) ensures r == leaf_of(*x) {
    match &x.kind {
        InstanceKind::Intrinsic => if bytes_eq(x.krate.as_slice(), b"core") { x_intrinsic(x.path.as_slice()) } else { None },
        InstanceKind::Item => if x.body.is_none() { x_extern_leaf(x.key.as_slice()) } else { None },
        _ => None,
    }
}

pub fn x_starts(s: &[u8], p: &[u8]) -> (r: bool) ensures r == starts(s@, p@) {
    if p.len() > s.len() { return false; }
    for i in 0..p.len()
        invariant p@.len() <= s@.len(), forall|k: int| 0 <= k < i ==> s@[k] == p@[k],
    {
        if s[i] != p[i] { proof { assert(s@.take(p@.len() as int)[i as int] != p@[i as int]); } return false; }
    }
    proof { assert(s@.take(p@.len() as int) =~= p@); }
    true
}

pub fn x_panics(x: &Inst) -> (r: bool) ensures r == panics(*x) {
    let (p, k) = (x.path.as_slice(), x.krate.as_slice());
    if bytes_eq(k, b"core") {
        if x_starts(p, b"::panicking::") || bytes_eq(p, b"::option::unwrap_failed") || bytes_eq(p, b"::option::expect_failed") || bytes_eq(p, b"::result::unwrap_failed")
            || bytes_eq(p, b"::slice::index::slice_index_fail") || bytes_eq(p, b"::str::slice_error_fail") || bytes_eq(p, b"::cell::panic_already_borrowed")
            || bytes_eq(p, b"::cell::panic_already_mutably_borrowed") || bytes_eq(p, b"::slice::copy_from_slice_impl::len_mismatch_fail") { return true; }
    }
    if bytes_eq(k, b"alloc") {
        if bytes_eq(p, b"::raw_vec::handle_error") || bytes_eq(p, b"::raw_vec::capacity_overflow") || bytes_eq(p, b"::alloc::handle_alloc_error") { return true; }
    }
    bytes_eq(k, b"std") && (x_starts(p, b"::panicking::") || bytes_eq(p, b"::process::abort"))
}

pub fn x_rust_call(x: &Inst) -> (r: bool) ensures r == rust_call(*x) {
    match &x.fn_sig { Some(s) => match &s.abi { Json::Str(a) => bytes_eq(a.as_slice(), b"RustCall"), _ => false }, None => false }
}

pub fn x_ty_arg(g: &GenericArgs) -> (r: Option<Ty>) ensures r == ty_arg_in(*g) {
    let ghost p = |x: GenericArgKind| x is Type;
    for i in 0..g.0.len()
        invariant p == (|x: GenericArgKind| x is Type), forall|k: int| 0 <= k < i ==> !p(#[trigger] g.0@[k]),
    {
        if let GenericArgKind::Type(t) = &g.0[i] { proof { assert(p(g.0@[i as int])); lemma_find(g.0@, p, i as nat); } return Some(*t); }
    }
    proof { lemma_find(g.0@, p, g.0@.len()); }
    None
}

fn x_nargs(l: &Leaf) -> (r: usize) ensures r as nat == nargs_of(*l) {
    match l {
        Leaf::Inhabited | Leaf::ZeroValid | Leaf::Nop => 0,
        Leaf::SizeOf | Leaf::AlignOf | Leaf::Ctpop | Leaf::Cttz | Leaf::Bswap | Leaf::Ctlz | Leaf::Known | Leaf::Load | Leaf::Exit => 1,
        Leaf::Swap | Leaf::PtrDist | Leaf::ArithOffset | Leaf::SatAdd | Leaf::SatSub | Leaf::ExactDiv | Leaf::RawEq | Leaf::Store | Leaf::Xchg | Leaf::Xsub
        | Leaf::Alloc | Leaf::AllocZ => 2,
        Leaf::WriteBytes | Leaf::Copy | Leaf::Cxchg | Leaf::Dealloc | Leaf::Select | Leaf::Cmp => 3,
        Leaf::Realloc => 4,
        Leaf::Syscall => 7,
    }
}

pub fn x_leaf(cx: &Cx, l: &Leaf, g: Option<Ty>, ts: &Vec<Ty>, dt: Ty) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> leaf_st(*cx.m, *cx.w, *l, g, ts@, dt),
{
    let n = match x_sz(cx, dt) { Some(n) => n, None => { return false; } };
    if matches!(l, Leaf::Nop) { return n == 0; }
    if ts.len() != x_nargs(l) { return false; }
    match l {
        Leaf::Syscall | Leaf::Alloc | Leaf::AllocZ => n == 8,
        Leaf::Realloc => x_psz(cx, ts[0]) && n == 8,
        Leaf::Dealloc => x_psz(cx, ts[0]) && n == 0,
        Leaf::SatAdd | Leaf::SatSub | Leaf::ExactDiv => x_prim(cx, ts[1]).is_some() && match x_prim(cx, ts[0]) { Some(it) => n == x_pbytes(&it), None => false },
        Leaf::Ctpop | Leaf::Cttz | Leaf::Ctlz => x_prim(cx, ts[0]).is_some() && n == 4,
        Leaf::Bswap => x_prim(cx, ts[0]).is_some() && x_is(cx, ts[0], n),
        Leaf::Select => x_prim(cx, ts[0]).is_some() && x_is(cx, ts[1], n) && x_is(cx, ts[2], n),
        Leaf::Known => n == 1,
        Leaf::Cmp => x_psz(cx, ts[0]) && x_psz(cx, ts[1]) && n == 4,
        Leaf::Exit => true,
        _ => {
            let t = match g { Some(t) => t, None => { return false; } };
            match l {
                Leaf::Inhabited => { return n == 0; },
                Leaf::ZeroValid => { return x_rank(cx.w, t) > 0 && n == 0; },
                Leaf::SizeOf | Leaf::AlignOf => { return x_psz(cx, ts[0]) && x_dsz(cx, t, x_is(cx, ts[0], 16), cx.tf) && n == 8; },
                _ => {},
            }
            if !x_psz(cx, ts[0]) || x_szal(cx, t).is_none() { return false; }
            let rk = x_rank(cx.w, t) > 0;
            match l {
                Leaf::Swap => rk && x_psz(cx, ts[1]) && n == 0,
                Leaf::WriteBytes => x_prim(cx, ts[1]).is_some() && n == 0,
                Leaf::Copy => x_psz(cx, ts[1]) && n == 0,
                Leaf::PtrDist => x_psz(cx, ts[1]) && n == 8,
                Leaf::ArithOffset => x_prim(cx, ts[1]).is_some() && n == 8,
                Leaf::RawEq => x_psz(cx, ts[1]) && n == 1,
                Leaf::Load => rk && x_is(cx, t, n),
                Leaf::Store => x_eqsz(cx, ts[1], t) && n == 0,
                Leaf::Xchg => rk && x_eqsz(cx, ts[1], t) && x_is(cx, t, n),
                Leaf::Cxchg => rk && x_eqsz(cx, ts[2], t) && match (t_layout(cx.m, cx.tb, dt), x_sz(cx, t)) {
                    (Some(y), Some(z)) => match x_offs_of(&y.fields) { Some(os) => os.len() == 2 && x_room(os, 0, z, n) && x_room(os, 1, 1, n), None => false },
                    _ => false,
                },
                Leaf::Xsub => rk && x_prim(cx, t).is_some() && x_prim(cx, ts[1]).is_some() && x_is(cx, t, n),
                _ => false,
            }
        },
    }
}

/// `flat_st`, on the vector itself.
pub fn x_flat(cx: &Cx, x: &Inst, ts: Vec<Ty>) -> (r: Option<Vec<Ty>>)
    requires cx_ok(*cx),
    ensures r matches Some(us) ==> flat_st(*cx.m, *x, ts@) == Some(us@),
{
    if !x_rust_call(x) { return Some(ts); }
    if ts.len() == 0 { return None; }
    let last = ts[ts.len() - 1];
    match (t_rigid(cx.m, cx.tb, last), t_layout(cx.m, cx.tb, last)) {
        (Some(RigidTy::Tuple(us)), Some(l)) => {
            let os = x_offs_of(&l.fields)?;
            if os.len() != us.len() { return None; }
            let ghost ts0 = ts@;
            let mut out = ts;
            out.pop();
            proof { assert(out@ =~= ts0.drop_last() + us@.take(0)); }
            for k in 0..us.len()
                invariant cx_ok(*cx), os@.len() == us@.len(), out@ == ts0.drop_last() + us@.take(k as int),
                    forall|i: int| 0 <= i < k ==> szal(*cx.m, #[trigger] us@[i]) is Some && off_at(os@, i as nat) is Some,
            {
                if x_szal(cx, us[k]).is_none() || x_off_at(os, k).is_none() { return None; }
                out.push(us[k]);
                proof { assert(out@ =~= ts0.drop_last() + us@.take(k + 1)); }
            }
            proof { assert(us@.take(us@.len() as int) =~= us@); }
            Some(out)
        },
        _ => None,
    }
}

pub fn x_call(cx: &Cx, f: Ty, ts: Vec<Ty>, dt: Ty, back: bool) -> (r: Result<(), Why>)
    requires cx_ok(*cx),
    ensures r is Ok ==> call_st(*cx.m, *cx.w, f, ts@, dt, back),
{
    let row = ix_calls(cx.m, cx.tb, f);
    match t_rigid(cx.m, cx.tb, f) {
        Some(RigidTy::FnDef(_, _)) => {
            let k = match row { Some(k) => k, None => { return Err(Why::Callee(f)); } };
            let r = &cx.m.calls[k];
            let id = match r.resolved { Some(i) => i, None => { return Err(Why::Callee(f)); } };
            let g = match t_inst_idx(cx.m, cx.tb, id) { Some(g) => g, None => { return Err(Why::Callee(f)); } };
            let x = &cx.m.insts[g];
            let us = match x_flat(cx, x, ts) { Some(u) => u, None => { return Err(Why::Args(f)); } };
            if matches!(x.kind, InstanceKind::Virtual { .. }) { return yes(us.len() > 0 && x_is(cx, us[0], 16), Why::Args(f)); }
            if x_panics(x) && !back { return Ok(()); }
            match x_leaf_of(x) {
                Some(l) => yes(!x_rust_call(x) && x_leaf(cx, &l, x_ty_arg(&r.args), &us, dt), Why::Leaf(id)),
                None => yes(x_on(&cx.w.s, g), Why::NoBody(id)),
            }
        },
        Some(RigidTy::FnPtr(_)) => yes(row.is_none(), Why::Callee(f)),
        _ => Err(Why::Callee(f)),
    }
}

pub fn x_drop(cx: &Cx, q: &XP) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> drop_st(*cx.m, *cx.w, sp(*q)),
{
    if matches!(t_rigid(cx.m, cx.tb, q.ty), Some(RigidTy::Dynamic(_, _))) { return q.meta; }
    match t_drop_row(cx.m, cx.tb, q.ty) {
        Some(d) => d.empty || match t_inst_idx(cx.m, cx.tb, d.glue) { Some(g) => x_on(&cx.w.s, g), None => false },
        None => false,
    }
}

// ------------------------------------------------------------------ terminators, bodies

/// `x` is an operand of at most 16 bytes.
fn x_small(cx: &Cx, b: &Body, x: &Operand) -> (r: Result<(), Why>)
    requires cx_ok(*cx),
    ensures r is Ok ==> (oper_st(*cx.m, *cx.w, *b, *x) matches Some(t) && (sz(*cx.m, t) matches Some(n) && n <= 16)),
{
    let t = x_oper(cx, b, x)?;
    yes(match x_sz(cx, t) { Some(n) => n <= 16, None => false }, Why::Switch(t))
}

pub fn x_term(cx: &Cx, b: &Body, j: usize, t: &TerminatorKind) -> (r: Result<(), Why>)
    requires cx_ok(*cx),
    ensures r is Ok ==> term_st(*cx.m, *cx.w, *b, j as nat, *t),
{
    let w = cx.w;
    match t {
        TerminatorKind::Goto { target } => yes(x_rb(w, j, *target), Why::Block),
        TerminatorKind::SwitchInt { discr, targets } => {
            for k in 0..targets.branches.len()
                invariant forall|i: int| 0 <= i < k ==> rb(*w, j as nat, (#[trigger] targets.branches@[i]).1 as nat),
            {
                if !x_rb(w, j, targets.branches[k].1) { return Err(Why::Block); }
            }
            if !x_rb(w, j, targets.otherwise) { return Err(Why::Block); }
            x_small(cx, b, discr)
        },
        TerminatorKind::Return | TerminatorKind::Unreachable | TerminatorKind::Abort => Ok(()),
        TerminatorKind::Drop { place, target, .. } => {
            if !x_rb(w, j, *target) { return Err(Why::Block); }
            let q = x_place(cx, b, place)?;
            yes(x_drop(cx, &q), Why::Drop(q.ty))
        },
        TerminatorKind::Call { func, args, destination, target, .. } => {
            if let Some(k) = target { if !x_rb(w, j, *k) { return Err(Why::Block); } }
            let f = x_oper(cx, b, func)?;
            let ts = x_opers(cx, b, args)?;
            let q = x_place(cx, b, destination)?;
            if q.meta { return Err(Why::Wide(q.ty)); }
            x_call(cx, f, ts, q.ty, target.is_some())
        },
        TerminatorKind::Assert { cond, target, .. } => if !x_rb(w, j, *target) { Err(Why::Block) } else { x_small(cx, b, cond) },
        TerminatorKind::InlineAsm { .. } => Err(Why::Asm),
        _ => Err(Why::Term),
    }
}

pub fn x_sig(cx: &Cx, b: &Body, out: &mut Vec<Why>)
    requires cx_ok(*cx),
    ensures final(out)@.len() >= old(out)@.len(), final(out)@.len() == old(out)@.len() ==> sig_st(*cx.m, *cx.w, *b),
{
    let ghost n0 = out@.len();
    if b.arg_count >= b.locals.len() { out.push(Why::Sig); return; }
    for i in 0..b.locals.len()
        invariant cx_ok(*cx), out@.len() >= n0, n0 == old(out)@.len(), b.arg_count < b.locals@.len(),
            out@.len() == n0 ==> forall|k: int| 0 <= k < i ==> szal(*cx.m, (#[trigger] b.locals@[k]).ty) is Some && (k <= b.arg_count ==> rank(*cx.w, b.locals@[k].ty) > 0),
    {
        let t = b.locals[i].ty;
        if x_szal(cx, t).is_none() { out.push(Why::Local(t)); } else if i <= b.arg_count && x_rank(cx.w, t) == 0 { out.push(Why::Value(t)); }
    }
    if let Some(l) = b.spread_arg {
        if l != b.arg_count || l == 0 { out.push(Why::Sig); return; }
        let os = match t_layout(cx.m, cx.tb, b.locals[l].ty) { Some(y) => match x_offs_of(&y.fields) { Some(os) => os, None => { out.push(Why::Sig); return; } }, None => { out.push(Why::Sig); return; } };
        let ghost n1 = out@.len();
        for k in 0..os.len()
            invariant out@.len() == n1, n1 >= n0, n0 == old(out)@.len(), forall|i: nat| i < k ==> (#[trigger] off_at(os@, i)) is Some,
        {
            if x_off_at(os, k).is_none() { out.push(Why::Sig); return; }
        }
    }
}

/// **Every reason why `insts[j]` is outside the subset**; none: it is in it, given the witness.
pub fn x_fn(cx: &Cx, j: usize) -> (r: Vec<Why>)
    requires cx_ok(*cx),
    ensures r@.len() == 0 ==> fn_ok(*cx.m, *cx.w, j as nat),
{
    let mut out: Vec<Why> = Vec::new();
    if j >= cx.m.insts.len() { out.push(Why::Sig); return out; }
    let x = &cx.m.insts[j];
    let b = match &x.body { Some(b) => b, None => { out.push(Why::NoBody(x.id)); return out; } };
    if !matches!(x.kind, InstanceKind::Item | InstanceKind::Shim) || x_leaf_of(x).is_some() { out.push(Why::NoBody(x.id)); return out; }
    if j >= cx.w.rs.len() || !x_rb(cx.w, j, 0) || cx.w.rs[j].len() > b.blocks.len() { out.push(Why::Block); return out; }
    x_sig(cx, b, &mut out);
    let rs = &cx.w.rs[j];
    for k in 0..rs.len()
        invariant cx_ok(*cx), j < cx.w.rs@.len(), *rs == cx.w.rs@[j as int], rs@.len() <= b.blocks@.len(), j < cx.m.insts@.len(), cx.m.insts@[j as int].body == Some(*b),
            out@.len() == 0 ==> sig_st(*cx.m, *cx.w, *b),
            out@.len() == 0 ==> forall|i: nat| i < k && #[trigger] rb(*cx.w, j as nat, i) ==> block_st(*cx.m, *cx.w, *b, j as nat, b.blocks@[i as int]),
    {
        if rs[k] {
            let bl = &b.blocks[k];
            for i in 0..bl.statements.len()
                invariant cx_ok(*cx), *bl == b.blocks@[k as int], k < b.blocks@.len(),
                    out@.len() == 0 ==> sig_st(*cx.m, *cx.w, *b),
                    out@.len() == 0 ==> forall|i: nat| i < k && #[trigger] rb(*cx.w, j as nat, i) ==> block_st(*cx.m, *cx.w, *b, j as nat, b.blocks@[i as int]),
                    out@.len() == 0 ==> forall|l: int| 0 <= l < i ==> stmt_st(*cx.m, *cx.w, *b, (#[trigger] bl.statements@[l]).kind),
            {
                if let Err(y) = x_stmt(cx, b, &bl.statements[i].kind) { out.push(y); }
            }
            if let Err(y) = x_term(cx, b, j, &bl.terminator.kind) { out.push(y); }
        }
    }
    out
}

// ------------------------------------------------------------------ the set

/// The ranks: each type of a rank above 0 can be read.
pub fn x_nd(cx: &Cx) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> nd_ok(*cx.m, *cx.w),
{
    for t in 0..cx.w.nd.len()
        invariant cx_ok(*cx), forall|u: Ty| u < t && #[trigger] rank(*cx.w, u) > 0 ==> rank(*cx.w, u) <= tfuel(*cx.m) && norm_st(*cx.m, *cx.w, u),
    {
        let d = cx.w.nd[t];
        if d > 0 && (d > cx.tf || !x_norm(cx, t, d)) { return false; }
    }
    true
}

/// The global memory.
pub fn x_ga(cx: &Cx) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> ga_ok(*cx.m, *cx.w),
{
    let (m, w) = (cx.m, cx.w);
    for k in 0..w.ga.len()
        invariant cx_ok(*cx), *m == *cx.m, *w == *cx.w,
            forall|i: nat| i < k && #[trigger] on(w.ga@, i) ==> i < m.allocs@.len() && (m.allocs@[i as int].alloc matches GlobalAlloc::Memory(a) && alloc_st(*m, *w, a)),
    {
        if w.ga[k] {
            if k >= m.allocs.len() { return false; }
            match &m.allocs[k].alloc { GlobalAlloc::Memory(a) => if !x_alloc_st(cx, a) { return false; }, _ => { return false; } }
        }
    }
    true
}

/// The functions a pointer may name.
pub fn x_fp(cx: &Cx) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> fp_ok(*cx.m, *cx.w),
{
    let (m, w) = (cx.m, cx.w);
    for i in 0..w.fp.len()
        invariant cx_ok(*cx), *m == *cx.m, *w == *cx.w, forall|k: usize| k < i && #[trigger] on(w.fp@, k as nat) ==> (inst_idx(*m, k) matches Some(j) && on(w.s@, j)),
    {
        if w.fp[i] { match t_inst_idx(m, cx.tb, i) { Some(j) => if !x_on(&w.s, j) { return false; }, None => { return false; } } }
    }
    true
}

/// **The check**: `true` only for a closed witness.
pub fn x_closed(cx: &Cx) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> crate::sem_eff_ok::closed(*cx.m, *cx.w),
{
    if !x_nd(cx) || !x_ga(cx) || !x_fp(cx) { return false; }
    let w = cx.w;
    for j in 0..w.s.len()
        invariant cx_ok(*cx), *w == *cx.w, forall|k: nat| k < j && #[trigger] on(w.s@, k) ==> fn_ok(*cx.m, *w, k),
    {
        if w.s[j] && x_fn(cx, j).len() != 0 { return false; }
    }
    true
}

/// **The check of a whole program**: `true` only if no run of `insts[i]` meets a construct without a meaning, for any
/// environment and arguments that name only what the witness lists, and none of `prog_run`.
pub fn x_runs_ok(cx: &Cx, i: usize) -> (r: bool)
    requires cx_ok(*cx),
    ensures
        r ==> forall|e: EEnv, n: nat| !(#[trigger] prog_run(*cx.m, e, i as nat, n) matches EOut::Stop(q, _) && q is Unsup),
        r ==> forall|e: EEnv, vs: Seq<EV>, mem: Mem, io: Io, n: nat| minv(*cx.m, *cx.w, mem) && cls(*cx.m, *cx.w, vs)
            ==> !(#[trigger] eff_run(*cx.m, e, i as nat, vs, mem, io, n) matches EOut::Stop(q, _) && q is Unsup),
{
    if !x_on(&cx.w.s, i) || !x_closed(cx) { return false; }
    proof {
        let (m, w, j) = (*cx.m, *cx.w, i as nat);
        assert forall|e: EEnv, n: nat| !(#[trigger] prog_run(m, e, j, n) matches EOut::Stop(q, _) && q is Unsup) by { thm_prog_ok(m, w, e, j, n); }
        assert forall|e: EEnv, vs: Seq<EV>, mem: Mem, io: Io, n: nat| minv(m, w, mem) && cls(m, w, vs) implies
            !(#[trigger] eff_run(m, e, j, vs, mem, io, n) matches EOut::Stop(q, _) && q is Unsup) by { thm_eff_run_ok(m, w, e, j, vs, mem, io, n); }
    }
    true
}

} // verus!
