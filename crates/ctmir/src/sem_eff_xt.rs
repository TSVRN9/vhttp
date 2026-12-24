//! The executable twin of `sem_eff`, part three: types and layouts (`sem_eff_ty`). `Cx` holds the dump, its tables and the
//! environment. `x_norm` writes the value of a type into a window of a given string, so nested types need no strings of
//! their own.
#![allow(unused_variables)] // some are read by proofs only
use crate::eval_tab::*;
use crate::json::{bytes_eq, obj_get, Json};
use crate::look::{x_int_of, x_tfuel};
#[cfg(verus_keep_ghost)]
use crate::look::{lemma_find, lemma_find_spec};
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, find, int_of, layout, offs_of, rigid, tag_variant, tfuel};
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use crate::sem_eff_xb::*;
use crate::sem_eff_xm::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::bits;
use ctcore::syntax::IntTy as CTy;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the context

/// A dump with its tables, sizes by type id, vtable rows (type, trait object type, row), the id of `bool` and environment.
pub struct Cx<'a> {
    pub m: &'a MirCrate,
    pub tb: Tabs,
    pub fuel: usize,
    pub sz: Vec<Option<(usize, u64)>>,
    pub vts: Vec<(u128, u128, usize)>,
    pub bool_ty: Option<Ty>,
    pub env: XEnv,
}

pub open spec fn vsz(o: Option<(usize, u64)>) -> Option<(nat, nat)> { match o { Some((n, al)) => Some((n as nat, al as nat)), None => None } }

pub open spec fn cx_ok(c: Cx) -> bool {
    &&& tabs_ok(*c.m, c.tb)
    &&& c.fuel as nat == tfuel(*c.m)
    &&& forall|t: usize| (t as int) < c.sz@.len() ==> vsz(#[trigger] c.sz@[t as int]) == szal(*c.m, t)
    &&& vts_ok(*c.m, c.vts@)
    &&& c.bool_ty == crate::sem_eff_ev::bool_ty(*c.m)
}

/// The rows of `allocs` that are vtables, in order.
#[verifier::opaque]
pub open spec fn vts_ok(m: MirCrate, v: Seq<(u128, u128, usize)>) -> bool {
    &&& forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).2 < m.allocs@.len() && m.allocs@[v[i].2 as int].alloc == GlobalAlloc::VTable(Json::Num(false, v[i].0), Json::Num(false, v[i].1))
    &&& forall|i: int, j: int| 0 <= i < j < v.len() ==> (#[trigger] v[i]).2 < (#[trigger] v[j]).2
    &&& forall|k: int| 0 <= k < m.allocs@.len() && ((#[trigger] m.allocs@[k]).alloc matches GlobalAlloc::VTable(Json::Num(false, _), Json::Num(false, _))) ==> exists|i: int| 0 <= i < v.len() && (#[trigger] v[i]).2 == k
}

// ------------------------------------------------------------------ sizes

pub fn x_jget<'a>(j: &'a Json, k: &[u8]) -> (r: Option<&'a Json>)
    ensures match r { Some(x) => jget(*j, k@) == Some(*x), None => jget(*j, k@) is None },
{
    match j { Json::Obj(f) => obj_get(f, k), _ => None }
}

pub fn x_unsz(l: &LayoutShape) -> (r: bool)
    ensures r == unsz_lay(*l),
{
    match x_jget(&l.abi, b"Aggregate") { Some(a) => matches!(x_jget(a, b"sized"), Some(Json::Bool(false))), None => false }
}

fn x_szal0(m: &MirCrate, tb: &Tabs, t: Ty) -> (r: Option<(usize, u64)>)
    requires tabs_ok(*m, *tb),
    ensures vsz(r) == szal(*m, t),
{
    match t_layout(m, tb, t) {
        Some(l) => if x_unsz(l) || l.size.num_bits % 8 != 0 || l.abi_align == 0 { None } else { Some((l.size.num_bits / 8, l.abi_align)) },
        None => None,
    }
}

fn mk_sz(m: &MirCrate, tb: &Tabs) -> (r: Vec<Option<(usize, u64)>>)
    requires tabs_ok(*m, *tb),
    ensures forall|t: usize| (t as int) < r@.len() ==> vsz(#[trigger] r@[t as int]) == szal(*m, t),
{
    let mut r: Vec<Option<(usize, u64)>> = Vec::new();
    let n = tb.layouts.len();
    let mut i: usize = 0;
    while i < n
        invariant i <= n, r@.len() == i, tabs_ok(*m, *tb), forall|t: usize| (t as int) < i ==> vsz(#[trigger] r@[t as int]) == szal(*m, t),
        decreases n - i,
    {
        r.push(x_szal0(m, tb, i));
        i += 1;
    }
    r
}

fn mk_vts(m: &MirCrate) -> (r: Vec<(u128, u128, usize)>)
    ensures vts_ok(*m, r@),
{
    let mut v: Vec<(u128, u128, usize)> = Vec::new();
    let mut k: usize = 0;
    while k < m.allocs.len()
        invariant k <= m.allocs@.len(),
            forall|i: int| 0 <= i < v@.len() ==> (#[trigger] v@[i]).2 < k && m.allocs@[v@[i].2 as int].alloc == GlobalAlloc::VTable(Json::Num(false, v@[i].0), Json::Num(false, v@[i].1)),
            forall|i: int, j: int| 0 <= i < j < v@.len() ==> (#[trigger] v@[i]).2 < (#[trigger] v@[j]).2,
            forall|q: int| 0 <= q < k && ((#[trigger] m.allocs@[q]).alloc matches GlobalAlloc::VTable(Json::Num(false, _), Json::Num(false, _))) ==> exists|i: int| 0 <= i < v@.len() && (#[trigger] v@[i]).2 == q,
        decreases m.allocs.len() - k,
    {
        let ghost v0 = v@;
        if let GlobalAlloc::VTable(Json::Num(false, a), Json::Num(false, b)) = &m.allocs[k].alloc {
            v.push((*a, *b, k));
            proof {
                assert(v@[v0.len() as int].2 == k);
                assert forall|q: int| 0 <= q < k + 1 && ((#[trigger] m.allocs@[q]).alloc matches GlobalAlloc::VTable(Json::Num(false, _), Json::Num(false, _)))
                    implies exists|i: int| 0 <= i < v@.len() && (#[trigger] v@[i]).2 == q by {
                    if q < k { let i = choose|i: int| 0 <= i < v0.len() && (#[trigger] v0[i]).2 == q; assert(v@[i] == v0[i]); }
                };
            }
        }
        k += 1;
    }
    proof { reveal(vts_ok); }
    v
}

#[verifier::loop_isolation(false)]
fn x_bool_ty(m: &MirCrate) -> (r: Option<Ty>)
    ensures r == crate::sem_eff_ev::bool_ty(*m),
{
    broadcast use crate::look::lemma_find_spec;
    let mut k: usize = 0;
    while k < m.tys.len()
        invariant k <= m.tys@.len(), forall|j: int| 0 <= j < k ==> (#[trigger] m.tys@[j]).kind != TyKind::RigidTy(RigidTy::Bool),
        decreases m.tys.len() - k,
    {
        if matches!(&m.tys[k].kind, TyKind::RigidTy(RigidTy::Bool)) { proof { assert(m.tys@[k as int].kind == TyKind::RigidTy(RigidTy::Bool)); } return Some(m.tys[k].id); }
        k += 1;
    }
    None
}

/// The context of a dump; `None` when an id is past the tables' cap.
pub fn x_cx<'a>(m: &'a MirCrate, env: XEnv) -> (r: Option<Cx<'a>>)
    ensures r matches Some(c) ==> cx_ok(c) && c.m == m && c.env == env,
{
    let tb = tabs(m)?;
    let fuel = x_tfuel(m)?;
    let sz = mk_sz(m, &tb);
    let vts = mk_vts(m);
    let bool_ty = x_bool_ty(m);
    Some(Cx { m, tb, fuel, sz, vts, bool_ty, env })
}

pub fn x_szal(c: &Cx, t: Ty) -> (r: Option<(usize, u64)>)
    requires cx_ok(*c),
    ensures vsz(r) == szal(*c.m, t),
{
    if t < c.sz.len() { c.sz[t] } else { x_szal0(c.m, &c.tb, t) }
}

pub fn x_rigid<'a>(c: &Cx<'a>, t: Ty) -> (r: Option<&'a RigidTy>)
    requires cx_ok(*c),
    ensures match r { Some(x) => rigid(*c.m, t) == Some(*x), None => rigid(*c.m, t) is None },
{
    t_rigid(c.m, &c.tb, t)
}

pub fn x_layout<'a>(c: &Cx<'a>, t: Ty) -> (r: Option<&'a LayoutShape>)
    requires cx_ok(*c),
    ensures match r { Some(x) => layout(*c.m, t) == Some(*x), None => layout(*c.m, t) is None },
{
    t_layout(c.m, &c.tb, t)
}

pub fn x_row<'a>(c: &Cx<'a>, t: Ty) -> (r: Option<&'a Adt>)
    requires cx_ok(*c),
    ensures match r { Some(x) => adt_row(*c.m, t) == Some(*x), None => adt_row(*c.m, t) is None },
{
    t_adt_row(c.m, &c.tb, t)
}

pub open spec fn onat64(o: Option<u64>) -> Option<nat> { match o { Some(i) => Some(i as nat), None => None } }

pub fn x_al_of(c: &Cx, t: Ty) -> (r: Option<u64>)
    requires cx_ok(*c),
    ensures onat64(r) == al_of(*c.m, t),
{
    match (x_layout(c, t), x_rigid(c, t)) {
        (Some(l), Some(r)) => if l.abi_align == 0 || matches!(r, RigidTy::Dynamic(_, _)) { None } else { Some(l.abi_align) },
        _ => None,
    }
}

pub fn x_pointee(c: &Cx, t: Ty) -> (r: Option<Ty>)
    requires cx_ok(*c),
    ensures r == pointee(*c.m, t),
{
    match x_rigid(c, t) { Some(RigidTy::Ref(_, p, _)) => Some(*p), Some(RigidTy::RawPtr(p, _)) => Some(*p), _ => None }
}

pub fn x_wide(c: &Cx, t: Ty) -> (r: Option<bool>)
    requires cx_ok(*c),
    ensures r == wide(*c.m, t),
{
    match x_szal(c, t) { Some((n, _)) => if n == 8 { Some(false) } else if n == 16 { Some(true) } else { None }, None => None }
}

pub fn x_stride(c: &Cx, t: Ty) -> (r: Option<usize>)
    requires cx_ok(*c),
    ensures onat(r) == stride(*c.m, t),
{
    match (x_rigid(c, t), x_layout(c, t)) {
        (Some(r), Some(l)) => match &l.fields {
            FieldsShape::Array { stride, .. } => if stride.num_bits % 8 == 0 && matches!(r, RigidTy::Array(_, _) | RigidTy::Slice(_) | RigidTy::Str) { Some(stride.num_bits / 8) } else { None },
            _ => None,
        },
        _ => None,
    }
}

pub open spec fn velem(o: Option<(Ty, usize)>) -> Option<(Ty, nat)> { match o { Some((t, z)) => Some((t, z as nat)), None => None } }

pub fn x_elem(c: &Cx, t: Ty) -> (r: Option<(Ty, usize)>)
    requires cx_ok(*c),
    ensures velem(r) == elem(*c.m, t),
{
    match (x_rigid(c, t), x_stride(c, t)) {
        (Some(RigidTy::Array(e, _)), Some(z)) => Some((*e, z)),
        (Some(RigidTy::Slice(e)), Some(z)) => Some((*e, z)),
        _ => None,
    }
}

pub fn x_arr_len(c: &Cx, t: Ty) -> (r: Option<u64>)
    requires cx_ok(*c),
    ensures onat64(r) == arr_len(*c.m, t),
{
    match (x_rigid(c, t), x_layout(c, t)) {
        (Some(RigidTy::Array(_, _)), Some(l)) => match &l.fields { FieldsShape::Array { count, .. } => Some(*count), _ => None },
        _ => None,
    }
}

// ------------------------------------------------------------------ scalars

fn x_prim_of(r: &RigidTy) -> (o: Option<CTy>)
    ensures o == if *r is Char { Some(CTy::U32) } else { int_of(*r) },
{
    match r { RigidTy::Char => Some(CTy::U32), _ => x_int_of(r) }
}

pub fn x_prim(c: &Cx, t: Ty) -> (r: Option<CTy>)
    requires cx_ok(*c),
    ensures r == prim(*c.m, t),
{
    match x_rigid(c, t) { Some(r) => x_prim_of(r), None => None }
}

pub fn x_cmp_prim(c: &Cx, t: Ty) -> (r: Option<CTy>)
    requires cx_ok(*c),
    ensures r == cmp_prim(*c.m, t),
{
    match x_rigid(c, t) {
        Some(r) => match x_prim_of(r) {
            Some(it) => Some(it),
            None => match r {
                RigidTy::RawPtr(_, _) => match x_wide(c, t) { Some(false) => Some(CTy::Usize), _ => None },
                RigidTy::FnPtr(_) => Some(CTy::Usize),
                _ => None,
            },
        },
        None => None,
    }
}

pub fn x_pbytes(it: &CTy) -> (r: usize)
    ensures r == pbytes(*it), 1 <= r <= 16,
{
    match it {
        CTy::U8 | CTy::I8 | CTy::Bool => 1,
        CTy::U16 | CTy::I16 => 2,
        CTy::U32 | CTy::I32 => 4,
        CTy::U64 | CTy::I64 | CTy::Usize | CTy::Isize => 8,
        CTy::U128 | CTy::I128 => 16,
    }
}

/// `int_val`.
pub fn x_int_val(bs: &Vec<XB>) -> (r: X<u128>)
    ensures match r { Ok(v) => int_val(vbs(bs@)) == Ok::<u128, Er>(v), Err(h) => herr(h, int_val(vbs(bs@))) },
{
    if bs.len() > 16 {
        proof { lemma_dec_some(vbs(bs@)); }
        let mut i: usize = 0;
        while i < bs.len()
            invariant i <= bs@.len(), bs@.len() > 16, forall|j: int| 0 <= j < i ==> (#[trigger] vbs(bs@)[j]) is By,
            decreases bs.len() - i,
        {
            if matches!(bs[i], XB::Un) { proof { assert(vbs(bs@)[i as int] is Un); lemma_dec_none(vbs(bs@), i as int); } return ub(Uk::Invalid); }
            i += 1;
        }
        proof { lemma_dec_some(vbs(bs@)); }
        return unsup();
    }
    proof { assert(vbs(bs@).subrange(0, bs@.len() as int) =~= vbs(bs@)); }
    match x_dec(bs, 0, bs.len()) { Some(v) => Ok(v), None => ub(Uk::Invalid) }
}

pub fn x_scalar_range(l: &LayoutShape) -> (r: X<Option<(u128, u128)>>)
    ensures match r { Ok(o) => scalar_range(*l) == Ok::<Option<(u128, u128)>, Er>(o), Err(h) => herr(h, scalar_range(*l)) },
{
    let s = match x_jget(&l.abi, b"Scalar") {
        Some(s) => s,
        None => match x_jget(&l.abi, b"ScalarPair") { Some(Json::Arr(v)) => if v.len() == 2 { &v[0] } else { return unsup() }, _ => return unsup() },
    };
    match x_jget(s, b"Initialized") {
        Some(i) => match x_jget(i, b"valid_range") {
            Some(r) => match (x_jget(r, b"start"), x_jget(r, b"end")) {
                (Some(Json::Num(false, a)), Some(Json::Num(false, z))) => Ok(Some((*a, *z))),
                _ => unsup(),
            },
            None => unsup(),
        },
        None => if x_jget(s, b"Union").is_some() { Ok(None) } else { unsup() },
    }
}

// ------------------------------------------------------------------ fields and variants

pub fn x_off_at(os: &Vec<MachineSize>, i: usize) -> (r: Option<usize>)
    ensures onat(r) == off_at(os@, i as nat),
{
    if i < os.len() && os[i].num_bits % 8 == 0 { Some(os[i].num_bits / 8) } else { None }
}

pub open spec fn vseq<T>(o: Option<&Vec<T>>) -> Option<Seq<T>> { match o { Some(v) => Some(v@), None => None } }

pub fn x_offs_of(f: &FieldsShape) -> (r: Option<&Vec<MachineSize>>)
    ensures vseq(r) == offs_of(*f),
{
    match f { FieldsShape::Arbitrary { offsets } => Some(offsets), _ => None }
}

pub fn x_upvars<'a>(c: &Cx<'a>, g: &GenericArgs) -> (r: Option<&'a Vec<Ty>>)
    requires cx_ok(*c),
    ensures vseq(r) == upvars(*c.m, *g),
{
    let n = g.0.len();
    if n == 0 { return None; }
    match &g.0[n - 1] {
        GenericArgKind::Type(t) => match x_rigid(c, *t) { Some(RigidTy::Tuple(ts)) => Some(ts), _ => None },
        _ => None,
    }
}

pub fn x_fld_tys<'a>(c: &Cx<'a>, t: Ty, k: usize) -> (r: Option<&'a Vec<Ty>>)
    requires cx_ok(*c),
    ensures vseq(r) == fld_tys(*c.m, t, k as nat),
{
    match x_rigid(c, t) {
        Some(RigidTy::Tuple(ts)) => if k == 0 { Some(ts) } else { None },
        Some(RigidTy::Closure(_, g)) => if k == 0 { x_upvars(c, g) } else { None },
        Some(RigidTy::Adt(_, _)) => match x_row(c, t) {
            Some(a) => if k < a.variants.len() { Some(&a.variants[k].fields) } else { None },
            None => None,
        },
        _ => None,
    }
}

pub fn x_var_offs(l: &LayoutShape, k: usize) -> (r: Option<&Vec<MachineSize>>)
    ensures vseq(r) == var_offs(*l, k as nat),
{
    match &l.variants {
        VariantsShape::Single { index } => if *index == k { x_offs_of(&l.fields) } else { None },
        VariantsShape::Multiple { variants, .. } => if k < variants.len() { Some(&variants[k].offsets) } else { None },
        _ => None,
    }
}

pub fn x_is_enum(c: &Cx, t: Ty) -> (r: bool)
    requires cx_ok(*c),
    ensures r == crate::sem_eff_ev::is_enum(*c.m, t),
{
    matches!(x_rigid(c, t), Some(RigidTy::Adt(_, _))) && match x_row(c, t) { Some(a) => matches!(a.kind, AdtKind::Enum), None => false }
}

/// `tag_at`; every tag width is at most 16 bytes.
pub fn x_tag_at(l: &LayoutShape) -> (r: Option<(usize, usize, &TagEncoding)>)
    ensures match r { Some((o, n, e)) => tag_at(*l) == Some((o as nat, n as nat, *e)) && n <= 16, None => tag_at(*l) is None },
{
    match &l.variants {
        VariantsShape::Multiple { tag, tag_encoding, tag_field, .. } => match (tag, x_offs_of(&l.fields)) {
            (Scalar::Initialized { value, valid_range: _ }, Some(o)) => {
                let n = match value {
                    Primitive::Int { length, signed: _ } => match length {
                        IntegerLength::I8 => 1, IntegerLength::I16 => 2, IntegerLength::I32 => 4, IntegerLength::I64 => 8, _ => 16,
                    },
                    Primitive::Pointer(_) => 8,
                    _ => return None,
                };
                match x_off_at(o, *tag_field) { Some(off) => Some((off, n, tag_encoding)), None => None }
            },
            _ => None,
        },
        _ => None,
    }
}

/// `2^(8n)`, for a tag of at most 8 bytes.
fn x_mod(n: usize) -> (r: Option<u128>)
    ensures r matches Some(p) ==> p == pow2(8 * n as nat) && 0 < p <= 0x1_0000_0000_0000_0000,
{
    proof { lemma2_to64(); lemma2_to64_rest(); }
    match n { 1 => Some(0x100), 2 => Some(0x1_0000), 4 => Some(0x1_0000_0000), 8 => Some(0x1_0000_0000_0000_0000), _ => None }
}

/// `d` in `n` bytes.
fn x_low(d: u128, n: usize) -> (r: Option<u128>)
    ensures r matches Some(p) ==> p as int == d as int % (pow2(8 * n as nat) as int),
{
    if n == 16 {
        proof { lemma2_to64_rest(); vstd::arithmetic::power2::lemma_pow2_adds(64, 64); vstd::arithmetic::div_mod::lemma_small_mod(d as nat, pow2(128)); }
        return Some(d);
    }
    match x_mod(n) { Some(p) => Some(d % p), None => None }
}

spec fn dhit(v: AdtVariant, t: nat, b: nat) -> bool { v.discr is Some && (v.discr->Some_0 as int) % (pow2(b) as int) == t as int }

/// `tag_variant`, for the value `t` of a tag of `n` bytes; `Gave` for a niche past 8 bytes.
fn x_tag_variant(row: &Adt, enc: &TagEncoding, t: u128, n: usize) -> (r: X<Option<usize>>)
    requires n <= 16, (t as nat) < pow2(8 * n as nat),
    ensures match r { Ok(o) => onat(o) == tag_variant(*row, *enc, t as nat, 8 * n as nat), Err(h) => h is Gave },
{
    let ghost b = 8 * n as nat;
    match enc {
        TagEncoding::Direct => {
            let ghost p = |v: AdtVariant| v.discr is Some && (v.discr->Some_0 as int) % (pow2(b) as int) == t as int;
            let mut k: usize = 0;
            while k < row.variants.len()
                invariant k <= row.variants@.len(), *enc is Direct, b == 8 * n as nat, p == (|v: AdtVariant| v.discr is Some && (v.discr->Some_0 as int) % (pow2(b) as int) == t as int),
                    forall|i: int| 0 <= i < k ==> !p(#[trigger] row.variants@[i]),
                decreases row.variants.len() - k,
            {
                if let Some(d) = row.variants[k].discr { let low = match x_low(d, n) { Some(x) => x, None => return Err(Halt::Gave) }; if low == t { proof { lemma_find(row.variants@, p, k as nat); } return Ok(Some(k)); } }
                k += 1;
            }
            proof { lemma_find(row.variants@, p, k as nat); }
            Ok(None)
        },
        TagEncoding::Niche { untagged_variant, niche_variants, niche_start } => {
            let md = match x_mod(n) { Some(p) => p, None => return Err(Halt::Gave) };
            let ns = *niche_start % md;
            let rel = if t >= ns { t - ns } else { t + (md - ns) };
            proof {
                let (a, s, m) = (t as int, *niche_start as int, md as int);
                vstd::arithmetic::div_mod::lemma_sub_mod_noop_right(a, s, m);
                vstd::arithmetic::div_mod::lemma_small_mod(rel as nat, m as nat);
                if t < ns { vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(a - ns as int, m); }
            }
            let (lo, hi) = (niche_variants.start, niche_variants.end);
            if lo <= hi && rel <= (hi - lo) as u128 { Ok(Some(lo + rel as usize)) } else { Ok(Some(*untagged_variant)) }
        },
        _ => Ok(None),
    }
}

pub fn x_tag_range(l: &LayoutShape) -> (r: (u128, u128))
    ensures r == tag_range(*l),
{
    match &l.variants { VariantsShape::Multiple { tag: Scalar::Initialized { value: _, valid_range }, .. } => (valid_range.start, valid_range.end), _ => (0, u128::MAX) }
}

pub fn x_in_wrap(r: (u128, u128), v: u128) -> (b: bool)
    ensures b == in_wrap(r, v as nat),
{
    if r.0 <= r.1 { r.0 <= v && v <= r.1 } else { r.0 <= v || v <= r.1 }
}

/// `active`, of the `n` bytes at `off`.
pub fn x_active(c: &Cx, t: Ty, bs: &Vec<XB>, off: usize, n: usize) -> (r: X<usize>)
    requires cx_ok(*c), off + n <= bs@.len(),
    ensures match r {
        Ok(k) => active(*c.m, t, vbs(bs@).subrange(off as int, off + n)) == Ok::<nat, Er>(k as nat),
        Err(h) => herr(h, active(*c.m, t, vbs(bs@).subrange(off as int, off + n))),
    },
{
    let ghost w = vbs(bs@).subrange(off as int, off + n);
    let _ = bs.len();
    match (x_row(c, t), x_layout(c, t)) {
        (Some(row), Some(l)) => match &l.variants {
            VariantsShape::Single { index } => if *index < row.variants.len() { Ok(*index) } else { ub(Uk::Invalid) },
            VariantsShape::Multiple { .. } => match x_tag_at(l) {
                Some((o, z, enc)) => {
                    if z == 0 { return Err(Halt::Gave); }
                    if o > n || z > n - o {
                        proof { assert(part(w, o as nat, z as nat)[0] is Un); lemma_dec_none(part(w, o as nat, z as nat), 0); }
                        return ub(Uk::Invalid);
                    }
                    proof { assert(part(w, o as nat, z as nat) =~= vbs(bs@).subrange(off + o, off + o + z)); lemma_dec_bound(part(w, o as nat, z as nat)); }
                    match x_dec(bs, off + o, z) {
                        Some(v) => match x_tag_variant(row, enc, v, z)? {
                            Some(k) => if k < row.variants.len() && x_in_wrap(x_tag_range(l), v) { Ok(k) } else { ub(Uk::Invalid) },
                            None => ub(Uk::Invalid),
                        },
                        None => ub(Uk::Invalid),
                    }
                },
                None => unsup(),
            },
            VariantsShape::Empty => ub(Uk::Invalid),
            VariantsShape::Unknown(_) => unsup(),
        },
        _ => unsup(),
    }
}

pub open spec fn vtag(o: Option<(usize, usize, u128)>) -> Option<(nat, nat, nat)> { match o { Some((a, b, v)) => Some((a as nat, b as nat, v as nat)), None => None } }

pub fn x_tag_of(c: &Cx, t: Ty, k: usize) -> (r: X<Option<(usize, usize, u128)>>)
    requires cx_ok(*c),
    ensures match r { Ok(o) => tag_of(*c.m, t, k as nat) == Ok::<Option<(nat, nat, nat)>, Er>(vtag(o)), Err(h) => herr(h, tag_of(*c.m, t, k as nat)) },
{
    match (x_row(c, t), x_layout(c, t)) {
        (Some(row), Some(l)) => match &l.variants {
            VariantsShape::Single { index } => if *index == k { Ok(None) } else { ub(Uk::Invalid) },
            VariantsShape::Multiple { .. } => match x_tag_at(l) {
                Some((off, n, TagEncoding::Direct)) => {
                    if k >= row.variants.len() { return unsup(); }
                    match row.variants[k].discr {
                        Some(d) => match x_low(d, n) { Some(p) => Ok(Some((off, n, p))), None => Err(Halt::Gave) },
                        None => unsup(),
                    }
                },
                Some((off, n, TagEncoding::Niche { untagged_variant, niche_variants, niche_start })) =>
                    if k == *untagged_variant { Ok(None) }
                    else if niche_variants.start <= k && k <= niche_variants.end {
                        match x_mod(n) {
                            Some(p) => {
                                let d = (k - niche_variants.start) as u128;
                                if *niche_start > u128::MAX - d { return Err(Halt::Gave); }
                                Ok(Some((off, n, (*niche_start + d) % p)))
                            },
                            None => Err(Halt::Gave),
                        }
                    } else { ub(Uk::Invalid) },
                _ => unsup(),
            },
            VariantsShape::Empty => ub(Uk::Invalid),
            VariantsShape::Unknown(_) => unsup(),
        },
        _ => unsup(),
    }
}

/// `x` replaces the window of `s` from `at`.
pub proof fn lemma_over_window(s: Seq<AB>, at: nat, w: Seq<AB>, o: nat, x: Seq<AB>)
    requires at + w.len() <= s.len(), o + x.len() <= w.len(),
    ensures over(over(s, at, w), at + o, x) == over(s, at, over(w, o, x)), over(s, at, w).subrange(at as int, at as int + w.len()) == w,
{
    assert(over(over(s, at, w), at + o, x) =~= over(s, at, over(w, o, x)));
    assert(over(s, at, w).subrange(at as int, at as int + w.len()) =~= w);
}

/// What `x_set_tag`, `x_norm` and its parts leave in the window: the value `s`, or an error.
pub open spec fn win(r: X<()>, s: Result<Seq<AB>, Er>, o0: Seq<XB>, o1: Seq<XB>, at: nat, n: nat) -> bool {
    o1.len() == o0.len() && match r {
        Ok(_) => s matches Ok(x) && x.len() == n && vbs(o1) == over(vbs(o0), at, x),
        Err(h) => herr(h, s),
    }
}

/// `set_tag` on the window of `n` bytes at `at`.
pub fn x_set_tag(c: &Cx, t: Ty, k: usize, out: &mut Vec<XB>, at: usize, n: usize) -> (r: X<()>)
    requires cx_ok(*c), at + n <= old(out)@.len(),
    ensures win(r, set_tag(*c.m, t, k as nat, vbs(old(out)@).subrange(at as int, at + n)), old(out)@, final(out)@, at as nat, n as nat),
{
    let ghost s0 = vbs(out@);
    let ghost w = s0.subrange(at as int, at + n);
    let _ = out.len();
    proof { assert(over(s0, at as nat, w) =~= s0); }
    match x_tag_of(c, t, k)? {
        Some((o, z, v)) => {
            if o > n || z > n - o { return Err(Halt::Gave); }
            let e = x_enc(v, z, &None);
            proof { broadcast use lemma_enc; assert(vbs(e@).len() == z); }
            x_over(out, at + o, &e);
            proof { lemma_over_window(s0, at as nat, w, o as nat, vbs(e@)); assert(over(w, o as nat, vbs(e@)).len() == n);
                lemma_over_window(s0, at as nat, over(w, o as nat, vbs(e@)), 0, seq![]); }
        },
        None => {},
    }
    match x_active(c, t, out, at, n)? { j => if j == k { Ok(()) } else { ub(Uk::Invalid) } }
}

// ------------------------------------------------------------------ guards

#[verifier::loop_isolation(false)]
pub fn x_gd_ok(c: &Cx, mem: &XMem, p: &XPV) -> (r: X<bool>)
    requires cx_ok(*c), mem_ok(*mem),
    ensures r matches Ok(b) ==> b == gd_ok(*c.m, mem.g@, vpv(*p)), r matches Err(h) ==> h is Gave,
{
    if let Some(XProv::Obj { id, .. }) = &p.prov {
        if *id as usize >= mem.objs.len() { return Ok(false); }
        proof { assert(obj_ok(mem.objs@[*id as int], mem.g@.objs[*id as int], mem.strict, mem.g@.log, *id as int)); }
        if mem.objs[*id as usize].is_none() { return Ok(false); }
    }
    match &p.prov {
        Some(XProv::Obj { id, since, gd: Some(gd) }) => {
            let ghost sg = vgds(gd@);
            proof { assert(vpv(*p).prov == Some(Prov::Obj { id: *id as nat, since: vsince(*since), gd: sg })); }
            let mut i: usize = 0;
            while i < gd.len()
                invariant i <= gd@.len(), cx_ok(*c), mem_ok(*mem), sg == vgds(gd@), p.prov == Some(XProv::Obj { id: *id, since: *since, gd: Some(*gd) }), forall|j: int| 0 <= j < i ==> gd1_ok(*c.m, mem.g@, *id as nat, #[trigger] sg[j]),
                decreases gd.len() - i,
            {
                let ok = x_gd1(c, mem, *id as usize, &gd[i])?;
                proof { assert(sg[i as int] == vgd1(gd@[i as int])); }
                if !ok { proof { let ghost q = vpv(*p).prov->Some_0; assert(q->Obj_gd[i as int] == sg[i as int]); assert(!gd1_ok(*c.m, mem.g@, q->Obj_id, q->Obj_gd[i as int])); assert(!gd_ok(*c.m, mem.g@, vpv(*p))); } return Ok(false); }
                i += 1;
            }
            Ok(true)
        },
        _ => Ok(true),
    }
}

fn x_gd1(c: &Cx, mem: &XMem, id: usize, g: &XGd) -> (r: X<bool>)
    requires cx_ok(*c), mem_ok(*mem),
    ensures r matches Ok(b) ==> b == gd1_ok(*c.m, mem.g@, id as nat, vgd1(*g)), r matches Err(h) ==> h is Gave,
{
    if id >= mem.objs.len() { return Ok(false); }
    proof { assert(obj_ok(mem.objs@[id as int], mem.g@.objs[id as int], mem.strict, mem.g@.log, id as int)); }
    match (&mem.objs[id], x_szal(c, g.ty)) {
        (Some(o), Some((n, _))) => {
            if g.off as u128 + n as u128 > o.bytes.len() as u128 { return Err(Halt::Gave); }
            match x_active(c, g.ty, &o.bytes, g.off as usize, n) {
                Ok(k) => Ok(k == g.k),
                Err(Halt::Gave) => Err(Halt::Gave),
                Err(Halt::E(_)) => Ok(false),
            }
        },
        _ => Ok(false),
    }
}

pub fn x_guard(mem: &XMem, p: &XPV, t: Ty, k: usize) -> (r: XPV)
    requires mem_ok(*mem),
    ensures vpv(r) == guard(mem.g@, vpv(*p), t, k as nat),
{
    if let Some(XProv::Obj { id, since, gd }) = &p.prov {
        let i = *id as usize;
        if i < mem.adr.len() && mem.adr[i] <= p.addr {
            let mut v = match gd { Some(v) => cp_gds(v), None => Vec::new() };
            let ghost v0 = v@;
            v.push(XGd { off: p.addr - mem.adr[i], ty: t, k });
            proof { assert(vgds(v@) =~= vgd(*gd).push(vgd1(v@[v0.len() as int]))); }
            return XPV { addr: p.addr, prov: Some(XProv::Obj { id: *id, since: *since, gd: Some(Box::new(v)) }) };
        }
    }
    cp_pv(p)
}

// ------------------------------------------------------------------ values

/// Bytes with their provenance dropped.
spec fn bare(s: Seq<AB>) -> Seq<AB> { Seq::new(s.len(), |i: int| match s[i] { AB::By(x, _) => AB::By(x, None), AB::Un => AB::Un }) }

proof fn lemma_bare(s: Seq<AB>)
    ensures dec(s) matches Some(v) ==> enc(v, s.len(), None) == bare(s),
    decreases s.len(),
{
    if s.len() == 0 { assert(bare(s) =~= seq![]); } else if dec(s) is Some {
        let t = s.drop_first();
        lemma_bare(t);
        let (x, r) = (s[0]->By_0, dec(t)->Some_0);
        let v = dec(s)->Some_0;
        assert(v == x as nat + 256 * r);
        assert(v % 256 == x && v / 256 == r);
        assert(enc(v, s.len(), None) =~= bare(s)) by { assert(bare(s) =~= seq![AB::By(x, None)] + bare(t)); };
    }
}

/// The scalar in the window, without its provenance.
#[verifier::loop_isolation(false)]
fn x_bare(bs: &Vec<XB>, off: usize, n: usize, out: &mut Vec<XB>, at: usize) -> (r: bool)
    requires off + n <= bs@.len(), at + n <= old(out)@.len(),
    ensures final(out)@.len() == old(out)@.len(), ({
        let w = vbs(bs@).subrange(off as int, off + n);
        if r { dec(w) is Some && vbs(final(out)@) == over(vbs(old(out)@), at as nat, enc(dec(w)->Some_0, n as nat, None)) } else { dec(w) is None }
    }),
{
    let ghost w = vbs(bs@).subrange(off as int, off + n);
    let ghost o0 = vbs(out@);
    let (bl, ol) = (bs.len(), out.len());
    let mut i: usize = 0;
    while i < n
        invariant i <= n, bl == bs@.len(), ol == out@.len(), off + n <= bl, at + n <= ol, ol == o0.len(), w == vbs(bs@).subrange(off as int, off + n),
            forall|j: int| 0 <= j < i ==> (#[trigger] w[j]) is By,
            forall|j: int| 0 <= j < ol ==> vb(#[trigger] out@[j]) == if at <= j < at + i { bare(w)[j - at] } else { o0[j] },
        decreases n - i,
    {
        proof { assert(w[i as int] == vb(bs@[off + i])); }
        match &bs[off + i] {
            XB::By(x, _) => { out.set(at + i, XB::By(*x, None)); },
            XB::Un => { proof { lemma_dec_none(w, i as int); } return false; },
        }
        i += 1;
    }
    proof { lemma_dec_some(w); lemma_bare(w); assert(vbs(out@) =~= over(o0, at as nat, bare(w))); }
    true
}

pub fn x_prim_ok(r: &RigidTy, v: u128) -> (b: bool)
    ensures forall|m: MirCrate, t: Ty| rigid(m, t) == Some(*r) ==> b == #[trigger] prim_ok(m, t, v as nat),
{
    match r { RigidTy::Bool => v <= 1, RigidTy::Char => v < 0xd800 || (0xe000 <= v && v < 0x11_0000), _ => true }
}

pub fn x_counts(c: &Cx, p: Ty) -> (r: bool)
    requires cx_ok(*c),
    ensures r == counts(*c.m, p),
{
    matches!(x_rigid(c, p), Some(RigidTy::Slice(_) | RigidTy::Str))
}

/// `norm_ptr` on a window.
fn x_norm_ptr(c: &Cx, t: Ty, bs: &Vec<XB>, off: usize, n: usize, out: &mut Vec<XB>, at: usize) -> (r: X<()>)
    requires cx_ok(*c), off + n <= bs@.len(), at + n <= old(out)@.len(), szal(*c.m, t) matches Some((k, _)) && k == n,
    ensures win(r, norm_ptr(*c.m, t, vbs(bs@).subrange(off as int, off + n)), old(out)@, final(out)@, at as nat, n as nat),
{
    let ghost w0 = vbs(bs@).subrange(off as int, off + n);
    let ghost o0 = vbs(out@);
    let _ = (bs.len(), out.len());
    let (w, p, r) = match (x_wide(c, t), x_pointee(c, t), x_rigid(c, t)) { (Some(w), Some(p), Some(r)) => (w, p, r), _ => return unsup() };
    proof {
        assert(part(w0, 0, 8) =~= vbs(bs@).subrange(off as int, off + 8));
        if w { assert(part(w0, 8, 8) =~= vbs(bs@).subrange(off + 8, off + 8 + 8)); }
    }
    let a = match x_dec_pv(bs, off) { Some(a) => a, None => return ub(Uk::Invalid) };
    let md = if w { match x_dec_pv(bs, off + 8) { Some(d) => d, None => return ub(Uk::Invalid) } } else { x_word(0) };
    if !matches!(r, RigidTy::RawPtr(_, _)) {
        if a.addr == 0 { return ub(Uk::Invalid); }
        match (x_al_of(c, p), x_rigid(c, p)) {
            (Some(al), _) => {
                if a.addr % al != 0 { return ub(Uk::Invalid); }
                if w { if let Some(z) = x_stride(c, p) {
                    proof { assert(md.addr as nat * z as nat == (md.addr as u128 as nat) * (z as u128 as nat)); assert(md.addr * z <= 0xffff_ffff_ffff_ffff * 0xffff_ffff_ffff_ffff) by (nonlinear_arith) requires md.addr <= 0xffff_ffff_ffff_ffff, z <= 0xffff_ffff_ffff_ffff; }
                    if md.addr as u128 * z as u128 > 0x7fff_ffff_ffff_ffff { return ub(Uk::Invalid); }
                } }
            },
            (None, Some(RigidTy::Dynamic(_, _))) => {},
            _ => return unsup(),
        }
    }
    let ea = x_enc_pv(&a);
    x_over(out, at, &ea);
    if w {
        let md = if x_counts(c, p) { x_word(md.addr) } else { md };
        let ed = x_enc_pv(&md);
        x_over(out, at + 8, &ed);
        proof { assert(over(over(o0, at as nat, vbs(ea@)), (at + 8) as nat, vbs(ed@)) =~= over(o0, at as nat, vbs(ea@) + vbs(ed@))); }
    }
    Ok(())
}

proof fn lemma_flds_err(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, fuel: nat, k: nat, n: nat)
    requires k <= n <= ts.len(), norm_flds(m, ts, os, bs, fuel, k) is Err,
    ensures norm_flds(m, ts, os, bs, fuel, n) == norm_flds(m, ts, os, bs, fuel, k),
    decreases n - k,
{
    if k < n { lemma_flds_err(m, ts, os, bs, fuel, k, (n - 1) as nat); }
}

proof fn lemma_elems_err(m: MirCrate, e: Ty, z: nat, bs: Seq<AB>, fuel: nat, k: nat, n: nat)
    requires k <= n, norm_elems(m, e, z, bs, fuel, k) is Err,
    ensures norm_elems(m, e, z, bs, fuel, n) == norm_elems(m, e, z, bs, fuel, k),
    decreases n - k,
{
    if k < n { lemma_elems_err(m, e, z, bs, fuel, k, (n - 1) as nat); }
}

/// The window made uninitialised.
fn x_clear(out: &mut Vec<XB>, at: usize, n: usize)
    requires at + n <= old(out)@.len(),
    ensures final(out)@.len() == old(out)@.len(), vbs(final(out)@) == over(vbs(old(out)@), at as nat, blank(n as nat)),
{
    let ghost o0 = vbs(out@);
    let ol = out.len();
    let mut i: usize = 0;
    while i < n
        invariant i <= n, ol == out@.len(), at + n <= ol, ol == o0.len(), forall|j: int| 0 <= j < ol ==> vb(#[trigger] out@[j]) == if at <= j < at + i { AB::Un } else { o0[j] },
        decreases n - i,
    {
        out.set(at + i, XB::Un);
        i += 1;
    }
    proof { assert(vbs(out@) =~= over(o0, at as nat, blank(n as nat))); }
}

/// `norm_flds` of all fields, on a window.
fn x_norm_flds(c: &Cx, ts: &Vec<Ty>, os: &Vec<MachineSize>, bs: &Vec<XB>, off: usize, n: usize, out: &mut Vec<XB>, at: usize, fuel: usize) -> (r: X<()>)
    requires cx_ok(*c), off + n <= bs@.len(), at + n <= old(out)@.len(),
    ensures win(r, norm_flds(*c.m, ts@, os@, vbs(bs@).subrange(off as int, off + n), fuel as nat, ts@.len()), old(out)@, final(out)@, at as nat, n as nat),
    decreases fuel, 1nat,
{
    let ghost w = vbs(bs@).subrange(off as int, off + n);
    let ghost o0 = vbs(out@);
    let ghost f = fuel as nat;
    let (bl, ol) = (bs.len(), out.len());
    x_clear(out, at, n);
    let mut k: usize = 0;
    let ghost mut acc: Seq<AB> = blank(n as nat);
    while k < ts.len()
        invariant k <= ts@.len(), cx_ok(*c), bl == bs@.len(), ol == out@.len(), ol == old(out)@.len(), off + n <= bl, at + n <= ol, ol == o0.len(), f == fuel as nat,
            w == vbs(bs@).subrange(off as int, off + n), acc.len() == n,
            norm_flds(*c.m, ts@, os@, w, f, k as nat) == Ok::<Seq<AB>, Er>(acc), vbs(out@) == over(o0, at as nat, acc),
        decreases ts.len() - k,
    {
        let ghost g = norm_flds(*c.m, ts@, os@, w, f, (k + 1) as nat);
        let (o, z) = match (x_off_at(os, k), x_szal(c, ts[k])) {
            (Some(o), Some((z, _))) => (o, z),
            _ => { proof { assert(g is Err); lemma_flds_err(*c.m, ts@, os@, w, f, (k + 1) as nat, ts@.len()); } return unsup(); },
        };
        if o > n || z > n - o { proof { assert(g is Err); lemma_flds_err(*c.m, ts@, os@, w, f, (k + 1) as nat, ts@.len()); } return unsup(); }
        proof { assert(part(w, o as nat, z as nat) =~= vbs(bs@).subrange(off + o, off + o + z)); }
        let ghost o1 = vbs(out@);
        match x_norm(c, ts[k], bs, off + o, z, out, at + o, fuel) {
            Ok(_) => {},
            Err(h) => { proof { if h is E { assert(g is Err); lemma_flds_err(*c.m, ts@, os@, w, f, (k + 1) as nat, ts@.len()); } } return Err(h); },
        }
        proof {
            let x = norm(*c.m, ts@[k as int], part(w, o as nat, z as nat), f)->Ok_0;
            lemma_over_window(o0, at as nat, acc, o as nat, x);
            acc = over(acc, o as nat, x);
        }
        k += 1;
    }
    Ok(())
}

/// `norm_elems` of all `cnt` elements, on a window.
fn x_norm_elems(c: &Cx, e: Ty, z: usize, bs: &Vec<XB>, off: usize, n: usize, out: &mut Vec<XB>, at: usize, fuel: usize, cnt: u64) -> (r: X<()>)
    requires cx_ok(*c), off + n <= bs@.len(), at + n <= old(out)@.len(),
    ensures win(r, norm_elems(*c.m, e, z as nat, vbs(bs@).subrange(off as int, off + n), fuel as nat, cnt as nat), old(out)@, final(out)@, at as nat, n as nat),
    decreases fuel, 1nat,
{
    let ghost w = vbs(bs@).subrange(off as int, off + n);
    let ghost o0 = vbs(out@);
    let ghost f = fuel as nat;
    let (bl, ol) = (bs.len(), out.len());
    x_clear(out, at, n);
    let mut k: u64 = 0;
    let mut o: usize = 0;
    let ghost mut acc: Seq<AB> = blank(n as nat);
    proof { assert(0 * z == 0) by (nonlinear_arith); }
    while k < cnt
        invariant k <= cnt, o == k * z, o <= n, cx_ok(*c), bl == bs@.len(), ol == out@.len(), ol == old(out)@.len(), off + n <= bl, at + n <= ol, ol == o0.len(), f == fuel as nat,
            w == vbs(bs@).subrange(off as int, off + n), acc.len() == n,
            norm_elems(*c.m, e, z as nat, w, f, k as nat) == Ok::<Seq<AB>, Er>(acc), vbs(out@) == over(o0, at as nat, acc),
        decreases cnt - k,
    {
        let ghost g = norm_elems(*c.m, e, z as nat, w, f, (k + 1) as nat);
        proof { assert((k + 1) * z == k * z + z) by (nonlinear_arith); }
        if z > n - o { proof { assert(g is Err); lemma_elems_err(*c.m, e, z as nat, w, f, (k + 1) as nat, cnt as nat); } return unsup(); }
        proof { assert(part(w, o as nat, z as nat) =~= vbs(bs@).subrange(off + o, off + o + z)); }
        match x_norm(c, e, bs, off + o, z, out, at + o, fuel) {
            Ok(_) => {},
            Err(h) => { proof { if h is E { assert(g is Err); lemma_elems_err(*c.m, e, z as nat, w, f, (k + 1) as nat, cnt as nat); } } return Err(h); },
        }
        proof {
            let x = norm(*c.m, e, part(w, o as nat, z as nat), f)->Ok_0;
            lemma_over_window(o0, at as nat, acc, o as nat, x);
            acc = over(acc, o as nat, x);
        }
        k += 1;
        o += z;
    }
    Ok(())
}

/// The `Adt` case of `norm`.
fn x_norm_adt(c: &Cx, t: Ty, l: &LayoutShape, bs: &Vec<XB>, off: usize, n: usize, out: &mut Vec<XB>, at: usize, f: usize) -> (r: X<()>)
    requires cx_ok(*c), off + n <= bs@.len(), at + n <= old(out)@.len(), layout(*c.m, t) == Some(*l), szal(*c.m, t) matches Some((k, _)) && k == n,
        rigid(*c.m, t) matches Some(RigidTy::Adt(_, _)),
    ensures win(r, norm(*c.m, t, vbs(bs@).subrange(off as int, off + n), (f + 1) as nat), old(out)@, final(out)@, at as nat, n as nat),
    decreases f, 2nat,
{
    let ghost w = vbs(bs@).subrange(off as int, off + n);
    let ghost o0 = vbs(out@);
    let row = match x_row(c, t) { Some(row) => row, None => return unsup() };
    if matches!(row.kind, AdtKind::Union) { x_move(out, at, bs, off, n); return Ok(()); }
    let k = x_active(c, t, bs, off, n)?;
    match (x_fld_tys(c, t, k), x_var_offs(l, k)) {
        (Some(ts), Some(os)) => {
            if ts.len() != os.len() { return unsup(); }
            x_norm_flds(c, ts, os, bs, off, n, out, at, f)?;
            proof {
                let x = norm_flds(*c.m, ts@, os@, w, f as nat, ts@.len())->Ok_0;
                lemma_over_window(o0, at as nat, x, 0, seq![]);
            }
            let ghost o1 = vbs(out@);
            let r = x_set_tag(c, t, k, out, at, n);
            proof {
                if r is Ok {
                    let x = norm_flds(*c.m, ts@, os@, w, f as nat, ts@.len())->Ok_0;
                    let y = set_tag(*c.m, t, k as nat, x)->Ok_0;
                    assert(over(o1, at as nat, y) =~= over(o0, at as nat, y));
                }
            }
            r
        },
        _ => unsup(),
    }
}

/// **`norm`** of the `n` bytes at `off`, into the window of `out` at `at`.
pub fn x_norm(c: &Cx, t: Ty, bs: &Vec<XB>, off: usize, n: usize, out: &mut Vec<XB>, at: usize, fuel: usize) -> (r: X<()>)
    requires cx_ok(*c), off + n <= bs@.len(), at + n <= old(out)@.len(),
    ensures win(r, norm(*c.m, t, vbs(bs@).subrange(off as int, off + n), fuel as nat), old(out)@, final(out)@, at as nat, n as nat),
    decreases fuel, 0nat,
{
    let ghost w = vbs(bs@).subrange(off as int, off + n);
    let ghost o0 = vbs(out@);
    let _ = (bs.len(), out.len());
    if fuel == 0 { return unsup(); }
    let f = fuel - 1;
    let (z, r, l) = match (x_szal(c, t), x_rigid(c, t), x_layout(c, t)) { (Some((z, _)), Some(r), Some(l)) => (z, r, l), _ => return unsup() };
    if n != z { return unsup(); }
    if let Some(it) = x_prim_of(r) {
        if n != x_pbytes(&it) { return unsup(); }
        if matches!(r, RigidTy::Bool | RigidTy::Char) {
            match x_dec(bs, off, n) { Some(v) => if !x_prim_ok(r, v) { return ub(Uk::Invalid); }, None => return ub(Uk::Invalid) }
        }
        proof { broadcast use lemma_enc; }
        return if x_bare(bs, off, n, out, at) { Ok(()) } else { ub(Uk::Invalid) };
    }
    match r {
        RigidTy::Ref(_, _, _) | RigidTy::RawPtr(_, _) => x_norm_ptr(c, t, bs, off, n, out, at),
        RigidTy::FnPtr(_) => {
            if n != 8 { proof { assert(dec_pv(w) is None); } return ub(Uk::Invalid); }
            match x_dec_pv(bs, off) {
                Some(p) => if p.addr == 0 { ub(Uk::Invalid) } else { let e = x_enc_pv(&p); x_over(out, at, &e); Ok(()) },
                None => ub(Uk::Invalid),
            }
        },
        RigidTy::FnDef(_, _) => if n == 0 { proof { assert(over(o0, at as nat, w) =~= o0); } Ok(()) } else { unsup() },
        RigidTy::Never => ub(Uk::Invalid),
        RigidTy::Pat(base, _) => {
            x_norm(c, *base, bs, off, n, out, at, f)?;
            match x_scalar_range(l)? {
                Some((lo, hi)) => {
                    let raw = matches!(x_rigid(c, *base), Some(RigidTy::RawPtr(_, _)));
                    let k = if n == 16 && raw { 8 } else { n };
                    if k > 16 { return Err(Halt::Gave); }
                    proof { assert(part(w, 0, k as nat) =~= vbs(bs@).subrange(off as int, off + k)); }
                    match x_dec(bs, off, k) {
                        Some(v) => if if lo <= hi { lo <= v && v <= hi } else { lo <= v || v <= hi } { Ok(()) } else { ub(Uk::Invalid) },
                        None => ub(Uk::Invalid),
                    }
                },
                None => Ok(()),
            }
        },
        RigidTy::Array(_, _) => match (x_elem(c, t), x_arr_len(c, t)) {
            (Some((e, z)), Some(cnt)) => x_norm_elems(c, e, z, bs, off, n, out, at, f, cnt),
            _ => unsup(),
        },
        RigidTy::Tuple(_) | RigidTy::Closure(_, _) => match (x_fld_tys(c, t, 0), x_offs_of(&l.fields)) {
            (Some(ts), Some(os)) => if ts.len() == os.len() { x_norm_flds(c, ts, os, bs, off, n, out, at, f) } else { unsup() },
            _ => unsup(),
        },
        RigidTy::Adt(_, _) => x_norm_adt(c, t, l, bs, off, n, out, at, f),
        _ => unsup(),
    }
}

/// `tnorm` of the `n` bytes at `off`.
pub fn x_tnorm_at(c: &Cx, t: Ty, bs: &Vec<XB>, off: usize, n: usize) -> (r: X<Vec<XB>>)
    requires cx_ok(*c), off + n <= bs@.len(),
    ensures match r {
        Ok(x) => tnorm(*c.m, t, vbs(bs@).subrange(off as int, off + n)) == Ok::<Seq<AB>, Er>(vbs(x@)) && x@.len() == n,
        Err(h) => herr(h, tnorm(*c.m, t, vbs(bs@).subrange(off as int, off + n))),
    },
{
    let mut out = x_blank(n);
    x_norm(c, t, bs, off, n, &mut out, 0, c.fuel)?;
    proof { let x = tnorm(*c.m, t, vbs(bs@).subrange(off as int, off + n))->Ok_0; assert(over(blank(n as nat), 0, x) =~= x); }
    Ok(out)
}

pub fn x_tnorm(c: &Cx, t: Ty, bs: &Vec<XB>) -> (r: X<Vec<XB>>)
    requires cx_ok(*c),
    ensures match r { Ok(x) => tnorm(*c.m, t, vbs(bs@)) == Ok::<Seq<AB>, Er>(vbs(x@)) && x@.len() == bs@.len(), Err(h) => herr(h, tnorm(*c.m, t, vbs(bs@))) },
{
    proof { assert(vbs(bs@).subrange(0, bs@.len() as int) =~= vbs(bs@)); }
    x_tnorm_at(c, t, bs, 0, bs.len())
}

// ------------------------------------------------------------------ building

/// An exec value: `EV`.
pub struct XEV { pub ty: Ty, pub bs: Vec<XB> }

pub open spec fn vev(v: XEV) -> EV { EV { ty: v.ty, bs: vbs(v.bs@) } }

pub open spec fn vevs(s: Seq<XEV>) -> Seq<EV> { Seq::new(s.len(), |i: int| vev(s[i])) }

proof fn lemma_build_err(os: Seq<MachineSize>, vs: Seq<EV>, n: nat, j: nat, k: nat)
    requires j <= k <= vs.len(), build(os, vs, n, j) is Err,
    ensures build(os, vs, n, k) == build(os, vs, n, j),
    decreases k - j,
{
    if j < k { lemma_build_err(os, vs, n, j, (k - 1) as nat); }
}

/// `build` of the values from `from` on.
pub fn x_build(os: &Vec<MachineSize>, vs: &Vec<XEV>, from: usize, n: usize) -> (r: X<Vec<XB>>)
    requires from <= vs@.len(),
    ensures ({ let v = vevs(vs@).subrange(from as int, vs@.len() as int); match r { Ok(x) => build(os@, v, n as nat, v.len()) == Ok::<Seq<AB>, Er>(vbs(x@)) && x@.len() == n, Err(h) => herr(h, build(os@, v, n as nat, v.len())) } }),
{
    let ghost v = vevs(vs@).subrange(from as int, vs@.len() as int);
    let mut out = x_blank(n);
    let vl = vs.len();
    let mut k: usize = 0;
    while k < vl - from
        invariant k <= vl - from, vl == vs@.len(), from <= vl, v == vevs(vs@).subrange(from as int, vs@.len() as int), out@.len() == n, build(os@, v, n as nat, k as nat) == Ok::<Seq<AB>, Er>(vbs(out@)),
        decreases vl - from - k,
    {
        let ghost g = build(os@, v, n as nat, (k + 1) as nat);
        proof { assert(v[k as int] == vev(vs@[from + k])); }
        let o = match x_off_at(os, k) { Some(o) => o, None => { proof { assert(g is Err); lemma_build_err(os@, v, n as nat, (k + 1) as nat, v.len()); } return unsup(); } };
        let b = &vs[from + k].bs;
        if o > n || b.len() > n - o { proof { assert(g is Err); lemma_build_err(os@, v, n as nat, (k + 1) as nat, v.len()); } return unsup(); }
        x_over(&mut out, o, b);
        k += 1;
    }
    Ok(out)
}

pub fn x_build_all(os: &Vec<MachineSize>, vs: &Vec<XEV>, n: usize) -> (r: X<Vec<XB>>)
    ensures match r { Ok(x) => build(os@, vevs(vs@), n as nat, vs@.len()) == Ok::<Seq<AB>, Er>(vbs(x@)) && x@.len() == n, Err(h) => herr(h, build(os@, vevs(vs@), n as nat, vs@.len())) },
{
    proof { assert(vevs(vs@).subrange(0, vs@.len() as int) =~= vevs(vs@)); }
    x_build(os, vs, 0, n)
}

pub fn x_frozen(c: &Cx, t: Ty, fuel: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r == frozen(*c.m, t, fuel as nat),
    decreases fuel, 0nat,
{
    if fuel == 0 { return false; }
    let f = fuel - 1;
    match x_rigid(c, t) {
        Some(r) => match r {
            RigidTy::Dynamic(_, _) => false,
            RigidTy::Tuple(ts) => x_frozens(c, ts, f),
            RigidTy::Array(e, _) => x_frozen(c, *e, f),
            RigidTy::Slice(e) => x_frozen(c, *e, f),
            RigidTy::Closure(_, g) => match x_upvars(c, g) { Some(ts) => {
                let r = x_frozens(c, ts, f);
                proof {
                    if !r { let k = choose|k: int| 0 <= k < ts@.len() && !frozen(*c.m, #[trigger] ts@[k], f as nat); assert(!frozen(*c.m, upvars(*c.m, *g)->Some_0[k], f as nat)); }
                }
                r
            }, None => false },
            RigidTy::Adt(_, _) => match x_row(c, t) {
                Some(a) => {
                    if bytes_eq(a.name.as_slice(), b"std::cell::UnsafeCell") { return false; }
                    x_frozen_vars(c, &a.variants, f)
                },
                None => false,
            },
            _ => true,
        },
        None => false,
    }
}

fn x_frozen_vars(c: &Cx, vs: &Vec<AdtVariant>, f: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r == (forall|k: int, i: int| 0 <= k < vs@.len() && 0 <= i < vs@[k].fields@.len() ==> frozen(*c.m, #[trigger] vs@[k].fields@[i], f as nat)),
    decreases f, 2nat,
{
    let mut k: usize = 0;
    while k < vs.len()
        invariant k <= vs@.len(), cx_ok(*c), forall|j: int, i: int| 0 <= j < k && 0 <= i < vs@[j].fields@.len() ==> frozen(*c.m, #[trigger] vs@[j].fields@[i], f as nat),
        decreases vs.len() - k,
    {
        if !x_frozens(c, &vs[k].fields, f) { return false; }
        k += 1;
    }
    true
}

fn x_frozens(c: &Cx, ts: &Vec<Ty>, f: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r == (forall|k: int| 0 <= k < ts@.len() ==> frozen(*c.m, #[trigger] ts@[k], f as nat)),
    decreases f, 1nat,
{
    let mut k: usize = 0;
    while k < ts.len()
        invariant k <= ts@.len(), cx_ok(*c), forall|j: int| 0 <= j < k ==> frozen(*c.m, #[trigger] ts@[j], f as nat),
        decreases ts.len() - k,
    {
        if !x_frozen(c, ts[k], f) { return false; }
        k += 1;
    }
    true
}

} // verus!
