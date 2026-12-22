//! **The check of a certificate, by running code**: places, operands, rvalues and statements, as `leak_ca` has them.
use crate::eval_tab::*;
#[cfg(verus_keep_ghost)]
use crate::leak_cp::*;
use crate::leak_ct::*;
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, layout, offs_of, rigid, tfuel};
#[cfg(verus_keep_ghost)]
use crate::sem_eff::*;
use crate::sem_eff_okx::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use crate::sem_eff_xt::x_tag_at;
use vstd::prelude::*;

use crate::leak_ca::*;
use crate::leak_xa::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::*;

use crate::leak_xb::*;
#[cfg(verus_keep_ghost)]
use crate::leak_rv::*;
#[cfg(verus_keep_ghost)]
use crate::leak_rval::*;
#[cfg(verus_keep_ghost)]
use crate::look::lemma_find;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;

verus! {

/// `Ap`, by running code.
pub struct Xa { pub d: Pd, pub ty: Ty, pub var: Option<usize>, pub wide: bool }

pub open spec fn av(a: Xa) -> Ap { Ap { d: a.d, ty: a.ty, var: onat(a.var), wide: a.wide } }

/// The cells of several values.
pub open spec fn vw(ks: Seq<Cv>) -> Seq<Cs> { Seq::new(ks.len(), |i: int| ks[i]@) }

pub fn x_at0(k: usize) -> (d: Pd) ensures d == at0(k) { Pd { reg: k, lo: 0, hi: 1, st: 1 } }

pub fn x_wd() -> (d: Pd) ensures d == wd() { Pd { reg: 0, lo: 0, hi: 1, st: 1 } }

pub fn x_aptr(l: &Cv) -> (r: Option<Pd>) ensures r == aptr(l@) {
    if l.len() != 8 { None } else if x_pubw(l) { Some(x_wd()) } else { x_ptr(l) }
}

pub fn x_aptrs(l: &Cv) -> (r: Option<(Pd, bool)>) ensures r == aptrs(l@) {
    if l.len() == 8 { match x_aptr(l) { Some(d) => Some((d, false)), None => None } }
    else if l.len() == 16 { if !x_pubw(&x_csub(l, 8, 8)) { None } else { match x_aptr(&x_csub(l, 0, 8)) { Some(d) => Some((d, true)), None => None } } }
    else { None }
}

// ------------------------------------------------------------------ places

fn x_foff(cx: &Cx, l: &LayoutShape, ty: Ty, var: Option<usize>, i: usize) -> (r: Option<usize>)
    requires cx_ok(*cx),
    ensures onat(r) == foff(*cx.m, *l, ty, onat(var), i as nat),
{
    match var {
        Some(k) => match x_var_offs(l, k) { Some(os) => x_off_at(os, i), None => None },
        None => match &l.fields {
            FieldsShape::Union(_) => if matches!(x_plain(cx, ty), Some(true)) { Some(0) } else { None },
            FieldsShape::Arbitrary { .. } => if !matches!(x_plain(cx, ty), Some(false)) || !matches!(l.variants, VariantsShape::Single { .. }) { None } else { match x_var_offs(l, 0) { Some(os) => x_off_at(os, i), None => None } },
            _ => None,
        },
    }
}

fn x_afld(cx: &Cx, c: &Cert, a: &Xa, i: usize, ft: Ty) -> (r: Option<Xa>)
    requires cx_ok(*cx),
    ensures r matches Some(q) ==> afld(*c, *cx.m, av(*a), i as nat, ft) == Some(av(q)),
{
    let l = t_layout(cx.m, cx.tb, a.ty)?;
    let fl = t_layout(cx.m, cx.tb, ft)?;
    let o = x_foff(cx, l, a.ty, a.var, i)?;
    if !x_unsz(fl) { let r = x_in(c, &a.d)?; Some(Xa { d: x_padd(r, &a.d, o), ty: ft, var: None, wide: false }) }
    else if a.d.reg == 0 { Some(Xa { d: x_wd(), ty: ft, var: None, wide: a.wide }) } else { None }
}

fn x_aelem(cx: &Cx, c: &Cert, a: &Xa) -> (r: Option<Xa>)
    requires cx_ok(*cx),
    ensures r matches Some(q) ==> aelem(*c, *cx.m, av(*a)) == Some(av(q)),
{
    let (e, z) = x_elem(cx, a.ty)?;
    let r = x_in(c, &a.d)?;
    let n = if a.wide { None } else { x_arr_len(cx, a.ty) };
    Some(Xa { d: x_pstep(r, &a.d, z, n)?, ty: e, var: None, wide: false })
}

/// Element `k` of what `a` is.
fn x_aat(cx: &Cx, c: &Cert, a: &Xa, k: u64, z: usize) -> (r: Option<Pd>)
    requires cx_ok(*cx),
    ensures r matches Some(d) ==> d == padd(reg_of(*c, a.d.reg as nat), a.d, k as nat * z as nat),
{
    if k > usize::MAX as u64 { return None; }
    let h = k as usize;
    assert(h as nat * z as nat == k as nat * z as nat);
    let x = h.checked_mul(z)?;
    let r = x_in(c, &a.d)?;
    Some(x_padd(r, &a.d, x))
}

fn x_aproj(cx: &Cx, c: &Cert, b: &Body, ls: &Vec<usize>, a: &Xa, pe: &ProjectionElem) -> (r: Option<Xa>)
    requires cx_ok(*cx),
    ensures r matches Some(q) ==> aproj(*c, *cx.m, *b, ls@, av(*a), *pe) == Some(av(q)),
{
    match pe {
        ProjectionElem::Deref => {
            let q = x_pointee(cx, a.ty)?;
            let l = x_rd(cx, c, &a.d, a.ty)?;
            let (d, w) = x_aptrs(&l)?;
            Some(Xa { d, ty: q, var: None, wide: w })
        },
        ProjectionElem::Field(i, ft) => x_afld(cx, c, a, *i, *ft),
        ProjectionElem::Index(x) => {
            if *x >= ls.len() || *x >= b.locals.len() || x_prim(cx, b.locals[*x].ty).is_none() { return None; }
            let l = x_rd(cx, c, &x_at0(ls[*x]), b.locals[*x].ty)?;
            if x_nos(&l) { x_aelem(cx, c, a) } else { None }
        },
        ProjectionElem::ConstantIndex { offset, from_end, .. } => {
            let (e, z) = x_elem(cx, a.ty)?;
            if !*from_end { Some(Xa { d: x_aat(cx, c, a, *offset, z)?, ty: e, var: None, wide: false }) } else {
                match (a.wide, x_arr_len(cx, a.ty)) {
                    (false, Some(n)) => if *offset <= n { Some(Xa { d: x_aat(cx, c, a, n - *offset, z)?, ty: e, var: None, wide: false }) } else { None },
                    _ => x_aelem(cx, c, a),
                }
            }
        },
        ProjectionElem::Subslice { from, .. } => { let (_, z) = x_elem(cx, a.ty)?; Some(Xa { d: x_aat(cx, c, a, *from, z)?, ty: a.ty, var: a.var, wide: a.wide }) },
        ProjectionElem::Downcast(k) => Some(Xa { d: a.d, ty: a.ty, var: Some(*k), wide: a.wide }),
        _ => None,
    }
}

pub fn x_aplace(cx: &Cx, c: &Cert, b: &Body, ls: &Vec<usize>, p: &Place) -> (r: Option<Xa>)
    requires cx_ok(*cx),
    ensures r matches Some(q) ==> aplace(*c, *cx.m, *b, ls@, *p) == Some(av(q)),
{
    if p.local >= ls.len() || p.local >= b.locals.len() { return None; }
    let mut a = Xa { d: x_at0(ls[p.local]), ty: b.locals[p.local].ty, var: None, wide: false };
    let ghost a0 = av(a);
    for i in 0..p.projection.len()
        invariant cx_ok(*cx), aprojs(*c, *cx.m, *b, ls@, a0, p.projection@, i as nat) == Some(av(a)),
    {
        a = x_aproj(cx, c, b, ls, &a, &p.projection[i])?;
    }
    Some(a)
}

// ------------------------------------------------------------------ operands

fn x_prov(a: &Allocation, i: usize) -> (r: bool)
    ensures r == (prov_row(*a, i as nat) is Some),
{
    let ghost p = |r: (usize, AllocId)| r.0 <= i as nat && (i as nat) < r.0 + 8;
    let v = &a.provenance.ptrs;
    for k in 0..v.len()
        invariant *v == a.provenance.ptrs, p == (|r: (usize, AllocId)| r.0 <= i as nat && (i as nat) < r.0 + 8), forall|j: int| 0 <= j < k ==> !p(#[trigger] v@[j]),
    {
        if v[k].0 <= i && i - v[k].0 < 8 {
            proof { assert(p(v@[k as int])); lemma_find(v@, p, k as nat); }
            return true;
        }
    }
    proof { lemma_find(v@, p, v@.len()); }
    false
}

pub fn x_wcells(o: &ConstOperand, n: usize) -> (r: Cv) ensures r@ == wcells(*o, n as nat) {
    match &o.const_.kind {
        ConstantKind::Allocated(a) => {
            let mut v: Cv = Vec::with_capacity(n);
            for i in 0..n
                invariant o.const_.kind == ConstantKind::Allocated(*a), v@.len() == i, forall|j: int| 0 <= j < i ==> v@[j] == wcells(*o, n as nat)[j],
            {
                v.push(if x_prov(a, i) { Cell::W } else { Cell::N });
            }
            assert(v@ =~= wcells(*o, n as nat));
            v
        },
        _ => x_fill(Cell::N, n),
    }
}

pub fn x_kcells(o: &ConstOperand, n: usize) -> (r: Cv) ensures r@ == kcells(*o, n as nat) {
    match &o.const_.kind {
        ConstantKind::Allocated(a) => {
            if a.bytes.len() != n || a.provenance.ptrs.len() != 0 { return x_fill(Cell::N, n); }
            let mut v: Cv = Vec::with_capacity(n);
            for i in 0..n
                invariant o.const_.kind == ConstantKind::Allocated(*a), a.bytes@.len() == n, v@.len() == i, forall|j: int| 0 <= j < i ==> (#[trigger] a.bytes@[j]) is Some && v@[j] == Cell::K(a.bytes@[j]->Some_0),
            {
                match a.bytes[i] { Some(x) => { v.push(Cell::K(x)); }, None => { return x_fill(Cell::N, n); } }
            }
            assert(v@ =~= kcells(*o, n as nat));
            v
        },
        _ => x_fill(Cell::N, n),
    }
}

pub fn x_aop(cx: &Cx, c: &Cert, b: &Body, ls: &Vec<usize>, x: &Operand) -> (r: Option<Cv>)
    requires cx_ok(*cx),
    ensures r matches Some(v) ==> aop(*c, *cx.m, *b, ls@, *x) == Some(v@),
{
    match x {
        Operand::Copy(p) | Operand::Move(p) => { let a = x_aplace(cx, c, b, ls, p)?; x_rd(cx, c, &a.d, a.ty) },
        Operand::Constant(o) => {
            let (n, _) = x_szal(cx, o.const_.ty)?;
            if x_prim(cx, o.const_.ty).is_some() { Some(x_kcells(o, n)) } else { x_tc(cx, o.const_.ty, &x_wcells(o, n), cx.tf) }
        },
        Operand::RuntimeChecks(_) => Some(x_fill(Cell::N, 1)),
        _ => None,
    }
}

pub fn x_aops(cx: &Cx, c: &Cert, b: &Body, ls: &Vec<usize>, xs: &Vec<Operand>) -> (r: Option<Vec<Cv>>)
    requires cx_ok(*cx),
    ensures r matches Some(v) ==> aops(*c, *cx.m, *b, ls@, xs@) == Some(vw(v@)) && v@.len() == xs@.len(),
{
    let mut v: Vec<Cv> = Vec::with_capacity(xs.len());
    for i in 0..xs.len()
        invariant cx_ok(*cx), v@.len() == i, forall|j: int| 0 <= j < i ==> aop(*c, *cx.m, *b, ls@, #[trigger] xs@[j]) == Some(v@[j]@),
    {
        let k = x_aop(cx, c, b, ls, &xs[i])?;
        v.push(k);
    }
    assert(aops(*c, *cx.m, *b, ls@, xs@)->Some_0 =~= vw(v@));
    Some(v)
}

pub fn x_aty(cx: &Cx, c: &Cert, b: &Body, ls: &Vec<usize>, x: &Operand) -> (r: Option<Ty>)
    requires cx_ok(*cx),
    ensures r matches Some(t) ==> aty(*c, *cx.m, *b, ls@, *x) == Some(t),
{
    match x { Operand::Copy(p) | Operand::Move(p) => Some(x_aplace(cx, c, b, ls, p)?.ty), Operand::Constant(o) => Some(o.const_.ty), _ => None }
}

pub fn x_apub(cx: &Cx, c: &Cert, b: &Body, ls: &Vec<usize>, x: &Operand) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> apub(*c, *cx.m, *b, ls@, *x),
{
    match x_aop(cx, c, b, ls, x) { Some(l) => x_nos(&l), None => false }
}

// ------------------------------------------------------------------ rvalues

pub fn x_num(n: usize, p: bool) -> (r: Cv) ensures r@ == num(n as nat, p) { x_fill(if p { Cell::N } else { Cell::S }, n) }

pub fn x_num_len(cx: &Cx, t: Ty, n: usize) -> (r: bool)
    requires cx_ok(*cx),
    ensures r == num_len(*cx.m, t, n as nat),
{
    match x_prim(cx, t) { Some(it) => n == x_pbytes(&it), None => false }
}

pub fn x_apw(a: &Xa) -> (r: Cv) ensures r@ == apw(av(*a)) { let l = x_pw(a.d); if a.wide { x_app(l, &x_fill(Cell::W, 8)) } else { l } }

fn x_abin(cx: &Cx, c: &Cert, op: &BinOp, l: &Cv, r: &Cv, dt: Ty, n: usize) -> (o: Option<Cv>)
    requires cx_ok(*cx),
    ensures o matches Some(v) ==> abin(*c, *cx.m, *op, l@, r@, dt, n as nat) == Some(v@),
{
    if matches!(op, BinOp::Offset) {
        let d = x_aptr(l)?;
        let q = x_pointee(cx, dt)?;
        let (z, _) = x_szal(cx, q)?;
        if n != 8 || !x_nos(r) { return None; }
        if x_alnn(l) { Some(x_fill(Cell::N, 8)) } else { let g = x_in(c, &d)?; Some(x_pw(x_pstep(g, &d, z, None)?)) }
    } else {
        let one = if matches!(op, BinOp::Cmp) { n == 1 } else { x_num_len(cx, dt, n) };
        if !one { return None; }
        let p = x_nos(r);
        if x_nos(l) && p { return Some(x_num(n, true)); }
        if matches!(op, BinOp::Div | BinOp::Rem) || matches!(op, BinOp::Shl | BinOp::ShlUnchecked | BinOp::Shr | BinOp::ShrUnchecked) && !p { None } else { Some(x_num(n, false)) }
    }
}

fn x_aun(cx: &Cx, op: &UnOp, l: &Cv, dt: Ty, n: usize) -> (o: Option<Cv>)
    requires cx_ok(*cx),
    ensures o matches Some(v) ==> aun(*cx.m, *op, l@, dt, n as nat) == Some(v@),
{
    if matches!(op, UnOp::PtrMetadata) {
        if !x_nos(l) { return None; }
        if l.len() == 16 && n == 8 { let k = x_csub(l, 8, 8); if x_pubw(&k) { Some(k) } else { None } } else if l.len() == 8 && n == 0 { let v: Cv = Vec::new(); assert(v@ =~= seq![]); Some(v) } else { None }
    } else if x_num_len(cx, dt, n) { Some(x_num(n, x_nos(l))) } else { None }
}

pub fn x_same(l: &Cv) -> (r: Cv) ensures r@ == l@ { let v = x_csub(l, 0, l.len()); assert(v@ =~= l@); v }

fn x_acast(cx: &Cx, ck: &CastKind, l: &Cv, to: Ty, n: usize) -> (o: Option<Cv>)
    requires cx_ok(*cx),
    ensures o matches Some(v) ==> acast(*cx.m, *ck, l@, to, n as nat) == Some(v@),
{
    match ck {
        CastKind::IntToInt => if x_num_len(cx, to, n) { Some(x_num(n, x_nos(l))) } else { None },
        CastKind::PtrToPtr => {
            if !x_nos(l) { return None; }
            if l.len() == n { Some(x_same(l)) } else if l.len() == 16 && n == 8 { let k = x_csub(l, 0, 8); if x_aptr(&k).is_some() { Some(k) } else { None } } else { None }
        },
        CastKind::PointerExposeAddress => if x_nos(l) && x_num_len(cx, to, n) { Some(x_num(n, true)) } else { None },
        CastKind::Transmute => x_tc(cx, to, l, cx.tf),
        CastKind::Subtype | CastKind::FnPtrToPtr => if x_nos(l) { Some(x_same(l)) } else { None },
        CastKind::PointerCoercion(pc) => match pc {
            PointerCoercion::MutToConstPointer | PointerCoercion::ArrayToPointer | PointerCoercion::UnsafeFnPointer => if x_nos(l) { Some(x_same(l)) } else { None },
            PointerCoercion::ReifyFnPointer(_) | PointerCoercion::ClosureFnPointer(_) => if x_nos(l) { Some(x_fill(Cell::W, 8)) } else { None },
            PointerCoercion::Unsize => if x_aptr(l).is_some() { Some(x_app(x_same(l), &x_fill(Cell::W, 8))) } else { None },
            _ => None,
        },
        _ => None,
    }
}

/// Offsets that are all there.
pub open spec fn ofs(v: Seq<usize>) -> Seq<Option<nat>> { Seq::new(v.len(), |i: int| Some(v[i] as nat)) }

pub fn x_offs(os: &Vec<MachineSize>, n: usize) -> (r: Option<Vec<usize>>)
    ensures r matches Some(v) ==> v@.len() == n && ofs(v@) == Seq::new(n as nat, |i: int| off_at(os@, i as nat)),
{
    let mut v: Vec<usize> = Vec::with_capacity(n);
    for i in 0..n
        invariant v@.len() == i, forall|j: int| 0 <= j < i ==> off_at(os@, j as nat) == Some(#[trigger] v@[j] as nat),
    {
        let o = x_off_at(os, i)?;
        v.push(o);
    }
    assert(ofs(v@) =~= Seq::new(n as nat, |i: int| off_at(os@, i as nat)));
    Some(v)
}

fn x_strides(z: usize, n: usize) -> (r: Option<Vec<usize>>)
    ensures r matches Some(v) ==> v@.len() == n && ofs(v@) == strides(z as nat, n as nat),
{
    let mut v: Vec<usize> = Vec::with_capacity(n);
    for i in 0..n
        invariant v@.len() == i, forall|j: int| 0 <= j < i ==> #[trigger] v@[j] as int == j * z,
    {
        let o = i.checked_mul(z)?;
        v.push(o);
    }
    assert(ofs(v@) =~= strides(z as nat, n as nat));
    Some(v)
}

/// Values side by side.
pub fn x_build(os: &Vec<usize>, ks: &Vec<Cv>, n: usize) -> (r: Option<Cv>)
    ensures r matches Some(v) ==> abuild(ofs(os@), vw(ks@), n as nat, ks@.len()) == Some(v@) && v@.len() == n,
{
    if os.len() != ks.len() { return None; }
    let mut a = x_fill(Cell::N, n);
    for i in 0..ks.len()
        invariant os@.len() == ks@.len(), a@.len() == n, nok(a@), abuild(ofs(os@), vw(ks@), n as nat, i as nat) == Some(a@),
    {
        if os[i] > n || ks[i].len() > n - os[i] { return None; }
        x_cput(&mut a, os[i], &ks[i]);
        assert(vw(ks@)[i as int] == ks@[i as int]@ && ofs(os@)[i as int] == Some(os@[i as int] as nat));
    }
    Some(a)
}

fn x_agg_at(cx: &Cx, ak: &AggregateKind, n: usize, dt: Ty) -> (r: Option<Vec<usize>>)
    requires cx_ok(*cx),
    ensures r matches Some(v) ==> agg_at(*cx.m, *ak, n as nat, dt) == Some(ofs(v@)),
{
    match ak {
        AggregateKind::Array(_) => { let (_, z) = x_elem(cx, dt)?; x_strides(z, n) },
        AggregateKind::Tuple | AggregateKind::Closure(_, _) => { let y = t_layout(cx.m, cx.tb, dt)?; let os = x_offs_of(&y.fields)?; x_offs(os, n) },
        AggregateKind::Adt(_, k, _, _, act) => match act {
            Some(_) => x_strides(0, n),
            None => { let y = t_layout(cx.m, cx.tb, dt)?; let os = x_var_offs(y, *k)?; x_offs(os, n) },
        },
        _ => None,
    }
}

pub fn x_tag_in(cx: &Cx, t: Ty, n: usize) -> (r: bool)
    requires cx_ok(*cx),
    ensures r == tag_in(*cx.m, t, n as nat),
{
    match t_layout(cx.m, cx.tb, t) { Some(l) => match x_tag_at(l) { Some((o, z, _)) => o <= n && z <= n - o, None => true }, None => true }
}

fn x_aagg(cx: &Cx, ak: &AggregateKind, ks: &Vec<Cv>, dt: Ty, n: usize) -> (o: Option<Cv>)
    requires cx_ok(*cx),
    ensures o matches Some(v) ==> aagg(*cx.m, *ak, vw(ks@), dt, n as nat) == Some(v@),
{
    if matches!(ak, AggregateKind::RawPtr(_, _)) {
        if ks.len() == 2 && x_aptr(&ks[0]).is_some() && ks[1].len() <= 8 && x_pubw(&ks[1]) { Some(x_app(x_same(&ks[0]), &ks[1])) } else { None }
    } else if !x_tag_in(cx, dt, n) { None } else {
        let os = x_agg_at(cx, ak, ks.len(), dt)?;
        let v = x_build(&os, ks, n)?;
        Some(x_mend(&v))
    }
}

fn x_arep(l: &Cv, n: usize) -> (o: Option<Cv>)
    ensures o matches Some(v) ==> arep(l@, n as nat) == Some(v@),
{
    if l.len() == 0 { return if n == 0 { Some(x_same(l)) } else { None }; }
    if n % l.len() != 0 { return None; }
    let mut v: Cv = Vec::with_capacity(n);
    for i in 0..n
        invariant l@.len() > 0, v@.len() == i, forall|j: int| 0 <= j < i ==> v@[j] == l@[j % l@.len() as int],
    {
        v.push(l[i % l.len()]);
    }
    assert(v@ =~= arep(l@, n as nat)->Some_0);
    Some(v)
}

fn x_arv(cx: &Cx, c: &Cert, b: &Body, ls: &Vec<usize>, rv: &Rvalue, dt: Ty, n: usize) -> (o: Option<Cv>)
    requires cx_ok(*cx),
    ensures o matches Some(v) ==> arv(*c, *cx.m, *b, ls@, *rv, dt, n as nat) == Some(v@),
{
    match rv {
        Rvalue::Use(x, _) => x_aop(cx, c, b, ls, x),
        Rvalue::BinaryOp(op, x, y) => { let l = x_aop(cx, c, b, ls, x)?; let r = x_aop(cx, c, b, ls, y)?; x_abin(cx, c, op, &l, &r, dt, n) },
        Rvalue::CheckedBinaryOp(_, x, y) => { let l = x_aop(cx, c, b, ls, x)?; let r = x_aop(cx, c, b, ls, y)?; Some(x_num(n, x_nos(&l) && x_nos(&r))) },
        Rvalue::UnaryOp(op, x) => { let l = x_aop(cx, c, b, ls, x)?; x_aun(cx, op, &l, dt, n) },
        Rvalue::Cast(ck, x, to) => { let l = x_aop(cx, c, b, ls, x)?; x_acast(cx, ck, &l, *to, n) },
        Rvalue::Aggregate(ak, xs) => { let ks = x_aops(cx, c, b, ls, xs)?; x_aagg(cx, ak, &ks, dt, n) },
        Rvalue::Repeat(x, _) => { let l = x_aop(cx, c, b, ls, x)?; x_arep(&l, n) },
        Rvalue::Ref(_, _, p) => Some(x_apw(&x_aplace(cx, c, b, ls, p)?)),
        Rvalue::Reborrow(_, _, p) => Some(x_apw(&x_aplace(cx, c, b, ls, p)?)),
        Rvalue::AddressOf(_, p) => Some(x_apw(&x_aplace(cx, c, b, ls, p)?)),
        Rvalue::Len(p) => if x_aplace(cx, c, b, ls, p).is_some() && x_num_len(cx, dt, n) { Some(x_num(n, true)) } else { None },
        Rvalue::Discriminant(p) => { let a = x_aplace(cx, c, b, ls, p)?; if x_atag(cx, c, &a.d, a.ty) && x_num_len(cx, dt, n) { Some(x_num(n, true)) } else { None } },
        Rvalue::CopyForDeref(p) => { let a = x_aplace(cx, c, b, ls, p)?; x_rd(cx, c, &a.d, a.ty) },
        _ => None,
    }
}

pub fn x_arval(cx: &Cx, c: &Cert, b: &Body, ls: &Vec<usize>, rv: &Rvalue, dt: Ty) -> (o: Option<Cv>)
    requires cx_ok(*cx),
    ensures o matches Some(v) ==> arval(*c, *cx.m, *b, ls@, *rv, dt) == Some(v@),
{
    let (n, _) = x_szal(cx, dt)?;
    let k = x_arv(cx, c, b, ls, rv, dt, n)?;
    if k.len() == n { Some(k) } else { None }
}

// ------------------------------------------------------------------ statements

pub fn x_ls_ok(cx: &Cx, c: &Cert, b: &Body, ls: &Vec<usize>) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> ls_ok(*c, *cx.m, *b, ls@),
{
    if ls.len() != b.locals.len() { return false; }
    for x in 0..ls.len()
        invariant
            cx_ok(*cx), ls@.len() == b.locals@.len(),
            forall|y: int| 0 <= y < x ==> (#[trigger] ls@[y]) < c.regs@.len() && (!reg_of(*c, ls@[y] as nat).rep ==> (szal(*cx.m, b.locals@[y].ty) matches Some((n, _)) ==> n == reg_of(*c, ls@[y] as nat).cells@.len())),
    {
        if ls[x] >= c.regs.len() { return false; }
        let r = &c.regs[ls[x]];
        if !r.rep { if let Some((n, _)) = x_szal(cx, b.locals[x].ty) { if n != r.cells.len() { return false; } } }
    }
    true
}

fn x_acno(cx: &Cx, c: &Cert, b: &Body, ls: &Vec<usize>, x: &CopyNonOverlapping) -> (r: Option<()>)
    requires cx_ok(*cx),
    ensures r is Some ==> acno(*c, *cx.m, *b, ls@, *x),
{
    if !x_apub(cx, c, b, ls, &x.count) { return None; }
    let l = x_aop(cx, c, b, ls, &x.src)?;
    let r = x_aop(cx, c, b, ls, &x.dst)?;
    let t = x_aty(cx, c, b, ls, &x.src)?;
    let (d1, _) = x_aptrs(&l)?;
    let (d2, _) = x_aptrs(&r)?;
    let q = x_pointee(cx, t)?;
    let (z, _) = x_szal(cx, q)?;
    if x_mv(c, &d1, &d2, z, None) { Some(()) } else { None }
}

pub fn x_astmt(cx: &Cx, c: &Cert, b: &Body, ls: &Vec<usize>, s: &StatementKind) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> astmt(*c, *cx.m, *b, ls@, *s),
{
    match s {
        StatementKind::Assign(p, rv) => match x_aplace(cx, c, b, ls, p) { Some(a) => match x_arval(cx, c, b, ls, rv, a.ty) { Some(k) => x_wr(c, &a.d, &k), None => false }, None => false },
        StatementKind::SetDiscriminant { place, .. } => match x_aplace(cx, c, b, ls, place) {
            Some(a) => match x_szal(cx, a.ty) { Some((n, _)) => a.d.reg < c.regs.len() && x_tag_in(cx, a.ty, n) && x_nok(&c.regs[a.d.reg].cells), None => false },
            None => false,
        },
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) => x_apub(cx, c, b, ls, x),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(x)) => x_acno(cx, c, b, ls, x).is_some(),
        _ => true,
    }
}

} // verus!
