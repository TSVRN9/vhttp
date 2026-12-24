//! The executable twin of `sem_eff`, part seven: the calls answered without a body (`sem_eff_leaf`).
#![allow(unused_variables)] // some are read by proofs only
use crate::interp_arith::*;
use crate::json::bytes_eq;
#[cfg(verus_keep_ghost)]
use crate::look::lemma_find;
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, in_range, layout, offs_of, rigid, tfuel};
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
use crate::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_sys::sys_leaf;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use crate::sem_eff_xb::*;
use crate::sem_eff_xe::*;
use crate::sem_eff_xm::*;
use crate::sem_eff_xs::*;
use crate::sem_eff_xt::*;
use crate::sem_eff_xv::*;
#[cfg(verus_keep_ghost)]
use crate::sem_heap::apart;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{binop, bits, ival, signed, trunc};
use ctcore::syntax::{BinOp as COp, IntTy as CTy};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ which calls

pub fn x_intrinsic(p: &[u8]) -> (r: Option<Leaf>)
    ensures r == intrinsic(p@),
{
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

pub fn x_extern_leaf(k: &[u8]) -> (r: Option<Leaf>)
    ensures r == extern_leaf(k@),
{
    if bytes_eq(k, b"alloc::alloc::__rust_alloc") { Some(Leaf::Alloc) }
    else if bytes_eq(k, b"alloc::alloc::__rust_alloc_zeroed") { Some(Leaf::AllocZ) }
    else if bytes_eq(k, b"alloc::alloc::__rust_realloc") { Some(Leaf::Realloc) }
    else if bytes_eq(k, b"alloc::alloc::__rust_dealloc") { Some(Leaf::Dealloc) }
    else if bytes_eq(k, b"alloc::alloc::__rust_no_alloc_shim_is_unstable_v2") || bytes_eq(k, b"core::core_arch::x86::sse2::pause") { Some(Leaf::Nop) }
    else if bytes_eq(k, b"os_static::glue::rt_sys6") { Some(Leaf::Syscall) }
    else if bytes_eq(k, b"os_static::glue::rt_exit") { Some(Leaf::Exit) }
    else { None }
}

pub fn x_leaf_of(x: &Inst) -> (r: Option<Leaf>)
    ensures r == leaf_of(*x),
{
    match &x.kind {
        InstanceKind::Intrinsic => if bytes_eq(x.krate.as_slice(), b"core") { x_intrinsic(x.path.as_slice()) } else { None },
        InstanceKind::Item => if x.body.is_none() { x_extern_leaf(x.key.as_slice()) } else { None },
        _ => None,
    }
}

// ------------------------------------------------------------------ arguments

pub fn x_ptr_arg(v: &XEV) -> (r: X<XPV>)
    ensures r_pv(r, ptr_arg(vev(*v))),
{
    Ok(x_split(&v.bs)?.0)
}

#[verifier::loop_isolation(false)]
pub fn x_ty_arg(g: Option<&GenericArgs>) -> (r: Option<Ty>)
    ensures r == ty_arg(match g { Some(g) => Some(*g), None => None }),
{
    let g = match g { Some(g) => g, None => return None };
    let ghost p = |x: GenericArgKind| x is Type;
    let mut k: usize = 0;
    while k < g.0.len()
        invariant k <= g.0@.len(), p == (|x: GenericArgKind| x is Type), forall|j: int| 0 <= j < k ==> !p(#[trigger] g.0@[j]),
        decreases g.0.len() - k,
    {
        if let GenericArgKind::Type(t) = &g.0[k] { proof { lemma_find(g.0@, p, k as nat); } return Some(*t); }
        k += 1;
    }
    proof { lemma_find(g.0@, p, k as nat); }
    None
}

pub fn x_at_ty(p: &XPV, t: Ty) -> (r: XPl)
    ensures vpl(r) == at_ty(vpv(*p), t),
{
    XPl { p: cp_pv(p), meta: None, ty: t, var: None, bad: false }
}

// ------------------------------------------------------------------ memory intrinsics

fn x_apart(a: u64, n: u64, c: u64, k: u64) -> (r: bool)
    ensures r == apart(a as nat, n as nat, c as nat, k as nat),
{
    a as u128 + n as u128 <= c as u128 || c as u128 + k as u128 <= a as u128
}

/// `n * z`, below `2^64`.
fn x_mul(n: u64, z: usize) -> (r: Option<u64>)
    ensures r matches Some(k) ==> k == n * z,
{
    proof { assert(n * z <= 0xffff_ffff_ffff_ffff * 0xffff_ffff_ffff_ffff) by (nonlinear_arith) requires n <= 0xffff_ffff_ffff_ffff, z <= 0xffff_ffff_ffff_ffff; }
    let k = n as u128 * z as u128;
    if k <= 0xffff_ffff_ffff_ffff { Some(k as u64) } else { None }
}

pub fn x_copy_mem(c: &Cx, mem: &mut XMem, t: Ty, src: &XPV, dst: &XPV, n: u64, apart_only: bool) -> (r: X<()>)
    requires st_ok(*c, *old(mem)),
    ensures st_ok(*c, *final(mem)), r_mem(r, *final(mem), copy_mem(*c.m, ev(c.env), old(mem).g@, t, vpv(*src), vpv(*dst), n as nat, apart_only)),
{
    let (z, al) = match x_szal(c, t) { Some(x) => x, None => return unsup() };
    let k = match x_mul(n, z) { Some(k) => k, None => return Err(Halt::Gave) };
    if apart_only && k > 0 && !x_apart(src.addr, k, dst.addr, k) { return ub(Uk::Alias); }
    let bs = x_load(c.env.strict, mem, src, k, al)?;
    x_store(c.env.strict, mem, dst, &bs, al)
}

pub fn x_swap(c: &Cx, mem: &mut XMem, t: Ty, p: &XPV, q: &XPV) -> (r: X<()>)
    requires st_ok(*c, *old(mem)),
    ensures st_ok(*c, *final(mem)), r_mem(r, *final(mem), swap(*c.m, ev(c.env), old(mem).g@, t, vpv(*p), vpv(*q))),
{
    hide(get);
    hide(set);
    let (a, b) = (x_at_ty(p, t), x_at_ty(q, t));
    let x = x_get(c, mem, &a)?;
    let y = x_get(c, mem, &b)?;
    let n = x.bs.len() as u64;
    if n > 0 && !x_apart(p.addr, n, q.addr, n) { return ub(Uk::Alias); }
    x_set(c, mem, &a, &y.bs)?;
    x_set(c, mem, &b, &x.bs)
}

fn x_inhabiteds(c: &Cx, ts: &Vec<Ty>, fuel: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r == (forall|k: int| 0 <= k < ts@.len() ==> inhabited(*c.m, #[trigger] ts@[k], fuel as nat)),
    decreases fuel, 1nat,
{
    let mut k: usize = 0;
    while k < ts.len()
        invariant k <= ts@.len(), cx_ok(*c), forall|j: int| 0 <= j < k ==> inhabited(*c.m, #[trigger] ts@[j], fuel as nat),
        decreases ts.len() - k,
    {
        if !x_inhabited(c, ts[k], fuel) { return false; }
        k += 1;
    }
    true
}

fn x_inhabited_vars(c: &Cx, vs: &Vec<AdtVariant>, f: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r == (forall|k: int, i: int| 0 <= k < vs@.len() && 0 <= i < vs@[k].fields@.len() ==> inhabited(*c.m, #[trigger] vs@[k].fields@[i], f as nat)),
    decreases f, 2nat,
{
    let mut k: usize = 0;
    while k < vs.len()
        invariant k <= vs@.len(), cx_ok(*c), forall|j: int, i: int| 0 <= j < k && 0 <= i < vs@[j].fields@.len() ==> inhabited(*c.m, #[trigger] vs@[j].fields@[i], f as nat),
        decreases vs.len() - k,
    {
        if !x_inhabiteds(c, &vs[k].fields, f) { return false; }
        k += 1;
    }
    true
}

pub fn x_inhabited(c: &Cx, t: Ty, fuel: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r == inhabited(*c.m, t, fuel as nat),
    decreases fuel, 0nat,
{
    if fuel == 0 { return false; }
    let (r, l) = match (x_rigid(c, t), x_layout(c, t)) { (Some(r), Some(l)) => (r, l), _ => return false };
    if matches!(r, RigidTy::Never) || matches!(l.variants, VariantsShape::Empty) { return false; }
    match r {
        RigidTy::Array(x, _) => matches!(x_arr_len(c, t), Some(0)) || x_inhabited(c, *x, fuel - 1),
        RigidTy::Tuple(ts) => x_inhabiteds(c, ts, fuel - 1),
        RigidTy::Adt(_, _) => match x_row(c, t) { Some(a) => !matches!(a.kind, AdtKind::Struct) || x_inhabited_vars(c, &a.variants, fuel - 1), None => false },
        _ => true,
    }
}

// ------------------------------------------------------------------ integer intrinsics

fn x_ones(v: u128, n: u32) -> (r: u32)
    ensures r as nat == ones(v as nat, n as nat), r <= n,
    decreases n,
{
    if n == 0 { 0 } else { (v % 2) as u32 + x_ones(v / 2, n - 1) }
}

fn x_zeros(v: u128, n: u32) -> (r: u32)
    ensures r as nat == zeros(v as nat, n as nat), r <= n,
    decreases n,
{
    if n == 0 || v % 2 == 1 { 0 } else { 1 + x_zeros(v / 2, n - 1) }
}

fn x_leads(v: u128, n: u32) -> (r: u32)
    requires n <= 128,
    ensures r as nat == leads(v as nat, n as nat), r <= n,
    decreases n,
{
    if n == 0 { return 0; }
    proof { vstd::bits::lemma_u128_shr_is_div(v, (n - 1) as u128); }
    if (v >> (n - 1)) % 2 == 1 { 0 } else { 1 + x_leads(v, n - 1) }
}

/// `clamp` of the sum (`sub`: the difference) of two readings.
fn x_sat(it: &CTy, a: u128, c: u128, sub: bool) -> (r: u128)
    ensures r == clamp(*it, if sub { ival(*it, a) - ival(*it, c) } else { ival(*it, a) + ival(*it, c) }),
{
    proof { lemma_md(*it); lemma_read(*it, a); lemma_read(*it, c); reveal(binop); }
    let ghost p = pow2(bits(*it)) as int;
    if x_exact(if sub { 1 } else { 0 }, it, a, c) { return binop_exec(if sub { &COp::Sub } else { &COp::Add }, it, a, c); }
    let h = half_exec(it);
    if is_signed(it) {
        if x_ival(it, a) < 0 {
            proof { vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(-(h as int), p, -1, h as int); }
            h
        } else {
            proof { vstd::arithmetic::div_mod::lemma_small_mod((h - 1) as nat, p as nat); }
            h - 1
        }
    } else if sub { 0 } else {
        proof { vstd::arithmetic::div_mod::lemma_small_mod((p - 1) as nat, p as nat); }
        (h - 1) + h
    }
}

/// `Vec::reverse`, of bytes.
fn x_rev(bs: &Vec<XB>) -> (r: Vec<XB>)
    ensures vbs(r@) == vbs(bs@).reverse(),
{
    let n = bs.len();
    let mut out: Vec<XB> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, n == bs@.len(), out@.len() == i, forall|j: int| 0 <= j < i ==> vb(#[trigger] out@[j]) == vb(bs@[n - 1 - j]),
        decreases n - i,
    {
        out.push(cp_b(&bs[n - 1 - i]));
        i += 1;
    }
    proof { assert(vbs(out@) =~= vbs(bs@).reverse()); }
    out
}

/// `exact_div` of unsigned integers; nothing for signed ones.
fn x_exact_div(it: &CTy, a: u128, c: u128) -> (r: X<Vec<XB>>)
    ensures r_bs(r, { let (x, y) = (ival(*it, a), ival(*it, c)); if y == 0 || !in_range(*it, x / y) || x % y != 0 { Err(Er::Ub(Uk::Arith)) } else { Ok(enc_int(*it, trunc(*it, x / y))) } }),
{
    proof { lemma_md(*it); lemma_read(*it, a); lemma_read(*it, c); }
    if is_signed(it) { return Err(Halt::Gave); }
    let (x, y) = (uval_exec(it, a), uval_exec(it, c));
    if y == 0 || x % y != 0 { return ub(Uk::Arith); }
    let q = x / y;
    proof {
        assert(0 <= x as int / y as int <= x) by (nonlinear_arith) requires x >= 0, y >= 1;
        vstd::arithmetic::div_mod::lemma_small_mod(q as nat, pow2(bits(*it)));
    }
    Ok(x_enc_int(it, q))
}

pub fn x_int_leaf(c: &Cx, l: &Leaf, vs: &Vec<XEV>) -> (r: X<Vec<XB>>)
    requires cx_ok(*c),
    ensures r_bs(r, int_leaf(*c.m, *l, vevs(vs@))),
{
    if vs.len() == 0 { return unsup(); }
    proof { assert(vevs(vs@)[0] == vev(vs@[0])); if vs@.len() == 2 { assert(vevs(vs@)[1] == vev(vs@[1])); } }
    let it = match x_prim(c, vs[0].ty) { Some(it) => it, None => return unsup() };
    let a = x_int_val(&vs[0].bs)?;
    let b = if vs.len() == 2 { x_int_val(&vs[1].bs)? } else { 0 };
    match l {
        Leaf::SatAdd => Ok(x_enc_int(&it, x_sat(&it, a, b, false))),
        Leaf::SatSub => Ok(x_enc_int(&it, x_sat(&it, a, b, true))),
        Leaf::Ctpop => Ok(x_num(x_ones(a, bits_exec(&it)) as u64, 4)),
        Leaf::Cttz => if a == 0 { ub(Uk::Arith) } else { Ok(x_num(x_zeros(a, bits_exec(&it)) as u64, 4)) },
        Leaf::Ctlz => Ok(x_num(x_leads(a, bits_exec(&it)) as u64, 4)),
        Leaf::Bswap => Ok(x_rev(&vs[0].bs)),
        Leaf::ExactDiv => x_exact_div(&it, a, b),
        _ => unsup(),
    }
}

// ------------------------------------------------------------------ pointer intrinsics

pub fn x_ptr_dist(c: &Cx, mem: &XMem, t: Ty, p: &XPV, q: &XPV) -> (r: X<Vec<XB>>)
    requires st_ok(*c, *mem),
    ensures r_bs(r, ptr_dist(*c.m, mem.g@, t, vpv(*p), vpv(*q))),
{
    let z = match x_szal(c, t) { Some((z, _)) => z as u64, None => return unsup() };
    if z == 0 { return Err(Halt::E(Er::Panic)); }
    if p.addr == q.addr { return Ok(x_num(0, 8)); }
    match (x_target(mem, p, 0), x_target(mem, q, 0)) {
        (Some((i, _)), Some((j, _))) => if i == j && q.addr <= p.addr && (p.addr - q.addr) % z == 0 { Ok(x_num((p.addr - q.addr) / z, 8)) } else { ub(Uk::Arith) },
        _ => ub(Uk::Pointer),
    }
}

pub fn x_arith_offset(c: &Cx, t: Ty, p: &XPV, i: u128) -> (r: X<Vec<XB>>)
    requires cx_ok(*c),
    ensures r_bs(r, arith_offset(*c.m, t, vpv(*p), i)),
{
    let z = match x_szal(c, t) { Some((z, _)) => z, None => return unsup() };
    proof { lemma_md(CTy::Isize); lemma_read(CTy::Isize, i); }
    let v = x_ival(&CTy::Isize, i);
    proof {
        let (x, y) = (v as int, z as int);
        assert(-0x8000_0000_0000_0000 * 0xffff_ffff_ffff_ffff <= x * y <= 0x8000_0000_0000_0000 * 0xffff_ffff_ffff_ffff) by (nonlinear_arith)
            requires -0x8000_0000_0000_0000 <= x < 0x8000_0000_0000_0000, 0 <= y <= 0xffff_ffff_ffff_ffff;
    }
    let ghost m = 0x1_0000_0000_0000_0000int;
    let d = v * z as i128;
    let ghost s = p.addr + d;
    // the magnitude of a negative sum is taken from the modulus
    let r = if d >= 0 { (p.addr as u128 + d as u128) % 0x1_0000_0000_0000_0000 } else {
        let k = (-d) as u128 % 0x1_0000_0000_0000_0000;
        let w = (p.addr as u128 + (0x1_0000_0000_0000_0000 - k)) % 0x1_0000_0000_0000_0000;
        proof {
            let q = (-d) as int / m;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod((-d) as int, m);
            assert(p.addr + (m - k) == s + m * (q + 1)) by (nonlinear_arith) requires -d == m * q + k, s == p.addr + d;
            vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(q + 1, s, m);
        }
        w
    };
    Ok(x_enc_pv(&XPV { addr: r as u64, prov: cp_op(&p.prov) }))
}

fn x_plain(bs: &Vec<XB>) -> (r: bool)
    ensures r == (forall|i: int| 0 <= i < vbs(bs@).len() ==> (#[trigger] vbs(bs@)[i]) is By && vbs(bs@)[i]->By_1 is None),
{
    let mut i: usize = 0;
    while i < bs.len()
        invariant i <= bs@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] vbs(bs@)[j]) is By && vbs(bs@)[j]->By_1 is None,
        decreases bs.len() - i,
    {
        proof { assert(vbs(bs@)[i as int] == vb(bs@[i as int])); }
        if !matches!(&bs[i], XB::By(_, None)) { return false; }
        i += 1;
    }
    true
}

pub fn x_raw_eq(x: &Vec<XB>, y: &Vec<XB>) -> (r: X<Vec<XB>>)
    ensures r_bs(r, raw_eq(vbs(x@), vbs(y@))),
{
    if x_plain(x) && x_plain(y) { Ok(x_num(if x_eq(x, y) { 1 } else { 0 }, 1)) } else { ub(Uk::Invalid) }
}

// ------------------------------------------------------------------ atomics

pub fn x_cxchg(c: &Cx, mem: &mut XMem, t: Ty, p: &XPV, was: &XEV, new: &XEV, rt: Ty) -> (r: X<Vec<XB>>)
    requires st_ok(*c, *old(mem)),
    ensures st_ok(*c, *final(mem)), match r {
        Ok(bs) => cxchg(*c.m, ev(c.env), old(mem).g@, t, vpv(*p), vev(*was), vev(*new), rt) == Ok::<(Mem, Seq<AB>), Er>((final(mem).g@, vbs(bs@))),
        Err(h) => herr(h, cxchg(*c.m, ev(c.env), old(mem).g@, t, vpv(*p), vev(*was), vev(*new), rt)),
    },
{
    hide(get);
    hide(set);
    hide(build);
    let pl = x_at_ty(p, t);
    let x = x_get(c, mem, &pl)?;
    let (n, os) = match (x_szal(c, rt), x_layout(c, rt)) { (Some((n, _)), Some(l)) => match x_offs_of(&l.fields) { Some(os) => (n, os), None => return unsup() }, _ => return unsup() };
    if x.bs.len() > 16 || was.bs.len() > 16 { return Err(Halt::Gave); }
    proof { assert(vbs(x.bs@).subrange(0, x.bs@.len() as int) =~= vbs(x.bs@)); assert(vbs(was.bs@).subrange(0, was.bs@.len() as int) =~= vbs(was.bs@)); }
    let (a, b) = match (x_dec(&x.bs, 0, x.bs.len()), x_dec(&was.bs, 0, was.bs.len())) { (Some(a), Some(b)) => (a, b), _ => return ub(Uk::Invalid) };
    let f = XEV { ty: t, bs: x_num(if a == b { 1 } else { 0 }, 1) };
    let bs = x_build2(os, x, f, n)?;
    if a == b { x_set(c, mem, &pl, &new.bs)?; }
    if os.len() == 2 { Ok(bs) } else { unsup() }
}

// ------------------------------------------------------------------ the allocator

pub open spec fn r_mp(r: X<XPV>, mem: XMem, s: Result<(Mem, PV), Er>) -> bool { match r { Ok(p) => s == Ok::<(Mem, PV), Er>((mem.g@, vpv(p))), Err(h) => herr(h, s) } }

/// The null answer.
fn x_refuse(c: &Cx, mem: &mut XMem) -> (r: X<XPV>)
    requires st_ok(*c, *old(mem)),
    ensures r matches Err(h) ==> h is Gave, r matches Ok(p) ==> st_ok(*c, *final(mem)) && vpv(p) == word(0) && final(mem).g@ == refused(old(mem).g@),
{
    x_add_dead(mem, Ghost(Obj { addr: 0, size: 0, align: 1, live: false, kind: OKind::Heap, wr: false, bytes: seq![] }))?;
    Ok(x_word(0))
}

pub fn x_heap_alloc(c: &Cx, mem: &mut XMem, n: u64, al: u64, fill: Vec<XB>) -> (r: X<XPV>)
    requires st_ok(*c, *old(mem)), fill@.len() == n,
    ensures r is Ok ==> st_ok(*c, *final(mem)), r_mp(r, *final(mem), heap_alloc(ev(c.env), old(mem).g@, n as nat, al as nat, vbs(fill@))),
{
    if n == 0 || al == 0 { return ub(Uk::Alloc); }
    if n > c.env.lim { return x_refuse(c, mem); }
    match x_pick(mem.top, c.env.base, n, al) { Some(_) => {}, None => return x_refuse(c, mem) }
    let k = fill.len();
    let (id, a) = x_new(mem, c.env.base, k, al, OKind::Heap, fill)?;
    Ok(x_obj_pv(a, id))
}

fn x_is_heap(k: &OKind) -> (r: bool)
    ensures r == (*k is Heap),
{
    matches!(k, OKind::Heap)
}

pub fn x_block_of(c: &Cx, mem: &XMem, p: &XPV, n: u64, al: u64) -> (r: X<u32>)
    requires st_ok(*c, *mem),
    ensures match r {
        Ok(id) => block_of(ev(c.env), mem.g@, vpv(*p), n as nat, al as nat) == Ok::<nat, Er>(id as nat) && id < mem.objs@.len() && mem.objs@[id as int] is Some
            && mem.g@.objs[id as int] == vobj(*mem.objs@[id as int]->Some_0) && mem.objs@[id as int]->Some_0.bytes@.len() == n,
        Err(h) => herr(h, block_of(ev(c.env), mem.g@, vpv(*p), n as nat, al as nat)),
    },
{
    match x_target(mem, p, n) {
        Some((id, off)) => match &mem.objs[id as usize] {
            Some(o) => if x_is_heap(&o.kind) && off == 0 && o.bytes.len() as u64 == n && o.align == al { if c.env.strict && x_since(p) != 0 { ub(Uk::Alias) } else { Ok(id) } } else { ub(Uk::Alloc) },
            None => Err(Halt::Gave),
        },
        None => ub(Uk::Alloc),
    }
}

pub fn x_dealloc(c: &Cx, mem: &mut XMem, p: &XPV, n: u64, al: u64) -> (r: X<()>)
    requires st_ok(*c, *old(mem)),
    ensures st_ok(*c, *final(mem)), r_mem(r, *final(mem), dealloc(ev(c.env), old(mem).g@, vpv(*p), n as nat, al as nat)),
{
    let id = x_block_of(c, mem, p, n, al)?;
    x_kill(mem, id as usize);
    Ok(())
}

/// The first `k` bytes, then uninitialised ones up to `n`.
fn x_resize(bs: &Vec<XB>, n: usize) -> (r: Vec<XB>)
    ensures r@.len() == n, vbs(r@) == Seq::new(n as nat, |i: int| if i < bs@.len() { vbs(bs@)[i] } else { AB::Un }),
{
    let mut out: Vec<XB> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, out@.len() == i, forall|j: int| 0 <= j < i ==> vb(#[trigger] out@[j]) == if j < bs@.len() { vbs(bs@)[j] } else { AB::Un },
        decreases n - i,
    {
        out.push(if i < bs.len() { cp_b(&bs[i]) } else { XB::Un });
        i += 1;
    }
    proof { assert(vbs(out@) =~= Seq::new(n as nat, |i: int| if i < bs@.len() { vbs(bs@)[i] } else { AB::Un })); }
    out
}

/// `usize::MAX` is only known to be at least `2^32 - 1`.
fn x_usize(n: u64) -> (r: X<usize>)
    ensures r matches Ok(k) ==> k == n, r matches Err(h) ==> h is Gave,
{
    if n as u128 <= usize::MAX as u128 { Ok(n as usize) } else { Err(Halt::Gave) }
}

pub fn x_realloc(c: &Cx, mem: &mut XMem, p: &XPV, n: u64, al: u64, n2: u64) -> (r: X<XPV>)
    requires st_ok(*c, *old(mem)),
    ensures r is Ok ==> st_ok(*c, *final(mem)), r_mp(r, *final(mem), realloc(ev(c.env), old(mem).g@, vpv(*p), n as nat, al as nat, n2 as nat)),
{
    let id = x_block_of(c, mem, p, n, al)?;
    let ghost g = mem.g@;
    let ghost k = kill(g, id as nat);
    proof {
        let d = Obj { live: false, ..g.objs[id as int] };
        assert(mshape(k) =~= mshape(g).update(id as int, oshape(d)));
        assert(mshape(g)[id as int] == oshape(g.objs[id as int]));
        lemma_top_update(mshape(g), id as int, oshape(d));
        assert(top(mshape(k)) == mem.top);
    }
    if n2 == 0 || al == 0 { return ub(Uk::Alloc); }
    if n2 > c.env.lim { return x_refuse(c, mem); }
    match x_pick(mem.top, c.env.base, n2, al) { Some(_) => {}, None => return x_refuse(c, mem) }
    let sz = x_usize(n2)?;
    let bs = match &mem.objs[id as usize] { Some(o) => x_resize(&o.bytes, sz), None => return Err(Halt::Gave) };
    let ghost was = g.objs[id as int].bytes;
    proof { assert(vbs(bs@) =~= Seq::new(n2 as nat, |i: int| if i < n { was[i] } else { AB::Un })); }
    x_kill(mem, id as usize);
    let (id2, a) = x_new(mem, c.env.base, sz, al, OKind::Heap, bs)?;
    proof { lemma_pick(k, c.env.base, n2 as nat, al as nat); }
    Ok(x_obj_pv(a, id2))
}

// ------------------------------------------------------------------ dispatch

fn unit(r: X<()>) -> (o: X<XL>)
    ensures match r { Ok(_) => o matches Ok(XL::Val(bs)) && vbs(bs@) == Seq::<AB>::empty(), Err(h) => o == Err::<XL, Halt>(h) },
{
    match r { Ok(_) => { let bs: Vec<XB> = Vec::new(); proof { assert(vbs(bs@) =~= seq![]); } Ok(XL::Val(bs)) }, Err(h) => Err(h) }
}

fn val(r: X<Vec<XB>>) -> (o: X<XL>)
    ensures match r { Ok(bs) => o == Ok::<XL, Halt>(XL::Val(bs)), Err(h) => o == Err::<XL, Halt>(h) },
{
    match r { Ok(bs) => Ok(XL::Val(bs)), Err(h) => Err(h) }
}

fn ptr(r: X<XPV>) -> (o: X<XL>)
    ensures match r { Ok(p) => o matches Ok(XL::Val(bs)) && vbs(bs@) == enc_pv(vpv(p)), Err(h) => o == Err::<XL, Halt>(h) },
{
    match r { Ok(p) => Ok(XL::Val(x_enc_pv(&p))), Err(h) => Err(h) }
}

fn x_nargs(l: &Leaf) -> (r: usize)
    ensures r == nargs_of(*l),
{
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

fn x_write_bytes(c: &Cx, mem: &mut XMem, t: Ty, p: &XPV, vs: &Vec<XEV>) -> (r: X<()>)
    requires st_ok(*c, *old(mem)), vs@.len() == 3,
    ensures st_ok(*c, *final(mem)), r_mem(r, *final(mem), match (int_val(vs@[1].bs@.map_values(|b: XB| vb(b))), num_arg(vev(vs@[2])), szal(*c.m, t)) {
        (Ok(b), Ok(n), Some((z, al))) => store(c.env.strict, old(mem).g@, vpv(*p), Seq::new(n * z, |_i: int| AB::By(b as u8, None)), al),
        (Err(r), _, _) => Err(r),
        (_, Err(r), _) => Err(r),
        _ => Err(Er::Unsup),
    }),
{
    proof { assert(vs@[1].bs@.map_values(|b: XB| vb(b)) =~= vbs(vs@[1].bs@)); }
    let b = x_int_val(&vs[1].bs)?;
    let n = x_num_arg(&vs[2])?;
    let (z, al) = match x_szal(c, t) { Some(x) => x, None => return unsup() };
    let k = match x_mul(n, z) { Some(k) => k, None => return Err(Halt::Gave) };
    let k = x_usize(k)?;
    let bs = x_fill(k, (b % 256) as u8);
    proof { assert(b as u8 == (b % 256) as u8) by (bit_vector); }
    x_store(c.env.strict, mem, p, &bs, al)
}

fn x_xsub(c: &Cx, mem: &mut XMem, t: Ty, p: &XPV, v1: &XEV) -> (r: X<Vec<XB>>)
    requires st_ok(*c, *old(mem)),
    ensures st_ok(*c, *final(mem)), forall|io: Io, vs: Seq<EV>, rt: Ty| vs.len() == 2 && vs[1] == vev(*v1) ==> match r {
        Ok(bs) => #[trigger] ptr_leaf(*c.m, ev(c.env), old(mem).g@, io, Leaf::Xsub, t, vpv(*p), vs, rt) == LRes::Val(final(mem).g@, io, vbs(bs@)),
        Err(Halt::E(e)) => ptr_leaf(*c.m, ev(c.env), old(mem).g@, io, Leaf::Xsub, t, vpv(*p), vs, rt) == LRes::Err(e),
        _ => true,
    },
{
    hide(get);
    hide(set);
    let pl = x_at_ty(p, t);
    let v = x_get(c, mem, &pl)?;
    let it = match x_prim(c, t) { Some(it) => it, None => return unsup() };
    let a = x_int_val(&v.bs)?;
    let b = x_int_val(&v1.bs)?;
    proof { reveal(binop); }
    // `trunc(a - c)` of the raw values: the wrapping difference of the unsigned readings
    let d = x_sub_raw(&it, a, b);
    x_set(c, mem, &pl, &x_enc_int(&it, d))?;
    Ok(v.bs)
}

fn x_sub_raw(it: &CTy, a: u128, b: u128) -> (r: u128)
    ensures r == trunc(*it, a - b),
{
    proof { lemma_md(*it); }
    if a >= b { let d = a - b; proof { assert(ctcore::sem::uval(*it, d) == d as int % pow2(bits(*it)) as int); } uval_exec(it, d) } else {
        let d = b - a;
        let w = (u128::MAX - d) + 1;
        proof {
            let (m, p) = (pow2(128) as int, pow2(bits(*it)) as int);
            lemma_md(CTy::U128);
            vstd::arithmetic::power2::lemma_pow2_adds(bits(*it), (128 - bits(*it)) as nat);
            let k = pow2((128 - bits(*it)) as nat) as int;
            assert(m - d == p * k + (a - b)) by (nonlinear_arith) requires m == p * k, d == b - a;
            vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(k, a - b, p);
        }
        uval_exec(it, w)
    }
}

fn x_ptr_read(c: &Cx, mem: &XMem, l: &Leaf, t: Ty, p: &XPV, vs: &Vec<XEV>, rt: Ty, Ghost(io): Ghost<Io>) -> (r: X<XL>)
    requires st_ok(*c, *mem), vs@.len() == nargs_of(*l), l is PtrDist || l is ArithOffset || l is RawEq || l is Load,
    ensures r_l(r, mem.g@, io, ptr_leaf(*c.m, ev(c.env), mem.g@, io, *l, t, vpv(*p), vevs(vs@), rt)),
{
    hide(get);
    hide(load);
    hide(raw_eq);
    hide(ptr_dist);
    hide(arith_offset);
    proof { assert forall|i: int| 0 <= i < vs@.len() implies #[trigger] vevs(vs@)[i] == vev(vs@[i]) by {}; }
    match l {
        Leaf::PtrDist => { let q = x_ptr_arg(&vs[1])?; val(x_ptr_dist(c, mem, t, p, &q)) },
        Leaf::ArithOffset => { let i = x_int_val(&vs[1].bs)?; val(x_arith_offset(c, t, p, i)) },
        Leaf::RawEq => {
            let q = x_ptr_arg(&vs[1])?;
            let (z, al) = match x_szal(c, t) { Some(x) => x, None => return unsup() };
            let x = x_load(c.env.strict, mem, p, z as u64, al)?;
            let y = x_load(c.env.strict, mem, &q, z as u64, al)?;
            val(x_raw_eq(&x, &y))
        },
        Leaf::Load => { let v = x_get(c, mem, &x_at_ty(p, t))?; Ok(XL::Val(v.bs)) },
        _ => unsup(),
    }
}

pub fn x_ptr_leaf(c: &Cx, mem: &mut XMem, l: &Leaf, t: Ty, p: &XPV, vs: &Vec<XEV>, rt: Ty, Ghost(io): Ghost<Io>) -> (r: X<XL>)
    requires st_ok(*c, *old(mem)), vs@.len() == nargs_of(*l), l is Swap || l is WriteBytes || l is Copy || l is Store || l is Xchg || l is Cxchg || l is Xsub,
    ensures r is Ok ==> st_ok(*c, *final(mem)), r_l(r, final(mem).g@, io, ptr_leaf(*c.m, ev(c.env), old(mem).g@, io, *l, t, vpv(*p), vevs(vs@), rt)),
{
    hide(get);
    hide(set);
    hide(store);
    hide(swap);
    hide(copy_mem);
    hide(cxchg);
    proof { assert forall|i: int| 0 <= i < vs@.len() implies #[trigger] vevs(vs@)[i] == vev(vs@[i]) by {}; }
    match l {
        Leaf::Swap => { let q = x_ptr_arg(&vs[1])?; unit(x_swap(c, mem, t, p, &q)) },
        Leaf::WriteBytes => { proof { assert(vs@[1].bs@.map_values(|b: XB| vb(b)) =~= vbs(vs@[1].bs@)); } unit(x_write_bytes(c, mem, t, p, vs)) },
        Leaf::Copy => { let q = x_ptr_arg(&vs[1])?; let n = x_num_arg(&vs[2])?; unit(x_copy_mem(c, mem, t, p, &q, n, false)) },
        Leaf::Store => unit(x_set(c, mem, &x_at_ty(p, t), &vs[1].bs)),
        Leaf::Xchg => { let pl = x_at_ty(p, t); let v = x_get(c, mem, &pl)?; x_set(c, mem, &pl, &vs[1].bs)?; Ok(XL::Val(v.bs)) },
        Leaf::Cxchg => val(x_cxchg(c, mem, t, p, &vs[1], &vs[2], rt)),
        Leaf::Xsub => val(x_xsub(c, mem, t, p, &vs[1])),
        _ => unsup(),
    }
}

pub fn x_heap_leaf(c: &Cx, mem: &mut XMem, l: &Leaf, vs: &Vec<XEV>, Ghost(io): Ghost<Io>) -> (r: X<XL>)
    requires st_ok(*c, *old(mem)), vs@.len() == nargs_of(*l), l is Alloc || l is AllocZ || l is Dealloc || l is Realloc,
    ensures r is Ok ==> st_ok(*c, *final(mem)), r_l(r, final(mem).g@, io, heap_leaf(ev(c.env), old(mem).g@, io, *l, vevs(vs@))),
{
    hide(heap_alloc);
    hide(realloc);
    hide(dealloc);
    proof { assert forall|i: int| 0 <= i < vs@.len() implies #[trigger] vevs(vs@)[i] == vev(vs@[i]) by {}; }
    match l {
        Leaf::Alloc | Leaf::AllocZ => {
            let n = x_num_arg(&vs[0])?;
            let al = x_num_arg(&vs[1])?;
            let k = x_usize(n)?;
            // no bytes for a block that will not be given
            if n > c.env.lim && n > 0 && al > 0 { proof { reveal(heap_alloc); } return ptr(x_refuse(c, mem)); }
            let fill = if matches!(l, Leaf::Alloc) { x_blank(k) } else { x_fill(k, 0) };
            ptr(x_heap_alloc(c, mem, n, al, fill))
        },
        Leaf::Dealloc => { let p = x_ptr_arg(&vs[0])?; let n = x_num_arg(&vs[1])?; let al = x_num_arg(&vs[2])?; unit(x_dealloc(c, mem, &p, n, al)) },
        Leaf::Realloc => { let p = x_ptr_arg(&vs[0])?; let n = x_num_arg(&vs[1])?; let al = x_num_arg(&vs[2])?; let n2 = x_num_arg(&vs[3])?; ptr(x_realloc(c, mem, &p, n, al, n2)) },
        _ => unsup(),
    }
}

fn x_zero_valid(c: &Cx, t: Ty) -> (r: X<()>)
    requires cx_ok(*c),
    ensures forall|e: EEnv, mem: Mem, io: Io, g: GenericArgs, rt: Ty| ty_arg_in(g) == Some(t) ==> match r {
        Ok(_) => #[trigger] leaf(*c.m, e, mem, io, Leaf::ZeroValid, Some(g), seq![], rt) == unit_ok(mem, io),
        Err(Halt::E(x)) => leaf(*c.m, e, mem, io, Leaf::ZeroValid, Some(g), seq![], rt) == LRes::Err(x),
        _ => true,
    },
{
    let n = match x_szal(c, t) { Some((n, _)) => n, None => return unsup() };
    match x_tnorm(c, t, &x_fill(n, 0)) { Ok(_) => Ok(()), Err(Halt::E(Er::Ub(_))) => Err(Halt::E(Er::Panic)), Err(h) => Err(h) }
}

/// The leaves with a type argument.
fn x_leaf_ty(c: &Cx, mem: &mut XMem, l: &Leaf, g: Option<&GenericArgs>, vs: &Vec<XEV>, rt: Ty, Ghost(io): Ghost<Io>) -> (r: X<XL>)
    requires st_ok(*c, *old(mem)), vs@.len() == nargs_of(*l), l is Inhabited || l is ZeroValid || l is SizeOf || l is AlignOf || l is Swap || l is WriteBytes || l is Copy
        || l is PtrDist || l is ArithOffset || l is RawEq || l is Load || l is Store || l is Xchg || l is Cxchg || l is Xsub,
    ensures r is Ok ==> st_ok(*c, *final(mem)),
        r_l(r, final(mem).g@, io, leaf(*c.m, ev(c.env), old(mem).g@, io, *l, match g { Some(g) => Some(*g), None => None }, vevs(vs@), rt)),
{
    hide(ptr_leaf);
    hide(dsz);
    hide(inhabited);
    hide(ty_arg_in);
    let t = match x_ty_arg(g) { Some(t) => t, None => return unsup() };
    match l {
        Leaf::Inhabited => if x_inhabited(c, t, c.fuel) { unit(Ok(())) } else { Err(Halt::E(Er::Panic)) },
        Leaf::ZeroValid => { proof { assert(vevs(vs@) =~= seq![]); } unit(x_zero_valid(c, t)) },
        Leaf::SizeOf | Leaf::AlignOf => {
            proof { assert(vevs(vs@)[0] == vev(vs@[0])); }
            let (_, d) = x_split(&vs[0].bs)?;
            let (n, al) = x_dsz(c, mem, t, &d, c.fuel)?;
            Ok(XL::Val(x_num(if matches!(l, Leaf::SizeOf) { n } else { al }, 8)))
        },
        _ => {
            proof { assert(vevs(vs@)[0] == vev(vs@[0])); }
            let p = x_ptr_arg(&vs[0])?;
            if matches!(l, Leaf::PtrDist | Leaf::ArithOffset | Leaf::RawEq | Leaf::Load) { x_ptr_read(c, mem, l, t, &p, vs, rt, Ghost(io)) } else { x_ptr_leaf(c, mem, l, t, &p, vs, rt, Ghost(io)) }
        },
    }
}

fn x_select(vs: &Vec<XEV>) -> (r: X<XL>)
    requires vs@.len() == 3,
    ensures forall|mem: Mem, io: Io| r_l(r, mem, io, #[trigger] val_res(mem, select(vevs(vs@)[0], vevs(vs@)[1], vevs(vs@)[2]), io)),
{
    proof { assert forall|i: int| 0 <= i < 3 implies #[trigger] vevs(vs@)[i] == vev(vs@[i]) by {}; }
    let c = x_int_val(&vs[0].bs)?;
    let b = if c != 0 { &vs[1].bs } else { &vs[2].bs };
    let r = x_sub(b, 0, b.len());
    proof { assert(vbs(r@) =~= vbs(b@)); }
    Ok(XL::Val(r))
}

fn x_b(x: &XB) -> (r: u8)
    ensures vb(*x) is By ==> r == vb(*x)->By_0,
{
    match x { XB::By(b, _) => *b, XB::Un => 0 }
}

pub fn x_cmp_res(c: &Cx, x: &Vec<XB>, y: &Vec<XB>) -> (r: X<Vec<XB>>)
    ensures r_bs(r, cmp_res(ev(c.env), vbs(x@), vbs(y@))),
{
    if !x_plain(x) || !x_plain(y) { return ub(Uk::Invalid); }
    let ghost (a, b) = (nums(vbs(x@)), nums(vbs(y@)));
    let mut i: usize = 0;
    while i < x.len() && i < y.len()
        invariant i <= x@.len(), i <= y@.len(), a == nums(vbs(x@)), b == nums(vbs(y@)), plain_bs(vbs(x@)), plain_bs(vbs(y@)), cmp_bs(a, b, 0) == cmp_bs(a, b, i as nat),
        ensures i >= x@.len() || i >= y@.len(),
        decreases x.len() - i,
    {
        proof { assert(vbs(x@)[i as int] == vb(x@[i as int]) && vbs(y@)[i as int] == vb(y@[i as int])); }
        let (u, v) = (x_b(&x[i]), x_b(&y[i]));
        proof { assert(a[i as int] == u && b[i as int] == v); }
        if u < v { return Ok(x_num(0xffff_ffff, 4)); }
        if u > v { return Ok(x_num(1, 4)); }
        i += 1;
    }
    Ok(x_num(0, 4))
}

fn x_cmp_mem(c: &Cx, mem: &XMem, p: &XEV, q: &XEV, n: &XEV) -> (r: X<Vec<XB>>)
    requires st_ok(*c, *mem),
    ensures r_bs(r, cmp_mem(ev(c.env), mem.g@, vev(*p), vev(*q), vev(*n))),
{
    hide(load);
    hide(cmp_res);
    let p = x_ptr_arg(p)?;
    let q = x_ptr_arg(q)?;
    let n = x_num_arg(n)?;
    let x = x_load(c.env.strict, mem, &p, n, 1)?;
    let y = x_load(c.env.strict, mem, &q, n, 1)?;
    x_cmp_res(c, &x, &y)
}

/// **A leaf call.**
pub fn x_leaf(c: &Cx, mem: &mut XMem, io: &mut Vec<(XCall, XRet)>, l: &Leaf, g: Option<&GenericArgs>, vs: &Vec<XEV>, rt: Ty) -> (r: X<XL>)
    requires st_ok(*c, *old(mem)),
    ensures r is Ok ==> st_ok(*c, *final(mem)),
        r_l(r, final(mem).g@, vio(final(io)@), leaf(*c.m, ev(c.env), old(mem).g@, vio(old(io)@), *l, match g { Some(g) => Some(*g), None => None }, vevs(vs@), rt)),
{
    hide(ptr_leaf);
    hide(heap_leaf);
    hide(int_leaf);
    hide(dsz);
    hide(inhabited);
    hide(sys_leaf);
    hide(crate::sem_eff_sys::exit_leaf);
    hide(cmp_mem);
    hide(ty_arg_in);
    if matches!(l, Leaf::Nop) { return unit(Ok(())); }
    if vs.len() != x_nargs(l) { return unsup(); }
    match l {
        Leaf::Syscall => return x_sys_leaf(c, mem, io, vs),
        Leaf::Alloc | Leaf::AllocZ | Leaf::Dealloc | Leaf::Realloc => return x_heap_leaf(c, mem, l, vs, Ghost(vio(io@))),
        Leaf::SatAdd | Leaf::SatSub | Leaf::Ctpop | Leaf::Cttz | Leaf::Ctlz | Leaf::Bswap | Leaf::ExactDiv => return val(x_int_leaf(c, l, vs)),
        Leaf::Select => return x_select(vs),
        Leaf::Known => return Ok(XL::Val(x_num(0, 1))),
        Leaf::Cmp => { proof { assert forall|i: int| 0 <= i < 3 implies #[trigger] vevs(vs@)[i] == vev(vs@[i]) by {}; } return val(x_cmp_mem(c, mem, &vs[0], &vs[1], &vs[2])); },
        Leaf::Exit => { proof { assert(vevs(vs@)[0] == vev(vs@[0])); } return x_exit_leaf(c, io, &vs[0], Ghost(mem.g@)); },
        _ => {},
    }
    x_leaf_ty(c, mem, l, g, vs, rt, Ghost(vio(io@)))
}

} // verus!
