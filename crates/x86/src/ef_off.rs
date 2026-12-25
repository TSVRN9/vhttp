//! **A pointer moved by a number of elements** (`BinOp::Offset`, docs/x86/bytes.md §2, stage E3): `ctmir::sem_eff_ev::bin_offset` over typed chunks.
//!
//! Where the semantics gives a pointer, it is in the bounds of the same live object, so the machine's sum modulo 2^64 is its address (`ef_place::moved`). The operands
//! are values that a typed copy or a constant gave (`was`): the pointer's bytes have one provenance and the number is there.
use crate::ef_callee::*;
#[cfg(verus_keep_ghost)]
use crate::ef_path::ptr_bs;
use crate::ef_place::moved;
#[cfg(verus_keep_ghost)]
use crate::ef_place::sized;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::firm;
use crate::ef_rv::int_of;
#[cfg(verus_keep_ghost)]
use crate::ef_rv::{done, num_ok};
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{bits, ival};
use ctcore::syntax::IntTy as CTy;
#[cfg(verus_keep_ghost)]
use ctmir::mir::{BinOp, MirCrate};
use ctmir::mir::{RigidTy, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{dec, dec_pv, enc_pv, shift, Er, Mem, Pl, AB, EV, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{bin_offset, rbin};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::{int_val, pointee, prim, szal, tnorm, wide};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_whole8::came;
use ctmir::sem_eff_xt::{x_pointee, x_prim, x_rigid, x_szal, x_wide, Cx as Dump};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma2_to64_rest, pow2};
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use vstd::prelude::*;

verus! {

/// `x` is what a typed copy makes, or has no bytes.
pub open spec fn was(m: MirCrate, x: EV) -> bool { came(m, x) || x.bs.len() == 0 }

/// The bytes of a number that was read are all there.
proof fn lemma_num_there(m: MirCrate, y: EV)
    requires was(m, y), prim(m, y.ty) matches Some(it) && (it is Usize || it is Isize),
    ensures int_val(y.bs) matches Ok(i) && i <= u64::MAX,
{
    if came(m, y) {
        let u = choose|u: Seq<AB>| #[trigger] tnorm(m, y.ty, u) == Ok::<Seq<AB>, Er>(y.bs);
        assert(tnorm(m, y.ty, u) is Ok);
        ctmir::sem_eff_agree_b::lemma_dec(u);
        ctmir::sem_eff_agree_b::lemma_enc(dec(u)->Some_0, 8, None);
        assert(ctmir::sem_eff_agree_b::cap(8) == 0x1_0000_0000_0000_0000) by (compute_only);
    } else {
        assert(dec(y.bs) == Some(0nat));
    }
}

/// The displacement as a machine word.
proof fn lemma_disp(it: CTy, i: u64, z: nat, w: u64, t: u64)
    requires it is Usize || it is Isize, z <= u64::MAX, w == z, t == op_val(Op::Mul, i, w),
    ensures t == wrap(ival(it, i as u128) * z),
{
    lemma2_to64();
    lemma2_to64_rest();
    let md = 0x1_0000_0000_0000_0000int;
    let v = ival(it, i as u128);
    assert(bits(it) == 64);
    assert(pow2(64) == md && pow2(63) == 0x8000_0000_0000_0000);
    assert(ctcore::sem::uval(it, i as u128) == i) by { vstd::arithmetic::div_mod::lemma_small_mod(i as nat, md as nat); }
    assert(v == i || v == i - md);
    if v == i - md {
        assert((i - md) * z == i * z + (-(z as int)) * md) by (nonlinear_arith);
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(-(z as int), i * z, md);
        assert((-(z as int)) * md == md * (-(z as int))) by (nonlinear_arith);
    }
}

/// One moved pointer.
proof fn lemma_off(m: MirCrate, v: Vw, n0: Seq<Node>, n1: Seq<Node>, q: Rho, x: SV, y: SV, dt: Ty, k: PK, t: u64, z: nat, d: u64, r: PK, u: EV, w: EV)
    requires
        sv_ok(v, n0, q, x, u), was(m, u), was(m, w), w.ty == y.ty, sized(v), firm(v.mem), x.ty == dt, x.cs@.len() == 1, x.cs@[0].n == 8,
        rigid_ptr(m, x.ty), wide(m, x.ty) == Some(false), pointee(m, x.ty) matches Some(e) && szal(m, e) matches Some((a, _)) && a == z, z <= u64::MAX,
        prim(m, y.ty) matches Some(it) && (it is Usize || it is Isize), num_ok(int_val(w.bs), t), d == op_val(Op::Mul, t, z as u64),
        crate::ef_val::one_prov(u.bs) ==> (dec_pv(u.bs) matches Some(p) ==> pk_ok(v, n0, q, k, p)),
        forall|p: PV, e: int| #[trigger] pk_ok(v, n0, q, k, p) && (#[trigger] shift(v.mem, p, e)) is Ok && d == wrap(e) ==> pk_ok(v, n1, q, r, shift(v.mem, p, e)->Ok_0),
    ensures done(rbin(m, v.mem, BinOp::Offset, u, w, dt), v, n1, q, seq![pck(r)]),
{
    hide(pk_ok);
    hide(shift);
    hide(szal);
    hide(cks_ok);
    lemma_num_there(m, w);
    let (it, i) = (prim(m, y.ty)->Some_0, int_val(w.bs)->Ok_0);
    lemma_disp(it, t, z, z as u64, d);
    assert(u.bs.len() == 8) by { reveal_with_fuel(cks_ok, 2); assert(x.cs@.drop_first().len() == 0); }
    let b = choose|b: Seq<AB>| #[trigger] tnorm(m, u.ty, b) == Ok::<Seq<AB>, Er>(u.bs);
    crate::ef_path::lemma_ptr_norm(m, u.ty, b);
    let (p, j) = ctmir::sem_eff_ev::split_ptr(u.bs)->Ok_0;
    assert(u.bs == ptr_bs(p, None));
    crate::ef_path::lemma_enc_one(p);
    let e = ival(it, i) * z;
    crate::ef_proj::lemma_shift_fits(v.mem, p, e);
    if let Ok(o) = shift(v.mem, p, e) { lemma_ptr_ck(v, n1, q, r, o); }
}

pub open spec fn rigid_ptr(m: MirCrate, t: Ty) -> bool { ctmir::sem::rigid(m, t) matches Some(RigidTy::RawPtr(_, _)) }

/// **`Offset`**: `x` moved by `y` elements.
pub fn offset_rv(a: &mut Arena, c: &Dump, x: &SV, y: &SV, dt: Ty) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, x.cs@), cks_in(old(a).ns@, y.cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, u: EV, w: EV| #[trigger] sv_ok(v, old(a).ns@, q, *x, u) && #[trigger] sv_ok(v, old(a).ns@, q, *y, w) && was(*c.m, u) && was(*c.m, w) && sized(v) && firm(v.mem)
            ==> done(rbin(*c.m, v.mem, BinOp::Offset, u, w, dt), v, final(a).ns@, q, z@),
{
    hide(cks_ok);
    hide(rbin);
    hide(int_val);
    hide(pk_ok);
    hide(shift);
    hide(was);
    hide(one_prov);
    hide(sized);
    let ghost a0 = *a;
    if x.ty != dt || !matches!(x_rigid(c, x.ty), Some(RigidTy::RawPtr(_, _))) || !matches!(x_wide(c, x.ty), Some(false)) { return None; }
    if !matches!(x_prim(c, y.ty), Some(CTy::Usize | CTy::Isize)) { return None; }
    let (z, _) = x_szal(c, x_pointee(c, x.ty)?)?;
    let k = pointer(a, &x.cs)?;
    if x.cs.len() != 1 || x.cs[0].n != 8 { return None; }
    let t = int_of(a, &y.cs);
    let ghost a1 = *a;
    let t = t?;
    let s = konst(a, z as u64);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
    let d = bin(a, Op::Mul, t, s, 8);
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); lemma_ext(a0, a3); }
    let r = moved(a, k, d);
    let mut o: Vec<Ck> = Vec::new();
    o.push(ptr_ck(r));
    proof {
        lemma_ext_trans(a0, a3, *a);
        assert(o@ =~= seq![pck(r)]);
        assert forall|v: Vw, q: Rho, u: EV, w: EV| #[trigger] sv_ok(v, a0.ns@, q, *x, u) && #[trigger] sv_ok(v, a0.ns@, q, *y, w) && was(*c.m, u) && was(*c.m, w) && sized(v) && firm(v.mem)
            implies done(rbin(*c.m, v.mem, BinOp::Offset, u, w, dt), v, a.ns@, q, o@) by {
            assert(val(a2.ns@, q, t) == val(a1.ns@, q, t));
            assert(val(a2.ns@, q, s) == z);
            let dv = val(a3.ns@, q, d);
            assert forall|p: PV, e: int| #[trigger] pk_ok(v, a0.ns@, q, k, p) && (#[trigger] shift(v.mem, p, e)) is Ok && dv == wrap(e) implies pk_ok(v, a.ns@, q, r, shift(v.mem, p, e)->Ok_0) by {
                crate::ef_seg::lemma_pk_ext(a0, a3, v, q, k, p);
            }
            lemma_off(*c.m, v, a0.ns@, a.ns@, q, *x, *y, dt, k, val(a1.ns@, q, t), z as nat, dv, r, u, w);
        }
    }
    Some(o)
}

// ---- what a moved pointer shows of the count ----

proof fn lemma_fits(m: MirCrate, mem: Mem, x: SV, y: SV, dt: Ty, z: nat, top: u64, t: u64, u: EV, w: EV)
    requires
        rbin(m, mem, BinOp::Offset, u, w, dt) is Ok, u.ty == x.ty, w.ty == y.ty, prim(m, y.ty) == Some(CTy::Usize), pointee(m, x.ty) matches Some(e) && szal(m, e) matches Some((a, _)) && a == z,
        0 < z, top == 0x7fff_ffff_ffff_ffffint / z as int, num_ok(int_val(w.bs), t),
    ensures t <= top,
{
    hide(shift);
    hide(szal);
    hide(int_val);
    lemma2_to64();
    lemma2_to64_rest();
    let i = int_val(w.bs)->Ok_0;
    assert(ctcore::sem::uval(CTy::Usize, i) == i) by { vstd::arithmetic::div_mod::lemma_small_mod(i as nat, 0x1_0000_0000_0000_0000); }
    assert(ival(CTy::Usize, i) * z <= 0x7fff_ffff_ffff_ffff);
    vstd::arithmetic::div_mod::lemma_div_is_ordered(i as int * z, 0x7fff_ffff_ffff_ffff, z as int);
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish(i as int, z as int);
    assert(i as int * z == z as int * i as int) by (nonlinear_arith);
}

/// **What `Offset` shows**: `y` elements of `x`'s type are no more bytes than an `isize` counts, for a pointer moved further has no value. Of a signed count it says nothing here.
pub fn fits(a: &mut Arena, c: &Dump, x: &SV, y: &SV, Ghost(dt): Ghost<Ty>) -> (r: Vec<Fact>)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, x.cs@), cks_in(old(a).ns@, y.cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@),
        forall|v: Vw, q: Rho, mem: Mem, u: EV, w: EV| #[trigger] sv_ok(v, old(a).ns@, q, *x, u) && #[trigger] sv_ok(v, old(a).ns@, q, *y, w) && (#[trigger] rbin(*c.m, mem, BinOp::Offset, u, w, dt)) is Ok
            ==> facts_ok(final(a).ns@, q, r@),
{
    hide(cks_ok);
    hide(rbin);
    hide(int_val);
    let ghost a0 = *a;
    proof { lemma_ext_refl(a0); }
    let mut r: Vec<Fact> = Vec::new();
    if !matches!(x_prim(c, y.ty), Some(CTy::Usize)) { return r; }
    let e = match x_pointee(c, x.ty) { Some(e) => e, None => return r };
    let z = match x_szal(c, e) { Some((z, _)) => z as u64, None => return r };
    if z == 0 { return r; }
    let t = match int_of(a, &y.cs) { Some(t) => t, None => return r };
    let ghost a1 = *a;
    let top = 0x7fff_ffff_ffff_ffff / z;
    let k = konst(a, top + 1);
    let ghost a2 = *a;
    let l = bin(a, Op::Lt, t, k, 8);
    proof { lemma_ext(a1, a2); lemma_ext(a2, *a); lemma_ext_trans(a0, a1, a2); lemma_ext_trans(a0, a2, *a); }
    r.push(Fact { t: l, v: 1 });
    proof {
        assert forall|v: Vw, q: Rho, mem: Mem, u: EV, w: EV| #[trigger] sv_ok(v, a0.ns@, q, *x, u) && #[trigger] sv_ok(v, a0.ns@, q, *y, w) && (#[trigger] rbin(*c.m, mem, BinOp::Offset, u, w, dt)) is Ok
            implies facts_ok(a.ns@, q, r@) by {
            lemma_fits(*c.m, mem, *x, *y, dt, z as nat, top, val(a1.ns@, q, t), u, w);
            assert(val(a2.ns@, q, t) == val(a1.ns@, q, t));
            assert(val(a2.ns@, q, k) == top + 1);
        }
    }
    r
}

// ---- and of where it goes ----

proof fn lemma_up(m: MirCrate, v: Vw, ns: Seq<Node>, q: Rho, x: SV, y: SV, dt: Ty, p: usize, t: u64, z: nat, u: EV, w: EV)
    requires
        rbin(m, v.mem, BinOp::Offset, u, w, dt) is Ok, sv_ok(v, ns, q, x, u), was(m, u), was(m, w), w.ty == y.ty, sized(v), x.cs@.len() == 1, x.cs@[0].n == 8,
        rigid_ptr(m, x.ty), wide(m, x.ty) == Some(false), pointee(m, x.ty) matches Some(e) && szal(m, e) matches Some((a, _)) && a == z, z <= u64::MAX,
        prim(m, y.ty) == Some(CTy::Usize), num_ok(int_val(w.bs), t),
        crate::ef_val::one_prov(u.bs) ==> (dec_pv(u.bs) matches Some(k) ==> pk_ok(v, ns, q, PK::Word(p), k)),
    ensures wrap(val(ns, q, p) + op_val(Op::Mul, t, z as u64)) >= val(ns, q, p),
{
    hide(shift);
    hide(szal);
    hide(cks_ok);
    lemma_num_there(m, w);
    let i = int_val(w.bs)->Ok_0;
    lemma_disp(CTy::Usize, t, z, z as u64, op_val(Op::Mul, t, z as u64));
    assert(u.bs.len() == 8) by { reveal_with_fuel(cks_ok, 2); assert(x.cs@.drop_first().len() == 0); }
    let b = choose|b: Seq<AB>| #[trigger] tnorm(m, u.ty, b) == Ok::<Seq<AB>, Er>(u.bs);
    crate::ef_path::lemma_ptr_norm(m, u.ty, b);
    let (k, j) = ctmir::sem_eff_ev::split_ptr(u.bs)->Ok_0;
    assert(u.bs == ptr_bs(k, None));
    crate::ef_path::lemma_enc_one(k);
    let e = ival(CTy::Usize, i) * z;
    assert(ctcore::sem::uval(CTy::Usize, i) == i) by { lemma2_to64(); lemma2_to64_rest(); vstd::arithmetic::div_mod::lemma_small_mod(i as nat, 0x1_0000_0000_0000_0000); }
    assert(e >= 0) by (nonlinear_arith) requires e == i as int * z;
    let a = val(ns, q, p);
    crate::ef_place::lemma_shift_up(v, k, e, a, wrap(a + wrap(e)));
}

/// **Nor does it go round the end of the addresses**: `x` moved up by `y` elements is no lower than `x`. Said of pointers that the machine has.
pub fn up(a: &mut Arena, c: &Dump, x: &SV, y: &SV, Ghost(dt): Ghost<Ty>) -> (r: Vec<Fact>)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, x.cs@), cks_in(old(a).ns@, y.cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@),
        forall|v: Vw, q: Rho, u: EV, w: EV| #[trigger] sv_ok(v, old(a).ns@, q, *x, u) && #[trigger] sv_ok(v, old(a).ns@, q, *y, w) && was(*c.m, u) && was(*c.m, w) && sized(v) && rbin(*c.m, v.mem, BinOp::Offset, u, w, dt) is Ok
            ==> facts_ok(final(a).ns@, q, r@),
{
    hide(cks_ok);
    hide(rbin);
    hide(int_val);
    hide(pk_ok);
    hide(was);
    hide(one_prov);
    hide(sized);
    let ghost a0 = *a;
    proof { lemma_ext_refl(a0); }
    let mut r: Vec<Fact> = Vec::new();
    if !matches!(x_rigid(c, x.ty), Some(RigidTy::RawPtr(_, _))) || !matches!(x_wide(c, x.ty), Some(false)) || !matches!(x_prim(c, y.ty), Some(CTy::Usize)) { return r; }
    let e = match x_pointee(c, x.ty) { Some(e) => e, None => return r };
    let z = match x_szal(c, e) { Some((z, _)) => z, None => return r };
    if x.cs.len() != 1 || x.cs[0].n != 8 { return r; }
    let p = match pointer(a, &x.cs) { Some(PK::Word(p)) => p, _ => return r };
    let t = match int_of(a, &y.cs) { Some(t) => t, None => return r };
    let ghost a1 = *a;
    let s = konst(a, z as u64);
    let ghost a2 = *a;
    let d = bin(a, Op::Mul, t, s, 8);
    let ghost a3 = *a;
    let n = bin(a, Op::Add, p, d, 8);
    let ghost a4 = *a;
    let l = bin(a, Op::Lt, n, p, 8);
    proof {
        lemma_ext(a1, a2);
        lemma_ext(a2, a3);
        lemma_ext(a3, a4);
        lemma_ext(a4, *a);
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a0, a3, a4);
        lemma_ext_trans(a0, a4, *a);
    }
    r.push(Fact { t: l, v: 0 });
    proof {
        assert forall|v: Vw, q: Rho, u: EV, w: EV| #[trigger] sv_ok(v, a0.ns@, q, *x, u) && #[trigger] sv_ok(v, a0.ns@, q, *y, w) && was(*c.m, u) && was(*c.m, w) && sized(v) && rbin(*c.m, v.mem, BinOp::Offset, u, w, dt) is Ok
            implies facts_ok(a.ns@, q, r@) by {
            assert(val(a2.ns@, q, t) == val(a1.ns@, q, t));
            assert(val(a2.ns@, q, s) == z);
            lemma_ext_val(a0, a3, q, p);
            lemma_ext_val(a3, a4, q, p);
            lemma_up(*c.m, v, a0.ns@, q, *x, *y, dt, p, val(a1.ns@, q, t), z as nat, u, w);
        }
    }
    r
}

} // verus!
