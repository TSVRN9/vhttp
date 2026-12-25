//! **`u128` in the walk**: sixteen bytes that hold one number are two words, low one first, and the operators on them are those of
//! `tv_wide`, built the way the machine computes with two registers. Here: the chunks as a pair and back (`pair`, `pair_ck`), the operators
//! without `/` and `%` (`bin_wide`), and the casts from an unsigned type and to every type up to 64 bits (`cast_wide`). Refused: `i128`.
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::ef_callee::*;
use crate::ef_rv::*;
use crate::ef_state::*;
use crate::ef_val::*;
use crate::tv_mir_int::*;
use crate::tv_mir_rv::x_core_bin;
use crate::tv_mir_wide::{w_arith, w_cmp};
#[cfg(verus_keep_ghost)]
use crate::tv_mir_wide::{lemma_w_down, lemma_w_up};
#[cfg(verus_keep_ghost)]
use crate::tv_sym::sval;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::tv_wide::{has2, lemma_wide, wide, wval};
#[cfg(verus_keep_ghost)]
use ctcore::sem::{binop, bits, cast, Val};
use ctcore::syntax::{BinOp as COp, IntTy as CTy};
use ctmir::mir::{BinOp, CastKind, MirCrate, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::sem::core_bin;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{dec, enc, EEnv, Er, Mem};
use ctmir::sem_eff::{AB, EV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_agree_b::{cap, lemma_dec, lemma_enc};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{rbin, rcast};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::{cmp_prim, int_val, pbytes, prim};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_cmp_prim, x_pbytes, x_prim, Cx as Dump};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, pow2};
use vstd::prelude::*;

verus! {

/// `w` is the integer in the bytes.
pub open spec fn wide_ok(r: Result<u128, Er>, w: u128) -> bool { match r { Ok(u) => u == w, Err(e) => e is Ub } }

proof fn lemma_cap_pos(n: nat)
    ensures cap(n) > 0,
    decreases n,
{
    if n > 0 { lemma_cap_pos((n - 1) as nat); }
}

/// The number of bytes in two parts.
proof fn lemma_dec_cat(bs: Seq<AB>, k: nat)
    requires k <= bs.len(),
    ensures
        dec(bs) is Some <==> dec(bs.take(k as int)) is Some && dec(bs.skip(k as int)) is Some,
        dec(bs) is Some ==> dec(bs) == Some((dec(bs.take(k as int))->Some_0 + cap(k) * dec(bs.skip(k as int))->Some_0) as nat),
    decreases k,
{
    if k == 0 {
        assert(bs.skip(0) =~= bs);
        assert(bs.take(0).len() == 0);
        assert(dec(bs.take(0)) == Some(0nat) && cap(0) == 1);
        if dec(bs) is Some { let x = dec(bs)->Some_0 as int; assert(cap(0) * x == x) by (nonlinear_arith) requires cap(0) == 1; }
    } else {
        let t = bs.drop_first();
        lemma_dec_cat(t, (k - 1) as nat);
        assert(bs.take(k as int).drop_first() =~= t.take(k - 1));
        assert(bs.skip(k as int) =~= t.skip(k - 1));
        assert(bs.take(k as int)[0] == bs[0]);
        if dec(t) is Some {
            let (c, y, l) = (cap((k - 1) as nat) as int, dec(bs.skip(k as int))->Some_0 as int, dec(t.take(k - 1))->Some_0 as int);
            assert(256 * (l + c * y) == 256 * l + (256 * c) * y) by (nonlinear_arith);
        }
    }
}

/// The bytes of a number in two parts.
proof fn lemma_enc_cat(l: nat, h: nat, k: nat, n: nat)
    requires l < cap(k),
    ensures enc((l + cap(k) * h) as nat, k + n, None) == enc(l, k, None) + enc(h, n, None),
    decreases k,
{
    if k == 0 {
        assert(enc(l, 0, None) + enc(h, n, None) =~= enc(h, n, None));
    } else {
        let c = cap((k - 1) as nat);
        lemma_cap_pos((k - 1) as nat);
        let v = (l + cap(k) * h) as int;
        assert(v == l + 256 * (c * h)) by (nonlinear_arith) requires v == l + cap(k) * h, cap(k) == 256 * c;
        assert(v % 256 == l as int % 256 && v / 256 == l as int / 256 + c * h);
        lemma_enc_cat(l / 256, h, (k - 1) as nat, n);
        assert(enc(v as nat, k + n, None) =~= enc(l, k, None) + enc(h, n, None));
    }
}

proof fn lemma_cap8()
    ensures cap(8) == 0x1_0000_0000_0000_0000,
{
    assert(cap(8) == 0x1_0000_0000_0000_0000) by (compute);
}

/// Sixteen bytes whose halves hold `lo` and `hi`.
proof fn lemma_halves(bs: Seq<AB>, lo: u64, hi: u64)
    requires bs.len() == 16, ints(bs.take(8), lo), ints(bs.skip(8), hi),
    ensures wide_ok(int_val(bs), wide(lo, hi)),
{
    lemma_dec_cat(bs, 8);
    lemma_cap8();
    lemma_wide(lo, hi);
    lemma2_to64();
    if dec(bs) is Some {
        lemma_ints_dec(bs.take(8), lo);
        lemma_ints_dec(bs.skip(8), hi);
        vstd::arithmetic::div_mod::lemma_small_mod(lo as nat, pow2(64));
        vstd::arithmetic::div_mod::lemma_small_mod(hi as nat, pow2(64));
        assert(cap(8) * (hi as nat) == hi * crate::tv_wide::b64()) by (nonlinear_arith) requires cap(8) == crate::tv_wide::b64();
    }
}

/// The number that the chunks hold, as a pair: of up to eight bytes, with 0 above, or of sixteen.
pub fn pair(a: &mut Arena, cs: &Vec<Ck>) -> (r: Option<(usize, usize)>)
    requires old(a).wf(), cks_in(old(a).ns@, cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(p) ==> has2(*final(a), p) && forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, old(a).ns@, q, cs@, bs) ==> wide_ok(int_val(bs), wval(final(a).ns@, q, p)),
{
    hide(cks_ok);
    hide(cks_in);
    hide(int_val);
    let ghost a0 = *a;
    let n = match bytes_of(cs) { Some(n) => n, None => return None };
    if n != 16 {
        let t = match int_of(a, cs) { Some(t) => t, None => return None };
        let ghost a1 = *a;
        let h = konst(a, 0);
        proof {
            lemma_ext_trans(a0, a1, *a);
            lemma_ext(a1, *a);
            assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, q, cs@, bs) implies wide_ok(int_val(bs), wval(a.ns@, q, (t, h))) by {
                assert(num_ok(int_val(bs), val(a1.ns@, q, t)));
                assert(val(a.ns@, q, h) == 0);
            }
        }
        return Some((t, h));
    }
    let (x, y) = match split(a, cs, 0, 8) { Some(p) => p, None => return None };
    let ghost a1 = *a;
    let l = match joined(a, &x, 0, 8) { Some(t) => t, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_all_ext(a1, a2, y@); }
    let h = match joined(a, &y, 0, 8) { Some(t) => t, None => { proof { lemma_ext_trans(a0, a2, *a); } return None } };
    proof {
        lemma_ext_trans(a0, a2, *a);
        lemma_ext(a2, *a);
        assert(cs@.skip(0) =~= cs@ && x@.skip(0) =~= x@ && y@.skip(0) =~= y@);
        assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, q, cs@, bs) implies wide_ok(int_val(bs), wval(a.ns@, q, (l, h))) by {
            assert(bs.len() == 16);
            assert(cks_ok(v, a1.ns@, q, x@, bs.take(8)) && cks_ok(v, a1.ns@, q, y@, bs.skip(8)));
            assert(cks_ok(v, a2.ns@, q, y@, bs.skip(8)));
            lemma_halves(bs, val(a2.ns@, q, l), val(a.ns@, q, h));
            assert(val(a.ns@, q, l) == val(a2.ns@, q, l));
        }
    }
    Some((l, h))
}

/// The number `p` as sixteen bytes.
pub fn pair_ck(p: (usize, usize)) -> (r: Vec<Ck>)
    ensures
        forall|ns: Seq<Node>| p.0 < ns.len() && p.1 < ns.len() ==> #[trigger] cks_in(ns, r@),
        forall|v: Vw, ns: Seq<Node>, q: Rho| #[trigger] cks_ok(v, ns, q, r@, enc(wval(ns, q, p) as nat, 16, None)),
{
    let mut r = int_ck(8, p.0);
    let mut s = int_ck(8, p.1);
    let ghost (r0, s0) = (r@, s@);
    r.append(&mut s);
    proof {
        assert(r@ =~= r0 + s0);
        assert forall|ns: Seq<Node>| p.0 < ns.len() && p.1 < ns.len() implies #[trigger] cks_in(ns, r@) by { assert(cks_in(ns, r0) && cks_in(ns, s0)); }
        assert forall|v: Vw, ns: Seq<Node>, q: Rho| #[trigger] cks_ok(v, ns, q, r@, enc(wval(ns, q, p) as nat, 16, None)) by {
            let (l, h) = (val(ns, q, p.0), val(ns, q, p.1));
            let (x, y) = (enc(l as nat, 8, None), enc(h as nat, 8, None));
            lemma_cap8();
            lemma_wide(l, h);
            lemma_enc_cat(l as nat, h as nat, 8, 8);
            assert(cap(8) * (h as nat) == h * crate::tv_wide::b64()) by (nonlinear_arith) requires cap(8) == crate::tv_wide::b64();
            lemma_enc(l as nat, 8, None);
            assert((x + y).take(8) =~= x && (x + y).skip(8) =~= y);
            assert(cks_ok(v, ns, q, r0, x) && cks_ok(v, ns, q, s0, y));
            lemma_cks_cat(v, ns, q, r0, s0, x + y, 8);
        }
    }
    r
}

/// What `rbin` is for two numbers of up to 128 bits.
proof fn lemma_rbin_wide(m: MirCrate, mem: Mem, op: BinOp, x: EV, y: EV, dt: Ty, it: CTy, rt: CTy, cop: COp, s: u128, t: u128)
    requires
        !(op is Offset), core_bin(op) == Some(cop), cmp_prim(m, x.ty) == Some(it), cmp_prim(m, y.ty) == Some(rt), is_rel(cop) || prim(m, x.ty) is Some && prim(m, y.ty) is Some,
        prim(m, dt) == Some(if is_rel(cop) { CTy::Bool } else { it }), wide_ok(int_val(x.bs), s), wide_ok(int_val(y.bs), t),
    ensures
        rbin(m, mem, op, x, y, dt) matches Ok(bs) ==> bs == enc(binop(cop, it, s, t) as nat, pbytes(if is_rel(cop) { CTy::Bool } else { it }), None),
        rbin(m, mem, op, x, y, dt) matches Err(e) ==> e is Ub,
{
    hide(int_val);
    hide(prim);
    hide(cmp_prim);
    hide(ctmir::sem::bin_ok);
}

/// **A binary operator on `u128`.** The amount of a shift may have any width.
pub fn bin_wide(a: &mut Arena, c: &Dump, op: &BinOp, x: &SV, y: &SV, dt: Ty) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, x.cs@), cks_in(old(a).ns@, y.cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, mem: Mem, u: EV, w: EV| #[trigger] sv_ok(v, old(a).ns@, q, *x, u) && #[trigger] sv_ok(v, old(a).ns@, q, *y, w)
            ==> done(#[trigger] rbin(*c.m, mem, *op, u, w, dt), v, final(a).ns@, q, z@),
{
    hide(cks_ok);
    hide(cks_in);
    hide(rbin);
    hide(int_val);
    let ghost a0 = *a;
    let cop = match x_core_bin(op) { Some(o) => o, None => return None };
    if matches!(op, BinOp::Offset) { return None; }
    let (it, rt) = match (x_cmp_prim(c, x.ty), x_cmp_prim(c, y.ty)) { (Some(i), Some(j)) => (i, j), _ => return None };
    if !matches!(it, CTy::U128) { return None; }
    let rel = matches!(cop, COp::Eq | COp::Lt | COp::Le | COp::Ne | COp::Ge | COp::Gt);
    if !rel && (x_prim(c, x.ty).is_none() || x_prim(c, y.ty).is_none()) { return None; }
    let ot = match x_prim(c, dt) { Some(t) => t, None => return None };
    if !(if rel { matches!(ot, CTy::Bool) } else { matches!(ot, CTy::U128) }) { return None; }
    let s = match pair(a, &x.cs) { Some(p) => p, None => return None };
    let ghost a1 = *a;
    proof { lemma_all_ext(a0, a1, y.cs@); }
    let t = match pair(a, &y.cs) { Some(p) => p, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
    let ghost a2 = *a;
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext(a1, a2);
        assert forall|v: Vw, q: Rho, mem: Mem, u: EV, w: EV| #[trigger] sv_ok(v, a0.ns@, q, *x, u) && #[trigger] sv_ok(v, a0.ns@, q, *y, w) implies ({
            &&& #[trigger] rbin(*c.m, mem, *op, u, w, dt) matches Ok(bs) ==> bs == enc(binop(cop, it, wval(a2.ns@, q, s), wval(a2.ns@, q, t)) as nat, pbytes(ot), None)
            &&& rbin(*c.m, mem, *op, u, w, dt) matches Err(e) ==> e is Ub
        }) by {
            assert(cks_ok(v, a1.ns@, q, y.cs@, w.bs));
            assert(wval(a2.ns@, q, s) == wval(a1.ns@, q, s));
            lemma_rbin_wide(*c.m, mem, *op, u, w, dt, it, rt, cop, wval(a2.ns@, q, s), wval(a2.ns@, q, t));
        }
    }
    if rel {
        let o = match w_cmp(a, &cop, s, t) { Some(crate::tv_sym::SV::Int(o)) => o, _ => { proof { lemma_ext_trans(a0, a2, *a); } return None } };
        let z = int_ck(1, o);
        proof {
            lemma_ext_trans(a0, a2, *a);
            assert forall|v: Vw, q: Rho, mem: Mem, u: EV, w: EV| #[trigger] sv_ok(v, a0.ns@, q, *x, u) && #[trigger] sv_ok(v, a0.ns@, q, *y, w)
                implies done(#[trigger] rbin(*c.m, mem, *op, u, w, dt), v, a.ns@, q, z@) by {
                assert(sval(a.ns@, q, crate::tv_sym::SV::Int(o)) == Val::Int(val(a.ns@, q, o) as u128));
                assert(cks_ok(v, a.ns@, q, z@, enc(val(a.ns@, q, o) as nat, 1, None)));
            }
        }
        return Some(z);
    }
    let o = match w_arith(a, &cop, s, t) { Some(o) => o, None => { proof { lemma_ext_trans(a0, a2, *a); } return None } };
    let z = pair_ck(o);
    proof {
        lemma_ext_trans(a0, a2, *a);
        assert(pbytes(CTy::U128) == 16);
        assert forall|v: Vw, q: Rho, mem: Mem, u: EV, w: EV| #[trigger] sv_ok(v, a0.ns@, q, *x, u) && #[trigger] sv_ok(v, a0.ns@, q, *y, w)
            implies done(#[trigger] rbin(*c.m, mem, *op, u, w, dt), v, a.ns@, q, z@) by {
            assert(sval(a.ns@, q, crate::tv_sym::SV::Wide(o.0, o.1)) == Val::Int(wval(a.ns@, q, o)));
            assert(cks_ok(v, a.ns@, q, z@, enc(wval(a.ns@, q, o) as nat, 16, None)));
        }
    }
    Some(z)
}

/// `u128` to a type of up to 64 bits: the low word, cut.
fn cast_down(a: &mut Arena, c: &Dump, x: &SV, to: Ty) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, x.cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, e: EEnv, u: EV| #[trigger] sv_ok(v, old(a).ns@, q, *x, u)
            ==> done(#[trigger] rcast(*c.m, e, CastKind::IntToInt, u, to), v, final(a).ns@, q, z@),
{
    hide(cks_ok);
    hide(cks_in);
    hide(int_val);
    let ghost a0 = *a;
    let (f, t) = match (x_prim(c, x.ty), x_prim(c, to)) { (Some(i), Some(j)) => (i, j), _ => return None };
    if !matches!(f, CTy::U128) { return None; }
    let w = match width(&t) { Some(w) => w, None => return None };
    let n = x_pbytes(&t);
    if n > 8 { return None; }
    let p = match pair(a, &x.cs) { Some(p) => p, None => return None };
    let ghost a1 = *a;
    let o = tr(a, w, p.0);
    let z = int_ck(n, o);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|v: Vw, q: Rho, e: EEnv, u: EV| #[trigger] sv_ok(v, a0.ns@, q, *x, u) implies done(#[trigger] rcast(*c.m, e, CastKind::IntToInt, u, to), v, a.ns@, q, z@) by {
            lemma_w_down(t, val(a1.ns@, q, p.0), val(a1.ns@, q, p.1));
            assert(cks_ok(v, a.ns@, q, z@, enc(val(a.ns@, q, o) as nat, n as nat, None)));
        }
    }
    Some(z)
}

/// An unsigned number as `u128`: 0 above it.
fn cast_up(a: &mut Arena, c: &Dump, x: &SV, to: Ty) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, x.cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, e: EEnv, u: EV| #[trigger] sv_ok(v, old(a).ns@, q, *x, u)
            ==> done(#[trigger] rcast(*c.m, e, CastKind::IntToInt, u, to), v, final(a).ns@, q, z@),
{
    hide(cks_ok);
    hide(cks_in);
    hide(int_val);
    let ghost a0 = *a;
    let (f, t) = match (x_prim(c, x.ty), x_prim(c, to)) { (Some(i), Some(j)) => (i, j), _ => return None };
    if !matches!(t, CTy::U128) || is_signed(&f) { return None; }
    let w = match width(&f) { Some(w) => w, None => return None };
    let s = match int_of(a, &x.cs) { Some(s) => s, None => return None };
    let ghost a1 = *a;
    let o = tr(a, w, s);
    let ghost a2 = *a;
    let h = konst(a, 0);
    let z = pair_ck((o, h));
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, *a);
        lemma_ext(a2, *a);
        assert forall|v: Vw, q: Rho, e: EEnv, u: EV| #[trigger] sv_ok(v, a0.ns@, q, *x, u) implies done(#[trigger] rcast(*c.m, e, CastKind::IntToInt, u, to), v, a.ns@, q, z@) by {
            lemma_w_up(f, w, val(a1.ns@, q, s));
            assert(val(a.ns@, q, o) == val(a2.ns@, q, o) && val(a.ns@, q, h) == 0);
            assert(cks_ok(v, a.ns@, q, z@, enc(wval(a.ns@, q, (o, h)) as nat, 16, None)));
        }
    }
    Some(z)
}

/// **A cast from or to `u128`.** A signed number is not widened, nor is `u128` cast to itself.
pub fn cast_wide(a: &mut Arena, c: &Dump, x: &SV, to: Ty) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, x.cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, e: EEnv, u: EV| #[trigger] sv_ok(v, old(a).ns@, q, *x, u)
            ==> done(#[trigger] rcast(*c.m, e, CastKind::IntToInt, u, to), v, final(a).ns@, q, z@),
{
    if matches!(x_prim(c, x.ty), Some(CTy::U128)) { cast_down(a, c, x, to) } else { cast_up(a, c, x, to) }
}

} // verus!
