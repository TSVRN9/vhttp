//! **Rvalues on terms** (docs/x86/bytes.md §2, stage E3): `ctmir::sem_eff_ev`'s `rbin`, `rchecked`, `runary`, `rcast` and `build` over typed chunks. The operands
//! are evaluated already (`SV`).
//!
//! Each function gives the chunks of the result (`done`): where the semantics gives bytes, they are these; where it gives none, that is undefined behaviour and
//! never a form without a meaning. `None` is a refusal and says nothing. Refused: `u128` and `i128`, the address of a pointer as a number, signed division.
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::ef_callee::*;
use crate::ef_state::*;
use crate::ef_val::*;
use crate::tv_mir_div::t_bin_nz;
use crate::tv_mir_int::*;
use crate::tv_mir_rv::x_core_bin;
#[cfg(verus_keep_ghost)]
use crate::tv_mir_rv::exact;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{binop, bits, cast, ival, signed, unop};
use ctcore::syntax::{BinOp as COp, IntTy as CTy, UnOp as CUn};
use ctmir::look::x_tfuel;
use ctmir::mir::{BinOp, CastKind, MachineSize, MirCrate, PointerCoercion, RigidTy, Ty, UnOp};
#[cfg(verus_keep_ghost)]
use ctmir::sem::{bin_ok, core_bin, in_range};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{blank, dec, enc, enc_pv, over, word, EEnv, Er, Mem};
use ctmir::sem_eff::{AB, EV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{cmp_byte, enc_int, rbin, rcast, rchecked, runary};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::{build, cmp_prim, int_val, off_at, pbytes, prim, szal};
use ctmir::sem_eff_xt::{x_arr_len, x_cmp_prim, x_elem, x_layout, x_off_at, x_offs_of, x_pbytes, x_pointee, x_prim, x_rigid, x_szal, x_wide, Cx as Dump};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xv::{eq_ity, x_inner_ptr, x_pair_of};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_pos, pow2};
use vstd::prelude::*;

verus! {

/// `cs` are the bytes that `r` gives, if it gives any; if not, that is undefined behaviour.
pub open spec fn done(r: Result<Seq<AB>, Er>, v: Vw, ns: Seq<Node>, q: Rho, cs: Seq<Ck>) -> bool { match r { Ok(bs) => cks_ok(v, ns, q, cs, bs), Err(e) => e is Ub } }

// ---- numbers and chunks ----

/// How many bytes the chunks are.
#[verifier::loop_isolation(false)]
pub fn bytes_of(cs: &Vec<Ck>) -> (r: Option<usize>)
    ensures r matches Some(n) ==> forall|v: Vw, ns: Seq<Node>, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, ns, q, cs@, bs) ==> bs.len() == n,
{
    let mut k = cs.len();
    let mut n: usize = 0;
    while k > 0
        invariant k <= cs@.len(), forall|v: Vw, ns: Seq<Node>, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, ns, q, cs@.skip(k as int), bs) ==> bs.len() == n,
        decreases k,
    {
        if cs[k - 1].n > usize::MAX - n { return None; }
        proof {
            let (x, y) = (cs@.skip(k - 1), cs@.skip(k as int));
            assert(x.drop_first() =~= y && x[0] == cs@[k - 1]);
            assert forall|v: Vw, ns: Seq<Node>, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, ns, q, x, bs) implies bs.len() == n + cs@[k - 1].n by {
                assert(cks_ok(v, ns, q, y, bs.skip(x[0].n as int)));
            }
        }
        n += cs[k - 1].n;
        k -= 1;
    }
    assert(cs@.skip(0) =~= cs@);
    Some(n)
}

/// `t` is the integer in the bytes.
pub open spec fn num_ok(r: Result<u128, Er>, w: u64) -> bool { match r { Ok(u) => u == w, Err(e) => e is Ub } }

/// The integer that the chunks hold.
pub fn int_of(a: &mut Arena, cs: &Vec<Ck>) -> (r: Option<usize>)
    requires old(a).wf(), cks_in(old(a).ns@, cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, old(a).ns@, q, cs@, bs) ==> num_ok(int_val(bs), val(final(a).ns@, q, t)),
{
    hide(cks_ok);
    hide(dec);
    let n = match bytes_of(cs) { Some(n) => n, None => return None };
    number(a, cs, n)
}

/// The integer `t` as `n` bytes.
pub fn int_ck(n: usize, t: usize) -> (r: Vec<Ck>)
    requires n <= 8,
    ensures
        forall|ns: Seq<Node>| t < ns.len() ==> #[trigger] cks_in(ns, r@),
        forall|v: Vw, ns: Seq<Node>, q: Rho| #[trigger] cks_ok(v, ns, q, r@, enc(val(ns, q, t) as nat, n as nat, None)),
{
    let mut r: Vec<Ck> = Vec::new();
    r.push(Ck { n, k: CK::Int(t) });
    proof {
        assert forall|v: Vw, ns: Seq<Node>, q: Rho| #[trigger] cks_ok(v, ns, q, r@, enc(val(ns, q, t) as nat, n as nat, None)) by {
            let bs = enc(val(ns, q, t) as nat, n as nat, None);
            lemma_enc_bytes(val(ns, q, t), n as nat);
            assert(bs.take(n as int) =~= bs && r@.drop_first().len() == 0 && bs.skip(n as int).len() == 0);
            assert(cks_ok(v, ns, q, r@.drop_first(), bs.skip(n as int)));
        }
    }
    r
}

/// Two integers from two values.
fn two(a: &mut Arena, x: &SV, y: &SV) -> (r: Option<(usize, usize)>)
    requires old(a).wf(), cks_in(old(a).ns@, x.cs@), cks_in(old(a).ns@, y.cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((s, t)) ==> final(a).has(s) && final(a).has(t) && forall|v: Vw, q: Rho, u: EV, w: EV| #[trigger] sv_ok(v, old(a).ns@, q, *x, u) && #[trigger] sv_ok(v, old(a).ns@, q, *y, w)
            ==> num_ok(int_val(u.bs), val(final(a).ns@, q, s)) && num_ok(int_val(w.bs), val(final(a).ns@, q, t)),
{
    hide(cks_ok);
    hide(int_val);
    let ghost a0 = *a;
    let s = match int_of(a, &x.cs) { Some(s) => s, None => return None };
    let ghost a1 = *a;
    proof { lemma_cks_ext(a0, a1, arbitrary(), arbitrary(), y.cs@, seq![]); }
    let t = match int_of(a, &y.cs) { Some(t) => t, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_ext(a1, *a);
        assert forall|v: Vw, q: Rho, u: EV, w: EV| #[trigger] sv_ok(v, a0.ns@, q, *x, u) && #[trigger] sv_ok(v, a0.ns@, q, *y, w)
            implies num_ok(int_val(u.bs), val(a.ns@, q, s)) && num_ok(int_val(w.bs), val(a.ns@, q, t)) by {
            lemma_cks_ext(a0, a1, v, q, y.cs@, w.bs);
            assert(val(a.ns@, q, s) == val(a1.ns@, q, s));
        }
    }
    Some((s, t))
}

// ---- operators ----

/// `/` and `%` have a value only for a divisor that the width does not cut to zero.
proof fn lemma_nz(op: BinOp, it: CTy, rt: CTy, w: u8, u: u128, c: u64)
    requires bin_ok(op, it, rt, u, c as u128), op is Div || op is Rem, w_ok(w), bits(it) == w,
    ensures c as nat % md(w) != 0,
{
    lemma2_to64();
    assert(pow2(bits(it)) == md(w));
    lemma_pow2_pos((bits(it) - 1) as nat);
}

/// `binop` on two numbers of any width: a term for it at the width of `it`.
fn op_term(a: &mut Arena, op: &COp, it: &CTy, s: usize, t: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(s), old(a).has(t),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(o) ==> final(a).has(o) && (exists|w: u8| w_ok(w) && #[trigger] bits(*it) == w) && forall|q: Rho| (op is Rem ==> val(old(a).ns@, q, t) as nat % pow2(bits(*it)) != 0)
            ==> binop(*op, *it, val(old(a).ns@, q, s) as u128, val(old(a).ns@, q, t) as u128) == #[trigger] val(final(a).ns@, q, o),
{
    let ghost a0 = *a;
    let w = match width(it) { Some(w) => w, None => return None };
    let x = tr(a, w, s);
    let ghost a1 = *a;
    let y = tr(a, w, t);
    let ghost a2 = *a;
    proof { lemma_ext(a0, a1); lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
    let r = t_bin_nz(a, op, it, w, x, y);
    proof {
        lemma_ext_trans(a0, a2, *a);
        lemma2_to64();
        assert(pow2(bits(*it)) == md(w));
        if let Some(o) = r {
            assert forall|q: Rho| (op is Rem ==> val(a0.ns@, q, t) as nat % pow2(bits(*it)) != 0) implies binop(*op, *it, val(a0.ns@, q, s) as u128, val(a0.ns@, q, t) as u128) == #[trigger] val(a.ns@, q, o) by {
                assert(val(a2.ns@, q, x) == val(a1.ns@, q, x));
                assert(val(a2.ns@, q, x) == val(a0.ns@, q, s) as nat % md(w));
                assert(val(a2.ns@, q, y) == val(a0.ns@, q, t) as nat % md(w));
            }
        }
    }
    r
}

pub open spec fn is_rel(op: COp) -> bool { op is Eq || op is Lt || op is Le || op is Ne || op is Ge || op is Gt }

/// What `rbin` is for two numbers.
proof fn lemma_rbin(m: MirCrate, mem: Mem, op: BinOp, x: EV, y: EV, dt: Ty, it: CTy, rt: CTy, cop: COp, s: u64, t: u64, o: u64)
    requires
        !(op is Offset), core_bin(op) == Some(cop), cmp_prim(m, x.ty) == Some(it), cmp_prim(m, y.ty) == Some(rt), is_rel(cop) || prim(m, x.ty) is Some && prim(m, y.ty) is Some,
        prim(m, dt) == Some(if is_rel(cop) { CTy::Bool } else { it }), num_ok(int_val(x.bs), s), num_ok(int_val(y.bs), t), exists|w: u8| w_ok(w) && #[trigger] bits(it) == w,
        (cop is Rem ==> t as nat % pow2(bits(it)) != 0) ==> binop(cop, it, s as u128, t as u128) == o,
    ensures
        rbin(m, mem, op, x, y, dt) matches Ok(bs) ==> bs == enc(o as nat, pbytes(if is_rel(cop) { CTy::Bool } else { it }), None),
        rbin(m, mem, op, x, y, dt) matches Err(e) ==> e is Ub,
{
    hide(int_val);
    hide(prim);
    hide(cmp_prim);
    hide(bin_ok);
    if let (Ok(u), Ok(c)) = (int_val(x.bs), int_val(y.bs)) {
        if bin_ok(op, it, rt, u, c) && cop is Rem {
            let w = choose|w: u8| w_ok(w) && #[trigger] bits(it) == w;
            lemma_nz(op, it, rt, w, u, t);
            lemma2_to64();
            assert(pow2(bits(it)) == md(w));
        }
    }
}

/// Whether a number is 0 is all that a comparison with 0 asks.
proof fn lemma_zero_same(cop: COp, n: u64, s: u64)
    requires cop is Eq || cop is Ne, (n == 0) == (s == 0),
    ensures binop(cop, CTy::Usize, n as u128, 0) == binop(cop, CTy::Usize, s as u128, 0),
{
    reveal(binop);
    lemma2_to64();
    assert(bits(CTy::Usize) == 64 && !signed(CTy::Usize));
    vstd::arithmetic::div_mod::lemma_small_mod(n as nat, pow2(64));
    vstd::arithmetic::div_mod::lemma_small_mod(s as nat, pow2(64));
    vstd::arithmetic::div_mod::lemma_small_mod(0, pow2(64));
    assert(ival(CTy::Usize, n as u128) == n && ival(CTy::Usize, s as u128) == s && ival(CTy::Usize, 0) == 0);
}

/// What `rbin` is for the address `x` of a pointer against 0, `s` being 0 where the address is.
proof fn lemma_rbin_nil(m: MirCrate, mem: Mem, op: BinOp, x: EV, y: EV, dt: Ty, cop: COp, s: u64, o: u64)
    requires
        !(op is Offset), core_bin(op) == Some(cop), cop is Eq || cop is Ne, cmp_prim(m, x.ty) == Some(CTy::Usize), cmp_prim(m, y.ty) is Some, prim(m, dt) == Some(CTy::Bool),
        x.bs.len() == 8, nil_as(x.bs, s), num_ok(int_val(y.bs), 0), binop(cop, CTy::Usize, s as u128, 0) == o,
    ensures
        rbin(m, mem, op, x, y, dt) matches Ok(bs) ==> bs == enc(o as nat, pbytes(CTy::Bool), None),
        rbin(m, mem, op, x, y, dt) matches Err(e) ==> e is Ub,
{
    hide(rbin);
    ctmir::sem_eff_agree_b::lemma_dec(x.bs);
    assert(ctmir::sem_eff_agree_b::cap(8) == 0x1_0000_0000_0000_0000) by (compute);
    lemma2_to64();
    let n = match dec(x.bs) { Some(n) => n as u64, None => s };
    assert(bits(CTy::Usize) == 64);
    assert(w_ok(8) || w_ok(64));
    lemma_zero_same(cop, n, s);
    assert(num_ok(int_val(x.bs), n));
    lemma_rbin(m, mem, op, x, y, dt, CTy::Usize, cmp_prim(m, y.ty)->Some_0, cop, n, 0, o);
}

/// The term of an address.
fn nil_of(cs: &Vec<Ck>) -> (r: Option<usize>)
    ensures r matches Some(t) ==> cs@ =~= seq![Ck { n: 8, k: CK::Nil(t) }],
{
    if cs.len() != 1 || cs[0].n != 8 { return None; }
    match cs[0].k { CK::Nil(t) => Some(t), _ => None }
}

/// **The address of a pointer compared with 0**, as `is_null` does it.
fn null_eq(a: &mut Arena, c: &Dump, op: &BinOp, x: &SV, s: usize, y: &SV, dt: Ty) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, x.cs@), cks_in(old(a).ns@, y.cs@), x.cs@ == seq![Ck { n: 8, k: CK::Nil(s) }],
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, mem: Mem, u: EV, w: EV| #[trigger] sv_ok(v, old(a).ns@, q, *x, u) && #[trigger] sv_ok(v, old(a).ns@, q, *y, w)
            ==> done(#[trigger] rbin(*c.m, mem, *op, u, w, dt), v, final(a).ns@, q, z@),
{
    hide(cks_in);
    hide(rbin);
    hide(int_val);
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); assert(ck_in(a0.ns@, x.cs@[0])) by { reveal(cks_in); } }
    let cop = match x_core_bin(op) { Some(o) => o, None => return None };
    if matches!(op, BinOp::Offset) || !matches!(cop, COp::Eq | COp::Ne) { return None; }
    let it = match (x_cmp_prim(c, x.ty), x_cmp_prim(c, y.ty)) { (Some(i), Some(_)) => i, _ => return None };
    if !matches!(it, CTy::Usize) || !matches!(x_prim(c, dt), Some(CTy::Bool)) { return None; }
    let t = match int_of(a, &y.cs) { Some(t) => t, None => return None };
    let ghost a1 = *a;
    if !matches!(a.ns[t], Node::Const(0)) { return None; }
    let o = match op_term(a, &cop, &it, s, t) { Some(o) => o, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
    let z = int_ck(1, o);
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_ext(a0, a1);
        assert forall|v: Vw, q: Rho, mem: Mem, u: EV, w: EV| #[trigger] sv_ok(v, a0.ns@, q, *x, u) && #[trigger] sv_ok(v, a0.ns@, q, *y, w)
            implies done(#[trigger] rbin(*c.m, mem, *op, u, w, dt), v, a.ns@, q, z@) by {
            assert(cks_ok(v, a0.ns@, q, x.cs@.drop_first(), u.bs.skip(8)));
            assert(u.bs.take(8) =~= u.bs);
            assert(ck_ok(v, a0.ns@, q, x.cs@[0], u.bs));
            assert(val(a1.ns@, q, t) == 0);
            lemma_rbin_nil(*c.m, mem, *op, u, w, dt, cop, val(a0.ns@, q, s), val(a.ns@, q, o));
            assert(cks_ok(v, a.ns@, q, z@, enc(val(a.ns@, q, o) as nat, 1, None)));
        }
    }
    Some(z)
}

/// **A binary operator** on numbers.
pub fn bin_rv(a: &mut Arena, c: &Dump, op: &BinOp, x: &SV, y: &SV, dt: Ty) -> (r: Option<Vec<Ck>>)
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
    if let Some(s) = nil_of(&x.cs) { return null_eq(a, c, op, x, s, y, dt); }
    if matches!(x_cmp_prim(c, x.ty), Some(CTy::U128)) { return crate::ef_u128::bin_wide(a, c, op, x, y, dt); }
    let cop = match x_core_bin(op) { Some(o) => o, None => return None };
    if matches!(op, BinOp::Offset) { return None; }
    let (it, rt) = match (x_cmp_prim(c, x.ty), x_cmp_prim(c, y.ty)) { (Some(i), Some(j)) => (i, j), _ => return None };
    let rel = matches!(cop, COp::Eq | COp::Lt | COp::Le | COp::Ne | COp::Ge | COp::Gt);
    if !rel && (x_prim(c, x.ty).is_none() || x_prim(c, y.ty).is_none()) { return None; }
    let ot = match x_prim(c, dt) { Some(t) => t, None => return None };
    if !(if rel { matches!(ot, CTy::Bool) } else { eq_ity(&ot, &it) }) { return None; }
    let (s, t) = match two(a, x, y) { Some(p) => p, None => return None };
    let ghost a1 = *a;
    let o = match op_term(a, &cop, &it, s, t) { Some(o) => o, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
    let n = x_pbytes(&ot);
    if n > 8 { proof { lemma_ext_trans(a0, a1, *a); } return None; }
    let z = int_ck(n, o);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|v: Vw, q: Rho, mem: Mem, u: EV, w: EV| #[trigger] sv_ok(v, a0.ns@, q, *x, u) && #[trigger] sv_ok(v, a0.ns@, q, *y, w)
            implies done(#[trigger] rbin(*c.m, mem, *op, u, w, dt), v, a.ns@, q, z@) by {
            lemma_rbin(*c.m, mem, *op, u, w, dt, it, rt, cop, val(a1.ns@, q, s), val(a1.ns@, q, t), val(a.ns@, q, o));
            assert(cks_ok(v, a.ns@, q, z@, enc(val(a.ns@, q, o) as nat, n as nat, None)));
        }
    }
    Some(z)
}

/// `BinOp::Cmp`'s byte from the two comparisons.
proof fn lemma_cmp(it: CTy, s: u64, t: u64, l: u64, g: u64, z: u64)
    requires binop(COp::Lt, it, s as u128, t as u128) == l, binop(COp::Gt, it, s as u128, t as u128) == g, z == op_val(Op::Sub, g, l) as nat % bmod(1),
    ensures z == cmp_byte(ival(it, s as u128), ival(it, t as u128)),
{
    reveal(binop);
    let d = op_val(Op::Sub, g, l);
    if l == 1 { assert(d == u64::MAX); } else { assert(d == g); }
}

/// **The three-way comparison.**
pub fn cmp_rv(a: &mut Arena, c: &Dump, x: &SV, y: &SV) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, x.cs@), cks_in(old(a).ns@, y.cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, mem: Mem, u: EV, w: EV, dt: Ty| #[trigger] sv_ok(v, old(a).ns@, q, *x, u) && #[trigger] sv_ok(v, old(a).ns@, q, *y, w)
            ==> done(#[trigger] rbin(*c.m, mem, BinOp::Cmp, u, w, dt), v, final(a).ns@, q, z@),
{
    hide(cks_ok);
    hide(cks_in);
    hide(int_val);
    hide(cmp_prim);
    hide(op_val);
    let ghost a0 = *a;
    let it = match (x_cmp_prim(c, x.ty), x_cmp_prim(c, y.ty)) { (Some(i), Some(_)) => i, _ => return None };
    let (s, t) = match two(a, x, y) { Some(p) => p, None => return None };
    let ghost a1 = *a;
    let l = match op_term(a, &COp::Lt, &it, s, t) { Some(o) => o, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
    let g = match op_term(a, &COp::Gt, &it, s, t) { Some(o) => o, None => { proof { lemma_ext_trans(a0, a2, *a); } return None } };
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); }
    let d = bin(a, Op::Sub, g, l, 8);
    let ghost a4 = *a;
    let o = low(a, 1, d);
    let z = int_ck(1, o);
    proof {
        lemma_ext_trans(a0, a3, a4);
        lemma_ext_trans(a0, a4, *a);
        assert forall|v: Vw, q: Rho, mem: Mem, u: EV, w: EV, dt: Ty| #[trigger] sv_ok(v, a0.ns@, q, *x, u) && #[trigger] sv_ok(v, a0.ns@, q, *y, w)
            implies done(#[trigger] rbin(*c.m, mem, BinOp::Cmp, u, w, dt), v, a.ns@, q, z@) by {
            assert(val(a3.ns@, q, l) == val(a2.ns@, q, l));
            assert(val(a2.ns@, q, s) == val(a1.ns@, q, s) && val(a2.ns@, q, t) == val(a1.ns@, q, t));
            lemma_cmp(it, val(a1.ns@, q, s), val(a1.ns@, q, t), val(a2.ns@, q, l), val(a3.ns@, q, g), val(a.ns@, q, o));
            assert(cks_ok(v, a.ns@, q, z@, enc(val(a.ns@, q, o) as nat, 1, None)));
        }
    }
    Some(z)
}

// ---- several fields ----

/// The fields `vs` at the offsets `os` of `n` bytes: `build`.
#[verifier::loop_isolation(false)]
pub fn built(a: &mut Arena, os: &Vec<MachineSize>, vs: &Vec<SV>, n: usize) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), svs_in(old(a).ns@, vs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, old(a).ns@, q, vs@, xs)
            ==> (build(os@, xs, n as nat, vs@.len()) matches Ok(bs) && cks_ok(v, final(a).ns@, q, z@, bs)),
{
    hide(cks_ok);
    hide(cks_in);
    let ghost a0 = *a;
    let mut z: Vec<Ck> = Vec::new();
    z.push(Ck { n, k: CK::Un });
    let mut k: usize = 0;
    proof {
        assert(cks_in(a0.ns@, z@)) by { reveal(cks_in); }
        assert(z@ =~= seq![Ck { n, k: CK::Un }]);
        assert forall|v: Vw, q: Rho| #[trigger] cks_ok(v, a0.ns@, q, z@, blank(n as nat)) by { crate::ef_term::lemma_un(v, a0.ns@, q, n); }
    }
    while k < vs.len()
        invariant
            k <= vs@.len(), a.wf(), ext(a0, *a), cks_in(a.ns@, z@),
            forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, a0.ns@, q, vs@, xs) ==> (build(os@, xs, n as nat, k as nat) matches Ok(bs) && bs.len() == n && cks_ok(v, a.ns@, q, z@, bs)),
        decreases vs.len() - k,
    {
        let (o, m) = match (x_off_at(os, k), bytes_of(&vs[k].cs)) { (Some(o), Some(m)) => (o, m), _ => return None };
        if o > n || m > n - o { return None; }
        let ghost a1 = *a;
        proof { assert(cks_in(a0.ns@, vs@[k as int].cs@)); lemma_cks_ext(a0, a1, arbitrary(), arbitrary(), vs@[k as int].cs@, seq![]); }
        let y = match overlay(a, &z, o, &vs[k].cs, m) { Some(y) => y, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, a0.ns@, q, vs@, xs) implies
                (build(os@, xs, n as nat, (k + 1) as nat) matches Ok(bs) && bs.len() == n && cks_ok(v, a.ns@, q, y@, bs)) by {
                let b0 = build(os@, xs, n as nat, k as nat)->Ok_0;
                assert(sv_ok(v, a0.ns@, q, vs@[k as int], xs[k as int]));
                lemma_cks_ext(a0, a1, v, q, vs@[k as int].cs@, xs[k as int].bs);
                assert(cks_ok(v, a1.ns@, q, z@, b0));
                assert(cks_ok(v, a.ns@, q, y@, over(b0, o as nat, xs[k as int].bs)));
            }
        }
        z = y;
        k += 1;
    }
    Some(z)
}

// ---- checked operators ----

pub open spec fn over_is(op: COp, it: CTy, s: u64, t: u64, o: u64, f: u64) -> bool { binop(op, it, s as u128, t as u128) == o && f == b2u(!in_range(it, exact(op, it, s, t))) }

/// The wrapped result and the overflow flag.
fn over_term(a: &mut Arena, op: &COp, it: &CTy, s: usize, t: usize) -> (r: Option<(usize, usize)>)
    requires old(a).wf(), old(a).has(s), old(a).has(t), op is Add || op is Sub || op is Mul,
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((o, f)) ==> final(a).has(o) && final(a).has(f) && forall|q: Rho| #[trigger] over_is(*op, *it, val(old(a).ns@, q, s), val(old(a).ns@, q, t), val(final(a).ns@, q, o), val(final(a).ns@, q, f)),
{
    hide(sflag_val);
    hide(in_w);
    hide(in_range);
    hide(exact);
    let ghost a0 = *a;
    let w = match width(it) { Some(w) => w, None => return None };
    let sg = is_signed(it);
    let x = tr(a, w, s);
    let ghost a1 = *a;
    let y = tr(a, w, t);
    let ghost a2 = *a;
    proof { lemma_ext(a0, a1); lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
    let o = match t_binop(a, op, it, w, x, y) { Some(o) => o, None => { proof { lemma_ext_trans(a0, a2, *a); } return None } };
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); }
    let f = if sg { t_soverflow(a, op, it, w, x, y, o) } else if w == 64 && matches!(op, COp::Mul) { Some(crate::tv_mir_wide::t_mul_over(a, Ghost(*it), x, y)) }
        else { t_overflow(a, op, it, w, x, y, o) };
    proof { lemma_ext_trans(a0, a3, *a); lemma_ext(a3, *a); }
    let f = match f { Some(f) => f, None => return None };
    proof {
        assert forall|q: Rho| #[trigger] over_is(*op, *it, val(a0.ns@, q, s), val(a0.ns@, q, t), val(a.ns@, q, o), val(a.ns@, q, f)) by {
            let (u, c) = (val(a0.ns@, q, s), val(a0.ns@, q, t));
            assert(val(a.ns@, q, o) == val(a3.ns@, q, o));
            assert(val(a2.ns@, q, x) == val(a1.ns@, q, x) && val(a3.ns@, q, x) == val(a2.ns@, q, x) && val(a3.ns@, q, y) == val(a2.ns@, q, y));
            let (lu, lc, rt) = (val(a3.ns@, q, x), val(a3.ns@, q, y), val(a3.ns@, q, o));
            assert(lu == u as nat % md(w) && lc == c as nat % md(w));
            assert(binop(*op, *it, u as u128, c as u128) == rt);
            assert(val(a.ns@, q, f) == if sg { sflag_val(*op, w, lu, lc, rt) } else { b2u(!in_w(*op, *it, w, u, c)) });
            crate::tv_mir_rv::lemma_over(*op, *it, w, u, c, lu, lc, rt);
        }
    }
    Some((o, f))
}

/// The two fields of a checked result.
pub open spec fn pair(t: Ty, n: nat, o: u64, f: u64) -> Seq<EV> { seq![EV { ty: t, bs: enc(o as nat, n, None) }, EV { ty: t, bs: enc(f as nat, 1, None) }] }

proof fn lemma_pair_ok(v: Vw, ns: Seq<Node>, q: Rho, vs: Seq<SV>, t: Ty, n: nat, o: u64, f: u64)
    requires vs.len() == 2, vs[0].ty == t, vs[1].ty == t, cks_ok(v, ns, q, vs[0].cs@, enc(o as nat, n, None)), cks_ok(v, ns, q, vs[1].cs@, enc(f as nat, 1, None)),
    ensures svs_ok(v, ns, q, vs, pair(t, n, o, f)),
{
    hide(cks_ok);
}

proof fn lemma_rchecked(m: MirCrate, op: BinOp, x: EV, y: EV, dt: Ty, it: CTy, cop: COp, s: u64, t: u64, o: u64, f: u64, os: Seq<MachineSize>, n: nat)
    requires
        op is Add && cop is Add || op is Sub && cop is Sub || op is Mul && cop is Mul, prim(m, x.ty) == Some(it), num_ok(int_val(x.bs), s), num_ok(int_val(y.bs), t),
        szal(m, dt) matches Some((z, _)) && z == n, ctmir::sem::layout(m, dt) matches Some(l) && ctmir::sem::offs_of(l.fields) == Some(os), os.len() == 2,
        ctmir::sem_eff_ev::pair_of(m, dt, x.ty), over_is(cop, it, s, t, o, f),
    ensures
        rchecked(m, op, x, y, dt) matches Ok(bs) ==> build(os, pair(x.ty, pbytes(it), o, f), n, 2) == Ok::<Seq<AB>, Er>(bs),
        rchecked(m, op, x, y, dt) matches Err(e) ==> e is Ub || build(os, pair(x.ty, pbytes(it), o, f), n, 2) == Err::<Seq<AB>, Er>(e),
{
    hide(int_val);
    hide(build);
    hide(prim);
    hide(ctmir::sem_eff_ev::pair_of);
    hide(in_range);
    hide(ival);
}

/// **`CheckedBinaryOp`.**
pub fn checked_rv(a: &mut Arena, c: &Dump, op: &BinOp, x: &SV, y: &SV, dt: Ty) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, x.cs@), cks_in(old(a).ns@, y.cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, u: EV, w: EV| #[trigger] sv_ok(v, old(a).ns@, q, *x, u) && #[trigger] sv_ok(v, old(a).ns@, q, *y, w)
            ==> done(rchecked(*c.m, *op, u, w, dt), v, final(a).ns@, q, z@),
{
    hide(cks_ok);
    hide(cks_in);
    hide(rchecked);
    hide(build);
    hide(int_val);
    hide(over_is);
    hide(num_ok);
    hide(ctmir::sem_eff_ev::pair_of);
    let ghost a0 = *a;
    let cop = match op { BinOp::Add => COp::Add, BinOp::Sub => COp::Sub, BinOp::Mul => COp::Mul, _ => return None };
    let it = match x_prim(c, x.ty) { Some(i) => i, None => return None };
    let (n, l) = match (x_szal(c, dt), x_layout(c, dt)) { (Some((n, _)), Some(l)) => (n, l), _ => return None };
    let os = match x_offs_of(&l.fields) { Some(o) => o, None => return None };
    if os.len() != 2 || !x_pair_of(c, dt, x.ty) { return None; }
    let k = x_pbytes(&it);
    if k > 8 { return None; }
    let (s, t) = match two(a, x, y) { Some(p) => p, None => return None };
    let ghost a1 = *a;
    let (o, f) = match over_term(a, &cop, &it, s, t) { Some(p) => p, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); }
    let mut vs: Vec<SV> = Vec::new();
    vs.push(SV { ty: x.ty, cs: int_ck(k, o) });
    vs.push(SV { ty: x.ty, cs: int_ck(1, f) });
    let z = match built(a, os, &vs, n) { Some(z) => z, None => { proof { lemma_ext_trans(a0, a2, *a); } return None } };
    proof {
        lemma_ext_trans(a0, a2, *a);
        assert forall|v: Vw, q: Rho, u: EV, w: EV| #[trigger] sv_ok(v, a0.ns@, q, *x, u) && #[trigger] sv_ok(v, a0.ns@, q, *y, w)
            implies done(rchecked(*c.m, *op, u, w, dt), v, a.ns@, q, z@) by {
            let (ro, rf) = (val(a2.ns@, q, o), val(a2.ns@, q, f));
            assert(over_is(cop, it, val(a1.ns@, q, s), val(a1.ns@, q, t), ro, rf));
            lemma_rchecked(*c.m, *op, u, w, dt, it, cop, val(a1.ns@, q, s), val(a1.ns@, q, t), ro, rf, os@, n as nat);
            lemma_pair_ok(v, a2.ns@, q, vs@, x.ty, k as nat, ro, rf);
        }
    }
    Some(z)
}

/// An unchecked operator with a result did not overflow.
proof fn lemma_no_over(m: MirCrate, mem: Mem, op: BinOp, x: EV, y: EV, dt: Ty, it: CTy, cop: COp, s: u64, t: u64, o: u64, f: u64)
    requires
        op is AddUnchecked && cop is Add || op is SubUnchecked && cop is Sub || op is MulUnchecked && cop is Mul, prim(m, x.ty) == Some(it), num_ok(int_val(x.bs), s), num_ok(int_val(y.bs), t),
        over_is(cop, it, s, t, o, f), rbin(m, mem, op, x, y, dt) is Ok,
    ensures f == 0,
{
    hide(int_val);
    hide(in_range);
    hide(ival);
}

/// **No overflow**: the flag of an unchecked `+`, `-` or `*` is 0, for with an overflow MIR has no run.
pub fn no_over(a: &mut Arena, c: &Dump, op: &BinOp, x: &SV, y: &SV, Ghost(dt): Ghost<Ty>) -> (r: Vec<Fact>)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, x.cs@), cks_in(old(a).ns@, y.cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@),
        forall|v: Vw, q: Rho, mem: Mem, u: EV, w: EV| #[trigger] sv_ok(v, old(a).ns@, q, *x, u) && #[trigger] sv_ok(v, old(a).ns@, q, *y, w) && (#[trigger] rbin(*c.m, mem, *op, u, w, dt)) is Ok
            ==> facts_ok(final(a).ns@, q, r@),
{
    hide(cks_ok);
    hide(cks_in);
    hide(rbin);
    hide(int_val);
    hide(over_is);
    hide(num_ok);
    let ghost a0 = *a;
    let mut r: Vec<Fact> = Vec::new();
    let cop = match op { BinOp::AddUnchecked => COp::Add, BinOp::SubUnchecked => COp::Sub, BinOp::MulUnchecked => COp::Mul, _ => { proof { lemma_ext_refl(a0); } return r } };
    let it = match x_prim(c, x.ty) { Some(i) => i, None => { proof { lemma_ext_refl(a0); } return r } };
    let (s, t) = match two(a, x, y) { Some(p) => p, None => return r };
    let ghost a1 = *a;
    let (o, f) = match over_term(a, &cop, &it, s, t) { Some(p) => p, None => { proof { lemma_ext_trans(a0, a1, *a); } return r } };
    proof { lemma_ext_trans(a0, a1, *a); }
    r.push(Fact { t: f, v: 0 });
    proof {
        assert forall|v: Vw, q: Rho, mem: Mem, u: EV, w: EV| #[trigger] sv_ok(v, a0.ns@, q, *x, u) && #[trigger] sv_ok(v, a0.ns@, q, *y, w) && (#[trigger] rbin(*c.m, mem, *op, u, w, dt)) is Ok
            implies facts_ok(a.ns@, q, r@) by {
            let (vo, vf) = (val(a.ns@, q, o), val(a.ns@, q, f));
            assert(over_is(cop, it, val(a1.ns@, q, s), val(a1.ns@, q, t), vo, vf));
            lemma_no_over(*c.m, mem, *op, u, w, dt, it, cop, val(a1.ns@, q, s), val(a1.ns@, q, t), vo, vf);
        }
    }
    r
}

// ---- unary operators ----

proof fn lemma_runary(m: MirCrate, neg: bool, x: EV, dt: Ty, it: CTy, s: u64, o: u64)
    requires prim(m, x.ty) == Some(it), prim(m, dt) == Some(it), num_ok(int_val(x.bs), s), neg ==> signed(it), unop(un_op(neg), it, s as u128) == o,
    ensures
        runary(m, if neg { UnOp::Neg } else { UnOp::Not }, x, dt) matches Ok(bs) ==> bs == enc(o as nat, pbytes(it), None),
        runary(m, if neg { UnOp::Neg } else { UnOp::Not }, x, dt) matches Err(e) ==> e is Ub,
{
    hide(int_val);
    hide(prim);
}

/// `!` and `-` on numbers.
fn un_num(a: &mut Arena, c: &Dump, neg: bool, x: &SV, dt: Ty) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, x.cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, u: EV| #[trigger] sv_ok(v, old(a).ns@, q, *x, u)
            ==> done(runary(*c.m, if neg { UnOp::Neg } else { UnOp::Not }, u, dt), v, final(a).ns@, q, z@),
{
    hide(cks_ok);
    hide(cks_in);
    hide(int_val);
    hide(runary);
    let ghost a0 = *a;
    let (it, ot) = match (x_prim(c, x.ty), x_prim(c, dt)) { (Some(i), Some(j)) => (i, j), _ => return None };
    let w = match width(&it) { Some(w) => w, None => return None };
    let n = x_pbytes(&it);
    if !eq_ity(&it, &ot) || neg && !is_signed(&it) || n > 8 { return None; }
    let s = match int_of(a, &x.cs) { Some(s) => s, None => return None };
    let ghost a1 = *a;
    let l = tr(a, w, s);
    let ghost a2 = *a;
    let o = t_unop(a, neg, &it, w, l);
    let z = int_ck(n, o);
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, *a);
        assert forall|v: Vw, q: Rho, u: EV| #[trigger] sv_ok(v, a0.ns@, q, *x, u) implies done(runary(*c.m, if neg { UnOp::Neg } else { UnOp::Not }, u, dt), v, a.ns@, q, z@) by {
            assert(val(a2.ns@, q, l) == val(a1.ns@, q, s) as nat % md(w));
            assert(unop(un_op(neg), it, val(a1.ns@, q, s) as u128) == val(a.ns@, q, o));
            lemma_runary(*c.m, neg, u, dt, it, val(a1.ns@, q, s), val(a.ns@, q, o));
            assert(cks_ok(v, a.ns@, q, z@, enc(val(a.ns@, q, o) as nat, n as nat, None)));
        }
    }
    Some(z)
}

/// **A unary operator.**
pub fn un_rv(a: &mut Arena, c: &Dump, op: &UnOp, x: &SV, dt: Ty) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, x.cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, u: EV| #[trigger] sv_ok(v, old(a).ns@, q, *x, u) ==> done(runary(*c.m, *op, u, dt), v, final(a).ns@, q, z@),
{
    hide(cks_ok);
    hide(cks_in);
    match op {
        UnOp::Not => un_num(a, c, false, x, dt),
        UnOp::Neg => un_num(a, c, true, x, dt),
        UnOp::PtrMetadata => {
            let p = match x_pointee(c, x.ty) { Some(p) => p, None => return None };
            match bytes_of(&x.cs) {
                Some(16) => if matches!(x_prim(c, dt), Some(CTy::Usize)) { cut_out(a, &x.cs, 8, 8) } else { None },
                Some(8) => if matches!(x_rigid(c, p), Some(RigidTy::Slice(_)) | Some(RigidTy::Str) | None) { None } else {
                    let z: Vec<Ck> = Vec::new();
                    proof {
                        reveal(cks_in);
                        assert forall|v: Vw, q: Rho| #[trigger] cks_ok(v, a.ns@, q, z@, seq![]) by { reveal(cks_ok); }
                    }
                    Some(z)
                },
                _ => None,
            }
        },
        UnOp::Unknown(_) => None,
    }
}

// ---- casts ----

/// `as` between integers.
fn cast_num(a: &mut Arena, c: &Dump, x: &SV, to: Ty) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, x.cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, e: EEnv, u: EV| #[trigger] sv_ok(v, old(a).ns@, q, *x, u) ==> done(#[trigger] rcast(*c.m, e, CastKind::IntToInt, u, to), v, final(a).ns@, q, z@),
{
    hide(cks_ok);
    hide(cks_in);
    hide(int_val);
    let ghost a0 = *a;
    let (f, t) = match (x_prim(c, x.ty), x_prim(c, to)) { (Some(i), Some(j)) => (i, j), _ => return None };
    if matches!(f, CTy::U128) || matches!(t, CTy::U128) { return crate::ef_u128::cast_wide(a, c, x, to); }
    let (wf, wt) = match (width(&f), width(&t)) { (Some(i), Some(j)) => (i, j), _ => return None };
    let n = x_pbytes(&t);
    if n > 8 { return None; }
    let s = match int_of(a, &x.cs) { Some(s) => s, None => return None };
    let ghost a1 = *a;
    let l = tr(a, wf, s);
    let ghost a2 = *a;
    let o = t_cast(a, &f, wf, &t, wt, l);
    let z = int_ck(n, o);
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, *a);
        assert forall|v: Vw, q: Rho, e: EEnv, u: EV| #[trigger] sv_ok(v, a0.ns@, q, *x, u) implies done(#[trigger] rcast(*c.m, e, CastKind::IntToInt, u, to), v, a.ns@, q, z@) by {
            assert(val(a2.ns@, q, l) == val(a1.ns@, q, s) as nat % md(wf));
            assert(cast(f, t, val(a1.ns@, q, s) as u128) == val(a.ns@, q, o));
            assert(cks_ok(v, a.ns@, q, z@, enc(val(a.ns@, q, o) as nat, n as nat, None)));
        }
    }
    Some(z)
}

/// The same chunks.
pub fn copied(cs: &Vec<Ck>) -> (r: Vec<Ck>)
    ensures r@ == cs@,
{
    let r = cs.clone();
    assert(r@ =~= cs@);
    r
}

/// **A cast.** `copies`: a typed copy at the new type has a meaning, and the operand was read.
pub fn cast_rv(a: &mut Arena, c: &Dump, copies: bool, ck: &CastKind, x: &SV, to: Ty) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), copies ==> crate::ef_take::copies(*c.m, to), cks_in(old(a).ns@, x.cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, e: EEnv, u: EV| #[trigger] sv_ok(v, old(a).ns@, q, *x, u) && (copies ==> ctmir::sem_eff_whole8::came(*c.m, u)) ==> done(#[trigger] rcast(*c.m, e, *ck, u, to), v, final(a).ns@, q, z@),
{
    hide(cks_ok);
    hide(cks_in);
    match ck {
        CastKind::IntToInt => cast_num(a, c, x, to),
        CastKind::PtrToPtr => {
            let w = match (x_pointee(c, x.ty), x_pointee(c, to), x_wide(c, to)) { (Some(_), Some(_), Some(w)) => w, _ => return None };
            match bytes_of(&x.cs) { Some(n) => if n == 16 && !w { cut_out(a, &x.cs, 0, 8) } else if n == (if w { 16 } else { 8 }) { Some(copied(&x.cs)) } else { None }, None => None }
        },
        CastKind::FnPtrToPtr => match bytes_of(&x.cs) { Some(8) => Some(copied(&x.cs)), _ => None },
        CastKind::Subtype => Some(copied(&x.cs)),
        CastKind::Transmute => if copies { crate::ef_trans::trans(c, x.ty, to, &x.cs) } else { None },
        CastKind::PointerCoercion(pc) => match pc {
            PointerCoercion::MutToConstPointer | PointerCoercion::ArrayToPointer | PointerCoercion::UnsafeFnPointer => Some(copied(&x.cs)),
            PointerCoercion::Unsize => to_slice(a, c, x, to),
            PointerCoercion::ReifyFnPointer(_) | PointerCoercion::ClosureFnPointer(_) => crate::ef_trans::fn_ptr(c, x.ty),
            _ => None,
        },
        _ => None,
    }
}

/// `&[T; N]` as `&[T]`: the length is new.
fn to_slice(a: &mut Arena, c: &Dump, x: &SV, to: Ty) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, x.cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, e: EEnv, u: EV| #[trigger] sv_ok(v, old(a).ns@, q, *x, u)
            ==> done(#[trigger] rcast(*c.m, e, CastKind::PointerCoercion(PointerCoercion::Unsize), u, to), v, final(a).ns@, q, z@),
{
    hide(cks_ok);
    hide(ctmir::sem_eff_ev::inner_ptr);
    let ghost a0 = *a;
    let fuel = match x_tfuel(c.m) { Some(f) => f, None => return None };
    let (p, d) = match (x_inner_ptr(c, x.ty, fuel), x_inner_ptr(c, to, fuel)) { (Some(p), Some(d)) => (p, d), _ => return None };
    if !matches!(x_szal(c, to), Some((16, _))) || !matches!(bytes_of(&x.cs), Some(8)) || !matches!(x_rigid(c, d), Some(RigidTy::Slice(_))) { return None; }
    let n = match (x_arr_len(c, p), x_elem(c, p), x_elem(c, d)) { (Some(n), Some((i, j)), Some((k, l))) => if i == k && j == l { n } else { return None }, _ => return None };
    let t = konst(a, n);
    let mut y = int_ck(8, t);
    let mut z = copied(&x.cs);
    let ghost y0 = y@;
    z.append(&mut y);
    proof {
        lemma_cks_ext(a0, *a, arbitrary(), arbitrary(), x.cs@, seq![]);
        assert(cks_in(a.ns@, y0));
        assert(z@ =~= x.cs@ + y0);
        assert forall|i: int| 0 <= i < z@.len() implies ck_in(a.ns@, #[trigger] z@[i]) by { if i < x.cs@.len() { assert(z@[i] == x.cs@[i]); } else { assert(z@[i] == y0[i - x.cs@.len()]); } }
        assert forall|v: Vw, q: Rho, e: EEnv, u: EV| #[trigger] sv_ok(v, a0.ns@, q, *x, u) implies done(#[trigger] rcast(*c.m, e, CastKind::PointerCoercion(PointerCoercion::Unsize), u, to), v, a.ns@, q, z@) by {
            let m = enc_pv(word(n as nat));
            lemma_cks_ext(a0, *a, v, q, x.cs@, u.bs);
            assert(val(a.ns@, q, t) == n);
            assert(cks_ok(v, a.ns@, q, y0, m));
            assert((u.bs + m).take(8) =~= u.bs && (u.bs + m).skip(8) =~= m);
            lemma_cks_cat(v, a.ns@, q, x.cs@, y0, u.bs + m, 8);
        }
    }
    Some(z)
}

} // verus!
