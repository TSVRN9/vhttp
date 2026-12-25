//! `u128` in `tv_mir`: a value is a pair of terms (`SV::Wide`, `tv_wide`). Accepted: constants, casts from the unsigned types and to every
//! type up to 64 bits, `+ - * & | ^ !` and the comparisons, `<<` and `>>` by a constant below 128 or by a word not known (`tv_wide_sh`), and the
//! overflow of `+`, of `-`, and of `*` (`tv_wide_mul`). Refused: `i128`, division. Also the overflow of a 64-bit `*`.
use crate::tv_mir_int::*;
use crate::tv_mir_rv::*;
use crate::tv_mir_val::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use crate::tv_wide::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{binop, bits, cast, ival, signed, trunc, unop, uval, Event, Frame, Val};
use ctcore::syntax::{BinOp, IntTy};
#[cfg(verus_keep_ghost)]
use ctcore::syntax::UnOp;
use ctmir::eval_tab::{t_int_ty, t_op_ty, Tabs};
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::interp_val::CVal;
#[cfg(verus_keep_ghost)]
use ctmir::interp_val::cv;
use ctmir::mir;
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// The overflow flag of a 64-bit `*`: the high word is not 0.
pub fn t_mul_over(a: &mut Arena, Ghost(it): Ghost<IntTy>, x: usize, y: usize) -> (t: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(y), bits(it) == 64, !signed(it),
    ensures
        grew(*old(a), *final(a), t),
        forall|q: Rho, u: u64, v: u64| val(old(a).ns@, q, x) == u as nat % md(64) && val(old(a).ns@, q, y) == v as nat % md(64)
            ==> #[trigger] val(final(a).ns@, q, t) == b2u(!#[trigger] in_w(BinOp::Mul, it, 64, u, v)),
{
    let ghost a0 = *a;
    let h = bin(a, Op::Mulh, x, y, 8);
    let ghost a1 = *a;
    let z = bin_c(a, Op::Eq, h, 0, 8);
    let ghost a2 = *a;
    let t = bin_c(a, Op::Eq, z, 0, 8);
    proof {
        assert forall|q: Rho, u: u64, v: u64| val(a0.ns@, q, x) == u as nat % md(64) && val(a0.ns@, q, y) == v as nat % md(64)
            implies #[trigger] val(a.ns@, q, t) == b2u(!#[trigger] in_w(BinOp::Mul, it, 64, u, v)) by {
            vstd::arithmetic::power2::lemma2_to64();
            vstd::arithmetic::div_mod::lemma_small_mod(u as nat, b64() as nat);
            vstd::arithmetic::div_mod::lemma_small_mod(v as nat, b64() as nat);
            assert(ival(it, u as u128) == u && ival(it, v as u128) == v);
            let p = u * v;
            assert(p >= 0) by (nonlinear_arith) requires p == u * v;
            crate::tv_rule_mulh::lemma_mulh(u, v);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(p, b64());
            assert(val(a1.ns@, q, h) == op_val(Op::Mulh, u, v));
        }
    }
    t
}

/// An operand's value as a pair.
pub open spec fn w_is(m: MirCrate, x: Operand, a0: Arena, f: SF, a1: Arena, p: (usize, usize)) -> bool {
    has2(a1, p) && forall|q: Rho| (#[trigger] eval_op(m, sframe(a0.ns@, q, f), x)) matches Some((v, e, k))
        ==> v == Val::Int(wval(a1.ns@, q, p)) && e == Seq::<Event>::empty()
}

proof fn lemma_w_is_ext(m: MirCrate, x: Operand, a0: Arena, f: SF, a1: Arena, a2: Arena, p: (usize, usize))
    requires w_is(m, x, a0, f, a1, p), ext(a1, a2),
    ensures w_is(m, x, a0, f, a2, p),
{
    lemma_ext(a1, a2);
    assert forall|q: Rho| (#[trigger] eval_op(m, sframe(a0.ns@, q, f), x)) is Some implies
        (eval_op(m, sframe(a0.ns@, q, f), x) matches Some((v, e, k)) ==> v == Val::Int(wval(a2.ns@, q, p)) && e == Seq::<Event>::empty()) by {
        assert(wval(a2.ns@, q, p) == wval(a1.ns@, q, p));
    }
}

/// A constant as a pair.
fn w_const(a: &mut Arena, n: u128) -> (p: (usize, usize))
    requires old(a).wf(),
    ensures final(a).wf(), ext(*old(a), *final(a)), has2(*final(a), p), forall|q: Rho| #[trigger] wval(final(a).ns@, q, p) == n,
{
    let ghost a0 = *a;
    let l = konst(a, (n % 0x1_0000_0000_0000_0000) as u64);
    let ghost a1 = *a;
    let h = konst(a, (n / 0x1_0000_0000_0000_0000) as u64);
    proof {
        lemma_ext(a1, *a);
        lemma_ext_trans(a0, a1, *a);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n as int, b64());
        lemma_wide((n % 0x1_0000_0000_0000_0000) as u64, (n / 0x1_0000_0000_0000_0000) as u64);
    }
    (l, h)
}

fn w_op(m: &MirCrate, tb: &Tabs, a: &mut Arena, f: &SF, x: &Operand) -> (r: Option<(usize, usize)>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(p) ==> w_is(*m, *x, *old(a), *f, *final(a), p),
{
    let ghost a0 = *a;
    let v = match e_op(m, tb, a, f, x) { Some(v) => v, None => return None };
    let ghost a1 = *a;
    let p = match &v {
        SV::Int(i) => { let h = konst(a, 0); (*i, h) },
        SV::Wide(l, h) => (*l, *h),
        SV::C(CVal::Int(n)) => w_const(a, *n),
        _ => return None,
    };
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_ext(a1, *a);
        assert forall|q: Rho| (#[trigger] eval_op(*m, sframe(a0.ns@, q, *f), *x)) is Some implies
            (eval_op(*m, sframe(a0.ns@, q, *f), *x) matches Some((w, e, k)) ==> w == Val::Int(wval(a.ns@, q, p)) && e == Seq::<Event>::empty()) by {
            assert(sval(a1.ns@, q, v) == Val::Int(wval(a.ns@, q, p)));
        }
    }
    Some(p)
}

/// The type of an operand is `u128`.
fn w_ty(m: &MirCrate, tb: &Tabs, b: &Body, x: &Operand) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> (op_ty(*m, *b, *x) matches Some(t) && int_ty(*m, t) == Some(IntTy::U128)),
{
    match t_op_ty(m, tb, b, x) { Some(t) => matches!(t_int_ty(m, tb, t), Some(IntTy::U128)), None => false }
}

/// Is `rv` a rvalue on `u128`: one of `w_rv`'s.
pub fn is_wide(m: &MirCrate, tb: &Tabs, b: &Body, rv: &Rvalue) -> bool
    requires tabs_ok(*m, *tb),
{
    match rv {
        Rvalue::BinaryOp(_, x, _) | Rvalue::CheckedBinaryOp(_, x, _) => w_ty(m, tb, b, x),
        Rvalue::UnaryOp(mir::UnOp::Not, x) | Rvalue::Use(x @ Operand::Constant(_), _) => w_ty(m, tb, b, x),
        Rvalue::Cast(CastKind::IntToInt, x, to) => w_ty(m, tb, b, x) || matches!(t_int_ty(m, tb, *to), Some(IntTy::U128)),
        _ => false,
    }
}

/// What a binary operator gives on the values of two pairs: a pair, or a truth value as a pair.
pub open spec fn w_bin_is(op: BinOp, n0: Seq<Node>, x: (usize, usize), y: (usize, usize), n1: Seq<Node>, r: SV) -> bool {
    forall|q: Rho| #[trigger] sval(n1, q, r) == Val::Int(binop(op, IntTy::U128, wval(n0, q, x), wval(n0, q, y)))
}

/// The value of `binop` at `u128`.
proof fn lemma_w_binop(op: BinOp, u: u128, v: u128)
    ensures
        op is Add ==> binop(op, IntTy::U128, u, v) == ((u + v) % b128()) as u128,
        op is Sub ==> binop(op, IntTy::U128, u, v) == ((u - v) % b128()) as u128,
        op is Mul ==> binop(op, IntTy::U128, u, v) == ((u * v) % b128()) as u128,
        op is BitAnd ==> binop(op, IntTy::U128, u, v) == u & v,
        op is BitOr ==> binop(op, IntTy::U128, u, v) == u | v,
        op is BitXor ==> binop(op, IntTy::U128, u, v) == u ^ v,
        op is Shl && v < 128 ==> binop(op, IntTy::U128, u, v) == ((u * pow2(v as nat)) % b128()) as u128,
        op is Shr && v < 128 ==> binop(op, IntTy::U128, u, v) == u as int / pow2(v as nat) as int,
        op is Eq ==> binop(op, IntTy::U128, u, v) == b2u(u == v), op is Ne ==> binop(op, IntTy::U128, u, v) == b2u(u != v),
        op is Lt ==> binop(op, IntTy::U128, u, v) == b2u(u < v), op is Ge ==> binop(op, IntTy::U128, u, v) == b2u(!(u < v)),
        op is Gt ==> binop(op, IntTy::U128, u, v) == b2u(v < u), op is Le ==> binop(op, IntTy::U128, u, v) == b2u(!(v < u)),
{
    reveal(binop);
    lemma_u128(u);
    lemma_u128(v);
    lemma_u128(u & v);
    lemma_u128(u | v);
    lemma_u128(u ^ v);
    vstd::arithmetic::div_mod::lemma_small_mod((u & v) as nat, b128() as nat);
    vstd::arithmetic::div_mod::lemma_small_mod((u | v) as nat, b128() as nat);
    vstd::arithmetic::div_mod::lemma_small_mod((u ^ v) as nat, b128() as nat);
    if v < 128 {
        vstd::arithmetic::div_mod::lemma_small_mod(v as nat, 128);
        vstd::arithmetic::power2::lemma_pow2_pos(v as nat);
        let p = pow2(v as nat) as int;
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(u as int, p);
        vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(u as int, 1, p);
        vstd::arithmetic::div_mod::lemma_div_basics(u as int);
        vstd::arithmetic::div_mod::lemma_small_mod((u as int / p) as nat, b128() as nat);
    }
}

/// A comparison of pairs, as a truth term.
#[verifier::spinoff_prover]
pub fn w_cmp(a: &mut Arena, op: &BinOp, x: (usize, usize), y: (usize, usize)) -> (r: Option<SV>)
    requires old(a).wf(), has2(*old(a), x), has2(*old(a), y),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(v) ==> sv_in(final(a).ns@, v) && w_bin_is(*op, old(a).ns@, x, y, final(a).ns@, v),
{
    let ghost a0 = *a;
    let (swap, neg, eq) = match op {
        BinOp::Eq => (false, false, true),
        BinOp::Ne => (false, true, true),
        BinOp::Lt => (false, false, false),
        BinOp::Ge => (false, true, false),
        BinOp::Gt => (true, false, false),
        BinOp::Le => (true, true, false),
        _ => return None,
    };
    let c = if eq { w_eq(a, x, y) } else if swap { w_sub(a, y, x).2 } else { w_sub(a, x, y).2 };
    let ghost a1 = *a;
    let t = if neg { bin_c(a, Op::Eq, c, 0, 8) } else { c };
    proof {
        if neg { lemma_ext_trans(a0, a1, *a); }
        assert forall|q: Rho| #[trigger] sval(a.ns@, q, SV::Int(t)) == Val::Int(binop(*op, IntTy::U128, wval(a0.ns@, q, x), wval(a0.ns@, q, y))) by {
            let (xl, xh, yl, yh) = (val(a0.ns@, q, x.0), val(a0.ns@, q, x.1), val(a0.ns@, q, y.0), val(a0.ns@, q, y.1));
            lemma_w_binop(*op, wide(xl, xh), wide(yl, yh));
            lemma_wsub(xl, xh, yl, yh);
            lemma_wsub(yl, yh, xl, xh);
            let cv = val(a1.ns@, q, c);
            assert(cv == b2u(if eq { wide(xl, xh) == wide(yl, yh) } else if swap { wide(yl, yh) < wide(xl, xh) } else { wide(xl, xh) < wide(yl, yh) }));
            assert(val(a.ns@, q, t) == if neg { b2u(cv == 0) } else { cv });
        }
    }
    Some(SV::Int(t))
}

/// A binary operator that is no comparison.
#[verifier::spinoff_prover]
pub fn w_arith(a: &mut Arena, op: &BinOp, x: (usize, usize), y: (usize, usize)) -> (r: Option<(usize, usize)>)
    requires old(a).wf(), has2(*old(a), x), has2(*old(a), y),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(v) ==> has2(*final(a), v) && w_bin_is(*op, old(a).ns@, x, y, final(a).ns@, SV::Wide(v.0, v.1)),
{
    let ghost a0 = *a;
    let r = match op {
        BinOp::Add => { let r = w_add(a, x, y); (r.0, r.1) },
        BinOp::Sub => { let r = w_sub(a, x, y); (r.0, r.1) },
        BinOp::Mul => w_mul(a, x, y),
        BinOp::BitAnd => w_bits(a, Op::And, x, y),
        BinOp::BitOr => w_bits(a, Op::Or, x, y),
        BinOp::BitXor => w_bits(a, Op::Xor, x, y),
        BinOp::Shl | BinOp::Shr => {
            let h = as_const(a, y.1)?;
            if h != 0 { return None; }
            let t = match as_const(a, y.0) {
                Some(t) => t,
                None => {
                    let left = matches!(op, BinOp::Shl);
                    let r = crate::tv_wide_sh::w_shv(a, left, x, y.0);
                    proof {
                        lemma_node_const(a0, y.1, h);
                        assert forall|q: Rho| #[trigger] sval(a.ns@, q, SV::Wide(r.0, r.1)) == Val::Int(binop(*op, IntTy::U128, wval(a0.ns@, q, x), wval(a0.ns@, q, y))) by {
                            assert(sval(a.ns@, q, SV::Wide(r.0, r.1)) == Val::Int(wval(a.ns@, q, r)));
                            assert(wval(a0.ns@, q, y) == val(a0.ns@, q, y.0) as u128);
                        }
                    }
                    return Some(r);
                },
            };
            if t >= 128 { return None; }
            proof {
                lemma_node_const(a0, y.0, t);
                lemma_node_const(a0, y.1, h);
            }
            w_shift(a, matches!(op, BinOp::Shl), x, t)
        },
        _ => return None,
    };
    proof {
        assert forall|q: Rho| #[trigger] sval(a.ns@, q, SV::Wide(r.0, r.1)) == Val::Int(binop(*op, IntTy::U128, wval(a0.ns@, q, x), wval(a0.ns@, q, y))) by {
            let (xl, xh, yl, yh) = (val(a0.ns@, q, x.0), val(a0.ns@, q, x.1), val(a0.ns@, q, y.0), val(a0.ns@, q, y.1));
            assert(sval(a.ns@, q, SV::Wide(r.0, r.1)) == Val::Int(wval(a.ns@, q, r)));
            lemma_w_binop(*op, wide(xl, xh), wide(yl, yh));
            match op {
                BinOp::Add => lemma_wadd(xl, xh, yl, yh),
                BinOp::Sub => lemma_wsub(xl, xh, yl, yh),
                BinOp::Mul => lemma_wmul(xl, xh, yl, yh),
                BinOp::Shl => { assert(wide(yl, 0) == yl); lemma_wshl(xl, xh, yl) },
                BinOp::Shr => { assert(wide(yl, 0) == yl); lemma_wshr(xl, xh, yl) },
                _ => lemma_wbits(xl, xh, yl, yh),
            }
        }
    }
    Some(r)
}

/// Both operands.
fn w_ops(m: &MirCrate, tb: &Tabs, a: &mut Arena, f: &SF, x: &Operand, y: &Operand) -> (r: Option<((usize, usize), (usize, usize))>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((p, s)) ==> w_is(*m, *x, *old(a), *f, *final(a), p) && w_is(*m, *y, *old(a), *f, *final(a), s),
{
    let ghost a0 = *a;
    let p = match w_op(m, tb, a, f, x) { Some(p) => p, None => return None };
    let ghost a1 = *a;
    proof { lemma_sframe_ext(a0, a1, *f); }
    let s = match w_op(m, tb, a, f, y) { Some(p) => p, None => return None };
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_w_is_ext(*m, *x, a0, *f, a1, *a, p);
        assert forall|q: Rho| (#[trigger] eval_op(*m, sframe(a0.ns@, q, *f), *y)) is Some implies
            (eval_op(*m, sframe(a0.ns@, q, *f), *y) matches Some((v, e, k)) ==> v == Val::Int(wval(a.ns@, q, s)) && e == Seq::<Event>::empty()) by {
            assert(sframe(a1.ns@, q, *f) == sframe(a0.ns@, q, *f));
        }
    }
    Some((p, s))
}

#[verifier::spinoff_prover]
fn w_bin(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &SF, Ghost(rv): Ghost<Rvalue>, op: &mir::BinOp, x: &Operand, y: &Operand)
    -> (r: Option<(SV, Option<SE>)>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f), rv == Rvalue::BinaryOp(*op, *x, *y),
    ensures rv_done(*m, *b, rv, *old(a), *f, *final(a), r),
{
    hide(val);
    hide(eval_op);
    hide(eval_rv);
    let ghost a0 = *a;
    if !w_ty(m, tb, b, x) { return None; }
    let cop = match x_core_bin(op) { Some(c) => c, None => return None };
    let (p, s) = match w_ops(m, tb, a, f, x, y) { Some(v) => v, None => return None };
    let ghost a1 = *a;
    let shift = matches!(cop, BinOp::Shl | BinOp::Shr);
    if matches!(cop, BinOp::Div | BinOp::Rem) { return None; }
    if shift && !matches!(as_const(a, s.1), Some(0)) { return None; }
    let v = match cop {
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => match w_cmp(a, &cop, p, s) { Some(v) => v, None => return None },
        _ => match w_arith(a, &cop, p, s) { Some(r) => SV::Wide(r.0, r.1), None => return None },
    };
    let ev = if shift { Some(SE { k: EK::Shamt, a: s.0, b: s.0 }) } else { None };
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_ext(a1, *a);
        if shift { lemma_node_const(a1, s.1, 0); }
        assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv)) is Some implies
            (eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv) matches Some((w, evs, k)) ==> (w == sval(a.ns@, q, v) && evs == opt_ev(a.ns@, q, ev))) by {
            let fr = sframe(a0.ns@, q, *f);
            lemma_rv_bin(*m, *b, fr, *op, *x, *y, cop, IntTy::U128);
            assert(eval_op(*m, fr, *x) is Some && eval_op(*m, fr, *y) is Some);
            let (u, c) = (wval(a1.ns@, q, p), wval(a1.ns@, q, s));
            assert(sval(a.ns@, q, v) == Val::Int(binop(cop, IntTy::U128, u, c)));
            let e = Seq::<Event>::empty();
            assert(e + e + bin_ev(*op, u, c) =~= bin_ev(*op, u, c));
            if shift { assert(wide(val(a1.ns@, q, s.0), 0) == val(a1.ns@, q, s.0)); }
            assert(bin_ev(*op, u, c) =~= opt_ev(a.ns@, q, ev));
        }
    }
    Some((v, ev))
}

/// The result of a checked operator and its overflow flag.
#[verifier::spinoff_prover]
fn w_over(a: &mut Arena, op: &BinOp, x: (usize, usize), y: (usize, usize)) -> (r: Option<(usize, usize, usize)>)
    requires old(a).wf(), has2(*old(a), x), has2(*old(a), y),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(v) ==> has2(*final(a), (v.0, v.1)) && final(a).has(v.2) && w_bin_is(*op, old(a).ns@, x, y, final(a).ns@, SV::Wide(v.0, v.1))
            && forall|q: Rho| #[trigger] val(final(a).ns@, q, v.2) == ({
                let (i, j) = (wval(old(a).ns@, q, x) as int, wval(old(a).ns@, q, y) as int);
                b2u(!in_range(IntTy::U128, if op is Add { i + j } else if op is Sub { i - j } else { i * j }))
            }),
{
    let ghost a0 = *a;
    let r = match op {
        BinOp::Add => w_add(a, x, y),
        BinOp::Sub => w_sub(a, x, y),
        BinOp::Mul => {
            let r = w_mul(a, x, y);
            let ghost a1 = *a;
            proof { lemma_ext(a0, a1); }
            let z = crate::tv_wide_mul::w_mul_over(a, x, y);
            proof { lemma_ext(a1, *a); lemma_ext_trans(a0, a1, *a); }
            assert(forall|q: Rho| #[trigger] wval(a.ns@, q, r) == wval(a1.ns@, q, r));
            (r.0, r.1, z)
        },
        _ => return None,
    };
    proof {
        assert forall|q: Rho| #[trigger] sval(a.ns@, q, SV::Wide(r.0, r.1)) == Val::Int(binop(*op, IntTy::U128, wval(a0.ns@, q, x), wval(a0.ns@, q, y)))
            && val(a.ns@, q, r.2) == ({
                let (i, j) = (wval(a0.ns@, q, x) as int, wval(a0.ns@, q, y) as int);
                b2u(!in_range(IntTy::U128, if op is Add { i + j } else if op is Sub { i - j } else { i * j }))
            }) by {
            let (xl, xh, yl, yh) = (val(a0.ns@, q, x.0), val(a0.ns@, q, x.1), val(a0.ns@, q, y.0), val(a0.ns@, q, y.1));
            assert(sval(a.ns@, q, SV::Wide(r.0, r.1)) == Val::Int(wval(a.ns@, q, (r.0, r.1))));
            lemma_w_binop(*op, wide(xl, xh), wide(yl, yh));
            lemma_u128(0);
            match op {
                BinOp::Add => lemma_wadd(xl, xh, yl, yh),
                BinOp::Sub => lemma_wsub(xl, xh, yl, yh),
                _ => {
                    lemma_wmul(xl, xh, yl, yh);
                    assert(wide(xl, xh) * wide(yl, yh) >= 0) by (nonlinear_arith);
                },
            }
        }
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r.2) == ({
                let (i, j) = (wval(a0.ns@, q, x) as int, wval(a0.ns@, q, y) as int);
                b2u(!in_range(IntTy::U128, if op is Add { i + j } else if op is Sub { i - j } else { i * j }))
            }) by { let _ = sval(a.ns@, q, SV::Wide(r.0, r.1)); }
    }
    Some(r)
}

#[verifier::spinoff_prover]
fn w_checked(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &SF, Ghost(rv): Ghost<Rvalue>, op: &mir::BinOp, x: &Operand, y: &Operand)
    -> (r: Option<(SV, Option<SE>)>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f), rv == Rvalue::CheckedBinaryOp(*op, *x, *y),
    ensures rv_done(*m, *b, rv, *old(a), *f, *final(a), r),
{
    hide(val);
    hide(eval_op);
    hide(eval_rv);
    let ghost a0 = *a;
    if !w_ty(m, tb, b, x) { return None; }
    let cop = match op { mir::BinOp::Add => BinOp::Add, mir::BinOp::Sub => BinOp::Sub, mir::BinOp::Mul => BinOp::Mul, _ => return None };
    let (p, s) = match w_ops(m, tb, a, f, x, y) { Some(v) => v, None => return None };
    let ghost a1 = *a;
    let r = match w_over(a, &cop, p, s) { Some(r) => r, None => return None };
    let vs = vec![SV::Wide(r.0, r.1), SV::Int(r.2)];
    let v = SV::Tup(vs);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert(sv_in(a.ns@, v)) by { assert forall|i: int| 0 <= i < vs@.len() implies sv_in(a.ns@, #[trigger] vs@[i]) by {} }
        assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv)) is Some implies
            (eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv) matches Some((w, evs, k)) ==> (w == sval(a.ns@, q, v) && evs == opt_ev(a.ns@, q, None))) by {
            let fr = sframe(a0.ns@, q, *f);
            lemma_rv_checked(*m, *b, fr, *op, *x, *y, cop, IntTy::U128);
            assert(eval_op(*m, fr, *x) is Some && eval_op(*m, fr, *y) is Some);
            let (u, c) = (wval(a1.ns@, q, p), wval(a1.ns@, q, s));
            lemma_u128(u);
            lemma_u128(c);
            assert(sval(a.ns@, q, SV::Wide(r.0, r.1)) == Val::Int(binop(cop, IntTy::U128, u, c)));
            let fl = val(a.ns@, q, r.2);
            assert(sval(a.ns@, q, SV::Int(r.2)) == Val::Int(fl as u128));
            lemma_sval_agg(a.ns@, q, v);
            assert(svals(a.ns@, q, vs@) =~= seq![Val::Int(binop(cop, IntTy::U128, u, c)), Val::Int(fl as u128)]);
            assert(Seq::<Event>::empty() + Seq::<Event>::empty() =~= Seq::<Event>::empty());
        }
    }
    Some((v, None))
}

proof fn lemma_w_not(lo: u64, hi: u64)
    ensures unop(UnOp::Not, IntTy::U128, wide(lo, hi)) == wide(lo ^ 0xffff_ffff_ffff_ffff, hi ^ 0xffff_ffff_ffff_ffff),
{
    reveal(unop);
    let u = wide(lo, hi);
    lemma_u128(u);
    lemma_wide(lo, hi);
    assert(lo ^ 0xffff_ffff_ffff_ffff == sub(0xffff_ffff_ffff_ffff, lo) && hi ^ 0xffff_ffff_ffff_ffff == sub(0xffff_ffff_ffff_ffff, hi)) by (bit_vector);
    lemma_wide(lo ^ 0xffff_ffff_ffff_ffff, hi ^ 0xffff_ffff_ffff_ffff);
    vstd::arithmetic::div_mod::lemma_small_mod((b128() - 1 - u) as nat, b128() as nat);
}

#[verifier::spinoff_prover]
fn w_not(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &SF, Ghost(rv): Ghost<Rvalue>, x: &Operand) -> (r: Option<(SV, Option<SE>)>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f), rv == Rvalue::UnaryOp(mir::UnOp::Not, *x),
    ensures rv_done(*m, *b, rv, *old(a), *f, *final(a), r),
{
    hide(eval_op);
    let ghost a0 = *a;
    if !w_ty(m, tb, b, x) { return None; }
    let p = match w_op(m, tb, a, f, x) { Some(p) => p, None => return None };
    let ghost a1 = *a;
    let lo = bin_c(a, Op::Xor, p.0, u64::MAX, 8);
    let ghost a2 = *a;
    let hi = bin_c(a, Op::Xor, p.1, u64::MAX, 8);
    proof {
        lemma_ext(a1, a2);
        lemma_ext(a2, *a);
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, *a);
        assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv)) is Some implies
            (eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv) matches Some((w, evs, k))
                ==> (w == sval(a.ns@, q, SV::Wide(lo, hi)) && evs == opt_ev(a.ns@, q, None))) by {
            assert(eval_op(*m, sframe(a0.ns@, q, *f), *x) is Some);
            lemma_w_not(val(a1.ns@, q, p.0), val(a1.ns@, q, p.1));
        }
    }
    Some((SV::Wide(lo, hi), None))
}

/// `x as t` to or from `u128`.
#[verifier::spinoff_prover]
fn w_cast(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &SF, Ghost(rv): Ghost<Rvalue>, x: &Operand, to: Ty) -> (r: Option<(SV, Option<SE>)>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f), rv == Rvalue::Cast(CastKind::IntToInt, *x, to),
    ensures rv_done(*m, *b, rv, *old(a), *f, *final(a), r),
{
    hide(eval_op);
    let ghost a0 = *a;
    let tt = match t_int_ty(m, tb, to) { Some(t) => t, None => return None };
    if w_ty(m, tb, b, x) {
        let p = match w_op(m, tb, a, f, x) { Some(p) => p, None => return None };
        let ghost a1 = *a;
        let v = if let IntTy::U128 = tt { SV::Wide(p.0, p.1) } else {
            let w = match width(&tt) { Some(w) => w, None => return None };
            SV::Int(tr(a, w, p.0))
        };
        proof {
            if !(tt is U128) { lemma_ext(a1, *a); lemma_ext_trans(a0, a1, *a); }
            assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv)) is Some implies
                (eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv) matches Some((z, evs, k)) ==> (z == sval(a.ns@, q, v) && evs == opt_ev(a.ns@, q, None))) by {
                assert(eval_op(*m, sframe(a0.ns@, q, *f), *x) is Some);
                lemma_w_down(tt, val(a1.ns@, q, p.0), val(a1.ns@, q, p.1));
            }
        }
        return Some((v, None));
    }
    if !matches!(tt, IntTy::U128) { return None; }
    let o = match x_int_op(m, tb, b, a, f, x) { Some(v) => v, None => return None };
    if is_signed(&o.it) { return None; }
    let ghost a1 = *a;
    let h = konst(a, 0);
    proof {
        lemma_ext(a1, *a);
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv)) is Some implies
            (eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv) matches Some((z, evs, k))
                ==> (z == sval(a.ns@, q, SV::Wide(o.low, h)) && evs == opt_ev(a.ns@, q, None))) by {
            assert(eval_op(*m, sframe(a0.ns@, q, *f), *x) is Some);
            lemma_w_up(o.it, o.w, val(a1.ns@, q, o.raw));
        }
    }
    Some((SV::Wide(o.low, h), None))
}

pub proof fn lemma_w_down(t: IntTy, lo: u64, hi: u64)
    ensures
        t is U128 ==> cast(IntTy::U128, t, wide(lo, hi)) == wide(lo, hi),
        !(t is U128 || t is I128) ==> cast(IntTy::U128, t, wide(lo, hi)) == lo as nat % md(bits(t) as u8),
{
    reveal(cast);
    let u = wide(lo, hi);
    lemma_u128(u);
    lemma_wide(lo, hi);
    vstd::arithmetic::div_mod::lemma_small_mod(u as nat, b128() as nat);
    if !(t is U128 || t is I128) {
        vstd::arithmetic::power2::lemma2_to64();
        let m = md(bits(t) as u8) as int;
        let k = lemma_div_md(64, bits(t) as u8);
        assert(b64() == m * k && pow2(bits(t)) == m);
        assert(hi * b64() == m * (hi * k)) by (nonlinear_arith) requires b64() == m * k;
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(hi * k, lo as int, m);
    }
}

pub proof fn lemma_w_up(f: IntTy, w: u8, u: u64)
    requires w_ok(w), bits(f) == w, !signed(f),
    ensures cast(f, IntTy::U128, u as u128) == wide((u as nat % md(w)) as u64, 0),
{
    reveal(cast);
    lemma_u128(0);
    vstd::arithmetic::power2::lemma2_to64();
    vstd::arithmetic::div_mod::lemma_mod_bound(u as int, md(w) as int);
    vstd::arithmetic::div_mod::lemma_small_mod(u as nat % md(w), b128() as nat);
}

/// The rvalues `is_wide` names.
pub fn w_rv(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &SF, rv: &Rvalue) -> (r: Option<(SV, Option<SE>)>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f),
    ensures rv_done(*m, *b, *rv, *old(a), *f, *final(a), r),
{
    match rv {
        Rvalue::BinaryOp(op, x, y) => w_bin(m, tb, b, a, f, Ghost(*rv), op, x, y),
        Rvalue::CheckedBinaryOp(op, x, y) => w_checked(m, tb, b, a, f, Ghost(*rv), op, x, y),
        Rvalue::UnaryOp(mir::UnOp::Not, x) => w_not(m, tb, b, a, f, Ghost(*rv), x),
        Rvalue::Cast(CastKind::IntToInt, x, to) => w_cast(m, tb, b, a, f, Ghost(*rv), x, *to),
        Rvalue::Use(x, _) => {
            if let Operand::Copy(_) | Operand::Move(_) = x { return None; }
            let ghost a0 = *a;
            let p = match w_op(m, tb, a, f, x) { Some(p) => p, None => return None };
            proof {
                assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), *rv)) is Some implies
                    (eval_rv(*m, *b, sframe(a0.ns@, q, *f), *rv) matches Some((w, evs, n))
                        ==> (w == sval(a.ns@, q, SV::Wide(p.0, p.1)) && evs == opt_ev(a.ns@, q, None))) by {
                    assert(eval_op(*m, sframe(a0.ns@, q, *f), *x) is Some);
                }
            }
            Some((SV::Wide(p.0, p.1), None))
        },
        _ => None,
    }
}

} // verus!
