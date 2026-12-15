//! NOT, NEG, INC and DEC (B3d): the value, lane and flag facts of one and two runs, as an ALU subtract or add where
//! `sound_alu_mov_val` has them.
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{add_val, sub_val};
#[cfg(verus_keep_ghost)]
use crate::judge_post::{alu_abs, alu_fl, fl6, fl_arith, ft, neg_val};
#[cfg(verus_keep_ghost)]
use crate::sem::Flags;
#[cfg(verus_keep_ghost)]
use crate::sem_alu::{alu_flags, alu_val};
#[cfg(verus_keep_ghost)]
use crate::sem_arith::un_val;
#[cfg(verus_keep_ghost)]
use crate::sem_core::{flags_add, flags_sub, wmod};
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_alu_mov_val::*;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_gen::*;
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::lemma_wmod_pow;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// The ALU op, operands and values that NEG, INC and DEC are.
pub open spec fn ua_op(op: Unary) -> Alu { if op is Inc { Alu::Add } else { Alu::Sub } }

pub open spec fn ua_p(op: Unary, w: Width, p: AbsVal) -> AbsVal { if op is Neg { cst(w, 0) } else { p } }

pub open spec fn ua_q(op: Unary, w: Width, p: AbsVal) -> AbsVal { if op is Neg { p } else { cst(w, 1) } }

pub open spec fn ua_x(op: Unary, x: u64) -> u64 { if op is Neg { 0 } else { x } }

pub open spec fn ua_y(op: Unary, x: u64) -> u64 { if op is Neg { x } else { 1 } }

pub open spec fn is_ua(op: Unary) -> bool { op is Neg || op is Inc || op is Dec }

/// The flags a unary op leaves defined, `post_un`'s.
pub open spec fn un_nf(op: Unary, w: Width, p: AbsVal, fa: Seq<FlagT>) -> Seq<FlagT> {
    let all = p.sec & wmask(w) != 0;
    let lo = bit8(p.sec, 0);
    match op {
        Unary::Not | Unary::Bswap => fa,
        Unary::Neg => fl_arith(all, lo),
        Unary::Inc | Unary::Dec => fl6(fa[0], ft(lo), ft(lo), ft(all), ft(all), ft(all)),
    }
}

pub open spec fn un_r(op: Unary, w: Width, x: u64, f: Flags, reg: bool) -> u64 { un_val(op, w, x, f, reg)->Some_0.0 }

pub open spec fn un_f(op: Unary, w: Width, x: u64, f: Flags, reg: bool) -> Flags { un_val(op, w, x, f, reg)->Some_0.1 }

/// A constant of the width is a value its `cst` describes.
pub proof fn lemma_cst_ok(f: Frame, w: Width, v: u64)
    requires (v as nat) < wmod(w),
    ensures val_ok(f, cst(w, v as int), v),
{
}

/// NEG, INC, DEC as the ALU op: the same value.
#[verifier::spinoff_prover]
pub proof fn lemma_ua_val(op: Unary, w: Width, x: u64)
    requires is_ua(op), w != Width::W16, (x as nat) < wmod(w),
    ensures un_r(op, w, x, Flags { cf: None, pf: None, af: None, zf: None, sf: None, of: None }, true)
        == alu_val(ua_op(op), w, ua_x(op, x), ua_y(op, x), false),
{
    lemma_wmod_pow(w);
    let m = wmod(w) as int;
    assert(m >= 256) by { reveal_with_fuel(crate::seed::pow256, 9); }
    lemma_small_mod(x as nat, wmod(w));
    match op {
        Unary::Neg => {
            lemma_mod_multiples_vanish(1, -(x as int), m);
            lemma_small_mod(0nat, wmod(w));
        },
        Unary::Inc => {
            lemma_small_mod(1nat, wmod(w));
        },
        Unary::Dec => {
            lemma_mod_multiples_vanish(1, x as int - 1, m);
            lemma_small_mod(1nat, wmod(w));
        },
        _ => {},
    }
}

/// NEG, INC, DEC as the ALU op: the same flags, but INC and DEC keep CF.
pub proof fn lemma_ua_flags(op: Unary, w: Width, x: u64, f: Flags, k: int)
    requires is_ua(op), 0 <= k < 6,
    ensures flag_at(un_f(op, w, x, f, true), k)
        == (if k == 0 && !(op is Neg) { f.cf } else { flag_at(alu_flags(ua_op(op), w, ua_x(op, x), ua_y(op, x), false, 0), k) }),
{
}

/// The flags `un_nf` is, against the ALU's flags: the same defined ones.
pub proof fn lemma_ua_nf(op: Unary, w: Width, p: AbsVal, fa: Seq<FlagT>, k: int)
    requires is_ua(op), 0 <= k < 6, fa.len() == 6,
    ensures un_nf(op, w, p, fa)[k] == (if k == 0 && !(op is Neg) { fa[0] }
        else { alu_fl(ua_op(op), w, ua_p(op, w, p), ua_q(op, w, p), false, false,
            alu_abs(ua_op(op), w, ua_p(op, w, p), ua_q(op, w, p), false, false))[k] }),
{
    let s = p.sec;
    assert((0u8 | s) == s) by (bit_vector);
    assert(!bit8(0u8, 0)) by { assert((0u8 >> 0u8) & 1u8 == 0u8) by (bit_vector); }
    assert(!bit8(0u8, 0));
    assert(!bit8(cst(w, 1).sec, 0) && cst(w, 1).sec == 0u8);
    assert((s | 0u8) == s) by (bit_vector);
    assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 5);
}

/// The secret lanes of BSWAP's result: lane `j` takes the source's lane `n - 1 - j`.
pub open spec fn bsw_sec(w: Width, m: u8) -> u8 {
    mk8(|j: int| j < width_bytes(w) as int && bit8(m, width_bytes(w) as int - 1 - j))
}

/// The abstract value a unary op writes, `post_un`'s.
pub open spec fn un_v(op: Unary, w: Width, p: AbsVal) -> AbsVal {
    match op {
        Unary::Not => num(p.sec & wmask(w), full_w(w)),
        Unary::Neg => neg_val(w, p),
        Unary::Inc => add_val(w, p, cst(w, 1)),
        Unary::Dec => sub_val(w, p, cst(w, 1)),
        Unary::Bswap => num(bsw_sec(w, p.sec), full_w(w)),
    }
}

/// Six checked flags from a quantified one.
pub proof fn lemma_ok6_of(nf: Seq<FlagT>, fl: Flags)
    requires nf.len() == 6, forall|k: int| 0 <= k < 6 ==> flag_ok(#[trigger] nf[k], flag_at(fl, k)),
    ensures flags_ok6(nf, fl),
{
    assert(flag_ok(nf[0], flag_at(fl, 0)) && flag_ok(nf[1], flag_at(fl, 1)) && flag_ok(nf[2], flag_at(fl, 2))
        && flag_ok(nf[3], flag_at(fl, 3)) && flag_ok(nf[4], flag_at(fl, 4)) && flag_ok(nf[5], flag_at(fl, 5)));
}

/// Six checked flags, the other way.
pub proof fn lemma_ok_at(nf: Seq<FlagT>, fl: Flags, k: int)
    requires flags_ok6(nf, fl), 0 <= k < 6,
    ensures flag_ok(nf[k], flag_at(fl, k)),
{
}

pub proof fn lemma_pub_at(nf: Seq<FlagT>, f1: Flags, f2: Flags, k: int)
    requires flags_pub6(nf, f1, f2), 0 <= k < 6, nf[k] is Pub,
    ensures flag_at(f1, k) == flag_at(f2, k),
{
}

/// NEG, INC and DEC, two runs: the values and lanes.
#[verifier::spinoff_prover]
pub proof fn lemma_ua_vals(f: Frame, op: Unary, w: Width, p: AbsVal, x1: u64, x2: u64, f1: Flags, f2: Flags)
    requires is_ua(op), w != Width::W16, (x1 as nat) < wmod(w), (x2 as nat) < wmod(w), val_ok(f, p, x1), val_ok(f, p, x2),
        lanes_eq(p.sec, x1, x2),
    ensures ({
        let v = un_v(op, w, p);
        let (r1, r2) = (un_r(op, w, x1, f1, true), un_r(op, w, x2, f2, true));
        &&& val_ok(f, v, r1) && val_ok(f, v, r2) && (r1 as nat) < wmod(w) && (r2 as nat) < wmod(w)
        &&& lanes_eq(v.sec, r1, r2)
    }),
{
    lemma_ua_one(f, op, w, p, x1, f1);
    lemma_ua_one(f, op, w, p, x2, f2);
    lemma_ua_lanes(f, op, w, p, x1, x2, f1, f2);
}

/// One run of `lemma_ua_vals`: the written value is in `un_v`'s set and below the width's modulus.
#[verifier::spinoff_prover]
proof fn lemma_ua_one(f: Frame, op: Unary, w: Width, p: AbsVal, x: u64, fl: Flags)
    requires is_ua(op), w != Width::W16, (x as nat) < wmod(w), val_ok(f, p, x),
    ensures ({
        let r = un_r(op, w, x, fl, true);
        val_ok(f, un_v(op, w, p), r) && (r as nat) < wmod(w)
    }),
{
    hide(alu_abs);
    hide(alu_val);
    let (aop, pp, qq) = (ua_op(op), ua_p(op, w, p), ua_q(op, w, p));
    let (xa, ya) = (ua_x(op, x), ua_y(op, x));
    lemma_wmod_pow(w);
    assert((wmod(w) as int) >= 256) by { reveal_with_fuel(crate::seed::pow256, 9); }
    lemma_cst_ok(f, w, 0);
    lemma_cst_ok(f, w, 1);
    lemma_alu_val_ok_alu_mov(f, aop, w, pp, qq, xa, ya, false, false, false);
    lemma_alu_val_lt_alu_mov(aop, w, xa, ya, false);
    lemma_ua_val(op, w, x);
    let nn = Flags { cf: None, pf: None, af: None, zf: None, sf: None, of: None };
    assert(un_r(op, w, x, fl, true) == un_r(op, w, x, nn, true));
    let ab = alu_abs(aop, w, pp, qq, false, false);
    lemma_ua_abs(op, w, p);
}

/// Two runs of `lemma_ua_vals`: equal lanes in, equal lanes out.
#[verifier::spinoff_prover]
proof fn lemma_ua_lanes(f: Frame, op: Unary, w: Width, p: AbsVal, x1: u64, x2: u64, f1: Flags, f2: Flags)
    requires is_ua(op), w != Width::W16, (x1 as nat) < wmod(w), (x2 as nat) < wmod(w), val_ok(f, p, x1), val_ok(f, p, x2),
        lanes_eq(p.sec, x1, x2),
    ensures lanes_eq(un_v(op, w, p).sec, un_r(op, w, x1, f1, true), un_r(op, w, x2, f2, true)),
{
    hide(alu_abs);
    hide(alu_val);
    let (aop, pp, qq) = (ua_op(op), ua_p(op, w, p), ua_q(op, w, p));
    lemma_wmod_pow(w);
    assert((wmod(w) as int) >= 256) by { reveal_with_fuel(crate::seed::pow256, 9); }
    lemma_cst_ok(f, w, 0);
    lemma_cst_ok(f, w, 1);
    lemma_lanes_refl(0u8, 0u64);
    lemma_lanes_refl(0u8, 1u64);
    lemma_alu_two_alu_mov(f, aop, w, pp, qq, ua_x(op, x1), ua_x(op, x2), ua_y(op, x1), ua_y(op, x2), false, false, false, false);
    lemma_ua_val(op, w, x1);
    lemma_ua_val(op, w, x2);
    let nn = Flags { cf: None, pf: None, af: None, zf: None, sf: None, of: None };
    assert(un_r(op, w, x1, f1, true) == un_r(op, w, x1, nn, true));
    assert(un_r(op, w, x2, f2, true) == un_r(op, w, x2, nn, true));
    let ab = alu_abs(aop, w, pp, qq, false, false);
    lemma_ua_abs(op, w, p);
}

/// NEG, INC and DEC write the ALU op's abstract value (§15.2 N2: NEG's window is `sub_range`'s), or, for NEG of anything
/// but a 64-bit number, every value with the same lanes.
#[verifier::spinoff_prover]
pub proof fn lemma_ua_abs(op: Unary, w: Width, p: AbsVal)
    requires is_ua(op),
    ensures ({
        let ab = alu_abs(ua_op(op), w, ua_p(op, w, p), ua_q(op, w, p), false, false);
        &&& un_v(op, w, p).sec == ab.sec
        &&& un_v(op, w, p) == ab || (op is Neg && !(w == Width::W8 && p.kind is Num) && un_v(op, w, p) == num(ab.sec, full_w(w)))
    }),
{
    let ab = alu_abs(ua_op(op), w, ua_p(op, w, p), ua_q(op, w, p), false, false);
    if op is Neg {
        let s = p.sec;
        assert((0u8 | s) == s) by (bit_vector);
        assert(ab.sec == pfx8(s) & wmask(w));
    }
}

/// NEG, INC and DEC, one run: the flags it defines.
#[verifier::spinoff_prover]
pub proof fn lemma_ua_fok(op: Unary, w: Width, p: AbsVal, x: u64, fa: Seq<FlagT>, fc: Flags)
    requires is_ua(op), w != Width::W16, flags_ok6(fa, fc),
    ensures flags_ok6(un_nf(op, w, p, fa), un_f(op, w, x, fc, true)),
{
    let nf = un_nf(op, w, p, fa);
    let g = un_f(op, w, x, fc, true);
    let (aop, pp, qq) = (ua_op(op), ua_p(op, w, p), ua_q(op, w, p));
    lemma_alu_flags_def_alu_mov(aop, w, pp, qq, ua_x(op, x), ua_y(op, x), false, false, false);
    assert forall|k: int| 0 <= k < 6 implies flag_ok(#[trigger] nf[k], flag_at(g, k)) by {
        lemma_ua_nf(op, w, p, fa, k);
        lemma_ua_flags(op, w, x, fc, k);
        if k == 0 && !(op is Neg) { lemma_ok_at(fa, fc, 0); }
    }
    lemma_ok6_of(nf, g);
}

/// NEG, INC and DEC, two runs: flag `k` is the same if it is public.
#[verifier::spinoff_prover]
pub proof fn lemma_ua_fpub_k(f: Frame, op: Unary, w: Width, p: AbsVal, x1: u64, x2: u64, fa: Seq<FlagT>, f1: Flags, f2: Flags,
    k: int)
    requires is_ua(op), w != Width::W16, (x1 as nat) < wmod(w), (x2 as nat) < wmod(w), val_ok(f, p, x1), val_ok(f, p, x2),
        lanes_eq(p.sec, x1, x2), flags_pub6(fa, f1, f2), 0 <= k < 6,
    ensures un_nf(op, w, p, fa)[k] is Pub ==> flag_at(un_f(op, w, x1, f1, true), k) == flag_at(un_f(op, w, x2, f2, true), k),
{
    let (aop, pp, qq) = (ua_op(op), ua_p(op, w, p), ua_q(op, w, p));
    lemma_wmod_pow(w);
    assert((wmod(w) as int) >= 256) by { reveal_with_fuel(crate::seed::pow256, 9); }
    lemma_cst_ok(f, w, 0);
    lemma_cst_ok(f, w, 1);
    lemma_lanes_refl(0u8, 0u64);
    lemma_lanes_refl(0u8, 1u64);
    lemma_flags_arith_pub_alu_mov(aop, w, pp, qq, ua_x(op, x1), ua_x(op, x2), ua_y(op, x1), ua_y(op, x2), false, false, false, false);
    lemma_ua_nf(op, w, p, fa, k);
    lemma_ua_flags(op, w, x1, f1, k);
    lemma_ua_flags(op, w, x2, f2, k);
    if k == 0 && !(op is Neg) && fa[0] is Pub { lemma_pub_at(fa, f1, f2, 0); }
}

/// NEG, INC and DEC, two runs: the flags that are public agree.
pub proof fn lemma_ua_fpub(f: Frame, op: Unary, w: Width, p: AbsVal, x1: u64, x2: u64, fa: Seq<FlagT>, f1: Flags, f2: Flags)
    requires is_ua(op), w != Width::W16, (x1 as nat) < wmod(w), (x2 as nat) < wmod(w), val_ok(f, p, x1), val_ok(f, p, x2),
        lanes_eq(p.sec, x1, x2), flags_pub6(fa, f1, f2),
    ensures flags_pub6(un_nf(op, w, p, fa), un_f(op, w, x1, f1, true), un_f(op, w, x2, f2, true)),
{
    let nf = un_nf(op, w, p, fa);
    lemma_ua_fpub_k(f, op, w, p, x1, x2, fa, f1, f2, 0);
    lemma_ua_fpub_k(f, op, w, p, x1, x2, fa, f1, f2, 1);
    lemma_ua_fpub_k(f, op, w, p, x1, x2, fa, f1, f2, 2);
    lemma_ua_fpub_k(f, op, w, p, x1, x2, fa, f1, f2, 3);
    lemma_ua_fpub_k(f, op, w, p, x1, x2, fa, f1, f2, 4);
    lemma_ua_fpub_k(f, op, w, p, x1, x2, fa, f1, f2, 5);
    lemma_ua_nf_len(op, w, p, fa);
}

pub proof fn lemma_ua_nf_len(op: Unary, w: Width, p: AbsVal, fa: Seq<FlagT>)
    requires fa.len() == 6,
    ensures un_nf(op, w, p, fa).len() == 6,
{
}

} // verus!
