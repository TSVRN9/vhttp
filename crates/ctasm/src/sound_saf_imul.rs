//! IMUL r, r/m[, imm] (B3d): `core2_ok` of `Instr::Imul`.
#[cfg(verus_keep_ghost)]
use crate::rel::rel_ok;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{gpr, rd, wr, Env};
#[cfg(verus_keep_ghost)]
use crate::judge_post::{post_data, post_imul, vt_ok};
#[cfg(verus_keep_ghost)]
use crate::judge_post::with_flags as aflags;
#[cfg(verus_keep_ghost)]
use crate::seed::wrap;
#[cfg(verus_keep_ghost)]
use crate::sem::{exec_instr, Ctx, MState};
#[cfg(verus_keep_ghost)]
use crate::sem_arith::mul_flags;
#[cfg(verus_keep_ghost)]
use crate::sem_core::*;
#[cfg(verus_keep_ghost)]
use crate::sem_shift::with_flags as sflags;
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_alu_mov_val::lemma_or_and_zero_alu_mov;
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::{lemma_trunc_lanes, lemma_wmod_pow};
#[cfg(verus_keep_ghost)]
use crate::sound_saf_gen::*;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_mul::{lemma_mu_flags, mu_nf};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{full_w, num, num_w, trunc, wmask};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

pub open spec fn im_ok(w: Width) -> bool { w != Width::W1 && w != Width::W16 }

pub open spec fn im_a2(w: Width, imm: Option<i64>, d: u64, b: u64) -> u64 {
    match imm { None => (d as nat % wmod(w)) as u64, Some(_) => b }
}

pub open spec fn im_a(s: MState, w: Width, dst: Gpr, imm: Option<i64>, b: u64) -> u64 {
    im_a2(w, imm, s.gpr[gpr_index(dst) as int], b)
}

pub open spec fn im_y(w: Width, imm: Option<i64>, b: u64) -> u64 {
    match imm { None => b, Some(k) => (k as int % wmod(w) as int) as u64 }
}

pub open spec fn im_p(w: Width, a: u64, y: u64) -> int { sx(w, a as nat) * sx(w, y as nat) }

pub open spec fn im_r(w: Width, a: u64, y: u64) -> u64 { (im_p(w, a, y) % wmod(w) as int) as u64 }

pub open spec fn im_c(w: Width, a: u64, y: u64) -> bool { im_p(w, a, y) != sx(w, im_r(w, a, y) as nat) }

pub open spec fn im_fin(s: MState, w: Width, dst: Gpr, r: u64, c: bool) -> MState {
    sflags(write_opnd(s, Opnd::Reg(dst), w, r, s.rip)->Some_0.0, mul_flags(c))
}

/// The range `post_imul` gives the product.
pub open spec fn im_range(w: Width, imm: Option<i64>, q: AbsVal) -> Range {
    match imm {
        Some(k) => if 0 <= k && k < wmod(w) / 2 && q.kind is Num && 0 <= q.range.lo && q.range.hi * k < wmod(w) / 2 {
            num_w(w, q.range.lo * k, q.range.hi * k, None)
        } else { full_w(w) },
        None => full_w(w),
    }
}

/// The step of IMUL, given its read.
#[verifier::spinoff_prover]
pub proof fn lemma_imul_exec(c: Ctx, s: MState, w: Width, dst: Gpr, src: Opnd, imm: Option<i64>, b: u64, rl: Seq<crate::sem::Leak>)
    requires im_ok(w), read_opnd(s, src, w, s.rip) == Some((b, rl)),
    ensures ({
        let (a, y) = (im_a(s, w, dst, imm, b), im_y(w, imm, b));
        exec_instr(c, Instr::Imul { w, dst, src, imm }, s)
            == Some((im_fin(s, w, dst, im_r(w, a, y), im_c(w, a, y)), rl + write_opnd(s, Opnd::Reg(dst), w, im_r(w, a, y), s.rip)->Some_0.1))
    }),
{
}

/// The product is below the modulus.
pub proof fn lemma_im_lt(w: Width, a: u64, y: u64)
    requires im_ok(w),
    ensures (im_r(w, a, y) as nat) < wmod(w), wmod(w) <= 0x1_0000_0000_0000_0000,
{
    lemma_mod_bound(im_p(w, a, y), wmod(w) as int);
}

/// The product is in the range.
#[verifier::spinoff_prover]
pub proof fn lemma_im_range(f: Frame, w: Width, imm: Option<i64>, q: AbsVal, a: u64, b: u64)
    requires im_ok(w), (b as nat) < wmod(w), val_ok(f, q, b), a == (match imm { None => a, Some(_) => b }),
    ensures val_ok(f, num(0u8, im_range(w, imm, q)), im_r(w, a, im_y(w, imm, b))),
{
    lemma_im_lt(w, a, im_y(w, imm, b));
    let m = wmod(w) as int;
    if let Some(k) = imm {
        if 0 <= k && k < wmod(w) / 2 && q.kind is Num && 0 <= q.range.lo && q.range.hi * k < wmod(w) / 2 {
            let (lo, hi) = (q.range.lo as int, q.range.hi as int);
            assert(lo <= b as int <= hi);
            assert((k as int) % m == k as int) by { lemma_small_mod(k as nat, m as nat); }
            let kk = k as int;
            if kk == 0 {
                assert(k == 0);
                lemma_small_mod(0nat, m as nat);
                assert(im_y(w, imm, b) == 0u64);
                assert(sx(w, 0u64 as nat) == 0);
                vstd::arithmetic::mul::lemma_mul_by_zero_is_zero(sx(w, b as nat));
                assert(im_p(w, b, 0u64) == 0);
                assert(im_r(w, b, 0u64) == 0u64);
                assert(q.range.lo * k == 0 && q.range.hi * k == 0);
            } else {
                assert(b as int * kk <= hi * kk) by (nonlinear_arith) requires b as int <= hi, kk >= 1;
                assert(lo * kk <= b as int * kk) by (nonlinear_arith) requires lo <= b as int, kk >= 1;
                assert(hi * kk < m / 2);
                assert((b as int) < m / 2) by (nonlinear_arith) requires b as int <= hi, hi * kk < m / 2, kk >= 1, 0 <= lo, lo <= b as int;
                assert(sx(w, b as nat) == b as int);
                assert(sx(w, kk as nat) == kk);
                assert(im_p(w, b, k as u64) == b as int * kk);
                lemma_small_mod((b as int * kk) as nat, m as nat);
            }
        }
    }
}

/// Two runs of IMUL: the secret lanes of the product, and equal flags when public.
#[verifier::spinoff_prover]
pub proof fn lemma_im_pure2(w: Width, imm: Option<i64>, gs: u8, qs: u8, d1: u64, d2: u64, b1: u64, b2: u64)
    requires im_ok(w), (b1 as nat) < wmod(w), (b2 as nat) < wmod(w), lanes_eq(gs, d1, d2), lanes_eq(qs, b1, b2),
    ensures ({
        let xs: u8 = match imm { None => if w == Width::W8 { gs } else { gs & wmask(w) }, Some(_) => qs };
        let all = (xs | qs) & wmask(w) != 0u8;
        let (a1, a2) = (im_a2(w, imm, d1, b1), im_a2(w, imm, d2, b2));
        let (y1, y2) = (im_y(w, imm, b1), im_y(w, imm, b2));
        &&& lanes_eq(if all { wmask(w) } else { 0u8 }, im_r(w, a1, y1), im_r(w, a2, y2))
        &&& !all ==> im_c(w, a1, y1) == im_c(w, a2, y2)
    }),
{
    lemma_wmod_pow(w);
    let xs: u8 = match imm { None => if w == Width::W8 { gs } else { gs & wmask(w) }, Some(_) => qs };
    let all = (xs | qs) & wmask(w) != 0u8;
    let (a1, a2) = (im_a2(w, imm, d1, b1), im_a2(w, imm, d2, b2));
    let (y1, y2) = (im_y(w, imm, b1), im_y(w, imm, b2));
    lemma_im_lt(w, a1, y1);
    lemma_im_lt(w, a2, y2);
    let wm = wmask(w);
    if all {
        assert(wm & wm == wm) by (bit_vector);
        lemma_lanes_res(wm, w, im_r(w, a1, y1), im_r(w, a2, y2));
    } else {
        lemma_or_and_zero_alu_mov(xs, qs, wm);
        lemma_pub_eq(qs, w, b1, b2);
        if imm is None {
            lemma_trunc_lanes(gs, d1, d2, w);
            assert(gs & wm == 0u8) by {
                if w == Width::W8 { } else { assert((gs & wm) & wm == gs & wm) by (bit_vector); }
            }
            assert((gs & wm) & wm == 0u8) by { assert(gs & wm == 0u8 ==> (gs & wm) & wm == 0u8) by (bit_vector); }
            lemma_mod_bound(d1 as int, wmod(w) as int);
            lemma_mod_bound(d2 as int, wmod(w) as int);
            lemma_pub_eq(gs & wm, w, (d1 as nat % wmod(w)) as u64, (d2 as nat % wmod(w)) as u64);
        }
        assert(a1 == a2 && y1 == y2);
        lemma_lanes_refl(0u8, im_r(w, a1, y1));
    }
}

/// The abstract side of IMUL: the write of the product with the flags.
pub open spec fn im_xs(w: Width, imm: Option<i64>, g: AbsVal, q: AbsVal) -> u8 {
    match imm { None => trunc(w, g).sec, Some(_) => q.sec }
}

pub proof fn lemma_post_imul_eq(e: Env, a: AbsSt, w: Width, dst: Gpr, src: Opnd, imm: Option<i64>, nx: u64)
    requires post_imul(e, a, w, dst, src, imm, nx) is Some,
    ensures im_ok(w), rd(e, a, src, w, nx) is Some, ({
        let q = rd(e, a, src, w, nx)->Some_0;
        let all = (im_xs(w, imm, gpr(a, dst), q) | q.sec) & wmask(w) != 0u8;
        post_imul(e, a, w, dst, src, imm, nx) == wr(e, aflags(a, mu_nf(all)), Opnd::Reg(dst), w,
            num(if all { wmask(w) } else { 0u8 }, im_range(w, imm, q)), nx)
    }),
{
    reveal(post_imul);
}

/// `trunc`'s secret lanes below the width.
pub proof fn lemma_im_xs(w: Width, g: AbsVal)
    requires w != Width::W16,
    ensures trunc(w, g).sec == (if w == Width::W8 { g.sec } else { g.sec & wmask(w) }),
{
}

/// Two runs of IMUL: both described afterwards, related.
#[verifier::spinoff_prover]
pub proof fn lemma_imul2_wr(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState, nx: u64, w: Width, dst: Gpr, src: Opnd,
    imm: Option<i64>, b1: u64, b2: u64)
    requires rel_ok(e, f, a0, s1), rel_ok(e, f, a0, s2), opnd_ok(e), desc(e, f, a0, s1), desc(e, f, a0, s2), agree(e, f, a0, s1, s2), a0.cmp is None,
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx), post_imul(e, a0, w, dst, src, imm, nx) is Some,
        (b1 as nat) < wmod(w), (b2 as nat) < wmod(w), val_ok(f, rd(e, a0, src, w, nx)->Some_0, b1),
        val_ok(f, rd(e, a0, src, w, nx)->Some_0, b2), lanes_eq(rd(e, a0, src, w, nx)->Some_0.sec, b1, b2),
        lanes_eq(gpr(a0, dst).sec, s1.gpr[gpr_index(dst) as int], s2.gpr[gpr_index(dst) as int]),
    ensures ({
        let (a_1, a_2) = (im_a(s1, w, dst, imm, b1), im_a(s2, w, dst, imm, b2));
        let (y1, y2) = (im_y(w, imm, b1), im_y(w, imm, b2));
        let a1 = post_imul(e, a0, w, dst, src, imm, nx)->Some_0;
        let (t1, t2) = (im_fin(s1, w, dst, im_r(w, a_1, y1), im_c(w, a_1, y1)), im_fin(s2, w, dst, im_r(w, a_2, y2), im_c(w, a_2, y2)));
        desc(e, f, a1, t1) && desc(e, f, a1, t2) && agree(e, f, a1, t1, t2)
    }),
{
    lemma_post_imul_eq(e, a0, w, dst, src, imm, nx);
    let q = rd(e, a0, src, w, nx)->Some_0;
    let g = gpr(a0, dst);
    lemma_im_xs(w, g);
    let (d1, d2) = (s1.gpr[gpr_index(dst) as int], s2.gpr[gpr_index(dst) as int]);
    lemma_im_pure2(w, imm, g.sec, q.sec, d1, d2, b1, b2);
    let (a_1, a_2) = (im_a(s1, w, dst, imm, b1), im_a(s2, w, dst, imm, b2));
    let (y1, y2) = (im_y(w, imm, b1), im_y(w, imm, b2));
    lemma_im_range(f, w, imm, q, a_1, b1);
    lemma_im_range(f, w, imm, q, a_2, b2);
    let xs = im_xs(w, imm, g, q);
    let all = (xs | q.sec) & wmask(w) != 0u8;
    lemma_im_lt(w, a_1, y1);
    lemma_im_lt(w, a_2, y2);
    let (r1, r2) = (im_r(w, a_1, y1), im_r(w, a_2, y2));
    let (c1, c2) = (im_c(w, a_1, y1), im_c(w, a_2, y2));
    lemma_mu_flags(all, c1, c2);
    let v = num(if all { wmask(w) } else { 0u8 }, im_range(w, imm, q));
    assert(val_ok(f, v, r1) && val_ok(f, v, r2));
    lemma_wf2_post(e, f, a0, mu_nf(all), s1, s2, Opnd::Reg(dst), w, v, r1, r2, nx, mul_flags(c1), mul_flags(c2),
        post_imul(e, a0, w, dst, src, imm, nx));
}

/// Two runs of IMUL: the read and its inputs.
#[verifier::spinoff_prover]
pub proof fn lemma_imul2_val(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState, nx: u64, w: Width, dst: Gpr, src: Opnd)
    requires rel_ok(e, f, a0, s1), rel_ok(e, f, a0, s2), opnd_ok(e), desc(e, f, a0, s1), desc(e, f, a0, s2), agree(e, f, a0, s1, s2), s1.rip == wrap(f.b + nx),
        s2.rip == wrap(f.b + nx), rd(e, a0, src, w, nx) is Some,
    ensures
        read_opnd(s1, src, w, s1.rip) is Some, read_opnd(s2, src, w, s2.rip) is Some,
        read_opnd(s1, src, w, s1.rip)->Some_0.1 == read_opnd(s2, src, w, s2.rip)->Some_0.1,
        ({
            let (b1, b2) = (read_opnd(s1, src, w, s1.rip)->Some_0.0, read_opnd(s2, src, w, s2.rip)->Some_0.0);
            let q = rd(e, a0, src, w, nx)->Some_0;
            &&& (b1 as nat) < wmod(w) && (b2 as nat) < wmod(w) && val_ok(f, q, b1) && val_ok(f, q, b2) && lanes_eq(q.sec, b1, b2)
            &&& lanes_eq(gpr(a0, dst).sec, s1.gpr[gpr_index(dst) as int], s2.gpr[gpr_index(dst) as int])
        }),
{
    lemma_rd1_saf(e, f, a0, s1, src, w, nx);
    lemma_rd1_saf(e, f, a0, s2, src, w, nx);
    lemma_rd2_saf(e, f, a0, s1, s2, src, w, nx);
    lemma_desc_fl(e, f, a0, s1);
    lemma_agree_gpr(e, f, a0, s1, s2, gpr_index(dst) as int);
    assert(a0.gpr[gpr_index(dst) as int] == gpr(a0, dst));
}

/// Two runs of IMUL.
#[verifier::spinoff_prover]
pub proof fn lemma_imul2(e: Env, f: Frame, c: Ctx, a0: AbsSt, s1: MState, s2: MState, nx: u64, w: Width, dst: Gpr, src: Opnd,
    imm: Option<i64>)
    ensures core2_ok(e, f, c, Instr::Imul { w, dst, src, imm }, a0, s1, s2, nx),
{
    let i = Instr::Imul { w, dst, src, imm };
    if opnd_ok(e) && desc(e, f, a0, s1) && rel_ok(e, f, a0, s1) && desc(e, f, a0, s2) && rel_ok(e, f, a0, s2) && agree(e, f, a0, s1, s2) && a0.cmp is None
        && s1.rip == wrap(f.b + nx) && s2.rip == wrap(f.b + nx) && post_data(e, i, nx, a0) is Some && vt_ok(e, a0, i, nx) {
        lemma_post_imul_eq(e, a0, w, dst, src, imm, nx);
        lemma_imul2_val(e, f, a0, s1, s2, nx, w, dst, src);
        let (b1, rl1) = read_opnd(s1, src, w, s1.rip)->Some_0;
        let (b2, rl2) = read_opnd(s2, src, w, s2.rip)->Some_0;
        lemma_imul2_wr(e, f, a0, s1, s2, nx, w, dst, src, imm, b1, b2);
        lemma_imul_exec(c, s1, w, dst, src, imm, b1, rl1);
        lemma_imul_exec(c, s2, w, dst, src, imm, b2, rl2);
        let (a_1, a_2) = (im_a(s1, w, dst, imm, b1), im_a(s2, w, dst, imm, b2));
        let (y1, y2) = (im_y(w, imm, b1), im_y(w, imm, b2));
        let (r1, r2) = (im_r(w, a_1, y1), im_r(w, a_2, y2));
        let (c1, c2) = (im_c(w, a_1, y1), im_c(w, a_2, y2));
        lemma_write_rip(s1, Opnd::Reg(dst), w, r1, s1.rip);
        lemma_write_rip(s2, Opnd::Reg(dst), w, r2, s2.rip);
        lemma_core2_fin(e, f, c, i, a0, s1, s2, nx, im_fin(s1, w, dst, r1, c1), im_fin(s2, w, dst, r2, c2),
            rl1 + write_opnd(s1, Opnd::Reg(dst), w, r1, s1.rip)->Some_0.1, rl2 + write_opnd(s2, Opnd::Reg(dst), w, r2, s2.rip)->Some_0.1);
    }
}

} // verus!
