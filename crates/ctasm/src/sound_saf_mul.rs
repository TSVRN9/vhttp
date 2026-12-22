//! MUL and IMUL r/m (B3d): `core2_ok` of `Instr::MulDiv` for the ops the judge accepts (DIV and IDIV have no `post`).
#[cfg(verus_keep_ghost)]
use crate::rel::rel_ok;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{gpr, rd, wr, Env};
#[cfg(verus_keep_ghost)]
use crate::judge_post::{fl6, ft, post_data, post_mul, vt_ok};
#[cfg(verus_keep_ghost)]
use crate::judge_post::with_flags as aflags;
#[cfg(verus_keep_ghost)]
use crate::seed::wrap;
#[cfg(verus_keep_ghost)]
use crate::sem::{exec_instr, Ctx, Flags, MState};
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
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{full_w, num, wmask};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

pub open spec fn mu_p(op: MulDiv, w: Width, a: nat, b: u64) -> int {
    if op is Imul { sx(w, a) * sx(w, b as nat) } else { a as int * (b as nat % wmod(w)) as int }
}

pub open spec fn mu_lo(op: MulDiv, w: Width, a: nat, b: u64) -> nat { (mu_p(op, w, a, b) % wmod(w) as int) as nat }

pub open spec fn mu_hi(op: MulDiv, w: Width, a: nat, b: u64) -> nat {
    ((mu_p(op, w, a, b) / wmod(w) as int) % wmod(w) as int) as nat
}

pub open spec fn mu_c(op: MulDiv, w: Width, a: nat, b: u64) -> bool {
    if op is Imul { mu_p(op, w, a, b) != sx(w, mu_lo(op, w, a, b)) } else { mu_hi(op, w, a, b) != 0 }
}

pub open spec fn mu_ok(op: MulDiv) -> bool { op is Mul || op is Imul }

pub open spec fn mu_a(s: MState, w: Width) -> nat { s.gpr[0] as nat % wmod(w) }

/// The state a MUL or IMUL leaves, as writes of the low and high halves and then the flags.
pub open spec fn mu_fin(s: MState, w: Width, lo: nat, hi: nat, c: bool) -> MState {
    if w == Width::W1 {
        sflags(write_opnd(s, Opnd::Reg(Gpr::Rax), Width::W2, (hi * 256 + lo) as u64, s.rip)->Some_0.0, mul_flags(c))
    } else {
        let t = sflags(write_opnd(s, Opnd::Reg(Gpr::Rax), w, lo as u64, s.rip)->Some_0.0, mul_flags(c));
        sflags(write_opnd(t, Opnd::Reg(Gpr::Rdx), w, hi as u64, t.rip)->Some_0.0, mul_flags(c))
    }
}

/// The step of MUL or IMUL, given its read.
#[verifier::spinoff_prover]
pub proof fn lemma_mul_exec(c: Ctx, s: MState, op: MulDiv, w: Width, src: Opnd, b: u64, rl: Seq<crate::sem::Leak>)
    requires mu_ok(op), w != Width::W16, read_opnd(s, src, w, s.rip) == Some((b, rl)),
    ensures exec_instr(c, Instr::MulDiv { op, w, src }, s) == Some((mu_fin(s, w, mu_lo(op, w, mu_a(s, w), b),
        mu_hi(op, w, mu_a(s, w), b), mu_c(op, w, mu_a(s, w), b)), rl)),
{
    let (a, lo, hi) = (mu_a(s, w), mu_lo(op, w, mu_a(s, w), b), mu_hi(op, w, mu_a(s, w), b));
    let m = wmod(w) as int;
    assert(m > 0);
    lemma_mod_bound(mu_p(op, w, a, b), m);
    lemma_mod_bound(mu_p(op, w, a, b) / m, m);
}

/// The halves are below the modulus.
pub proof fn lemma_mul_lt(op: MulDiv, w: Width, a: nat, b: u64)
    requires w != Width::W16,
    ensures mu_lo(op, w, a, b) < wmod(w), mu_hi(op, w, a, b) < wmod(w), wmod(w) <= 0x1_0000_0000_0000_0000,
        w == Width::W1 ==> wmod(w) == 256,
{
    let m = wmod(w) as int;
    assert(m > 0);
    lemma_mod_bound(mu_p(op, w, a, b), m);
    lemma_mod_bound(mu_p(op, w, a, b) / m, m);
}

/// Two runs of MUL or IMUL with a secret operand lane: the result is secret to the width.
#[verifier::spinoff_prover]
pub proof fn lemma_mul_all(op: MulDiv, w: Width, a1: nat, a2: nat, b1: u64, b2: u64)
    requires w != Width::W16, (b1 as nat) < wmod(w), (b2 as nat) < wmod(w),
    ensures ({
        let (lo1, lo2) = (mu_lo(op, w, a1, b1), mu_lo(op, w, a2, b2));
        let (hi1, hi2) = (mu_hi(op, w, a1, b1), mu_hi(op, w, a2, b2));
        &&& (w != Width::W1 ==> lanes_eq(wmask(w), lo1 as u64, lo2 as u64) && lanes_eq(wmask(w), hi1 as u64, hi2 as u64))
        &&& (w == Width::W1 ==> hi1 * 256 + lo1 < 65536 && hi2 * 256 + lo2 < 65536
            && lanes_eq(3u8, (hi1 * 256 + lo1) as u64, (hi2 * 256 + lo2) as u64))
    }),
{
    lemma_mul_lt(op, w, a1, b1);
    lemma_mul_lt(op, w, a2, b2);
    let wm = wmask(w);
    assert(wm & wm == wm) by (bit_vector);
    let (lo1, lo2) = (mu_lo(op, w, a1, b1), mu_lo(op, w, a2, b2));
    let (hi1, hi2) = (mu_hi(op, w, a1, b1), mu_hi(op, w, a2, b2));
    if w == Width::W1 {
        assert(wmask(Width::W2) == 3u8);
        assert(3u8 & 3u8 == 3u8) by (bit_vector);
        lemma_lanes_res(3u8, Width::W2, (hi1 * 256 + lo1) as u64, (hi2 * 256 + lo2) as u64);
    } else {
        lemma_lanes_res(wm, w, lo1 as u64, lo2 as u64);
        lemma_lanes_res(wm, w, hi1 as u64, hi2 as u64);
    }
}

/// Two runs of MUL or IMUL with public operands: the same result.
#[verifier::spinoff_prover]
pub proof fn lemma_mul_pub(op: MulDiv, w: Width, rs: u8, qs: u8, r1: u64, r2: u64, b1: u64, b2: u64)
    requires w != Width::W16, (b1 as nat) < wmod(w), (b2 as nat) < wmod(w), lanes_eq(rs, r1, r2), lanes_eq(qs, b1, b2),
        (rs | qs) & wmask(w) == 0u8,
    ensures r1 as nat % wmod(w) == r2 as nat % wmod(w), b1 == b2,
{
    lemma_wmod_pow(w);
    let m = wmod(w) as int;
    let wm = wmask(w);
    lemma_or_and_zero_alu_mov(rs, qs, wm);
    lemma_trunc_lanes(rs, r1, r2, w);
    assert((rs & wm) & wm == 0u8) by { assert(rs & wm == 0u8 ==> (rs & wm) & wm == 0u8) by (bit_vector); }
    let (a1, a2) = (r1 as nat % wmod(w), r2 as nat % wmod(w));
    lemma_mod_bound(r1 as int, m);
    lemma_mod_bound(r2 as int, m);
    lemma_mul_lt(op, w, a1, b1);
    lemma_pub_eq(rs & wm, w, a1 as u64, a2 as u64);
    lemma_pub_eq(qs, w, b1, b2);
}

/// Two runs of MUL or IMUL, all together.
pub proof fn lemma_mul_pure2(op: MulDiv, w: Width, rs: u8, qs: u8, r1: u64, r2: u64, b1: u64, b2: u64)
    requires mu_ok(op), w != Width::W16, (b1 as nat) < wmod(w), (b2 as nat) < wmod(w), lanes_eq(rs, r1, r2), lanes_eq(qs, b1, b2),
    ensures ({
        let all = (rs | qs) & wmask(w) != 0u8;
        let (a1, a2) = (r1 as nat % wmod(w), r2 as nat % wmod(w));
        let (lo1, lo2) = (mu_lo(op, w, a1, b1), mu_lo(op, w, a2, b2));
        let (hi1, hi2) = (mu_hi(op, w, a1, b1), mu_hi(op, w, a2, b2));
        &&& lo1 < wmod(w) && lo2 < wmod(w) && hi1 < wmod(w) && hi2 < wmod(w)
        &&& (w != Width::W1 ==> lanes_eq(if all { wmask(w) } else { 0u8 }, lo1 as u64, lo2 as u64)
            && lanes_eq(if all { wmask(w) } else { 0u8 }, hi1 as u64, hi2 as u64))
        &&& (w == Width::W1 ==> hi1 * 256 + lo1 < 65536 && hi2 * 256 + lo2 < 65536
            && lanes_eq(if all { 3u8 } else { 0u8 }, (hi1 * 256 + lo1) as u64, (hi2 * 256 + lo2) as u64))
        &&& !all ==> mu_c(op, w, a1, b1) == mu_c(op, w, a2, b2)
    }),
{
    let all = (rs | qs) & wmask(w) != 0u8;
    let (a1, a2) = (r1 as nat % wmod(w), r2 as nat % wmod(w));
    lemma_mul_lt(op, w, a1, b1);
    lemma_mul_lt(op, w, a2, b2);
    if all {
        lemma_mul_all(op, w, a1, a2, b1, b2);
    } else {
        lemma_mul_pub(op, w, rs, qs, r1, r2, b1, b2);
        let (lo1, hi1) = (mu_lo(op, w, a1, b1), mu_hi(op, w, a1, b1));
        lemma_lanes_refl(0u8, lo1 as u64);
        lemma_lanes_refl(0u8, hi1 as u64);
        lemma_lanes_refl(0u8, (hi1 * 256 + lo1) as u64);
    }
}

/// The flags a MUL or IMUL leaves defined.
pub open spec fn mu_nf(all: bool) -> Seq<FlagT> { fl6(ft(all), FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef, ft(all)) }

/// What two runs of MUL or IMUL know of their operands: `lemma_mul_pure2`'s facts.
pub open spec fn mul2_facts(op: MulDiv, w: Width, rs: u8, qs: u8, r1: u64, r2: u64, b1: u64, b2: u64) -> bool {
    let all = (rs | qs) & wmask(w) != 0u8;
    let (a1, a2) = (r1 as nat % wmod(w), r2 as nat % wmod(w));
    let (lo1, lo2) = (mu_lo(op, w, a1, b1), mu_lo(op, w, a2, b2));
    let (hi1, hi2) = (mu_hi(op, w, a1, b1), mu_hi(op, w, a2, b2));
    &&& lo1 < wmod(w) && lo2 < wmod(w) && hi1 < wmod(w) && hi2 < wmod(w)
    &&& (w != Width::W1 ==> lanes_eq(if all { wmask(w) } else { 0u8 }, lo1 as u64, lo2 as u64)
        && lanes_eq(if all { wmask(w) } else { 0u8 }, hi1 as u64, hi2 as u64))
    &&& (w == Width::W1 ==> hi1 * 256 + lo1 < 65536 && hi2 * 256 + lo2 < 65536
        && lanes_eq(if all { 3u8 } else { 0u8 }, (hi1 * 256 + lo1) as u64, (hi2 * 256 + lo2) as u64))
    &&& !all ==> mu_c(op, w, a1, b1) == mu_c(op, w, a2, b2)
}

/// `post_mul` is one or two writes with the flags.
pub proof fn lemma_post_mul_eq(e: Env, a: AbsSt, op: MulDiv, w: Width, src: Opnd, nx: u64)
    requires post_mul(e, a, op, w, src, nx) is Some, w != Width::W16,
    ensures ({
        let q = rd(e, a, src, w, nx)->Some_0;
        let all = (gpr(a, Gpr::Rax).sec | q.sec) & wmask(w) != 0u8;
        let nf = mu_nf(all);
        let v = num(if all { wmask(w) } else { 0u8 }, full_w(w));
        &&& rd(e, a, src, w, nx) is Some && mu_ok(op)
        &&& w == Width::W1 ==> post_mul(e, a, op, w, src, nx) == wr(e, aflags(a, nf), Opnd::Reg(Gpr::Rax), Width::W2,
            num(if all { 3u8 } else { 0u8 }, full_w(Width::W2)), nx)
        &&& w != Width::W1 ==> (wr(e, aflags(a, nf), Opnd::Reg(Gpr::Rax), w, v, nx) is Some
            && post_mul(e, a, op, w, src, nx) == wr(e, wr(e, aflags(a, nf), Opnd::Reg(Gpr::Rax), w, v, nx)->Some_0,
                Opnd::Reg(Gpr::Rdx), w, v, nx))
    }),
{
    reveal(post_mul);
    let q = rd(e, a, src, w, nx)->Some_0;
    let all = (gpr(a, Gpr::Rax).sec | q.sec) & wmask(w) != 0u8;
    let v = num(if all { wmask(w) } else { 0u8 }, full_w(w));
    let a1 = aflags(a, mu_nf(all));
    assert(gpr(a1, Gpr::Rax) == gpr(a, Gpr::Rax) && gpr(a1, Gpr::Rdx) == gpr(a, Gpr::Rdx));
    if w != Width::W1 {
        let a2 = wr(e, a1, Opnd::Reg(Gpr::Rax), w, v, nx)->Some_0;
        assert(gpr(a2, Gpr::Rdx) == gpr(a, Gpr::Rdx));
    }
}

/// The flags of MUL and IMUL against what they are told to be.
pub proof fn lemma_mu_flags(all: bool, c1: bool, c2: bool)
    requires !all ==> c1 == c2,
    ensures flags_ok6(mu_nf(all), mul_flags(c1)), flags_ok6(mu_nf(all), mul_flags(c2)),
        flags_pub6(mu_nf(all), mul_flags(c1), mul_flags(c2)),
{
}

/// Two runs of a byte MUL or IMUL: the 16-bit write to RAX.
#[verifier::spinoff_prover]
pub proof fn lemma_mul2_wr1(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState, nx: u64, op: MulDiv, src: Opnd, b1: u64, b2: u64)
    requires rel_ok(e, f, a0, s1), rel_ok(e, f, a0, s2), opnd_ok(e), desc(e, f, a0, s1), desc(e, f, a0, s2), agree(e, f, a0, s1, s2), a0.cmp is None,
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx), post_mul(e, a0, op, Width::W1, src, nx) is Some,
        mul2_facts(op, Width::W1, gpr(a0, Gpr::Rax).sec, rd(e, a0, src, Width::W1, nx)->Some_0.sec, s1.gpr[0], s2.gpr[0], b1, b2),
    ensures ({
        let w = Width::W1;
        let a1 = post_mul(e, a0, op, w, src, nx)->Some_0;
        let (c1, c2) = (mu_c(op, w, mu_a(s1, w), b1), mu_c(op, w, mu_a(s2, w), b2));
        let (lo1, lo2) = (mu_lo(op, w, mu_a(s1, w), b1), mu_lo(op, w, mu_a(s2, w), b2));
        let (hi1, hi2) = (mu_hi(op, w, mu_a(s1, w), b1), mu_hi(op, w, mu_a(s2, w), b2));
        let (t1, t2) = (mu_fin(s1, w, lo1, hi1, c1), mu_fin(s2, w, lo2, hi2, c2));
        desc(e, f, a1, t1) && desc(e, f, a1, t2) && agree(e, f, a1, t1, t2)
    }),
{
    let w = Width::W1;
    lemma_post_mul_eq(e, a0, op, w, src, nx);
    let q = rd(e, a0, src, w, nx)->Some_0;
    let all = (gpr(a0, Gpr::Rax).sec | q.sec) & wmask(w) != 0u8;
    let nf = mu_nf(all);
    let (c1, c2) = (mu_c(op, w, mu_a(s1, w), b1), mu_c(op, w, mu_a(s2, w), b2));
    let (lo1, lo2) = (mu_lo(op, w, mu_a(s1, w), b1), mu_lo(op, w, mu_a(s2, w), b2));
    let (hi1, hi2) = (mu_hi(op, w, mu_a(s1, w), b1), mu_hi(op, w, mu_a(s2, w), b2));
    lemma_mu_flags(all, c1, c2);
    let v = num(if all { 3u8 } else { 0u8 }, full_w(Width::W2));
    lemma_wf2_post(e, f, a0, nf, s1, s2, Opnd::Reg(Gpr::Rax), Width::W2, v, (hi1 * 256 + lo1) as u64, (hi2 * 256 + lo2) as u64,
        nx, mul_flags(c1), mul_flags(c2), post_mul(e, a0, op, w, src, nx));
}

/// Two runs of a wider MUL or IMUL: the writes to RAX and RDX.
#[verifier::spinoff_prover]
pub proof fn lemma_mul2_wrw(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState, nx: u64, op: MulDiv, w: Width, src: Opnd,
    b1: u64, b2: u64)
    requires rel_ok(e, f, a0, s1), rel_ok(e, f, a0, s2), opnd_ok(e), desc(e, f, a0, s1), desc(e, f, a0, s2), agree(e, f, a0, s1, s2), a0.cmp is None,
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx), post_mul(e, a0, op, w, src, nx) is Some, w != Width::W16,
        w != Width::W1,
        mul2_facts(op, w, gpr(a0, Gpr::Rax).sec, rd(e, a0, src, w, nx)->Some_0.sec, s1.gpr[0], s2.gpr[0], b1, b2),
    ensures ({
        let a1 = post_mul(e, a0, op, w, src, nx)->Some_0;
        let (c1, c2) = (mu_c(op, w, mu_a(s1, w), b1), mu_c(op, w, mu_a(s2, w), b2));
        let (lo1, lo2) = (mu_lo(op, w, mu_a(s1, w), b1), mu_lo(op, w, mu_a(s2, w), b2));
        let (hi1, hi2) = (mu_hi(op, w, mu_a(s1, w), b1), mu_hi(op, w, mu_a(s2, w), b2));
        let (t1, t2) = (mu_fin(s1, w, lo1, hi1, c1), mu_fin(s2, w, lo2, hi2, c2));
        desc(e, f, a1, t1) && desc(e, f, a1, t2) && agree(e, f, a1, t1, t2)
    }),
{
    lemma_post_mul_eq(e, a0, op, w, src, nx);
    let q = rd(e, a0, src, w, nx)->Some_0;
    let all = (gpr(a0, Gpr::Rax).sec | q.sec) & wmask(w) != 0u8;
    let nf = mu_nf(all);
    let (c1, c2) = (mu_c(op, w, mu_a(s1, w), b1), mu_c(op, w, mu_a(s2, w), b2));
    let (lo1, lo2) = (mu_lo(op, w, mu_a(s1, w), b1), mu_lo(op, w, mu_a(s2, w), b2));
    let (hi1, hi2) = (mu_hi(op, w, mu_a(s1, w), b1), mu_hi(op, w, mu_a(s2, w), b2));
    lemma_mu_flags(all, c1, c2);
    let (fl1, fl2) = (mul_flags(c1), mul_flags(c2));
    let rax = Opnd::Reg(Gpr::Rax);
    let v = num(if all { wmask(w) } else { 0u8 }, full_w(w));
    let (x1, x2) = (lo1 as u64, lo2 as u64);
    let b = wr(e, aflags(a0, nf), rax, w, v, nx);
    lemma_wf2_post(e, f, a0, nf, s1, s2, rax, w, v, x1, x2, nx, fl1, fl2, b);
    lemma_wr_aflags(e, a0, nf, rax, w, v, nx);
    let (t1, t2) = (write_opnd(s1, rax, w, x1, s1.rip)->Some_0.0, write_opnd(s2, rax, w, x2, s2.rip)->Some_0.0);
    lemma_write_rip(s1, rax, w, x1, s1.rip);
    lemma_write_rip(s2, rax, w, x2, s2.rip);
    let bb = b->Some_0;
    assert(aflags(bb, nf) == bb);
    lemma_wf2_post(e, f, bb, nf, sflags(t1, fl1), sflags(t2, fl2), Opnd::Reg(Gpr::Rdx), w, v, hi1 as u64, hi2 as u64, nx, fl1, fl2,
        post_mul(e, a0, op, w, src, nx));
}

/// The state MUL leaves keeps `rip`.
pub proof fn lemma_mu_fin_rip(s: MState, w: Width, lo: nat, hi: nat, c: bool)
    requires w != Width::W16,
    ensures mu_fin(s, w, lo, hi, c).rip == s.rip,
{
    if w == Width::W1 {
        lemma_write_rip(s, Opnd::Reg(Gpr::Rax), Width::W2, (hi * 256 + lo) as u64, s.rip);
    } else {
        lemma_write_rip(s, Opnd::Reg(Gpr::Rax), w, lo as u64, s.rip);
        let t = sflags(write_opnd(s, Opnd::Reg(Gpr::Rax), w, lo as u64, s.rip)->Some_0.0, mul_flags(c));
        lemma_write_rip(t, Opnd::Reg(Gpr::Rdx), w, hi as u64, t.rip);
    }
}

/// Two runs of MUL or IMUL: the read and the facts.
#[verifier::spinoff_prover]
pub proof fn lemma_mul2_val(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState, nx: u64, op: MulDiv, w: Width, src: Opnd)
    requires rel_ok(e, f, a0, s1), rel_ok(e, f, a0, s2), opnd_ok(e), desc(e, f, a0, s1), desc(e, f, a0, s2), agree(e, f, a0, s1, s2), s1.rip == wrap(f.b + nx),
        s2.rip == wrap(f.b + nx), rd(e, a0, src, w, nx) is Some, mu_ok(op), w != Width::W16,
    ensures
        read_opnd(s1, src, w, s1.rip) is Some, read_opnd(s2, src, w, s2.rip) is Some,
        read_opnd(s1, src, w, s1.rip)->Some_0.1 == read_opnd(s2, src, w, s2.rip)->Some_0.1,
        mul2_facts(op, w, gpr(a0, Gpr::Rax).sec, rd(e, a0, src, w, nx)->Some_0.sec, s1.gpr[0], s2.gpr[0],
            read_opnd(s1, src, w, s1.rip)->Some_0.0, read_opnd(s2, src, w, s2.rip)->Some_0.0),
{
    lemma_rd1_saf(e, f, a0, s1, src, w, nx);
    lemma_rd1_saf(e, f, a0, s2, src, w, nx);
    lemma_rd2_saf(e, f, a0, s1, s2, src, w, nx);
    lemma_desc_fl(e, f, a0, s1);
    lemma_agree_gpr(e, f, a0, s1, s2, 0);
    assert(a0.gpr[0] == gpr(a0, Gpr::Rax));
    lemma_mul_pure2(op, w, gpr(a0, Gpr::Rax).sec, rd(e, a0, src, w, nx)->Some_0.sec, s1.gpr[0], s2.gpr[0],
        read_opnd(s1, src, w, s1.rip)->Some_0.0, read_opnd(s2, src, w, s2.rip)->Some_0.0);
}

/// Two runs of MUL or IMUL.
#[verifier::spinoff_prover]
pub proof fn lemma_mul2(e: Env, f: Frame, c: Ctx, a0: AbsSt, s1: MState, s2: MState, nx: u64, op: MulDiv, w: Width, src: Opnd)
    ensures core2_ok(e, f, c, Instr::MulDiv { op, w, src }, a0, s1, s2, nx),
{
    let i = Instr::MulDiv { op, w, src };
    if opnd_ok(e) && desc(e, f, a0, s1) && rel_ok(e, f, a0, s1) && desc(e, f, a0, s2) && rel_ok(e, f, a0, s2) && agree(e, f, a0, s1, s2) && a0.cmp is None
        && s1.rip == wrap(f.b + nx) && s2.rip == wrap(f.b + nx) && post_data(e, i, nx, a0) is Some && vt_ok(e, a0, i, nx) {
        reveal(post_mul);
        assert(w != Width::W16);
        lemma_post_mul_eq(e, a0, op, w, src, nx);
        lemma_mul2_val(e, f, a0, s1, s2, nx, op, w, src);
        let (b1, rl1) = read_opnd(s1, src, w, s1.rip)->Some_0;
        let (b2, rl2) = read_opnd(s2, src, w, s2.rip)->Some_0;
        if w == Width::W1 {
            lemma_mul2_wr1(e, f, a0, s1, s2, nx, op, src, b1, b2);
        } else {
            lemma_mul2_wrw(e, f, a0, s1, s2, nx, op, w, src, b1, b2);
        }
        lemma_mul_exec(c, s1, op, w, src, b1, rl1);
        lemma_mul_exec(c, s2, op, w, src, b2, rl2);
        let (c1, c2) = (mu_c(op, w, mu_a(s1, w), b1), mu_c(op, w, mu_a(s2, w), b2));
        let (lo1, lo2) = (mu_lo(op, w, mu_a(s1, w), b1), mu_lo(op, w, mu_a(s2, w), b2));
        let (hi1, hi2) = (mu_hi(op, w, mu_a(s1, w), b1), mu_hi(op, w, mu_a(s2, w), b2));
        lemma_mu_fin_rip(s1, w, lo1, hi1, c1);
        lemma_mu_fin_rip(s2, w, lo2, hi2, c2);
        lemma_core2_fin(e, f, c, i, a0, s1, s2, nx, mu_fin(s1, w, lo1, hi1, c1), mu_fin(s2, w, lo2, hi2, c2), rl1, rl2);
    }
}

} // verus!
