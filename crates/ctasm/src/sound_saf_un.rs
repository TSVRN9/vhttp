//! NOT, NEG, INC, DEC, BSWAP (B3d): `core2_ok` of `Instr::Un`.
#[cfg(verus_keep_ghost)]
use crate::rel::rel_ok;
#[cfg(verus_keep_ghost)]
use crate::doit::doit;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{gpr, rd, wr, Env};
#[cfg(verus_keep_ghost)]
use crate::judge_post::{post_data, post_un, vt_ok};
#[cfg(verus_keep_ghost)]
use crate::judge_post::with_flags as aflags;
#[cfg(verus_keep_ghost)]
use crate::seed::wrap;
#[cfg(verus_keep_ghost)]
use crate::sem::{exec_instr, Ctx, Flags, MState};
#[cfg(verus_keep_ghost)]
use crate::sem_arith::un_val;
#[cfg(verus_keep_ghost)]
use crate::sem_core::*;
#[cfg(verus_keep_ghost)]
use crate::sem_shift::with_flags as sflags;
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_gen::*;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_notbsw::*;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_unarith::*;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{full_w, num, wf, wmask};
use vstd::prelude::*;

verus! {

/// A unary op that can run on this operand.
pub open spec fn un_defined(op: Unary, w: Width, dst: Opnd) -> bool {
    op is Bswap ==> (dst is Reg && (w == Width::W4 || w == Width::W8))
}

/// What two runs of a unary op read and what follows from it.
pub open spec fn un2_facts(f: Frame, op: Unary, w: Width, p: AbsVal, x1: u64, x2: u64, fa: Seq<FlagT>, f1: Flags, f2: Flags) -> bool {
    let v = un_v(op, w, p);
    let nf = un_nf(op, w, p, fa);
    let (r1, r2) = (un_r(op, w, x1, f1, true), un_r(op, w, x2, f2, true));
    let (g1, g2) = (un_f(op, w, x1, f1, true), un_f(op, w, x2, f2, true));
    &&& val_ok(f, v, r1) && val_ok(f, v, r2) && (r1 as nat) < wmod(w) && (r2 as nat) < wmod(w)
    &&& lanes_eq(v.sec, r1, r2)
    &&& flags_ok6(nf, g1) && flags_ok6(nf, g2) && flags_pub6(nf, g1, g2)
}

/// The facts of a unary op, any op.
#[verifier::spinoff_prover]
pub proof fn lemma_un_pure2(f: Frame, op: Unary, w: Width, p: AbsVal, x1: u64, x2: u64, fa: Seq<FlagT>, f1: Flags, f2: Flags)
    requires w != Width::W16, (x1 as nat) < wmod(w), (x2 as nat) < wmod(w), val_ok(f, p, x1), val_ok(f, p, x2),
        lanes_eq(p.sec, x1, x2), flags_ok6(fa, f1), flags_ok6(fa, f2), flags_pub6(fa, f1, f2),
        op is Bswap ==> (w == Width::W4 || w == Width::W8),
    ensures un2_facts(f, op, w, p, x1, x2, fa, f1, f2),
{
    if is_ua(op) {
        lemma_ua_vals(f, op, w, p, x1, x2, f1, f2);
        lemma_ua_fok(op, w, p, x1, fa, f1);
        lemma_ua_fok(op, w, p, x2, fa, f2);
        lemma_ua_fpub(f, op, w, p, x1, x2, fa, f1, f2);
    } else if op is Not {
        lemma_not_pure2(f, w, p, x1, x2, f1, f2);
    } else {
        lemma_bsw_pure2(f, w, p, x1, x2, f1, f2);
    }
}

/// `reg` only matters to BSWAP.
pub proof fn lemma_un_reg(op: Unary, w: Width, x: u64, fl: Flags, reg: bool)
    requires op is Bswap ==> (reg && (w == Width::W4 || w == Width::W8)),
    ensures un_val(op, w, x, fl, reg) == un_val(op, w, x, fl, true), un_val(op, w, x, fl, true) is Some,
{
}

/// `post_un` is the write of `un_v` with the flags `un_nf`.
pub proof fn lemma_post_un_eq(e: Env, a: AbsSt, op: Unary, w: Width, dst: Opnd, nx: u64)
    requires post_un(e, a, op, w, dst, nx) is Some,
    ensures
        rd(e, a, dst, w, nx) is Some, un_defined(op, w, dst),
        post_un(e, a, op, w, dst, nx) == wr(e, aflags(a, un_nf(op, w, rd(e, a, dst, w, nx)->Some_0, a.flags)), dst, w,
            un_v(op, w, rd(e, a, dst, w, nx)->Some_0), nx),
{
    reveal(post_un);
    let p = rd(e, a, dst, w, nx)->Some_0;
    assert(aflags(a, a.flags) == a);
    if op is Bswap {
        assert(un_v(op, w, p) == num(bsw_sec(w, p.sec), full_w(w)));
    }
}

/// The step of a unary op, given its read and write.
#[verifier::spinoff_prover]
pub proof fn lemma_un_exec(c: Ctx, s: MState, op: Unary, w: Width, dst: Opnd, x: u64, rl: Seq<crate::sem::Leak>, t: MState,
    wl: Seq<crate::sem::Leak>)
    requires read_opnd(s, dst, w, s.rip) == Some((x, rl)), un_val(op, w, x, s.flags, dst is Reg) is Some,
        write_opnd(s, dst, w, un_val(op, w, x, s.flags, dst is Reg)->Some_0.0, s.rip) == Some((t, wl)),
    ensures exec_instr(c, Instr::Un { op, w, dst }, s)
        == Some((sflags(t, un_val(op, w, x, s.flags, dst is Reg)->Some_0.1), rl + wl)),
{
}

/// Two runs of a unary op: the read and the facts.
#[verifier::spinoff_prover]
pub proof fn lemma_un2_val(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState, nx: u64, op: Unary, w: Width, dst: Opnd)
    requires rel_ok(e, f, a0, s1), rel_ok(e, f, a0, s2), opnd_ok(e), desc(e, f, a0, s1), desc(e, f, a0, s2), agree(e, f, a0, s1, s2), s1.rip == wrap(f.b + nx),
        s2.rip == wrap(f.b + nx), rd(e, a0, dst, w, nx) is Some, un_defined(op, w, dst),
    ensures ({
        let p = rd(e, a0, dst, w, nx)->Some_0;
        let (x1, x2) = (read_opnd(s1, dst, w, s1.rip)->Some_0.0, read_opnd(s2, dst, w, s2.rip)->Some_0.0);
        &&& read_opnd(s1, dst, w, s1.rip) is Some && read_opnd(s2, dst, w, s2.rip) is Some
        &&& read_opnd(s1, dst, w, s1.rip)->Some_0.1 == read_opnd(s2, dst, w, s2.rip)->Some_0.1
        &&& val_ok(f, p, x1) && val_ok(f, p, x2)
        &&& un2_facts(f, op, w, p, x1, x2, a0.flags, s1.flags, s2.flags)
    }),
{
    lemma_rd1_saf(e, f, a0, s1, dst, w, nx);
    lemma_rd1_saf(e, f, a0, s2, dst, w, nx);
    lemma_rd2_saf(e, f, a0, s1, s2, dst, w, nx);
    let p = rd(e, a0, dst, w, nx)->Some_0;
    let (x1, x2) = (read_opnd(s1, dst, w, s1.rip)->Some_0.0, read_opnd(s2, dst, w, s2.rip)->Some_0.0);
    lemma_desc_fl(e, f, a0, s1);
    lemma_desc_fl(e, f, a0, s2);
    lemma_agree_fl(e, f, a0, s1, s2);
    lemma_un_pure2(f, op, w, p, x1, x2, a0.flags, s1.flags, s2.flags);
}

/// Two runs of a unary op, reads and writes, and what each describes.
#[verifier::spinoff_prover]
pub proof fn lemma_un2_rw(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState, nx: u64, op: Unary, w: Width, dst: Opnd)
    requires rel_ok(e, f, a0, s1), rel_ok(e, f, a0, s2), opnd_ok(e), desc(e, f, a0, s1), desc(e, f, a0, s2), agree(e, f, a0, s1, s2), a0.cmp is None,
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx), post_data(e, Instr::Un { op, w, dst }, nx, a0) is Some,
    ensures
        read_opnd(s1, dst, w, s1.rip) is Some, read_opnd(s2, dst, w, s2.rip) is Some,
        read_opnd(s1, dst, w, s1.rip)->Some_0.1 == read_opnd(s2, dst, w, s2.rip)->Some_0.1,
        un_defined(op, w, dst),
        ({
            let (x1, x2) = (read_opnd(s1, dst, w, s1.rip)->Some_0.0, read_opnd(s2, dst, w, s2.rip)->Some_0.0);
            let (r1, r2) = (un_r(op, w, x1, s1.flags, dst is Reg), un_r(op, w, x2, s2.flags, dst is Reg));
            let (g1, g2) = (un_f(op, w, x1, s1.flags, dst is Reg), un_f(op, w, x2, s2.flags, dst is Reg));
            let a1 = post_data(e, Instr::Un { op, w, dst }, nx, a0)->Some_0;
            &&& un_val(op, w, x1, s1.flags, dst is Reg) is Some && un_val(op, w, x2, s2.flags, dst is Reg) is Some
            &&& write_opnd(s1, dst, w, r1, s1.rip) is Some && write_opnd(s2, dst, w, r2, s2.rip) is Some
            &&& write_opnd(s1, dst, w, r1, s1.rip)->Some_0.1 == write_opnd(s2, dst, w, r2, s2.rip)->Some_0.1
            &&& desc(e, f, a1, sflags(write_opnd(s1, dst, w, r1, s1.rip)->Some_0.0, g1))
            &&& desc(e, f, a1, sflags(write_opnd(s2, dst, w, r2, s2.rip)->Some_0.0, g2))
            &&& agree(e, f, a1, sflags(write_opnd(s1, dst, w, r1, s1.rip)->Some_0.0, g1),
                sflags(write_opnd(s2, dst, w, r2, s2.rip)->Some_0.0, g2))
        }),
{
    lemma_post_un_eq(e, a0, op, w, dst, nx);
    lemma_un2_val(e, f, a0, s1, s2, nx, op, w, dst);
    let p = rd(e, a0, dst, w, nx)->Some_0;
    let (x1, x2) = (read_opnd(s1, dst, w, s1.rip)->Some_0.0, read_opnd(s2, dst, w, s2.rip)->Some_0.0);
    lemma_un_reg(op, w, x1, s1.flags, dst is Reg);
    lemma_un_reg(op, w, x2, s2.flags, dst is Reg);
    let (r1, r2) = (un_r(op, w, x1, s1.flags, true), un_r(op, w, x2, s2.flags, true));
    let (g1, g2) = (un_f(op, w, x1, s1.flags, true), un_f(op, w, x2, s2.flags, true));
    let nf = un_nf(op, w, p, a0.flags);
    lemma_wf2_post(e, f, a0, nf, s1, s2, dst, w, un_v(op, w, p), r1, r2, nx, g1, g2, post_un(e, a0, op, w, dst, nx));
}

/// Two runs of a unary op.
#[verifier::spinoff_prover]
pub proof fn lemma_un2(e: Env, f: Frame, c: Ctx, a0: AbsSt, s1: MState, s2: MState, nx: u64, op: Unary, w: Width, dst: Opnd)
    ensures core2_ok(e, f, c, Instr::Un { op, w, dst }, a0, s1, s2, nx),
{
    hide(read_opnd);
    hide(write_opnd);
    let i = Instr::Un { op, w, dst };
    if opnd_ok(e) && desc(e, f, a0, s1) && rel_ok(e, f, a0, s1) && desc(e, f, a0, s2) && rel_ok(e, f, a0, s2) && agree(e, f, a0, s1, s2) && a0.cmp is None
        && s1.rip == wrap(f.b + nx) && s2.rip == wrap(f.b + nx) && post_data(e, i, nx, a0) is Some && vt_ok(e, a0, i, nx) {
        lemma_un2_rw(e, f, a0, s1, s2, nx, op, w, dst);
        let (x1, rl1) = read_opnd(s1, dst, w, s1.rip)->Some_0;
        let (x2, rl2) = read_opnd(s2, dst, w, s2.rip)->Some_0;
        let (r1, r2) = (un_r(op, w, x1, s1.flags, dst is Reg), un_r(op, w, x2, s2.flags, dst is Reg));
        let (t1, wl1) = write_opnd(s1, dst, w, r1, s1.rip)->Some_0;
        let (t2, wl2) = write_opnd(s2, dst, w, r2, s2.rip)->Some_0;
        lemma_un_exec(c, s1, op, w, dst, x1, rl1, t1, wl1);
        lemma_un_exec(c, s2, op, w, dst, x2, rl2, t2, wl2);
        let (g1, g2) = (un_f(op, w, x1, s1.flags, dst is Reg), un_f(op, w, x2, s2.flags, dst is Reg));
        lemma_write_rip(s1, dst, w, r1, s1.rip);
        lemma_write_rip(s2, dst, w, r2, s2.rip);
        lemma_core2_fin(e, f, c, i, a0, s1, s2, nx, sflags(t1, g1), sflags(t2, g2), rl1 + wl1, rl2 + wl2);
    }
}

} // verus!
