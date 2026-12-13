//! B3d: each instruction's core step, by instruction.
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::judge_post::{post_data, vt_ok};
#[cfg(verus_keep_ghost)]
use crate::sem::{Ctx, MState};
#[cfg(verus_keep_ghost)]
use crate::seed::{read64, wrap};
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_bit::lemma_bit2;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_cc::{lemma_cmov2, lemma_setcc2};
#[cfg(verus_keep_ghost)]
use crate::sound_saf_gen::*;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_imul::lemma_imul2;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_mul::lemma_mul2;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_sh::{lemma_sh1, lemma_sh2};
#[cfg(verus_keep_ghost)]
use crate::sound_saf_shd::{lemma_shd1, lemma_shd2};
#[cfg(verus_keep_ghost)]
use crate::sound_saf_un::lemma_un2;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
use vstd::prelude::*;

verus! {

/// A state agrees with itself.
#[verifier::spinoff_prover]
pub proof fn lemma_agree_refl(e: Env, f: Frame, a: AbsSt, s: MState)
    requires desc(e, f, a, s),
    ensures agree(e, f, a, s, s),
{
    assert forall|k: int| 0 <= k < 16 implies lanes_eq((#[trigger] a.gpr[k]).sec, s.gpr[k], s.gpr[k]) by {
        lemma_lanes_refl(a.gpr[k].sec, s.gpr[k]);
    }
    assert forall|k: int| 0 <= k < 16 implies lanes16_eq(#[trigger] a.xmm[k], s.xmm[k], s.xmm[k]) by {}
    assert forall|j: int| 0 <= j < a.stk.len() implies slot_eq(e, f, #[trigger] a.stk[j], s, s) by {
        if in_reg(e, f, Region::Stack, a.stk[j].0 as int) && in_reg(e, f, Region::Stack, a.stk[j].0 + 7) {
            lemma_lanes_refl(a.stk[j].1.sec, read64(s, addr(f, Region::Stack, a.stk[j].0 as int))->Some_0);
        }
    }
}

/// One run of an instruction of the group.
#[verifier::spinoff_prover]
pub proof fn lemma_core1_saf(e: Env, f: Frame, c: Ctx, i: Instr, a0: AbsSt, s1: MState, nx: u64)
    ensures core1_ok(e, f, c, i, a0, s1, nx),
{
    match i {
        Instr::Sh { op, w, dst, count } => lemma_sh1(e, f, c, a0, s1, nx, op, w, dst, count),
        Instr::Shd { left, w, dst, src, count } => lemma_shd1(e, f, c, a0, s1, nx, left, w, dst, src, count),
        _ => {
            if opnd_ok(e) && grp(i) == Grp::ShArFl && desc(e, f, a0, s1) && a0.cmp is None && s1.rip == wrap(f.b + nx)
                && post_data(e, i, nx, a0) is Some && vt_ok(e, a0, i, nx) {
                lemma_agree_refl(e, f, a0, s1);
                lemma_core2_saf(e, f, c, i, a0, s1, s1, nx);
            }
        },
    }
}

/// Two runs of an instruction of the group.
#[verifier::spinoff_prover]
pub proof fn lemma_core2_saf(e: Env, f: Frame, c: Ctx, i: Instr, a0: AbsSt, s1: MState, s2: MState, nx: u64)
    ensures core2_ok(e, f, c, i, a0, s1, s2, nx),
{
    match i {
        Instr::Sh { op, w, dst, count } => lemma_sh2(e, f, c, a0, s1, s2, nx, op, w, dst, count),
        Instr::Shd { left, w, dst, src, count } => lemma_shd2(e, f, c, a0, s1, s2, nx, left, w, dst, src, count),
        Instr::Un { op, w, dst } => lemma_un2(e, f, c, a0, s1, s2, nx, op, w, dst),
        Instr::MulDiv { op, w, src } => lemma_mul2(e, f, c, a0, s1, s2, nx, op, w, src),
        Instr::Imul { w, dst, src, imm } => lemma_imul2(e, f, c, a0, s1, s2, nx, w, dst, src, imm),
        Instr::Bit { op, w, dst, bit } => lemma_bit2(e, f, c, a0, s1, s2, nx, op, w, dst, bit),
        Instr::Setcc { c: cc, dst } => lemma_setcc2(e, f, c, a0, s1, s2, nx, cc, dst),
        Instr::Cmov { c: cc, w, dst, src } => lemma_cmov2(e, f, c, a0, s1, s2, nx, cc, w, dst, src),
        _ => {},
    }
}

} // verus!
