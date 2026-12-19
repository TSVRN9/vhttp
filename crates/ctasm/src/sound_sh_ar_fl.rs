//! B3d: the shift, arithmetic and flag-reader group's steps are sound (`sound::steps_ok(e, Grp::ShArFl)`): shifts and
//! rotates, SHLD/SHRD, NOT/NEG/INC/DEC/BSWAP, MUL/IMUL, BT*, SETcc and CMOVcc. Each instruction's core lemma
//! (`sound_saf_core`) proves one run's and two runs' steps from the operand layer; this module turns them into
//! `one_ok` and `two_ok`.
#[cfg(verus_keep_ghost)]
use crate::rel::rel_ok;
#[cfg(verus_keep_ghost)]
use crate::sound_rel_acc::lemma_rel_ok_same;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::decode::{encodes, MAX_LEN};
#[cfg(verus_keep_ghost)]
use crate::judge::{code_at, insn_at};
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::judge_post::{post, post_data, vt_ok};
#[cfg(verus_keep_ghost)]
use crate::sem::{decoded, step, MState, StepOut};
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{exec_instr, Leak, Ctx, data_operands};
#[cfg(verus_keep_ghost)]
use crate::doit::doit;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_core::{lemma_core1_saf, lemma_core2_saf};
#[cfg(verus_keep_ghost)]
use crate::judge_fact::fin;
#[cfg(verus_keep_ghost)]
use crate::sound_fact::{lemma_desc_rip, lemma_fin1, lemma_fin2};
#[cfg(verus_keep_ghost)]
use crate::sound_saf_gen::{core2_ok, lemma_agree_adv, lemma_desc_adv, lemma_next_rip, lemma_vt_cmp};
#[cfg(verus_keep_ghost)]
use crate::seed::{user_top, wrap};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::ctx_of;
use vstd::prelude::*;

verus! {

/// The state after the fetch: `rip` moved to the next instruction.
pub open spec fn advanced(s: MState, n: nat) -> MState {
    MState { rip: ((s.rip + n) % 0x1_0000_0000_0000_0000) as u64, gpr: s.gpr, xmm: s.xmm, flags: s.flags, mem: s.mem, wr: s.wr }
}

/// The instruction's `n` bytes at `pc` lie below the user top, so the next offset does not wrap.
pub proof fn lemma_fetch_bound(e: Env, f: Frame, pc: u64, s: MState)
    requires frame_ok(e, f, s), s.rip == wrap(f.b + pc), insn_at(e.img, pc) is Some,
    ensures f.b + pc + insn_at(e.img, pc)->Some_0.1 <= user_top(),
{
    hide(encodes);
    let (wi, wn) = choose|i: Instr, n: nat| 1 <= n <= MAX_LEN && code_at(e.img, pc, n) is Some && #[trigger] encodes(i, pc, code_at(e.img, pc, n)->Some_0);
    let w = (wi, wn);
    assert(1 <= w.1 <= MAX_LEN && code_at(e.img, pc, w.1) is Some && encodes(w.0, pc, code_at(e.img, pc, w.1)->Some_0));
    let (i, n) = insn_at(e.img, pc)->Some_0;
    assert(1 <= n <= MAX_LEN && code_at(e.img, pc, n) is Some && encodes(i, pc, code_at(e.img, pc, n)->Some_0));
    lemma_fetch_code(e, f, pc, n, s);
}

/// A step of a group instruction (no call): the fetch's events, the data operands' if off the DOIT list, the
/// instruction's own.
#[verifier::spinoff_prover]
pub proof fn lemma_step_next(c: Ctx, i: Instr, n: nat, s: MState)
    requires grp(i) == Grp::ShArFl, decoded(s) == Some((i, n)), exec_instr(c, i, advanced(s, n)) is Some,
    ensures step(c, s) == StepOut::Next(exec_instr(c, i, advanced(s, n))->Some_0.0,
        seq![Leak::Pc(s.rip)] + seq![] + (if doit(i) { seq![] } else { seq![Leak::Vt(data_operands(i, advanced(s, n)))] })
        + exec_instr(c, i, advanced(s, n))->Some_0.1),
{
}

/// One run, one step.
#[verifier::spinoff_prover]
pub proof fn lemma_one_saf(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState)
    requires opnd_ok(e),
    ensures one_ok(e, Grp::ShArFl, f, pc, a, s),
{
    if let Some((i, n)) = insn_at(e.img, pc) {
        if let Some(succ) = post(e, i, pc, n, a) {
            if grp(i) == Grp::ShArFl && at_pc(e, f, pc, s) && desc(e, f, a, s) && rel_ok(e, f, a, s) {
                let c = ctx_of(e.img, f.b);
                let next = (pc + n) as u64;
                let a0 = AbsSt { cmp: None, ..a };
                let s1 = advanced(s, n);
                lemma_fetch_bound(e, f, pc, s);
                lemma_next_rip(f, pc, n, s);
                assert(decoded(s) == Some((i, n)));
                assert(post_data(e, i, next, a0) is Some);
                lemma_desc_adv(e, f, a, s, s1);
                lemma_rel_ok_same(e, f, a, a0, s, s1);
                lemma_vt_cmp(e, a, i, next);
                lemma_core1_saf(e, f, c, i, a0, s1, next);
                lemma_step_next(c, i, n, s);
                let t = exec_instr(c, i, s1)->Some_0.0;
                lemma_desc_rip(e, f, a, s, s1);
                lemma_rel_ok_same(e, f, a, a, s, s1);
                lemma_fin1(e, f, c, i, next, a, s1);
                assert(succ == seq![(next, fin(e, i, next, a, post_data(e, i, next, a0)->Some_0))]);
                assert(at_succ(e, f, succ, 0, t));
            }
        }
    }
}

/// Two runs, one step, first half: both runs decode the instruction, the fetch leaves both at the next offset, and the
/// instruction's core lemma relates the results.
#[verifier::spinoff_prover]
proof fn lemma_two_saf_a(e: Env, f: Frame, pc: u64, a: AbsSt, s1: MState, s2: MState, i: Instr, n: nat,
    succ: Seq<(u64, AbsSt)>)
    requires opnd_ok(e), insn_at(e.img, pc) == Some((i, n)), post(e, i, pc, n, a) == Some(succ), grp(i) == Grp::ShArFl,
        at_pc(e, f, pc, s1), at_pc(e, f, pc, s2), desc(e, f, a, s1), desc(e, f, a, s2), rel_ok(e, f, a, s1),
        rel_ok(e, f, a, s2), agree(e, f, a, s1, s2),
    ensures
        decoded(s1) == Some((i, n)), decoded(s2) == Some((i, n)),
        advanced(s1, n).rip == wrap(f.b + ((pc + n) as u64)), advanced(s2, n).rip == wrap(f.b + ((pc + n) as u64)),
        post_data(e, i, (pc + n) as u64, AbsSt { cmp: None, ..a }) is Some,
        crate::judge_post::vt_ok(e, AbsSt { cmp: None, ..a }, i, (pc + n) as u64) == crate::judge_post::vt_ok(e, a, i, (pc + n) as u64),
        desc(e, f, AbsSt { cmp: None, ..a }, advanced(s1, n)), desc(e, f, AbsSt { cmp: None, ..a }, advanced(s2, n)),
        agree(e, f, AbsSt { cmp: None, ..a }, advanced(s1, n), advanced(s2, n)),
        rel_ok(e, f, AbsSt { cmp: None, ..a }, advanced(s1, n)), rel_ok(e, f, AbsSt { cmp: None, ..a }, advanced(s2, n)),
        f.b + pc + n <= user_top(),
        core2_ok(e, f, ctx_of(e.img, f.b), i, AbsSt { cmp: None, ..a }, advanced(s1, n), advanced(s2, n), (pc + n) as u64),
{
    hide(post_data);
    let c = ctx_of(e.img, f.b);
    let next = (pc + n) as u64;
    let a0 = AbsSt { cmp: None, ..a };
    let (u1, u2) = (advanced(s1, n), advanced(s2, n));
    lemma_fetch_bound(e, f, pc, s1);
    lemma_next_rip(f, pc, n, s1);
    lemma_next_rip(f, pc, n, s2);
    assert(decoded(s1) == Some((i, n)));
    assert(decoded(s2) == Some((i, n)));
    assert(post_data(e, i, next, a0) is Some);
    lemma_vt_cmp(e, a, i, next);
    lemma_desc_adv(e, f, a, s1, u1);
    lemma_desc_adv(e, f, a, s2, u2);
    lemma_agree_adv(e, f, a, s1, s2, u1, u2);
    lemma_rel_ok_same(e, f, a, a0, s1, u1);
    lemma_rel_ok_same(e, f, a, a0, s2, u2);
    lemma_core2_saf(e, f, c, i, a0, u1, u2, next);
}

/// Two runs, one step.
#[verifier::spinoff_prover]
pub proof fn lemma_two_saf(e: Env, f: Frame, pc: u64, a: AbsSt, s1: MState, s2: MState)
    requires opnd_ok(e),
    ensures two_ok(e, Grp::ShArFl, f, pc, a, s1, s2),
{
    hide(post_data);
    if let Some((i, n)) = insn_at(e.img, pc) {
        if let Some(succ) = post(e, i, pc, n, a) {
            if grp(i) == Grp::ShArFl && at_pc(e, f, pc, s1) && at_pc(e, f, pc, s2) && desc(e, f, a, s1) && desc(e, f, a, s2)
                && rel_ok(e, f, a, s1) && rel_ok(e, f, a, s2) && agree(e, f, a, s1, s2) {
                let c = ctx_of(e.img, f.b);
                let next = (pc + n) as u64;
                let a0 = AbsSt { cmp: None, ..a };
                let (u1, u2) = (advanced(s1, n), advanced(s2, n));
                lemma_two_saf_a(e, f, pc, a, s1, s2, i, n, succ);
                lemma_step_next(c, i, n, s1);
                lemma_step_next(c, i, n, s2);
                let (t1, l1) = exec_instr(c, i, u1)->Some_0;
                let (t2, l2) = exec_instr(c, i, u2)->Some_0;
                assert(l1 == l2 && s1.rip == s2.rip);
                assert(!doit(i) ==> data_operands(i, u1) == data_operands(i, u2));
                lemma_desc_rip(e, f, a, s1, u1);
                lemma_desc_rip(e, f, a, s2, u2);
                lemma_rel_ok_same(e, f, a, a, s1, u1);
                lemma_rel_ok_same(e, f, a, a, s2, u2);
                lemma_fin1(e, f, c, i, next, a, u1);
                lemma_fin1(e, f, c, i, next, a, u2);
                let a1 = post_data(e, i, next, a0)->Some_0;
                lemma_fin2(e, f, i, next, a, a1, t1, t2);
                assert(succ == seq![(next, fin(e, i, next, a, a1))]);
                assert(at_succ(e, f, succ, 0, t1) && at_succ(e, f, succ, 0, t2) && agree(e, f, succ[0].1, t1, t2));
            }
        }
    }
}

/// B3d's step lemma (frozen signature, `sound::steps_all`).
pub proof fn lemma_step_sh_ar_fl(e: Env)
    requires opnd_ok(e),
    ensures steps_ok(e, Grp::ShArFl),
{
    assert forall|f: Frame, pc: u64, a: AbsSt, s: MState| #[trigger] one_ok(e, Grp::ShArFl, f, pc, a, s) by {
        lemma_one_saf(e, f, pc, a, s);
    }
    assert forall|f: Frame, pc: u64, a: AbsSt, s1: MState, s2: MState| #[trigger] two_ok(e, Grp::ShArFl, f, pc, a, s1, s2) by {
        lemma_two_saf(e, f, pc, a, s1, s2);
    }
}

} // verus!
