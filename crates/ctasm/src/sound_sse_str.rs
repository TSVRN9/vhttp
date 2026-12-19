//! B3e: the steps of SSE and `rep movs` / `rep stos` are sound (`sound::steps_ok(e, Grp::SseStr)`), from the operand
//! layer (`sound::opnd_ok`). `sound_sse_op` and `sound_sse_rep` prove the pair of related runs of each instruction; this
//! module turns them into the `one_ok` and `two_ok` of every pc, state and certificate (one run is the pair `(s, s)`).
#[cfg(verus_keep_ghost)]
use crate::rel::rel_ok;
#[cfg(verus_keep_ghost)]
use crate::doit::doit;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge::insn_at;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{gpr, Env};
#[cfg(verus_keep_ghost)]
use crate::judge_post::{post, post_data, vt_ok, xop_pub};
#[cfg(verus_keep_ghost)]
use crate::seed::wrap;
#[cfg(verus_keep_ghost)]
use crate::sem::{decoded, step, Ctx, MState, StepOut};
#[cfg(verus_keep_ghost)]
use crate::sem_data::{data_operands, xv};
#[cfg(verus_keep_ghost)]
use crate::sem_sse::exec_sse;
#[cfg(verus_keep_ghost)]
use crate::sem_str::exec_str;
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_alu_mov::{lemma_insn_len_alu_mov, lemma_rip_alu_mov, lemma_two_setup_alu_mov, nx_alu_mov, s1_alu_mov};
#[cfg(verus_keep_ghost)]
use crate::sound_sse_op::{lemma_op_all, lemma_xv_pair, pr, pr0, r1, r2};
#[cfg(verus_keep_ghost)]
use crate::sound_sse_rep::{lemma_op_rep, rep_instr, rrs};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::ctx_of;
use vstd::prelude::*;

verus! {

/// The state's exec (`sem::exec_instr` at an SSE or string instruction).
pub open spec fn exec_sse_str(ctx: Ctx, i: Instr, s: MState) -> Option<(MState, Seq<crate::sem::Leak>)> {
    match i {
        Instr::Sse { .. } => exec_sse(ctx, i, s),
        _ => exec_str(ctx, i, s),
    }
}

/// A state agrees with itself.
pub proof fn lemma_agree_refl_sse_str(e: Env, f: Frame, a: AbsSt, s: MState)
    ensures agree(e, f, a, s, s),
{
    assert forall|k: int| 0 <= k < 16 implies lanes_eq((#[trigger] a.gpr[k]).sec, s.gpr[k], s.gpr[k]) by {}
    assert forall|k: int| 0 <= k < 16 implies lanes16_eq(#[trigger] a.xmm[k], s.xmm[k], s.xmm[k]) by {}
    assert forall|j: int| 0 <= j < a.stk.len() implies slot_eq(e, f, #[trigger] a.stk[j], s, s) by {
        let sl = a.stk[j];
        if crate::sound::in_reg(e, f, Region::Stack, sl.0 as int) && crate::sound::in_reg(e, f, Region::Stack, sl.0 + 7) {
            assert(lanes_eq(sl.1.sec, crate::seed::read64(s, addr(f, Region::Stack, sl.0 as int))->Some_0,
                crate::seed::read64(s, addr(f, Region::Stack, sl.0 as int))->Some_0));
        }
    }
}

/// The exec of an SSE or string instruction keeps `rip`.
pub proof fn lemma_exec_rip_sse_str(ctx: Ctx, i: Instr, s: MState)
    requires i is Sse || i is RepMovs || i is RepStos,
    ensures match exec_sse_str(ctx, i, s) { Some((t, _)) => t.rip == s.rip, None => true },
{
}

/// One instruction's pair of related runs, from the lemmas of `sound_sse_op` and `sound_sse_rep`.
#[verifier::spinoff_prover]
pub proof fn lemma_pair_sse_str(e: Env, f: Frame, a1: AbsSt, u1: MState, u2: MState, nx: u64, ctx: Ctx, i: Instr)
    requires pr(e, f, a1, u1, u2, nx), i is Sse || i is RepMovs || i is RepStos, post_data(e, i, nx, a1) is Some,
    ensures ({
        let a2 = post_data(e, i, nx, a1)->Some_0;
        &&& r1(e, f, a2, exec_sse_str(ctx, i, u1)) && r1(e, f, a2, exec_sse_str(ctx, i, u2))
        &&& r2(e, f, a2, exec_sse_str(ctx, i, u1), exec_sse_str(ctx, i, u2))
    }),
{
    match i {
        Instr::Sse { op, ps, dst, src, imm } => lemma_op_all(e, f, a1, u1, u2, nx, ctx, op, ps, dst, src, imm),
        Instr::RepMovs { w } => lemma_op_rep(e, f, a1, u1, u2, nx, ctx, w, true),
        Instr::RepStos { w } => lemma_op_rep(e, f, a1, u1, u2, nx, ctx, w, false),
        _ => {},
    }
}

/// The data operands a non-DOIT instruction leaks are equal in two related runs.
#[verifier::spinoff_prover]
pub proof fn lemma_vt_eq_sse_str(e: Env, f: Frame, a1: AbsSt, u1: MState, u2: MState, nx: u64, i: Instr)
    requires pr0(e, f, a1, u1, u2, nx), i is Sse || i is RepMovs || i is RepStos, vt_ok(e, a1, i, nx), !doit(i),
    ensures data_operands(i, u1) == data_operands(i, u2),
{
    assert(gpr_index(Gpr::Rcx) == 1 && gpr_index(Gpr::Rax) == 0);
    match i {
        Instr::Sse { dst, src, .. } => {
            lemma_xv_pair(e, f, a1, u1, u2, nx, dst);
            lemma_xv_pair(e, f, a1, u1, u2, nx, src);
        },
        Instr::RepMovs { .. } => {
            assert(lanes_eq(a1.gpr[1].sec, u1.gpr[1], u2.gpr[1]));
            lemma_lanes_all(u1.gpr[1], u2.gpr[1]);
        },
        Instr::RepStos { .. } => {
            assert(lanes_eq(a1.gpr[1].sec, u1.gpr[1], u2.gpr[1]) && lanes_eq(a1.gpr[0].sec, u1.gpr[0], u2.gpr[0]));
            lemma_lanes_all(u1.gpr[1], u2.gpr[1]);
            lemma_lanes_all(u1.gpr[0], u2.gpr[0]);
        },
        _ => {},
    }
}

/// The events of a step: `Pc`, no declassify, the data operands unless on the DOIT list, the instruction's.
pub open spec fn ev_sse_str(s: MState, u: MState, i: Instr, ev: Seq<crate::sem::Leak>) -> Seq<crate::sem::Leak> {
    seq![crate::sem::Leak::Pc(s.rip)] + seq![] + (if doit(i) { seq![] } else { seq![crate::sem::Leak::Vt(data_operands(i, u))] }) + ev
}

/// `step` at a group instruction is its exec on `s1_alu_mov`.
pub proof fn lemma_glue_sse_str(e: Env, f: Frame, pc: u64, n: nat, i: Instr, s: MState)
    requires at_pc(e, f, pc, s), insn_at(e.img, pc) == Some((i, n)), grp(i) == Grp::SseStr,
    ensures
        s1_alu_mov(s, n).rip == wrap(f.b + nx_alu_mov(pc, n)),
        step(ctx_of(e.img, e.seed, f.b), s) == match exec_sse_str(ctx_of(e.img, e.seed, f.b), i, s1_alu_mov(s, n)) {
            None => StepOut::Fault,
            Some((t, ev)) => StepOut::Next(t, ev_sse_str(s, s1_alu_mov(s, n), i, ev)),
        },
{
    assert(moved(i, f.b) == i);
    lemma_insn_len_alu_mov(e.img, pc, i, n);
    lemma_rip_alu_mov(f, pc, n, s.rip);
    assert(crate::sem::call_target(i) is None);
}

pub proof fn lemma_one_sse_str(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState)
    ensures one_ok(e, Grp::SseStr, f, pc, a, s),
{
    if let Some((i, n)) = insn_at(e.img, pc) {
        if let Some(succ) = post(e, i, pc, n, a) {
            if grp(i) == Grp::SseStr && at_pc(e, f, pc, s) && desc(e, f, a, s) && rel_ok(e, f, a, s) {
                lemma_glue_sse_str(e, f, pc, n, i, s);
                let nx = nx_alu_mov(pc, n);
                let u = s1_alu_mov(s, n);
                let a1 = AbsSt { cmp: None, ..a };
                lemma_agree_refl_sse_str(e, f, a, s);
                lemma_two_setup_alu_mov(e, f, a, s, s, n);
                let a2 = post_data(e, i, nx, a1)->Some_0;
                crate::sound_fact::lemma_fin_id(e, i, nx, a, a2);
                assert(succ == seq![(nx, a2)]);
                lemma_pair_sse_str(e, f, a1, u, u, nx, ctx_of(e.img, e.seed, f.b), i);
                lemma_exec_rip_sse_str(ctx_of(e.img, e.seed, f.b), i, u);
                let t = exec_sse_str(ctx_of(e.img, e.seed, f.b), i, u)->Some_0.0;
                assert(at_succ(e, f, succ, 0, t));
            }
        }
    }
}

/// The setup of two related runs: `pr` at the exec's states.
pub open spec fn setup_sse_str(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, n: nat, nx: u64, i: Instr) -> bool {
    &&& desc(e, f, a, s1) && desc(e, f, a, s2) && agree(e, f, a, s1, s2) && rel_ok(e, f, a, s1) && rel_ok(e, f, a, s2)
    &&& s1_alu_mov(s1, n).rip == wrap(f.b + nx)
    &&& s1_alu_mov(s2, n).rip == wrap(f.b + nx) && (i is Sse || i is RepMovs || i is RepStos)
    &&& post_data(e, i, nx, AbsSt { cmp: None, ..a }) is Some
}

/// Two related runs of a group instruction: they leak the same.
#[verifier::spinoff_prover]
pub proof fn lemma_core_ev_sse_str(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, n: nat, nx: u64, i: Instr)
    requires setup_sse_str(e, f, a, s1, s2, n, nx, i), vt_ok(e, a, i, nx),
    ensures ({
        let (u1, u2) = (s1_alu_mov(s1, n), s1_alu_mov(s2, n));
        let ctx = ctx_of(e.img, e.seed, f.b);
        &&& exec_sse_str(ctx, i, u1) is Some && exec_sse_str(ctx, i, u2) is Some
        &&& exec_sse_str(ctx, i, u1)->Some_0.1 == exec_sse_str(ctx, i, u2)->Some_0.1
        &&& (!doit(i) ==> data_operands(i, u1) == data_operands(i, u2))
    }),
{
    let (u1, u2) = (s1_alu_mov(s1, n), s1_alu_mov(s2, n));
    let a1 = AbsSt { cmp: None, ..a };
    let ctx = ctx_of(e.img, e.seed, f.b);
    lemma_two_setup_alu_mov(e, f, a, s1, s2, n);
    lemma_pair_sse_str(e, f, a1, u1, u2, nx, ctx, i);
    if !doit(i) {
        lemma_vt_eq_sse_str(e, f, a, u1, u2, nx, i);
    }
}

/// Two related runs of a group instruction land at the successor, related.
#[verifier::spinoff_prover]
pub proof fn lemma_core_at_sse_str(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, n: nat, nx: u64, i: Instr,
    succ: Seq<(u64, AbsSt)>)
    requires setup_sse_str(e, f, a, s1, s2, n, nx, i),
        succ == seq![(nx, post_data(e, i, nx, AbsSt { cmp: None, ..a })->Some_0)],
    ensures ({
        let (u1, u2) = (s1_alu_mov(s1, n), s1_alu_mov(s2, n));
        let ctx = ctx_of(e.img, e.seed, f.b);
        &&& exec_sse_str(ctx, i, u1) is Some && exec_sse_str(ctx, i, u2) is Some
        &&& at_succ(e, f, succ, 0, exec_sse_str(ctx, i, u1)->Some_0.0) && at_succ(e, f, succ, 0, exec_sse_str(ctx, i, u2)->Some_0.0)
        &&& agree(e, f, succ[0].1, exec_sse_str(ctx, i, u1)->Some_0.0, exec_sse_str(ctx, i, u2)->Some_0.0)
    }),
{
    let (u1, u2) = (s1_alu_mov(s1, n), s1_alu_mov(s2, n));
    let a1 = AbsSt { cmp: None, ..a };
    let ctx = ctx_of(e.img, e.seed, f.b);
    lemma_two_setup_alu_mov(e, f, a, s1, s2, n);
    lemma_pair_sse_str(e, f, a1, u1, u2, nx, ctx, i);
    lemma_exec_rip_sse_str(ctx, i, u1);
    lemma_exec_rip_sse_str(ctx, i, u2);
    let (t1, t2) = (exec_sse_str(ctx, i, u1)->Some_0.0, exec_sse_str(ctx, i, u2)->Some_0.0);
    assert(at_succ(e, f, succ, 0, t1) && at_succ(e, f, succ, 0, t2));
}

#[verifier::spinoff_prover]
pub proof fn lemma_two_sse_str(e: Env, f: Frame, pc: u64, a: AbsSt, s1: MState, s2: MState)
    ensures two_ok(e, Grp::SseStr, f, pc, a, s1, s2),
{
    if let Some((i, n)) = insn_at(e.img, pc) {
        if let Some(succ) = post(e, i, pc, n, a) {
            if grp(i) == Grp::SseStr && at_pc(e, f, pc, s1) && at_pc(e, f, pc, s2) && desc(e, f, a, s1) && desc(e, f, a, s2)
                && rel_ok(e, f, a, s1) && rel_ok(e, f, a, s2) && agree(e, f, a, s1, s2) {
                lemma_glue_sse_str(e, f, pc, n, i, s1);
                lemma_glue_sse_str(e, f, pc, n, i, s2);
                let nx = nx_alu_mov(pc, n);
                let a1 = AbsSt { cmp: None, ..a };
                let a2 = post_data(e, i, nx, a1)->Some_0;
                crate::sound_fact::lemma_fin_id(e, i, nx, a, a2);
                assert(succ == seq![(nx, a2)]);
                assert(setup_sse_str(e, f, a, s1, s2, n, nx, i));
                lemma_core_ev_sse_str(e, f, a, s1, s2, n, nx, i);
                lemma_core_at_sse_str(e, f, a, s1, s2, n, nx, i, succ);
                assert(s1.rip == s2.rip);
                let ctx = ctx_of(e.img, e.seed, f.b);
                let (u1, u2) = (s1_alu_mov(s1, n), s1_alu_mov(s2, n));
                let (t1, l1) = exec_sse_str(ctx, i, u1)->Some_0;
                let (t2, l2) = exec_sse_str(ctx, i, u2)->Some_0;
                assert(ev_sse_str(s1, u1, i, l1) == ev_sse_str(s2, u2, i, l2));
                assert(step(ctx, s1) == StepOut::Next(t1, ev_sse_str(s1, u1, i, l1)));
                assert(step(ctx, s2) == StepOut::Next(t2, ev_sse_str(s2, u2, i, l2)));
                assert(at_succ(e, f, succ, 0, t1) && at_succ(e, f, succ, 0, t2) && agree(e, f, succ[0].1, t1, t2));
            }
        }
    }
}

/// B3e: the steps of SSE and `rep movs` / `rep stos` are sound.
pub proof fn lemma_step_sse_str(e: Env)
    requires opnd_ok(e),
    ensures steps_ok(e, Grp::SseStr),
{
    assert forall|f: Frame, pc: u64, a: AbsSt, s: MState| #[trigger] one_ok(e, Grp::SseStr, f, pc, a, s) by {
        lemma_one_sse_str(e, f, pc, a, s);
    }
    assert forall|f: Frame, pc: u64, a: AbsSt, s1: MState, s2: MState| #[trigger] two_ok(e, Grp::SseStr, f, pc, a, s1, s2) by {
        lemma_two_sse_str(e, f, pc, a, s1, s2);
    }
}

} // verus!
