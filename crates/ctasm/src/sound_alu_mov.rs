//! B3b: the steps of ALU, MOV, MOVZX/MOVSX, LEA and XCHG are sound (`sound::steps_ok(e, Grp::AluMov)`), from the
//! operand layer (`sound::opnd_ok`). Each instruction has a one-run kernel (`k1_*`: the exec step lands in a state the
//! successor describes) and a two-run kernel (`k2_*`: both runs leak the same and land related); `lemma_step_alu_mov`
//! turns them into the `one_ok` and `two_ok` of every pc, state and certificate.
#[cfg(verus_keep_ghost)]
use crate::decode::MAX_LEN;
#[cfg(verus_keep_ghost)]
use crate::doit::doit;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge::insn_at;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{abs_ea, gpr, nvw, rd, wr, Env};
#[cfg(verus_keep_ghost)]
use crate::judge_post::{alu_abs, alu_fl, alu_res, fact, len_add, post, post_alu, post_data, sext, simm, vt_ok};
#[cfg(verus_keep_ghost)]
use crate::elf::byte_of;
#[cfg(verus_keep_ghost)]
use crate::seed::{in_image, pow256, wrap};
#[cfg(verus_keep_ghost)]
use crate::sem::{call_target, decoded, step, Leak, MState, StepOut};
#[cfg(verus_keep_ghost)]
use crate::sem_alu::{alu_exec, alu_flags, alu_val, with_flags};
#[cfg(verus_keep_ghost)]
use crate::sem_core::{flags_sub, read_opnd, sx, wmod, wrap as cwrap, write_opnd};
#[cfg(verus_keep_ghost)]
use crate::sem_data::data_operands;
#[cfg(verus_keep_ghost)]
use crate::sem_mov::mov_exec;
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_alu_mov_dec::lemma_movx_src_alu_mov;
#[cfg(verus_keep_ghost)]
use crate::judge_fact::fin;
#[cfg(verus_keep_ghost)]
use crate::sound_fact::{lemma_desc_rip, lemma_fin1, lemma_fin2};
#[cfg(verus_keep_ghost)]
use crate::sound_alu_mov_val::*;
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::lemma_wmod_pow;
#[cfg(verus_keep_ghost)]
use crate::sound_val::{lemma_cwrap, lemma_ff, lemma_win_in};
#[cfg(verus_keep_ghost)]
use crate::sound_saf_gen::lemma_lanes_refl;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::ctx_of;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_add_mod_noop, lemma_mod_add_multiples_vanish, lemma_small_mod};
#[cfg(verus_keep_ghost)]
use crate::rel::rel_ok;
use vstd::prelude::*;

verus! {

// ---- the step, as the group sees it ----

/// The state `step` hands the exec: `s` with `rip` moved on by `n`.
pub open spec fn s1_alu_mov(s: MState, n: nat) -> MState {
    MState { rip: ((s.rip + n) % 0x1_0000_0000_0000_0000) as u64, gpr: s.gpr, xmm: s.xmm, flags: s.flags, mem: s.mem, wr: s.wr }
}

pub open spec fn exec_alu_mov(i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    match i {
        Instr::Alu { .. } => alu_exec(i, s),
        _ => mov_exec(i, s),
    }
}

/// The events of a step: `Pc`, no declassify, the data operands unless on the DOIT list, the instruction's.
pub open spec fn ev_alu_mov(s: MState, s1: MState, i: Instr, ev: Seq<Leak>) -> Seq<Leak> {
    seq![Leak::Pc(s.rip)] + seq![] + (if doit(i) { seq![] } else { seq![Leak::Vt(data_operands(i, s1))] }) + ev
}

/// The image offset after the instruction.
pub open spec fn nx_alu_mov(pc: u64, n: nat) -> u64 { (pc + n) as u64 }

/// The instruction's length is at most 15 and it does not run past the address space.
pub proof fn lemma_insn_len_alu_mov(img: crate::elf::Image, pc: u64, i: Instr, n: nat)
    requires insn_at(img, pc) == Some((i, n)),
    ensures 1 <= n <= MAX_LEN, pc + n <= u64::MAX,
{
    let (wi, wn) = choose|i: Instr, n: nat| 1 <= n <= MAX_LEN && crate::judge::code_at(img, pc, n) is Some
        && #[trigger] crate::decode::encodes(i, pc, crate::judge::code_at(img, pc, n)->Some_0);
    let w = (wi, wn);
    assert(1 <= w.1 <= MAX_LEN && crate::judge::code_at(img, pc, w.1) is Some
        && crate::decode::encodes(w.0, pc, crate::judge::code_at(img, pc, w.1)->Some_0));
    assert(1 <= n <= MAX_LEN && crate::judge::code_at(img, pc, n) is Some
        && crate::decode::encodes(i, pc, crate::judge::code_at(img, pc, n)->Some_0));
    assert(crate::judge::code_at(img, pc, n)->Some_0.len() == n);
}

pub proof fn lemma_rip_alu_mov(f: Frame, pc: u64, n: nat, rip: u64)
    requires rip == wrap(f.b + pc), n <= MAX_LEN, pc + n <= u64::MAX,
    ensures ((rip + n) % 0x1_0000_0000_0000_0000) as u64 == wrap(f.b + nx_alu_mov(pc, n)),
{
    let m = 0x1_0000_0000_0000_0000int;
    lemma_add_mod_noop((f.b + pc) as int, n as int, m);
    lemma_add_mod_noop(f.b as int, (pc + n) as int, m);
    assert(n < m);
    lemma_small_mod(n, m as nat);
    lemma_small_mod(f.b as nat, m as nat);
    assert(rip as int == (f.b + pc) % m);
    assert(nx_alu_mov(pc, n) as int == pc + n);
    lemma_small_mod((pc + n) as nat, m as nat);
}

/// `step` at a group instruction is its exec on `s1_alu_mov`.
pub proof fn lemma_step_alu_mov_glue(e: Env, f: Frame, pc: u64, n: nat, i: Instr, s: MState)
    requires at_pc(e, f, pc, s), insn_at(e.img, pc) == Some((i, n)), grp(i) == Grp::AluMov,
    ensures
        s1_alu_mov(s, n).rip == wrap(f.b + nx_alu_mov(pc, n)),
        1 <= n <= MAX_LEN,
        step(ctx_of(e.img, e.seed, f.b), s) == match exec_alu_mov(i, s1_alu_mov(s, n)) {
            None => StepOut::Fault,
            Some((t, ev)) => StepOut::Next(t, ev_alu_mov(s, s1_alu_mov(s, n), i, ev)),
        },
{
    assert(moved(i, f.b) == i);
    lemma_insn_len_alu_mov(e.img, pc, i, n);
    lemma_rip_alu_mov(f, pc, n, s.rip);
    assert(call_target(i) is None);
}

// ---- operand helpers ----

/// A narrow read is below its modulus.
pub proof fn lemma_rd_lt_alu_mov(e: Env, f: Frame, a: AbsSt, o: Opnd, w: Width, nx: u64, v: AbsVal, x: u64)
    requires rd(e, a, o, w, nx) == Some(v), val_ok(f, v, x),
    ensures (x as nat) < wmod(w), v.kind is Num || w == Width::W8,
{
    if w != Width::W8 {
        assert(w != Width::W16);
        lemma_wmod_pow(w);
        match o {
            Opnd::Mem(m) => {
                let t = crate::judge_mem::acc(e, a, m, nx, width_bytes(w), false);
                assert(t is Some);
            },
            _ => {},
        }
    }
}

// ---- states that differ in rip, flags or the cmp record ----

/// `desc` follows a state whose registers, memory and slots are the same, if its flags and cmp record fit.
pub proof fn lemma_desc_xfer_alu_mov(e: Env, f: Frame, a: AbsSt, a1: AbsSt, s: MState, s1: MState)
    requires
        desc(e, f, a, s), wf(a1), a1.gpr == a.gpr, a1.stk == a.stk, a1.lens == a.lens, s1.gpr == s.gpr, s1.xmm == s.xmm, s1.mem == s.mem,
        s1.wr == s.wr,
        forall|k: int| 0 <= k < 6 ==> flag_ok(#[trigger] a1.flags[k], flag_at(s1.flags, k)), cmp_ok(e, f, a1.cmp, s1),
    ensures desc(e, f, a1, s1),
{
    assert(frame_ok(e, f, s1));
    assert forall|j: int| 0 <= j < a1.stk.len() implies slot_ok(e, f, #[trigger] a1.stk[j], s1) by {
        assert(slot_ok(e, f, a.stk[j], s));
    }
}

/// `agree` follows likewise.
pub proof fn lemma_agree_xfer_alu_mov(e: Env, f: Frame, a: AbsSt, a1: AbsSt, s1: MState, s2: MState, t1: MState, t2: MState)
    requires
        agree(e, f, a, s1, s2), a1.gpr == a.gpr, a1.xmm == a.xmm, a1.mem == a.mem, a1.stk == a.stk,
        t1.gpr == s1.gpr, t1.xmm == s1.xmm, t1.mem == s1.mem, t2.gpr == s2.gpr, t2.xmm == s2.xmm, t2.mem == s2.mem,
        forall|k: int| 0 <= k < 6 ==> (#[trigger] a1.flags[k]) is Pub ==> flag_at(t1.flags, k) == flag_at(t2.flags, k),
    ensures agree(e, f, a1, t1, t2),
{
    assert forall|k: int| 0 <= k < 16 implies lanes_eq((#[trigger] a1.gpr[k]).sec, t1.gpr[k], t2.gpr[k]) by {
        assert(lanes_eq(a.gpr[k].sec, s1.gpr[k], s2.gpr[k]));
    }
    assert forall|k: int| 0 <= k < 16 implies lanes16_eq(#[trigger] a1.xmm[k], t1.xmm[k], t2.xmm[k]) by {
        assert(lanes16_eq(a.xmm[k], s1.xmm[k], s2.xmm[k]));
    }
    assert forall|r: Region, o: int| #[trigger] pub_at(a1, r, o) && in_reg(e, f, r, o)
        implies t1.mem[addr(f, r, o)] == t2.mem[addr(f, r, o)] by {
        assert(pub_at(a, r, o));
        assert(s1.mem[addr(f, r, o)] == s2.mem[addr(f, r, o)]);
    }
    assert forall|j: int| 0 <= j < a1.stk.len() implies slot_eq(e, f, #[trigger] a1.stk[j], t1, t2) by {
        assert(slot_eq(e, f, a.stk[j], s1, s2));
    }
    assert forall|x: u64| #[trigger] crate::seed::in_image_ro(e.img, f.b, x) implies t1.mem[x] == t2.mem[x] by {
        assert(s1.mem[x] == s2.mem[x]);
    }
}

/// A write leaves the flags' origin.
pub proof fn lemma_wr_cmp_alu_mov(e: Env, a: AbsSt, o: Opnd, w: Width, v: AbsVal, nx: u64)
    requires wr(e, a, o, w, v, nx) is Some,
    ensures wr(e, a, o, w, v, nx)->Some_0.cmp == a.cmp,
{
    reveal(crate::judge_mem::store);
}

// ---- reads and writes, one run and two ----

/// A read `rd` allows: both runs read, the values are described, equal public lanes, equal leaks.
pub proof fn lemma_rd12_alu_mov(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, o: Opnd, w: Width, nx: u64, v: AbsVal)
    requires
        o is Mem ==> rel_ok(e, f, a, s1) && rel_ok(e, f, a, s2),
        opnd_ok(e), desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), rd(e, a, o, w, nx) == Some(v),
    ensures
        read_opnd(s1, o, w, wrap(f.b + nx)) is Some, read_opnd(s2, o, w, wrap(f.b + nx)) is Some,
        ({
            let (x1, l1) = read_opnd(s1, o, w, wrap(f.b + nx))->Some_0;
            let (x2, l2) = read_opnd(s2, o, w, wrap(f.b + nx))->Some_0;
            &&& val_ok(f, v, x1) && val_ok(f, v, x2) && lanes_eq(v.sec, x1, x2) && l1 == l2
            &&& (x1 as nat) < wmod(w) && (x2 as nat) < wmod(w)
        }),
{
    assert(rd1(e, f, a, s1, o, w, nx));
    assert(rd1(e, f, a, s2, o, w, nx));
    assert(rd2(e, f, a, s1, s2, o, w, nx));
    let (x1, l1) = read_opnd(s1, o, w, wrap(f.b + nx))->Some_0;
    let (x2, l2) = read_opnd(s2, o, w, wrap(f.b + nx))->Some_0;
    lemma_rd_lt_alu_mov(e, f, a, o, w, nx, v, x1);
    lemma_rd_lt_alu_mov(e, f, a, o, w, nx, v, x2);
}

pub proof fn lemma_rd11_alu_mov(e: Env, f: Frame, a: AbsSt, s: MState, o: Opnd, w: Width, nx: u64, v: AbsVal)
    requires o is Mem ==> rel_ok(e, f, a, s), opnd_ok(e), desc(e, f, a, s), rd(e, a, o, w, nx) == Some(v),
    ensures
        read_opnd(s, o, w, wrap(f.b + nx)) is Some,
        ({
            let (x, l) = read_opnd(s, o, w, wrap(f.b + nx))->Some_0;
            &&& val_ok(f, v, x) && (x as nat) < wmod(w)
        }),
{
    assert(rd1(e, f, a, s, o, w, nx));
    let (x, l) = read_opnd(s, o, w, wrap(f.b + nx))->Some_0;
    lemma_rd_lt_alu_mov(e, f, a, o, w, nx, v, x);
}

/// A write `wr` allows (the flags' origin clear): both runs write and stay described, related, with equal leaks.
pub proof fn lemma_wr12_alu_mov(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, o: Opnd, w: Width, v: AbsVal, x1: u64, x2: u64,
    nx: u64)
    requires
        o is Mem ==> rel_ok(e, f, a, s1) && rel_ok(e, f, a, s2),
        opnd_ok(e), desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), a.cmp is None, val_ok(f, v, x1),
        val_ok(f, v, x2), lanes_eq(v.sec, x1, x2), wr(e, a, o, w, v, nx) is Some,
    ensures
        write_opnd(s1, o, w, x1, wrap(f.b + nx)) is Some, write_opnd(s2, o, w, x2, wrap(f.b + nx)) is Some,
        ({
            let a2 = wr(e, a, o, w, v, nx)->Some_0;
            let (t1, l1) = write_opnd(s1, o, w, x1, wrap(f.b + nx))->Some_0;
            let (t2, l2) = write_opnd(s2, o, w, x2, wrap(f.b + nx))->Some_0;
            &&& desc(e, f, a2, t1) && desc(e, f, a2, t2) && agree(e, f, a2, t1, t2) && l1 == l2
            &&& t1.rip == s1.rip && t2.rip == s2.rip && a2.cmp is None
        }),
{
    assert(wr1(e, f, a, s1, o, w, v, x1, nx));
    assert(wr1(e, f, a, s2, o, w, v, x2, nx));
    assert(wr2(e, f, a, s1, s2, o, w, v, x1, x2, nx));
    lemma_wr_cmp_alu_mov(e, a, o, w, v, nx);
}

pub proof fn lemma_wr11_alu_mov(e: Env, f: Frame, a: AbsSt, s: MState, o: Opnd, w: Width, v: AbsVal, x: u64, nx: u64)
    requires o is Mem ==> rel_ok(e, f, a, s), opnd_ok(e), desc(e, f, a, s), a.cmp is None, val_ok(f, v, x), wr(e, a, o, w, v, nx) is Some,
    ensures
        write_opnd(s, o, w, x, wrap(f.b + nx)) is Some,
        ({
            let a2 = wr(e, a, o, w, v, nx)->Some_0;
            let (t, l) = write_opnd(s, o, w, x, wrap(f.b + nx))->Some_0;
            &&& desc(e, f, a2, t) && t.rip == s.rip && a2.cmp is None
        }),
{
    assert(wr1(e, f, a, s, o, w, v, x, nx));
    lemma_wr_cmp_alu_mov(e, a, o, w, v, nx);
}

// ---- the kernels ----

/// One run: the group's exec lands in a state `post_data`'s result describes.
pub open spec fn k1_post_alu_mov(e: Env, f: Frame, i: Instr, nx: u64, a: AbsSt, s: MState) -> bool {
    match (post_data(e, i, nx, a), exec_alu_mov(i, s)) {
        (Some(a2), Some((t, _))) => desc(e, f, a2, t) && t.rip == s.rip,
        _ => false,
    }
}

/// Two runs: both exec and leak the same, land described and related.
pub open spec fn k2_post_alu_mov(e: Env, f: Frame, i: Instr, nx: u64, a: AbsSt, s1: MState, s2: MState) -> bool {
    match (post_data(e, i, nx, a), exec_alu_mov(i, s1), exec_alu_mov(i, s2)) {
        (Some(a2), Some((t1, l1)), Some((t2, l2))) => l1 == l2 && desc(e, f, a2, t1) && desc(e, f, a2, t2) && agree(e, f, a2, t1, t2)
            && t1.rip == s1.rip && t2.rip == s2.rip,
        _ => false,
    }
}

pub proof fn k1_mov_alu_mov(e: Env, f: Frame, a: AbsSt, s: MState, w: Width, dst: Opnd, src: Opnd, nx: u64)
    requires
        rel_ok(e, f, a, s),
        opnd_ok(e), desc(e, f, a, s), a.cmp is None, s.rip == wrap(f.b + nx),
        post_data(e, Instr::Mov { w, dst, src }, nx, a) is Some,
    ensures k1_post_alu_mov(e, f, Instr::Mov { w, dst, src }, nx, a, s),
{
    let v = rd(e, a, src, w, nx)->Some_0;
    lemma_rd11_alu_mov(e, f, a, s, src, w, nx, v);
    let (x, _) = read_opnd(s, src, w, wrap(f.b + nx))->Some_0;
    lemma_simm_alu_mov(f, w, src, v, x);
    lemma_wr11_alu_mov(e, f, a, s, dst, w, simm(w, src, v), x, nx);
}

/// `simm` describes what a `mov` writes: a negative 64-bit immediate `i` reads as `i + 2^64`, whose representative
/// in the window `[i, i]` is `i` (§15.2 N2); its lanes are the immediate's, public.
pub proof fn lemma_simm_alu_mov(f: Frame, w: Width, src: Opnd, v: AbsVal, x: u64)
    requires val_ok(f, v, x), src matches Opnd::Imm(i) ==> x == (i as int % wmod(w) as int) as u64,
    ensures val_ok(f, simm(w, src, v), x), simm(w, src, v) == v || simm(w, src, v).sec == 0,
{
    if let Opnd::Imm(i) = src {
        if w == Width::W8 && i < 0 {
            lemma_mod_add_multiples_vanish(i as int, 0x1_0000_0000_0000_0000int);
            lemma_small_mod((i + 0x1_0000_0000_0000_0000int) as nat, 0x1_0000_0000_0000_0000nat);
            lemma_win_in(f, simm(w, src, v), x, i as int);
        }
    }
}

pub proof fn k2_mov_alu_mov(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, w: Width, dst: Opnd, src: Opnd, nx: u64)
    requires
        rel_ok(e, f, a, s1), rel_ok(e, f, a, s2),
        opnd_ok(e), desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), a.cmp is None,
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx), post_data(e, Instr::Mov { w, dst, src }, nx, a) is Some,
    ensures k2_post_alu_mov(e, f, Instr::Mov { w, dst, src }, nx, a, s1, s2),
{
    let v = rd(e, a, src, w, nx)->Some_0;
    lemma_rd12_alu_mov(e, f, a, s1, s2, src, w, nx, v);
    let (x1, _) = read_opnd(s1, src, w, wrap(f.b + nx))->Some_0;
    let (x2, _) = read_opnd(s2, src, w, wrap(f.b + nx))->Some_0;
    lemma_simm_alu_mov(f, w, src, v, x1);
    lemma_simm_alu_mov(f, w, src, v, x2);
    if simm(w, src, v) != v {
        lemma_lanes_refl(0u8, x1);
    }
    lemma_wr12_alu_mov(e, f, a, s1, s2, dst, w, simm(w, src, v), x1, x2, nx);
}

pub proof fn k1_lea_alu_mov(e: Env, f: Frame, a: AbsSt, s: MState, w: Width, dst: Gpr, m: Mem, nx: u64)
    requires
        opnd_ok(e), desc(e, f, a, s), a.cmp is None, s.rip == wrap(f.b + nx),
        post_data(e, Instr::Lea { w, dst, m }, nx, a) is Some,
    ensures k1_post_alu_mov(e, f, Instr::Lea { w, dst, m }, nx, a, s),
{
    assert(ea1(e, f, a, s, m, nx));
    lemma_wr11_alu_mov(e, f, a, s, Opnd::Reg(dst), w, abs_ea(a, m, nx), crate::sem_core::ea(s, m, wrap(f.b + nx)), nx);
}

pub proof fn k2_lea_alu_mov(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, w: Width, dst: Gpr, m: Mem, nx: u64)
    requires
        opnd_ok(e), desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), a.cmp is None,
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx), post_data(e, Instr::Lea { w, dst, m }, nx, a) is Some,
    ensures k2_post_alu_mov(e, f, Instr::Lea { w, dst, m }, nx, a, s1, s2),
{
    assert(ea1(e, f, a, s1, m, nx));
    assert(ea1(e, f, a, s2, m, nx));
    assert(ea2(e, f, a, s1, s2, m, nx));
    lemma_wr12_alu_mov(e, f, a, s1, s2, Opnd::Reg(dst), w, abs_ea(a, m, nx), crate::sem_core::ea(s1, m, wrap(f.b + nx)),
        crate::sem_core::ea(s2, m, wrap(f.b + nx)), nx);
}

pub proof fn k1_xchg_alu_mov(e: Env, f: Frame, a: AbsSt, s: MState, w: Width, x: Opnd, b: Gpr, nx: u64)
    requires
        rel_ok(e, f, a, s),
        opnd_ok(e), desc(e, f, a, s), a.cmp is None, s.rip == wrap(f.b + nx),
        post_data(e, Instr::Xchg { w, a: x, b }, nx, a) is Some,
    ensures k1_post_alu_mov(e, f, Instr::Xchg { w, a: x, b }, nx, a, s),
{
    let vx = rd(e, a, x, w, nx)->Some_0;
    let vb = rd(e, a, Opnd::Reg(b), w, nx)->Some_0;
    lemma_rd11_alu_mov(e, f, a, s, x, w, nx, vx);
    lemma_rd11_alu_mov(e, f, a, s, Opnd::Reg(b), w, nx, vb);
    let (xa, _) = read_opnd(s, x, w, wrap(f.b + nx))->Some_0;
    let (xb, _) = read_opnd(s, Opnd::Reg(b), w, wrap(f.b + nx))->Some_0;
    let a1 = wr(e, a, x, w, vb, nx)->Some_0;
    lemma_wr11_alu_mov(e, f, a, s, x, w, vb, xb, nx);
    let (t1, _) = write_opnd(s, x, w, xb, wrap(f.b + nx))->Some_0;
    lemma_wr11_alu_mov(e, f, a1, t1, Opnd::Reg(b), w, vx, xa, nx);
    let (t2, _) = write_opnd(t1, Opnd::Reg(b), w, xa, wrap(f.b + nx))->Some_0;
}

pub proof fn k2_xchg_alu_mov(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, w: Width, x: Opnd, b: Gpr, nx: u64)
    requires
        rel_ok(e, f, a, s1), rel_ok(e, f, a, s2),
        opnd_ok(e), desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), a.cmp is None,
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx), post_data(e, Instr::Xchg { w, a: x, b }, nx, a) is Some,
    ensures k2_post_alu_mov(e, f, Instr::Xchg { w, a: x, b }, nx, a, s1, s2),
{
    let i = Instr::Xchg { w, a: x, b };
    let vx = rd(e, a, x, w, nx)->Some_0;
    let vb = rd(e, a, Opnd::Reg(b), w, nx)->Some_0;
    lemma_rd12_alu_mov(e, f, a, s1, s2, x, w, nx, vx);
    lemma_rd12_alu_mov(e, f, a, s1, s2, Opnd::Reg(b), w, nx, vb);
    let (xa1, _) = read_opnd(s1, x, w, wrap(f.b + nx))->Some_0;
    let (xa2, _) = read_opnd(s2, x, w, wrap(f.b + nx))->Some_0;
    let (xb1, _) = read_opnd(s1, Opnd::Reg(b), w, wrap(f.b + nx))->Some_0;
    let (xb2, _) = read_opnd(s2, Opnd::Reg(b), w, wrap(f.b + nx))->Some_0;
    let a1 = wr(e, a, x, w, vb, nx)->Some_0;
    lemma_wr12_alu_mov(e, f, a, s1, s2, x, w, vb, xb1, xb2, nx);
    let (t1, _) = write_opnd(s1, x, w, xb1, wrap(f.b + nx))->Some_0;
    let (t2, _) = write_opnd(s2, x, w, xb2, wrap(f.b + nx))->Some_0;
    lemma_wr12_alu_mov(e, f, a1, t1, t2, Opnd::Reg(b), w, vx, xa1, xa2, nx);
}

pub proof fn k1_movx_alu_mov(e: Env, f: Frame, a: AbsSt, s: MState, signed: bool, w: Width, src_w: Width, dst: Gpr, src: Opnd, nx: u64)
    requires
        rel_ok(e, f, a, s),
        opnd_ok(e), desc(e, f, a, s), a.cmp is None, s.rip == wrap(f.b + nx), signed ==> narrow_alu_mov(src_w),
        post_data(e, Instr::Movx { signed, w, src_w, dst, src }, nx, a) is Some,
    ensures k1_post_alu_mov(e, f, Instr::Movx { signed, w, src_w, dst, src }, nx, a, s),
{
    let v = rd(e, a, src, src_w, nx)->Some_0;
    lemma_rd11_alu_mov(e, f, a, s, src, src_w, nx, v);
    let (x, _) = read_opnd(s, src, src_w, wrap(f.b + nx))->Some_0;
    lemma_rd_lt_alu_mov(e, f, a, src, src_w, nx, v, x);
    if signed {
        lemma_sext_val_alu_mov(f, src_w, v, x);
        lemma_cwrap(sx(src_w, x as nat));
        lemma_wr11_alu_mov(e, f, a, s, Opnd::Reg(dst), w, sext(src_w, v), wrap(sx(src_w, x as nat)), nx);
    } else {
        lemma_wr11_alu_mov(e, f, a, s, Opnd::Reg(dst), w, v, x, nx);
    }
}

pub proof fn k2_movx_alu_mov(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, signed: bool, w: Width, src_w: Width, dst: Gpr,
    src: Opnd, nx: u64)
    requires
        rel_ok(e, f, a, s1), rel_ok(e, f, a, s2),
        opnd_ok(e), desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), a.cmp is None,
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx), signed ==> narrow_alu_mov(src_w),
        post_data(e, Instr::Movx { signed, w, src_w, dst, src }, nx, a) is Some,
    ensures k2_post_alu_mov(e, f, Instr::Movx { signed, w, src_w, dst, src }, nx, a, s1, s2),
{
    let v = rd(e, a, src, src_w, nx)->Some_0;
    lemma_rd12_alu_mov(e, f, a, s1, s2, src, src_w, nx, v);
    let (x1, _) = read_opnd(s1, src, src_w, wrap(f.b + nx))->Some_0;
    let (x2, _) = read_opnd(s2, src, src_w, wrap(f.b + nx))->Some_0;
    lemma_rd_lt_alu_mov(e, f, a, src, src_w, nx, v, x1);
    if signed {
        lemma_sext_val_alu_mov(f, src_w, v, x1);
        lemma_sext_val_alu_mov(f, src_w, v, x2);
        lemma_sext_lanes_alu_mov(src_w, v, x1, x2);
        lemma_cwrap(sx(src_w, x1 as nat));
        lemma_cwrap(sx(src_w, x2 as nat));
        lemma_wr12_alu_mov(e, f, a, s1, s2, Opnd::Reg(dst), w, sext(src_w, v), wrap(sx(src_w, x1 as nat)),
            wrap(sx(src_w, x2 as nat)), nx);
    } else {
        lemma_wr12_alu_mov(e, f, a, s1, s2, Opnd::Reg(dst), w, v, x1, x2, nx);
    }
}

// ---- ALU ----

/// A write commutes with a change of flags.
pub proof fn lemma_write_flags_alu_mov(s: MState, f: crate::sem::Flags, o: Opnd, w: Width, v: u64, nx: u64)
    ensures
        match write_opnd(s, o, w, v, nx) {
            Some((t, l)) => write_opnd(with_flags(s, f), o, w, v, nx) == Some((with_flags(t, f), l)),
            None => write_opnd(with_flags(s, f), o, w, v, nx) is None,
        },
{
    let s2 = with_flags(s, f);
    match o {
        Opnd::Mem(m) => {
            assert(crate::sem_core::ea(s2, m, nx) == crate::sem_core::ea(s, m, nx));
        },
        _ => {},
    }
}

/// `cmp` sets CF to `x < y` and ZF to `x == y`.
#[verifier::spinoff_prover]
pub proof fn lemma_flags_cmp_alu_mov(w: Width, x: u64, y: u64)
    requires w != Width::W16, (x as nat) < wmod(w), (y as nat) < wmod(w),
    ensures flags_sub(w, x, y, false).cf == Some((x as int) < (y as int)), flags_sub(w, x, y, false).zf == Some(x == y),
{
    lemma_wmod_pow(w);
    lemma_small_mod(x as nat, wmod(w));
    lemma_small_mod(y as nat, wmod(w));
    let m = wmod(w) as int;
    if x >= y {
        lemma_small_mod((x - y) as nat, wmod(w));
    } else {
        lemma_small_mod((x + m - y) as nat, wmod(w));
        lemma_mod_add_multiples_vanish(x as int - y as int, m);
    }
}

/// `cmp r, r/imm` and `test r, r` leave the flags their record says.
#[verifier::spinoff_prover]
pub proof fn lemma_cmp_ok_alu_mov(e: Env, f: Frame, op: Alu, w: Width, dst: Opnd, src: Opnd, s: MState, nx: u64, x: u64, y: u64)
    requires
        w != Width::W16, op is Cmp || op is Test, (x as nat) < wmod(w), (y as nat) < wmod(w),
        read_opnd(s, dst, w, nx) matches Some((v, _)) && v == x, read_opnd(s, src, w, nx) matches Some((v, _)) && v == y,
    ensures cmp_ok(e, f, fact(op, w, dst, src), with_flags(s, alu_flags(op, w, x, y, false, alu_val(op, w, x, y, false)))),
{
    lemma_wmod_pow(w);
    lemma_small_mod(x as nat, wmod(w));
    lemma_small_mod(y as nat, wmod(w));
    let m = wmod(w) as int;
    if op is Cmp {
        lemma_flags_cmp_alu_mov(w, x, y);
        match (dst, src) {
            (Opnd::Reg(a), Opnd::Reg(b)) => {
                assert(x as int == s.gpr[gpr_index(a) as int] as int % m);
                assert(y as int == s.gpr[gpr_index(b) as int] as int % m);
            },
            (Opnd::Reg(a), Opnd::Imm(k)) => {
                assert(x as int == s.gpr[gpr_index(a) as int] as int % m);
                assert(y as int == k as int % m);
            },
            _ => {},
        }
    } else {
        match (dst, src) {
            (Opnd::Reg(a), Opnd::Reg(b)) => if a == b {
                assert(x == y);
                assert(x & x == x) by (bit_vector);
                assert(x as int == s.gpr[gpr_index(a) as int] as int % m);
                lemma_small_mod((x & x) as nat, wmod(w));
            },
            _ => {},
        }
    }
}

/// The abstract state after the flags an ALU op sets (`post_alu`'s `a1`).
pub open spec fn alu_a1(a: AbsSt, op: Alu, w: Width, dst: Opnd, src: Opnd, p: AbsVal, q: AbsVal, csec: bool, same: bool) -> AbsSt {
    AbsSt {
        flags: alu_fl(op, w, p, q, csec, same, alu_abs(op, w, p, q, csec, same)), cmp: fact(op, w, dst, src), ..a
    }
}

/// The state with the flags an ALU op sets is described by `alu_a1`.
#[verifier::spinoff_prover]
pub proof fn lemma_alu_desc_alu_mov(e: Env, f: Frame, a: AbsSt, s: MState, op: Alu, w: Width, dst: Opnd, src: Opnd, nx: u64,
    p: AbsVal, q: AbsVal, x: u64, y: u64, c: bool, csec: bool, same: bool)
    requires
        desc(e, f, a, s), w != Width::W16, (x as nat) < wmod(w), (y as nat) < wmod(w),
        read_opnd(s, dst, w, wrap(f.b + nx)) matches Some((v, _)) && v == x,
        read_opnd(s, src, w, wrap(f.b + nx)) matches Some((v, _)) && v == y,
        !(op is Adc || op is Sbb) ==> !c,
    ensures
        desc(e, f, alu_a1(a, op, w, dst, src, p, q, csec, same), with_flags(s, alu_flags(op, w, x, y, c, alu_val(op, w, x, y, c)))),
{
    let a1 = alu_a1(a, op, w, dst, src, p, q, csec, same);
    let fv = alu_flags(op, w, x, y, c, alu_val(op, w, x, y, c));
    let s1 = with_flags(s, fv);
    lemma_alu_flags_def_alu_mov(op, w, p, q, x, y, c, csec, same);
    if op is Cmp || op is Test {
        lemma_cmp_ok_alu_mov(e, f, op, w, dst, src, s, wrap(f.b + nx), x, y);
    }
    lemma_desc_xfer_alu_mov(e, f, a, a1, s, s1);
}

/// `alu_res` is `alu_abs` off a 64-bit `add` of a pointer and a length.
pub proof fn lemma_alu_res_abs(l: Seq<(i128, i128)>, op: Alu, w: Width, p: AbsVal, q: AbsVal, csec: bool, same: bool)
    requires !len_add(op, w, p, q),
    ensures alu_res(l, op, w, p, q, csec, same) == alu_abs(op, w, p, q, csec, same),
{
}

/// C3: `alu_res` describes the value an ALU op writes, with `alu_abs`'s lanes (`nvw` keeps a value's lanes).
pub proof fn lemma_alu_res_ok(f: Frame, l: Seq<(i128, i128)>, op: Alu, w: Width, p: AbsVal, q: AbsVal, x: u64, y: u64, c: bool,
    csec: bool, same: bool)
    requires
        w != Width::W16, (x as nat) < wmod(w), (y as nat) < wmod(w), val_ok(f, p, x), val_ok(f, q, y), same ==> x == y,
        lens_ok(f, l),
    ensures
        val_ok(f, alu_res(l, op, w, p, q, csec, same), alu_val(op, w, x, y, c)),
        alu_res(l, op, w, p, q, csec, same).sec == alu_abs(op, w, p, q, csec, same).sec,
{
    lemma_alu_val_ok_alu_mov(f, op, w, p, q, x, y, c, csec, same);
    if len_add(op, w, p, q) {
        crate::sound_val::lemma_nvw(f, l, p, x, Width::W8);
        crate::sound_val::lemma_nvw(f, l, q, y, Width::W8);
        lemma_alu_val_ok_alu_mov(f, op, w, nvw(l, p, Width::W8), nvw(l, q, Width::W8), x, y, c, csec, same);
    }
}

#[verifier::spinoff_prover]
pub proof fn k1_alu_alu_mov(e: Env, f: Frame, a: AbsSt, s: MState, op: Alu, w: Width, dst: Opnd, src: Opnd, nx: u64)
    requires
        rel_ok(e, f, a, s),
        opnd_ok(e), desc(e, f, a, s), a.cmp is None, s.rip == wrap(f.b + nx),
        post_data(e, Instr::Alu { op, w, dst, src }, nx, a) is Some,
    ensures k1_post_alu_mov(e, f, Instr::Alu { op, w, dst, src }, nx, a, s),
{
    reveal(post_alu);
    let n = wrap(f.b + nx);
    let carry = op is Adc || op is Sbb;
    let p = rd(e, a, dst, w, nx)->Some_0;
    let q = rd(e, a, src, w, nx)->Some_0;
    lemma_rd11_alu_mov(e, f, a, s, dst, w, nx, p);
    lemma_rd11_alu_mov(e, f, a, s, src, w, nx, q);
    let (x, l1) = read_opnd(s, dst, w, n)->Some_0;
    let (y, l2) = read_opnd(s, src, w, n)->Some_0;
    lemma_rd_lt_alu_mov(e, f, a, dst, w, nx, p, x);
    lemma_rd_lt_alu_mov(e, f, a, src, w, nx, q, y);
    assert(w != Width::W16);
    let c: bool = if carry { flag_at(s.flags, 0)->Some_0 } else { false };
    if carry {
        assert(!(a.flags[0] is Undef));
        assert(flag_ok(a.flags[0], flag_at(s.flags, 0)));
    }
    let csec = carry && a.flags[0] is Sec;
    let same = dst is Reg && dst == src;
    lemma_alu_res_ok(f, a.lens, op, w, p, q, x, y, c, csec, same);
    lemma_alu_desc_alu_mov(e, f, a, s, op, w, dst, src, nx, p, q, x, y, c, csec, same);
    k1_alu_tail_alu_mov(e, f, a, s, op, w, dst, src, nx, p, q, x, y, c);
}

/// `k1_alu_alu_mov` once the operands, carry and result are related: the flags, then the write.
#[verifier::spinoff_prover]
pub proof fn k1_alu_tail_alu_mov(e: Env, f: Frame, a: AbsSt, s: MState, op: Alu, w: Width, dst: Opnd, src: Opnd, nx: u64,
    p: AbsVal, q: AbsVal, x: u64, y: u64, c: bool)
    requires
        rel_ok(e, f, a, s),
        opnd_ok(e), a.cmp is None, w != Width::W16, post_data(e, Instr::Alu { op, w, dst, src }, nx, a) is Some,
        rd(e, a, dst, w, nx) == Some(p), rd(e, a, src, w, nx) == Some(q), s.rip == wrap(f.b + nx),
        (op is Adc || op is Sbb) ==> s.flags.cf is Some,
        read_opnd(s, dst, w, wrap(f.b + nx)) matches Some((v, _)) && v == x,
        read_opnd(s, src, w, wrap(f.b + nx)) matches Some((v, _)) && v == y,
        c == (if op is Adc || op is Sbb { flag_at(s.flags, 0)->Some_0 } else { false }),
        ({
            let csec = (op is Adc || op is Sbb) && a.flags[0] is Sec;
            let same = dst is Reg && dst == src;
            &&& desc(e, f, alu_a1(a, op, w, dst, src, p, q, csec, same), with_flags(s, alu_flags(op, w, x, y, c, alu_val(op, w, x, y, c))))
            &&& val_ok(f, alu_res(a.lens, op, w, p, q, csec, same), alu_val(op, w, x, y, c))
        }),
    ensures k1_post_alu_mov(e, f, Instr::Alu { op, w, dst, src }, nx, a, s),
{
    reveal(post_alu);
    let n = wrap(f.b + nx);
    let csec = (op is Adc || op is Sbb) && a.flags[0] is Sec;
    let same = dst is Reg && dst == src;
    let fv = alu_flags(op, w, x, y, c, alu_val(op, w, x, y, c));
    let a1 = alu_a1(a, op, w, dst, src, p, q, csec, same);
    let r_abs = alu_res(a.lens, op, w, p, q, csec, same);
    if !(op is Cmp || op is Test) {
        crate::sound_rel_acc::lemma_rel_ok_same(e, f, a, a1, s, with_flags(s, fv));
        lemma_wr11_alu_mov(e, f, a1, with_flags(s, fv), dst, w, r_abs, alu_val(op, w, x, y, c), nx);
        lemma_write_flags_alu_mov(s, fv, dst, w, alu_val(op, w, x, y, c), n);
    }
}

/// The two runs after an ALU op's flags: both described by `alu_a1`, related, and the result's lanes agree.
#[verifier::spinoff_prover]
pub proof fn lemma_alu_agree_alu_mov(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, op: Alu, w: Width, dst: Opnd, src: Opnd,
    nx: u64, p: AbsVal, q: AbsVal, x1: u64, x2: u64, y1: u64, y2: u64, c1: bool, c2: bool, csec: bool, same: bool)
    requires
        desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), w != Width::W16,
        (x1 as nat) < wmod(w), (x2 as nat) < wmod(w), (y1 as nat) < wmod(w), (y2 as nat) < wmod(w),
        val_ok(f, p, x1), val_ok(f, p, x2), val_ok(f, q, y1), val_ok(f, q, y2), lanes_eq(p.sec, x1, x2), lanes_eq(q.sec, y1, y2),
        !csec ==> c1 == c2, csec ==> (op is Adc || op is Sbb), same ==> (x1 == y1 && x2 == y2), !(op is Adc || op is Sbb) ==> !c1 && !c2,
        read_opnd(s1, dst, w, wrap(f.b + nx)) matches Some((v, _)) && v == x1,
        read_opnd(s1, src, w, wrap(f.b + nx)) matches Some((v, _)) && v == y1,
        read_opnd(s2, dst, w, wrap(f.b + nx)) matches Some((v, _)) && v == x2,
        read_opnd(s2, src, w, wrap(f.b + nx)) matches Some((v, _)) && v == y2,
    ensures ({
        let a1 = alu_a1(a, op, w, dst, src, p, q, csec, same);
        let t1 = with_flags(s1, alu_flags(op, w, x1, y1, c1, alu_val(op, w, x1, y1, c1)));
        let t2 = with_flags(s2, alu_flags(op, w, x2, y2, c2, alu_val(op, w, x2, y2, c2)));
        &&& desc(e, f, a1, t1) && desc(e, f, a1, t2) && agree(e, f, a1, t1, t2)
        &&& lanes_eq(alu_abs(op, w, p, q, csec, same).sec, alu_val(op, w, x1, y1, c1), alu_val(op, w, x2, y2, c2))
    }),
{
    lemma_alu_two_alu_mov(f, op, w, p, q, x1, x2, y1, y2, c1, c2, csec, same);
    lemma_alu_desc_alu_mov(e, f, a, s1, op, w, dst, src, nx, p, q, x1, y1, c1, csec, same);
    lemma_alu_desc_alu_mov(e, f, a, s2, op, w, dst, src, nx, p, q, x2, y2, c2, csec, same);
    let a1 = alu_a1(a, op, w, dst, src, p, q, csec, same);
    let t1 = with_flags(s1, alu_flags(op, w, x1, y1, c1, alu_val(op, w, x1, y1, c1)));
    let t2 = with_flags(s2, alu_flags(op, w, x2, y2, c2, alu_val(op, w, x2, y2, c2)));
    lemma_agree_xfer_alu_mov(e, f, a, a1, s1, s2, t1, t2);
}

/// `k2_alu_alu_mov` once both runs' operands, carries and results are related, for `cmp`/`test`: the flags only.
#[verifier::spinoff_prover]
pub proof fn k2_alu_cmp_alu_mov(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, op: Alu, w: Width, dst: Opnd, src: Opnd,
    nx: u64, p: AbsVal, q: AbsVal, x1: u64, x2: u64, y1: u64, y2: u64, c1: bool, c2: bool)
    requires
        rel_ok(e, f, a, s1), rel_ok(e, f, a, s2),
        op is Cmp || op is Test,
        opnd_ok(e), a.cmp is None, w != Width::W16, post_data(e, Instr::Alu { op, w, dst, src }, nx, a) is Some,
        rd(e, a, dst, w, nx) == Some(p), rd(e, a, src, w, nx) == Some(q),
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx),
        (op is Adc || op is Sbb) ==> s1.flags.cf is Some && s2.flags.cf is Some,
        read_opnd(s1, dst, w, wrap(f.b + nx))->Some_0.1 == read_opnd(s2, dst, w, wrap(f.b + nx))->Some_0.1,
        read_opnd(s1, src, w, wrap(f.b + nx))->Some_0.1 == read_opnd(s2, src, w, wrap(f.b + nx))->Some_0.1,
        read_opnd(s1, dst, w, wrap(f.b + nx)) matches Some((v, _)) && v == x1,
        read_opnd(s1, src, w, wrap(f.b + nx)) matches Some((v, _)) && v == y1,
        read_opnd(s2, dst, w, wrap(f.b + nx)) matches Some((v, _)) && v == x2,
        read_opnd(s2, src, w, wrap(f.b + nx)) matches Some((v, _)) && v == y2,
        c1 == (if op is Adc || op is Sbb { flag_at(s1.flags, 0)->Some_0 } else { false }),
        c2 == (if op is Adc || op is Sbb { flag_at(s2.flags, 0)->Some_0 } else { false }),
        ({
            let csec = (op is Adc || op is Sbb) && a.flags[0] is Sec;
            let same = dst is Reg && dst == src;
            let r = alu_abs(op, w, p, q, csec, same);
            let a1 = alu_a1(a, op, w, dst, src, p, q, csec, same);
            let t1 = with_flags(s1, alu_flags(op, w, x1, y1, c1, alu_val(op, w, x1, y1, c1)));
            let t2 = with_flags(s2, alu_flags(op, w, x2, y2, c2, alu_val(op, w, x2, y2, c2)));
            &&& desc(e, f, a1, t1) && desc(e, f, a1, t2) && agree(e, f, a1, t1, t2)
            &&& lanes_eq(r.sec, alu_val(op, w, x1, y1, c1), alu_val(op, w, x2, y2, c2))
            &&& val_ok(f, r, alu_val(op, w, x1, y1, c1)) && val_ok(f, r, alu_val(op, w, x2, y2, c2))
        }),
    ensures k2_post_alu_mov(e, f, Instr::Alu { op, w, dst, src }, nx, a, s1, s2),
{
    hide(alu_res);
    lemma_alu_res_abs(a.lens, op, w, p, q, (op is Adc || op is Sbb) && a.flags[0] is Sec, dst is Reg && dst == src);
    reveal(post_alu);
    let n = wrap(f.b + nx);
    let csec = (op is Adc || op is Sbb) && a.flags[0] is Sec;
    let same = dst is Reg && dst == src;
    let fv1 = alu_flags(op, w, x1, y1, c1, alu_val(op, w, x1, y1, c1));
    let fv2 = alu_flags(op, w, x2, y2, c2, alu_val(op, w, x2, y2, c2));
    let t1 = with_flags(s1, fv1);
    let t2 = with_flags(s2, fv2);
    let a1 = alu_a1(a, op, w, dst, src, p, q, csec, same);
    let r_abs = alu_abs(op, w, p, q, csec, same);
    if !(op is Cmp || op is Test) {
        crate::sound_rel_acc::lemma_rel_ok_same(e, f, a, a1, s1, t1);
        crate::sound_rel_acc::lemma_rel_ok_same(e, f, a, a1, s2, t2);
        lemma_wr12_alu_mov(e, f, a1, t1, t2, dst, w, r_abs, alu_val(op, w, x1, y1, c1), alu_val(op, w, x2, y2, c2), nx);
        lemma_write_flags_alu_mov(s1, fv1, dst, w, alu_val(op, w, x1, y1, c1), n);
        lemma_write_flags_alu_mov(s2, fv2, dst, w, alu_val(op, w, x2, y2, c2), n);
    }
}

/// The same for `and`/`or`/`xor`: the flags, then the write.
#[verifier::spinoff_prover]
pub proof fn k2_alu_logic_alu_mov(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, op: Alu, w: Width, dst: Opnd, src: Opnd,
    nx: u64, p: AbsVal, q: AbsVal, x1: u64, x2: u64, y1: u64, y2: u64, c1: bool, c2: bool)
    requires
        rel_ok(e, f, a, s1), rel_ok(e, f, a, s2),
        op is And || op is Or || op is Xor,
        opnd_ok(e), a.cmp is None, w != Width::W16, post_data(e, Instr::Alu { op, w, dst, src }, nx, a) is Some,
        rd(e, a, dst, w, nx) == Some(p), rd(e, a, src, w, nx) == Some(q),
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx),
        (op is Adc || op is Sbb) ==> s1.flags.cf is Some && s2.flags.cf is Some,
        read_opnd(s1, dst, w, wrap(f.b + nx))->Some_0.1 == read_opnd(s2, dst, w, wrap(f.b + nx))->Some_0.1,
        read_opnd(s1, src, w, wrap(f.b + nx))->Some_0.1 == read_opnd(s2, src, w, wrap(f.b + nx))->Some_0.1,
        read_opnd(s1, dst, w, wrap(f.b + nx)) matches Some((v, _)) && v == x1,
        read_opnd(s1, src, w, wrap(f.b + nx)) matches Some((v, _)) && v == y1,
        read_opnd(s2, dst, w, wrap(f.b + nx)) matches Some((v, _)) && v == x2,
        read_opnd(s2, src, w, wrap(f.b + nx)) matches Some((v, _)) && v == y2,
        c1 == (if op is Adc || op is Sbb { flag_at(s1.flags, 0)->Some_0 } else { false }),
        c2 == (if op is Adc || op is Sbb { flag_at(s2.flags, 0)->Some_0 } else { false }),
        ({
            let csec = (op is Adc || op is Sbb) && a.flags[0] is Sec;
            let same = dst is Reg && dst == src;
            let r = alu_abs(op, w, p, q, csec, same);
            let a1 = alu_a1(a, op, w, dst, src, p, q, csec, same);
            let t1 = with_flags(s1, alu_flags(op, w, x1, y1, c1, alu_val(op, w, x1, y1, c1)));
            let t2 = with_flags(s2, alu_flags(op, w, x2, y2, c2, alu_val(op, w, x2, y2, c2)));
            &&& desc(e, f, a1, t1) && desc(e, f, a1, t2) && agree(e, f, a1, t1, t2)
            &&& lanes_eq(r.sec, alu_val(op, w, x1, y1, c1), alu_val(op, w, x2, y2, c2))
            &&& val_ok(f, r, alu_val(op, w, x1, y1, c1)) && val_ok(f, r, alu_val(op, w, x2, y2, c2))
        }),
    ensures k2_post_alu_mov(e, f, Instr::Alu { op, w, dst, src }, nx, a, s1, s2),
{
    hide(alu_res);
    lemma_alu_res_abs(a.lens, op, w, p, q, (op is Adc || op is Sbb) && a.flags[0] is Sec, dst is Reg && dst == src);
    reveal(post_alu);
    let n = wrap(f.b + nx);
    let csec = (op is Adc || op is Sbb) && a.flags[0] is Sec;
    let same = dst is Reg && dst == src;
    let fv1 = alu_flags(op, w, x1, y1, c1, alu_val(op, w, x1, y1, c1));
    let fv2 = alu_flags(op, w, x2, y2, c2, alu_val(op, w, x2, y2, c2));
    let t1 = with_flags(s1, fv1);
    let t2 = with_flags(s2, fv2);
    let a1 = alu_a1(a, op, w, dst, src, p, q, csec, same);
    let r_abs = alu_abs(op, w, p, q, csec, same);
    if !(op is Cmp || op is Test) {
        crate::sound_rel_acc::lemma_rel_ok_same(e, f, a, a1, s1, t1);
        crate::sound_rel_acc::lemma_rel_ok_same(e, f, a, a1, s2, t2);
        lemma_wr12_alu_mov(e, f, a1, t1, t2, dst, w, r_abs, alu_val(op, w, x1, y1, c1), alu_val(op, w, x2, y2, c2), nx);
        lemma_write_flags_alu_mov(s1, fv1, dst, w, alu_val(op, w, x1, y1, c1), n);
        lemma_write_flags_alu_mov(s2, fv2, dst, w, alu_val(op, w, x2, y2, c2), n);
    }
}

/// The same for `add`/`sub`: the flags, then the write.
#[verifier::spinoff_prover]
pub proof fn k2_alu_arith_alu_mov(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, op: Alu, w: Width, dst: Opnd, src: Opnd,
    nx: u64, p: AbsVal, q: AbsVal, x1: u64, x2: u64, y1: u64, y2: u64, c1: bool, c2: bool)
    requires
        rel_ok(e, f, a, s1), rel_ok(e, f, a, s2),
        op is Add || op is Sub,
        opnd_ok(e), a.cmp is None, w != Width::W16, post_data(e, Instr::Alu { op, w, dst, src }, nx, a) is Some,
        rd(e, a, dst, w, nx) == Some(p), rd(e, a, src, w, nx) == Some(q),
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx),
        (op is Adc || op is Sbb) ==> s1.flags.cf is Some && s2.flags.cf is Some,
        read_opnd(s1, dst, w, wrap(f.b + nx))->Some_0.1 == read_opnd(s2, dst, w, wrap(f.b + nx))->Some_0.1,
        read_opnd(s1, src, w, wrap(f.b + nx))->Some_0.1 == read_opnd(s2, src, w, wrap(f.b + nx))->Some_0.1,
        read_opnd(s1, dst, w, wrap(f.b + nx)) matches Some((v, _)) && v == x1,
        read_opnd(s1, src, w, wrap(f.b + nx)) matches Some((v, _)) && v == y1,
        read_opnd(s2, dst, w, wrap(f.b + nx)) matches Some((v, _)) && v == x2,
        read_opnd(s2, src, w, wrap(f.b + nx)) matches Some((v, _)) && v == y2,
        c1 == (if op is Adc || op is Sbb { flag_at(s1.flags, 0)->Some_0 } else { false }),
        c2 == (if op is Adc || op is Sbb { flag_at(s2.flags, 0)->Some_0 } else { false }),
        ({
            let csec = (op is Adc || op is Sbb) && a.flags[0] is Sec;
            let same = dst is Reg && dst == src;
            let r = alu_res(a.lens, op, w, p, q, csec, same);
            let a1 = alu_a1(a, op, w, dst, src, p, q, csec, same);
            let t1 = with_flags(s1, alu_flags(op, w, x1, y1, c1, alu_val(op, w, x1, y1, c1)));
            let t2 = with_flags(s2, alu_flags(op, w, x2, y2, c2, alu_val(op, w, x2, y2, c2)));
            &&& desc(e, f, a1, t1) && desc(e, f, a1, t2) && agree(e, f, a1, t1, t2)
            &&& lanes_eq(r.sec, alu_val(op, w, x1, y1, c1), alu_val(op, w, x2, y2, c2))
            &&& val_ok(f, r, alu_val(op, w, x1, y1, c1)) && val_ok(f, r, alu_val(op, w, x2, y2, c2))
        }),
    ensures k2_post_alu_mov(e, f, Instr::Alu { op, w, dst, src }, nx, a, s1, s2),
{
    reveal(post_alu);
    let n = wrap(f.b + nx);
    let csec = (op is Adc || op is Sbb) && a.flags[0] is Sec;
    let same = dst is Reg && dst == src;
    let fv1 = alu_flags(op, w, x1, y1, c1, alu_val(op, w, x1, y1, c1));
    let fv2 = alu_flags(op, w, x2, y2, c2, alu_val(op, w, x2, y2, c2));
    let t1 = with_flags(s1, fv1);
    let t2 = with_flags(s2, fv2);
    let a1 = alu_a1(a, op, w, dst, src, p, q, csec, same);
    let r_abs = alu_res(a.lens, op, w, p, q, csec, same);
    if !(op is Cmp || op is Test) {
        crate::sound_rel_acc::lemma_rel_ok_same(e, f, a, a1, s1, t1);
        crate::sound_rel_acc::lemma_rel_ok_same(e, f, a, a1, s2, t2);
        lemma_wr12_alu_mov(e, f, a1, t1, t2, dst, w, r_abs, alu_val(op, w, x1, y1, c1), alu_val(op, w, x2, y2, c2), nx);
        lemma_write_flags_alu_mov(s1, fv1, dst, w, alu_val(op, w, x1, y1, c1), n);
        lemma_write_flags_alu_mov(s2, fv2, dst, w, alu_val(op, w, x2, y2, c2), n);
    }
}

/// `post_alu` at `adc`/`sbb`: the flags, then the write of `alu_abs`, standalone.
proof fn lemma_post_alu_carry(e: Env, a: AbsSt, op: Alu, w: Width, dst: Opnd, src: Opnd, nx: u64, p: AbsVal, q: AbsVal)
    requires op is Adc || op is Sbb, post_data(e, Instr::Alu { op, w, dst, src }, nx, a) is Some,
        rd(e, a, dst, w, nx) == Some(p), rd(e, a, src, w, nx) == Some(q),
    ensures ({
        let csec = a.flags[0] is Sec;
        let same = dst is Reg && dst == src;
        post_data(e, Instr::Alu { op, w, dst, src }, nx, a)
            == wr(e, alu_a1(a, op, w, dst, src, p, q, csec, same), dst, w, alu_abs(op, w, p, q, csec, same), nx)
    }),
{
    lemma_alu_res_abs(a.lens, op, w, p, q, a.flags[0] is Sec, dst is Reg && dst == src);
    reveal(post_alu);
}

/// The same for `adc`/`sbb`: the flags, then the write.
#[verifier::spinoff_prover]
pub proof fn k2_alu_carry_alu_mov(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, op: Alu, w: Width, dst: Opnd, src: Opnd,
    nx: u64, p: AbsVal, q: AbsVal, x1: u64, x2: u64, y1: u64, y2: u64, c1: bool, c2: bool)
    requires
        rel_ok(e, f, a, s1), rel_ok(e, f, a, s2),
        op is Adc || op is Sbb,
        opnd_ok(e), a.cmp is None, w != Width::W16, post_data(e, Instr::Alu { op, w, dst, src }, nx, a) is Some,
        rd(e, a, dst, w, nx) == Some(p), rd(e, a, src, w, nx) == Some(q),
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx),
        (op is Adc || op is Sbb) ==> s1.flags.cf is Some && s2.flags.cf is Some,
        read_opnd(s1, dst, w, wrap(f.b + nx))->Some_0.1 == read_opnd(s2, dst, w, wrap(f.b + nx))->Some_0.1,
        read_opnd(s1, src, w, wrap(f.b + nx))->Some_0.1 == read_opnd(s2, src, w, wrap(f.b + nx))->Some_0.1,
        read_opnd(s1, dst, w, wrap(f.b + nx)) matches Some((v, _)) && v == x1,
        read_opnd(s1, src, w, wrap(f.b + nx)) matches Some((v, _)) && v == y1,
        read_opnd(s2, dst, w, wrap(f.b + nx)) matches Some((v, _)) && v == x2,
        read_opnd(s2, src, w, wrap(f.b + nx)) matches Some((v, _)) && v == y2,
        c1 == (if op is Adc || op is Sbb { flag_at(s1.flags, 0)->Some_0 } else { false }),
        c2 == (if op is Adc || op is Sbb { flag_at(s2.flags, 0)->Some_0 } else { false }),
        ({
            let csec = (op is Adc || op is Sbb) && a.flags[0] is Sec;
            let same = dst is Reg && dst == src;
            let r = alu_abs(op, w, p, q, csec, same);
            let a1 = alu_a1(a, op, w, dst, src, p, q, csec, same);
            let t1 = with_flags(s1, alu_flags(op, w, x1, y1, c1, alu_val(op, w, x1, y1, c1)));
            let t2 = with_flags(s2, alu_flags(op, w, x2, y2, c2, alu_val(op, w, x2, y2, c2)));
            &&& desc(e, f, a1, t1) && desc(e, f, a1, t2) && agree(e, f, a1, t1, t2)
            &&& lanes_eq(r.sec, alu_val(op, w, x1, y1, c1), alu_val(op, w, x2, y2, c2))
            &&& val_ok(f, r, alu_val(op, w, x1, y1, c1)) && val_ok(f, r, alu_val(op, w, x2, y2, c2))
        }),
    ensures k2_post_alu_mov(e, f, Instr::Alu { op, w, dst, src }, nx, a, s1, s2),
{
    lemma_post_alu_carry(e, a, op, w, dst, src, nx, p, q);
    let n = wrap(f.b + nx);
    let csec = (op is Adc || op is Sbb) && a.flags[0] is Sec;
    let same = dst is Reg && dst == src;
    let fv1 = alu_flags(op, w, x1, y1, c1, alu_val(op, w, x1, y1, c1));
    let fv2 = alu_flags(op, w, x2, y2, c2, alu_val(op, w, x2, y2, c2));
    let t1 = with_flags(s1, fv1);
    let t2 = with_flags(s2, fv2);
    let a1 = alu_a1(a, op, w, dst, src, p, q, csec, same);
    let r_abs = alu_abs(op, w, p, q, csec, same);
    if !(op is Cmp || op is Test) {
        crate::sound_rel_acc::lemma_rel_ok_same(e, f, a, a1, s1, t1);
        crate::sound_rel_acc::lemma_rel_ok_same(e, f, a, a1, s2, t2);
        lemma_wr12_alu_mov(e, f, a1, t1, t2, dst, w, r_abs, alu_val(op, w, x1, y1, c1), alu_val(op, w, x2, y2, c2), nx);
        lemma_write_flags_alu_mov(s1, fv1, dst, w, alu_val(op, w, x1, y1, c1), n);
        lemma_write_flags_alu_mov(s2, fv2, dst, w, alu_val(op, w, x2, y2, c2), n);
    }
}

/// What a step `post_alu` takes needs: both operands read, a width below 16 bytes, a defined carry for `adc`/`sbb`.
pub proof fn lemma_post_alu_rd(e: Env, a: AbsSt, op: Alu, w: Width, dst: Opnd, src: Opnd, nx: u64)
    requires post_data(e, Instr::Alu { op, w, dst, src }, nx, a) is Some,
    ensures rd(e, a, dst, w, nx) is Some, rd(e, a, src, w, nx) is Some, w != Width::W16,
        (op is Adc || op is Sbb) ==> !(a.flags[0] is Undef),
{
    reveal(post_alu);
}

/// `k2_alu_alu_mov` once both runs' operands and carries are read and related: the results related.
#[verifier::spinoff_prover]
pub proof fn k2_alu_rel_alu_mov(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, op: Alu, w: Width, dst: Opnd, src: Opnd,
    nx: u64, p: AbsVal, q: AbsVal, x1: u64, x2: u64, y1: u64, y2: u64, c1: bool, c2: bool)
    requires
        rel_ok(e, f, a, s1), rel_ok(e, f, a, s2),
        opnd_ok(e), desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), a.cmp is None, w != Width::W16,
        post_data(e, Instr::Alu { op, w, dst, src }, nx, a) is Some,
        rd(e, a, dst, w, nx) == Some(p), rd(e, a, src, w, nx) == Some(q),
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx),
        (op is Adc || op is Sbb) ==> s1.flags.cf is Some && s2.flags.cf is Some,
        read_opnd(s1, dst, w, wrap(f.b + nx))->Some_0.1 == read_opnd(s2, dst, w, wrap(f.b + nx))->Some_0.1,
        read_opnd(s1, src, w, wrap(f.b + nx))->Some_0.1 == read_opnd(s2, src, w, wrap(f.b + nx))->Some_0.1,
        read_opnd(s1, dst, w, wrap(f.b + nx)) matches Some((v, _)) && v == x1,
        read_opnd(s1, src, w, wrap(f.b + nx)) matches Some((v, _)) && v == y1,
        read_opnd(s2, dst, w, wrap(f.b + nx)) matches Some((v, _)) && v == x2,
        read_opnd(s2, src, w, wrap(f.b + nx)) matches Some((v, _)) && v == y2,
        val_ok(f, p, x1), val_ok(f, p, x2), val_ok(f, q, y1), val_ok(f, q, y2), lanes_eq(p.sec, x1, x2), lanes_eq(q.sec, y1, y2),
        (x1 as nat) < wmod(w), (x2 as nat) < wmod(w), (y1 as nat) < wmod(w), (y2 as nat) < wmod(w),
        c1 == (if op is Adc || op is Sbb { flag_at(s1.flags, 0)->Some_0 } else { false }),
        c2 == (if op is Adc || op is Sbb { flag_at(s2.flags, 0)->Some_0 } else { false }),
        !((op is Adc || op is Sbb) && a.flags[0] is Sec) ==> c1 == c2,
    ensures ({
        let csec = (op is Adc || op is Sbb) && a.flags[0] is Sec;
        let same = dst is Reg && dst == src;
        let r = alu_abs(op, w, p, q, csec, same);
        let a1 = alu_a1(a, op, w, dst, src, p, q, csec, same);
        let t1 = with_flags(s1, alu_flags(op, w, x1, y1, c1, alu_val(op, w, x1, y1, c1)));
        let t2 = with_flags(s2, alu_flags(op, w, x2, y2, c2, alu_val(op, w, x2, y2, c2)));
        &&& desc(e, f, a1, t1) && desc(e, f, a1, t2) && agree(e, f, a1, t1, t2)
        &&& lanes_eq(r.sec, alu_val(op, w, x1, y1, c1), alu_val(op, w, x2, y2, c2))
        &&& val_ok(f, r, alu_val(op, w, x1, y1, c1)) && val_ok(f, r, alu_val(op, w, x2, y2, c2))
        &&& lanes_eq(alu_res(a.lens, op, w, p, q, csec, same).sec, alu_val(op, w, x1, y1, c1), alu_val(op, w, x2, y2, c2))
        &&& val_ok(f, alu_res(a.lens, op, w, p, q, csec, same), alu_val(op, w, x1, y1, c1))
        &&& val_ok(f, alu_res(a.lens, op, w, p, q, csec, same), alu_val(op, w, x2, y2, c2))
    }),
{
    let csec = (op is Adc || op is Sbb) && a.flags[0] is Sec;
    let same = dst is Reg && dst == src;
    lemma_alu_val_ok_alu_mov(f, op, w, p, q, x1, y1, c1, csec, same);
    lemma_alu_val_ok_alu_mov(f, op, w, p, q, x2, y2, c2, csec, same);
    lemma_alu_res_ok(f, a.lens, op, w, p, q, x1, y1, c1, csec, same);
    lemma_alu_res_ok(f, a.lens, op, w, p, q, x2, y2, c2, csec, same);
    lemma_alu_agree_alu_mov(e, f, a, s1, s2, op, w, dst, src, nx, p, q, x1, x2, y1, y2, c1, c2, csec, same);
}

#[verifier::spinoff_prover]
pub proof fn k2_alu_alu_mov(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, op: Alu, w: Width, dst: Opnd, src: Opnd, nx: u64)
    requires
        rel_ok(e, f, a, s1), rel_ok(e, f, a, s2),
        opnd_ok(e), desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), a.cmp is None,
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx), post_data(e, Instr::Alu { op, w, dst, src }, nx, a) is Some,
    ensures k2_post_alu_mov(e, f, Instr::Alu { op, w, dst, src }, nx, a, s1, s2),
{
    lemma_post_alu_rd(e, a, op, w, dst, src, nx);
    let n = wrap(f.b + nx);
    let carry = op is Adc || op is Sbb;
    let p = rd(e, a, dst, w, nx)->Some_0;
    let q = rd(e, a, src, w, nx)->Some_0;
    lemma_rd12_alu_mov(e, f, a, s1, s2, dst, w, nx, p);
    lemma_rd12_alu_mov(e, f, a, s1, s2, src, w, nx, q);
    let (x1, l1) = read_opnd(s1, dst, w, n)->Some_0;
    let (x2, l1b) = read_opnd(s2, dst, w, n)->Some_0;
    let (y1, l2) = read_opnd(s1, src, w, n)->Some_0;
    let (y2, l2b) = read_opnd(s2, src, w, n)->Some_0;
    let c1: bool = if carry { flag_at(s1.flags, 0)->Some_0 } else { false };
    let c2: bool = if carry { flag_at(s2.flags, 0)->Some_0 } else { false };
    if carry {
        assert(flag_ok(a.flags[0], flag_at(s1.flags, 0)));
        assert(flag_ok(a.flags[0], flag_at(s2.flags, 0)));
        if a.flags[0] is Pub {
            assert(flag_at(s1.flags, 0) == flag_at(s2.flags, 0));
        }
    }
    k2_alu_rel_alu_mov(e, f, a, s1, s2, op, w, dst, src, nx, p, q, x1, x2, y1, y2, c1, c2);
    if op is Cmp || op is Test {
        k2_alu_cmp_alu_mov(e, f, a, s1, s2, op, w, dst, src, nx, p, q, x1, x2, y1, y2, c1, c2);
    } else if op is And || op is Or || op is Xor {
        k2_alu_logic_alu_mov(e, f, a, s1, s2, op, w, dst, src, nx, p, q, x1, x2, y1, y2, c1, c2);
    } else if op is Add || op is Sub {
        k2_alu_arith_alu_mov(e, f, a, s1, s2, op, w, dst, src, nx, p, q, x1, x2, y1, y2, c1, c2);
    } else {
        k2_alu_carry_alu_mov(e, f, a, s1, s2, op, w, dst, src, nx, p, q, x1, x2, y1, y2, c1, c2);
    }
}

// ---- the group ----

/// An XCHG's data operands are the same in both runs when `vt_ok` holds.
#[verifier::spinoff_prover]
pub proof fn lemma_vt_eq_alu_mov(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, w: Width, x: Opnd, b: Gpr, nx: u64)
    requires
        rel_ok(e, f, a, s1), rel_ok(e, f, a, s2),
        opnd_ok(e), desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), vt_ok(e, a, Instr::Xchg { w, a: x, b }, nx),
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx),
    ensures
        data_operands(Instr::Xchg { w, a: x, b }, s1) == data_operands(Instr::Xchg { w, a: x, b }, s2),
{
    let vx = rd(e, a, x, w, nx)->Some_0;
    let vb = rd(e, a, Opnd::Reg(b), w, nx)->Some_0;
    lemma_rd12_alu_mov(e, f, a, s1, s2, x, w, nx, vx);
    lemma_rd12_alu_mov(e, f, a, s1, s2, Opnd::Reg(b), w, nx, vb);
    let (xa1, _) = read_opnd(s1, x, w, wrap(f.b + nx))->Some_0;
    let (xa2, _) = read_opnd(s2, x, w, wrap(f.b + nx))->Some_0;
    let (xb1, _) = read_opnd(s1, Opnd::Reg(b), w, wrap(f.b + nx))->Some_0;
    let (xb2, _) = read_opnd(s2, Opnd::Reg(b), w, wrap(f.b + nx))->Some_0;
    lemma_pub_eq_alu_mov(vx.sec, w, xa1, xa2);
    assert(vb == trunc(w, gpr(a, b)));
    lemma_trunc_sec_alu_mov(w, gpr(a, b));
    lemma_pub_eq_alu_mov(vb.sec, w, xb1, xb2);
}

/// The post state of the group: `post`'s successor.
pub open spec fn succ_alu_mov(e: Env, i: Instr, nx: u64, a: AbsSt) -> Option<AbsSt> { post_data(e, i, nx, AbsSt { cmp: None, ..a }) }

/// One run's kernel, by instruction.
pub proof fn k1_alu_mov(e: Env, f: Frame, pc: u64, n: nat, i: Instr, a1: AbsSt, s1: MState)
    requires
        rel_ok(e, f, a1, s1),
        opnd_ok(e), grp(i) == Grp::AluMov, insn_at(e.img, pc) == Some((i, n)), desc(e, f, a1, s1), a1.cmp is None,
        s1.rip == wrap(f.b + nx_alu_mov(pc, n)), post_data(e, i, nx_alu_mov(pc, n), a1) is Some,
    ensures k1_post_alu_mov(e, f, i, nx_alu_mov(pc, n), a1, s1),
{
    let nx = nx_alu_mov(pc, n);
    match i {
        Instr::Alu { op, w, dst, src } => k1_alu_alu_mov(e, f, a1, s1, op, w, dst, src, nx),
        Instr::Mov { w, dst, src } => k1_mov_alu_mov(e, f, a1, s1, w, dst, src, nx),
        Instr::Movx { signed, w, src_w, dst, src } => {
            lemma_movx_src_alu_mov(e.img, pc, i, n);
            k1_movx_alu_mov(e, f, a1, s1, signed, w, src_w, dst, src, nx);
        },
        Instr::Lea { w, dst, m } => k1_lea_alu_mov(e, f, a1, s1, w, dst, m, nx),
        Instr::Xchg { w, a: x, b } => k1_xchg_alu_mov(e, f, a1, s1, w, x, b, nx),
        _ => {},
    }
}

/// Two runs' kernel, by instruction.
pub proof fn k2_alu_mov(e: Env, f: Frame, pc: u64, n: nat, i: Instr, a1: AbsSt, s1: MState, s2: MState)
    requires
        rel_ok(e, f, a1, s1), rel_ok(e, f, a1, s2),
        opnd_ok(e), grp(i) == Grp::AluMov, insn_at(e.img, pc) == Some((i, n)), desc(e, f, a1, s1), desc(e, f, a1, s2),
        agree(e, f, a1, s1, s2), a1.cmp is None, s1.rip == wrap(f.b + nx_alu_mov(pc, n)), s2.rip == wrap(f.b + nx_alu_mov(pc, n)),
        post_data(e, i, nx_alu_mov(pc, n), a1) is Some,
    ensures k2_post_alu_mov(e, f, i, nx_alu_mov(pc, n), a1, s1, s2),
{
    let nx = nx_alu_mov(pc, n);
    match i {
        Instr::Alu { op, w, dst, src } => k2_alu_alu_mov(e, f, a1, s1, s2, op, w, dst, src, nx),
        Instr::Mov { w, dst, src } => k2_mov_alu_mov(e, f, a1, s1, s2, w, dst, src, nx),
        Instr::Movx { signed, w, src_w, dst, src } => {
            lemma_movx_src_alu_mov(e.img, pc, i, n);
            k2_movx_alu_mov(e, f, a1, s1, s2, signed, w, src_w, dst, src, nx);
        },
        Instr::Lea { w, dst, m } => k2_lea_alu_mov(e, f, a1, s1, s2, w, dst, m, nx),
        Instr::Xchg { w, a: x, b } => k2_xchg_alu_mov(e, f, a1, s1, s2, w, x, b, nx),
        _ => {},
    }
}

pub proof fn lemma_one_alu_mov(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState)
    requires opnd_ok(e),
    ensures one_ok(e, Grp::AluMov, f, pc, a, s),
{
    if let Some((i, n)) = insn_at(e.img, pc) {
        if let Some(succ) = post(e, i, pc, n, a) {
            if grp(i) == Grp::AluMov && at_pc(e, f, pc, s) && desc(e, f, a, s) && rel_ok(e, f, a, s) {
                lemma_step_alu_mov_glue(e, f, pc, n, i, s);
                let nx = nx_alu_mov(pc, n);
                let s1 = s1_alu_mov(s, n);
                let a1 = AbsSt { cmp: None, ..a };
                lemma_desc_xfer_alu_mov(e, f, a, a1, s, s1);
                crate::sound_rel_acc::lemma_rel_ok_same(e, f, a, a1, s, s1);
                let a2 = post_data(e, i, nx, a1)->Some_0;
                assert(succ == seq![(nx, fin(e, i, nx, a, a2))]);
                k1_alu_mov(e, f, pc, n, i, a1, s1);
                let t = exec_alu_mov(i, s1)->Some_0.0;
                let ctx = crate::theorem::ctx_of(e.img, e.seed, f.b);
                lemma_desc_rip(e, f, a, s, s1);
                crate::sound_rel_acc::lemma_rel_ok_same(e, f, a, a, s, s1);
                assert(exec_alu_mov(i, s1) == crate::sem::exec_instr(ctx, i, s1));
                lemma_fin1(e, f, ctx, i, nx, a, s1);
                assert(at_succ(e, f, succ, 0, t));
            }
        }
    }
}

/// The two runs at `u1`, `u2` (the exec's states) are described by `a1` and related.
#[verifier::spinoff_prover]
pub proof fn lemma_two_setup_alu_mov(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, n: nat)
    requires desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), rel_ok(e, f, a, s1), rel_ok(e, f, a, s2),
    ensures
        desc(e, f, AbsSt { cmp: None, ..a }, s1_alu_mov(s1, n)), desc(e, f, AbsSt { cmp: None, ..a }, s1_alu_mov(s2, n)),
        agree(e, f, AbsSt { cmp: None, ..a }, s1_alu_mov(s1, n), s1_alu_mov(s2, n)),
        desc(e, f, a, s1_alu_mov(s1, n)), desc(e, f, a, s1_alu_mov(s2, n)), agree(e, f, a, s1_alu_mov(s1, n), s1_alu_mov(s2, n)),
        rel_ok(e, f, AbsSt { cmp: None, ..a }, s1_alu_mov(s1, n)), rel_ok(e, f, a, s1_alu_mov(s1, n)),
        rel_ok(e, f, AbsSt { cmp: None, ..a }, s1_alu_mov(s2, n)), rel_ok(e, f, a, s1_alu_mov(s2, n)),
{
    let a1 = AbsSt { cmp: None, ..a };
    let (u1, u2) = (s1_alu_mov(s1, n), s1_alu_mov(s2, n));
    crate::sound_rel_acc::lemma_rel_ok_same(e, f, a, a1, s1, u1);
    crate::sound_rel_acc::lemma_rel_ok_same(e, f, a, a, s1, u1);
    crate::sound_rel_acc::lemma_rel_ok_same(e, f, a, a1, s2, u2);
    crate::sound_rel_acc::lemma_rel_ok_same(e, f, a, a, s2, u2);
    lemma_desc_xfer_alu_mov(e, f, a, a1, s1, u1);
    lemma_desc_xfer_alu_mov(e, f, a, a1, s2, u2);
    lemma_agree_xfer_alu_mov(e, f, a, a1, s1, s2, u1, u2);
    lemma_desc_xfer_alu_mov(e, f, a, a, s1, u1);
    lemma_desc_xfer_alu_mov(e, f, a, a, s2, u2);
    lemma_agree_xfer_alu_mov(e, f, a, a, s1, s2, u1, u2);
}

/// `lemma_two_alu_mov`'s first half: the glue of both runs, the fetched states related, and the core lemma's result.
#[verifier::spinoff_prover]
proof fn lemma_two_alu_mov_a(e: Env, f: Frame, pc: u64, a: AbsSt, s1: MState, s2: MState, i: Instr, n: nat,
    succ: Seq<(u64, AbsSt)>)
    requires opnd_ok(e), insn_at(e.img, pc) == Some((i, n)), post(e, i, pc, n, a) == Some(succ), grp(i) == Grp::AluMov,
        at_pc(e, f, pc, s1), at_pc(e, f, pc, s2), desc(e, f, a, s1), desc(e, f, a, s2), rel_ok(e, f, a, s1),
        rel_ok(e, f, a, s2), agree(e, f, a, s1, s2),
    ensures
        s1_alu_mov(s1, n).rip == wrap(f.b + nx_alu_mov(pc, n)), s1_alu_mov(s2, n).rip == wrap(f.b + nx_alu_mov(pc, n)),
        step(ctx_of(e.img, e.seed, f.b), s1) == match exec_alu_mov(i, s1_alu_mov(s1, n)) {
            None => StepOut::Fault,
            Some((t, ev)) => StepOut::Next(t, ev_alu_mov(s1, s1_alu_mov(s1, n), i, ev)),
        },
        step(ctx_of(e.img, e.seed, f.b), s2) == match exec_alu_mov(i, s1_alu_mov(s2, n)) {
            None => StepOut::Fault,
            Some((t, ev)) => StepOut::Next(t, ev_alu_mov(s2, s1_alu_mov(s2, n), i, ev)),
        },
        desc(e, f, a, s1_alu_mov(s1, n)), desc(e, f, a, s1_alu_mov(s2, n)),
        rel_ok(e, f, a, s1_alu_mov(s1, n)), rel_ok(e, f, a, s1_alu_mov(s2, n)),
        post_data(e, i, nx_alu_mov(pc, n), AbsSt { cmp: None, ..a }) is Some,
        k2_post_alu_mov(e, f, i, nx_alu_mov(pc, n), AbsSt { cmp: None, ..a }, s1_alu_mov(s1, n), s1_alu_mov(s2, n)),
        !doit(i) ==> data_operands(i, s1_alu_mov(s1, n)) == data_operands(i, s1_alu_mov(s2, n)),
{
    hide(desc);
    hide(agree);
    lemma_step_alu_mov_glue(e, f, pc, n, i, s1);
    lemma_step_alu_mov_glue(e, f, pc, n, i, s2);
    let nx = nx_alu_mov(pc, n);
    let (u1, u2) = (s1_alu_mov(s1, n), s1_alu_mov(s2, n));
    let a1 = AbsSt { cmp: None, ..a };
    lemma_two_setup_alu_mov(e, f, a, s1, s2, n);
    let a2 = post_data(e, i, nx, a1)->Some_0;
    assert(succ == seq![(nx, fin(e, i, nx, a, a2))]);
    if !doit(i) {
        if let Instr::Xchg { w, a: x, b } = i {
            lemma_vt_eq_alu_mov(e, f, a, u1, u2, w, x, b, nx);
        }
    }
    k2_alu_mov(e, f, pc, n, i, a1, u1, u2);
}

#[verifier::spinoff_prover]
pub proof fn lemma_two_alu_mov(e: Env, f: Frame, pc: u64, a: AbsSt, s1: MState, s2: MState)
    requires opnd_ok(e),
    ensures two_ok(e, Grp::AluMov, f, pc, a, s1, s2),
{
    hide(desc);
    hide(agree);
    if let Some((i, n)) = insn_at(e.img, pc) {
        if let Some(succ) = post(e, i, pc, n, a) {
            if grp(i) == Grp::AluMov && at_pc(e, f, pc, s1) && at_pc(e, f, pc, s2) && desc(e, f, a, s1) && desc(e, f, a, s2)
                && rel_ok(e, f, a, s1) && rel_ok(e, f, a, s2)
                && agree(e, f, a, s1, s2) {
                lemma_two_alu_mov_a(e, f, pc, a, s1, s2, i, n, succ);
                let nx = nx_alu_mov(pc, n);
                let (u1, u2) = (s1_alu_mov(s1, n), s1_alu_mov(s2, n));
                let a1 = AbsSt { cmp: None, ..a };
                let a2 = post_data(e, i, nx, a1)->Some_0;
                assert(succ == seq![(nx, fin(e, i, nx, a, a2))]);
                let (t1, l1) = exec_alu_mov(i, u1)->Some_0;
                let (t2, l2) = exec_alu_mov(i, u2)->Some_0;
                assert(s1.rip == s2.rip);
                assert(ev_alu_mov(s1, u1, i, l1) == ev_alu_mov(s2, u2, i, l2));
                let ctx = crate::theorem::ctx_of(e.img, e.seed, f.b);
                assert(exec_alu_mov(i, u1) == crate::sem::exec_instr(ctx, i, u1));
                assert(exec_alu_mov(i, u2) == crate::sem::exec_instr(ctx, i, u2));
                lemma_fin1(e, f, ctx, i, nx, a, u1);
                lemma_fin1(e, f, ctx, i, nx, a, u2);
                lemma_fin2(e, f, i, nx, a, a2, t1, t2);
                assert(at_succ(e, f, succ, 0, t1) && at_succ(e, f, succ, 0, t2) && agree(e, f, succ[0].1, t1, t2));
            }
        }
    }
}

/// B3b: the steps of ALU, MOV, MOVZX/MOVSX, LEA and XCHG are sound.
pub proof fn lemma_step_alu_mov(e: Env)
    requires opnd_ok(e),
    ensures steps_ok(e, Grp::AluMov),
{
    assert forall|f: Frame, pc: u64, a: AbsSt, s: MState| #[trigger] one_ok(e, Grp::AluMov, f, pc, a, s) by {
        lemma_one_alu_mov(e, f, pc, a, s);
    }
    assert forall|f: Frame, pc: u64, a: AbsSt, s1: MState, s2: MState| #[trigger] two_ok(e, Grp::AluMov, f, pc, a, s1, s2) by {
        lemma_two_alu_mov(e, f, pc, a, s1, s2);
    }
}

} // verus!
