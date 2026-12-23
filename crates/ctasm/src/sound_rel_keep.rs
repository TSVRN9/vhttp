//! CT-ASM NUM-K (docs/design/ct-asm.md §15.4): `rel_keep`'s facts hold. With `sound_rel` and its siblings, the only
//! place `rel::rel_ok` is revealed (R-A3).
//! - What each step writes (`gfr`, `mfr`): the registers outside `wg(i)` are unchanged, and memory is unchanged, or
//!   (an SSE store) is `put_bytes` at the operand's address, or (`rep`) is left unconstrained because `kill_keep`
//!   kills every slot. One lemma per semantics family: `lemma_fk_sse` (`lemma_fk_movgx`, `lemma_fk_mov128`,
//!   `lemma_fk_movsd`), `lemma_fk_flag`, `lemma_fk_shd`, `lemma_fk_xchg`, `lemma_fk_md`, `lemma_fk_str`, over
//!   `lemma_wo` (`write_opnd`'s frame).
//! - `lemma_slots_n`: an `nb <= 16`-byte store keeps the slots `hit_at` spares (`sound_rel_mem::lemma_st_slots`'s
//!   first clause at the SSE widths).
//! - `lemma_rel_keep`: `sound::rel_one` for `rel_keep::kcls` (the kept part is `sound_rel_mem::lemma_rel_kill`).
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge::{insn_at, succ_at};
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{acc, gpr, Env};
#[cfg(verus_keep_ghost)]
use crate::judge_sse::rep_reg;
#[cfg(verus_keep_ghost)]
use crate::judge_post::post;
#[cfg(verus_keep_ghost)]
use crate::rel::*;
#[cfg(verus_keep_ghost)]
use crate::rel_alu::gi;
#[cfg(verus_keep_ghost)]
use crate::rel_keep::*;
#[cfg(verus_keep_ghost)]
use crate::rel_mem::{hit_at, kept};
#[cfg(verus_keep_ghost)]
use crate::seed::{read64, wrap};
#[cfg(verus_keep_ghost)]
use crate::seed_wit::lemma_gpr_of;
#[cfg(verus_keep_ghost)]
use crate::sem::{decoded, step, Ctx, MState, StepOut};
#[cfg(verus_keep_ghost)]
use crate::sem_core::{ea, put_bytes, write_opnd};
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_acc::{lemma_acc_off, lemma_span_mapped};
#[cfg(verus_keep_ghost)]
use crate::sound_alu_mov::{lemma_insn_len_alu_mov, lemma_rip_alu_mov, s1_alu_mov};
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::lemma_read64_frame;
#[cfg(verus_keep_ghost)]
use crate::sound_rel::lemma_seed_rel;
#[cfg(verus_keep_ghost)]
use crate::sound_rel_mem::{lemma_rel_kill, same_at};
#[cfg(verus_keep_ghost)]
use crate::sound_wr::{lemma_slot_kept, put_st};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::ctx_of;
use vstd::prelude::*;

verus! {

// ---- what a step writes ----

/// The registers outside `wg(i)` are unchanged.
pub open spec fn gfr(i: Instr, u: MState, t: MState) -> bool {
    &&& t.gpr.len() == 16
    &&& forall|k: int| 0 <= k < 16 && !wg(i, k) ==> #[trigger] t.gpr[k] == u.gpr[k]
}

/// Memory is unchanged, or the SSE store's bytes are put at its address (`rep`: no claim, every slot is killed).
pub open spec fn mfr(i: Instr, u: MState, t: MState) -> bool {
    kall(i) || (kst(i) is None && t.mem == u.mem)
        || (kst(i) is Some && exists|y: nat| t.mem == #[trigger] put_bytes(u.mem, ea(u, kst(i)->Some_0.0, u.rip), kst(i)->Some_0.1, y))
}

/// An operand write's frame.
#[verifier::spinoff_prover]
proof fn lemma_wo(s: MState, o: Opnd, w: Width, v: u64, nx: u64, s2: MState, l: Seq<crate::sem::Leak>)
    requires s.gpr.len() == 16, write_opnd(s, o, w, v, nx) == Some((s2, l)),
    ensures
        s2.gpr.len() == 16,
        forall|k: int| 0 <= k < 16 && !(o matches Opnd::Reg(d) && k == gi(d)) && !(o matches Opnd::RegH(d) && k == gi(d))
            ==> #[trigger] s2.gpr[k] == s.gpr[k],
        !(o is Mem) ==> s2.mem == s.mem,
        o matches Opnd::Mem(m) ==> s2.mem == put_bytes(s.mem, ea(s, m, nx), width_bytes(w), v as nat),
{
    match o {
        Opnd::Reg(r) | Opnd::RegH(r) => lemma_gpr_of(r),
        _ => {},
    }
}

/// `movd`/`movq` (`n` = 4, 8): into an XMM register, or out to a register or memory.
#[verifier::spinoff_prover]
proof fn lemma_fk_movgx(s: MState, dst: Opnd, src: Opnd, n: nat, t: MState, l: Seq<crate::sem::Leak>)
    requires s.gpr.len() == 16, n == 4 || n == 8, crate::sem_sse::mov_gx(s, dst, src, n) == Some((t, l)),
    ensures
        t.gpr.len() == 16,
        forall|k: int| 0 <= k < 16 && !(dst matches Opnd::Reg(d) && k == gi(d)) && !(dst matches Opnd::RegH(d) && k == gi(d))
            ==> #[trigger] t.gpr[k] == s.gpr[k],
        !(dst is Mem) ==> t.mem == s.mem,
        dst matches Opnd::Mem(m) ==> exists|y: nat| t.mem == #[trigger] put_bytes(s.mem, ea(s, m, s.rip), n, y),
{
    if let Opnd::Xmm(_) = dst {
    } else if let Opnd::Xmm(y) = src {
        let w = if n == 4 { Width::W4 } else { Width::W8 };
        let v = crate::sem_sse::xlow(s, y, n) as u64;
        lemma_wo(s, dst, w, v, s.rip, t, l);
        if let Opnd::Mem(m) = dst {
            assert(t.mem == put_bytes(s.mem, ea(s, m, s.rip), n, v as nat));
        }
    }
}

/// 128-bit moves.
#[verifier::spinoff_prover]
proof fn lemma_fk_mov128(s: MState, dst: Opnd, src: Opnd, al: bool, t: MState, l: Seq<crate::sem::Leak>)
    requires s.gpr.len() == 16, crate::sem_sse::mov128(s, dst, src, al) == Some((t, l)),
    ensures
        t.gpr == s.gpr,
        !(dst is Mem) ==> t.mem == s.mem,
        dst matches Opnd::Mem(m) ==> exists|y: nat| t.mem == #[trigger] put_bytes(s.mem, ea(s, m, s.rip), 16, y),
{
    if let Opnd::Mem(m) = dst {
        if let Opnd::Xmm(y) = src {
            let a = ea(s, m, s.rip);
            assert(t.mem == put_bytes(s.mem, a, 16, s.xmm[y as int] as nat));
        }
    }
}

/// `movsd`.
#[verifier::spinoff_prover]
proof fn lemma_fk_movsd(s: MState, dst: Opnd, src: Opnd, t: MState, l: Seq<crate::sem::Leak>)
    requires s.gpr.len() == 16, crate::sem_sse::movsd(s, dst, src) == Some((t, l)),
    ensures
        t.gpr == s.gpr,
        !(dst is Mem) ==> t.mem == s.mem,
        dst matches Opnd::Mem(m) ==> exists|y: nat| t.mem == #[trigger] put_bytes(s.mem, ea(s, m, s.rip), 8, y),
{
    if let Opnd::Mem(m) = dst {
        if let Opnd::Xmm(y) = src {
            let a = ea(s, m, s.rip);
            assert(t.mem == put_bytes(s.mem, a, 8, crate::sem_sse::xlow(s, y, 8)));
        }
    }
}

/// An SSE step's memory frame, from its destination's.
proof fn lemma_mfr_sse(i: Instr, u: MState, t: MState, nb: nat)
    requires i is Sse, nb == sse_nb(i->Sse_op), nb > 0,
        !(i->Sse_dst is Mem) ==> t.mem == u.mem,
        i->Sse_dst is Mem ==> exists|y: nat| t.mem == #[trigger] put_bytes(u.mem, ea(u, i->Sse_dst->Mem_0, u.rip), nb, y),
    ensures mfr(i, u, t),
{
    if let Opnd::Mem(m) = i->Sse_dst {
        let y = choose|y: nat| t.mem == #[trigger] put_bytes(u.mem, ea(u, m, u.rip), nb, y);
        assert(kst(i) == Some((m, nb)));
        assert(t.mem == put_bytes(u.mem, ea(u, m, u.rip), nb, y));
        assert(exists|y2: nat| t.mem == #[trigger] put_bytes(u.mem, ea(u, m, u.rip), nb, y2));
        assert(!kall(i));
        assert(kst(i) is Some);
        assert(kst(i)->Some_0.0 == m && kst(i)->Some_0.1 == nb);
        assert(t.mem == put_bytes(u.mem, ea(u, kst(i)->Some_0.0, u.rip), kst(i)->Some_0.1, y));
        assert(mfr(i, u, t));
    } else {
        assert(kst(i) is None && !kall(i));
        assert(t.mem == u.mem);
        assert(mfr(i, u, t));
    }
}

/// The lane operations (`sse_val`, `ps_val`) and `pinsrw` write an XMM register only.
#[verifier::spinoff_prover]
proof fn lemma_fk_xmm(ctx: Ctx, i: Instr, u: MState, t: MState, l: Seq<crate::sem::Leak>)
    requires i is Sse, u.gpr.len() == 16, crate::sem_sse::exec_sse(ctx, i, u) == Some((t, l)),
        !(i->Sse_op is Movd || i->Sse_op is Movq || i->Sse_op is Movaps || i->Sse_op is Movdqa || i->Sse_op is Movups
            || i->Sse_op is Movdqu || i->Sse_op is Movupd || i->Sse_op is Movsd || i->Sse_op is Pmovmskb),
    ensures gfr(i, u, t), mfr(i, u, t),
{
    hide(crate::sem_sse::sse_val);
    hide(crate::sem_sse::ps_val);
    let op = i->Sse_op;
    assert(crate::sem_sse::sse_val(op, 0, 0, 0) == crate::sem_sse::sse_val(op, 0, 0, 0));
    assert(crate::sem_sse::ps_val(i->Sse_ps, 0, 0) == crate::sem_sse::ps_val(i->Sse_ps, 0, 0));
}

#[verifier::spinoff_prover]
proof fn lemma_fk_sse(ctx: Ctx, i: Instr, u: MState, t: MState, l: Seq<crate::sem::Leak>)
    requires i is Sse, u.gpr.len() == 16, crate::sem_sse::exec_sse(ctx, i, u) == Some((t, l)),
    ensures gfr(i, u, t), mfr(i, u, t),
{
    let op = i->Sse_op;
    let dst = i->Sse_dst;
    let src = i->Sse_src;
    match op {
        Sse::Movd => { lemma_fk_movgx(u, dst, src, 4, t, l); lemma_mfr_sse(i, u, t, 4); },
        Sse::Movq => { lemma_fk_movgx(u, dst, src, 8, t, l); lemma_mfr_sse(i, u, t, 8); },
        Sse::Movaps | Sse::Movdqa => { lemma_fk_mov128(u, dst, src, true, t, l); lemma_mfr_sse(i, u, t, 16); },
        Sse::Movups | Sse::Movdqu | Sse::Movupd => { lemma_fk_mov128(u, dst, src, false, t, l); lemma_mfr_sse(i, u, t, 16); },
        Sse::Movsd => { lemma_fk_movsd(u, dst, src, t, l); lemma_mfr_sse(i, u, t, 8); },
        Sse::Pmovmskb => {
            if let Opnd::Reg(_) = dst {
                if let Opnd::Xmm(y) = src {
                    let v = crate::sem_sse::pack(1, 16, |j: nat| if crate::sem_sse::lane(u.xmm[y as int], 8, j) >= 128 { 1 } else { 0 }) as u64;
                    lemma_wo(u, dst, Width::W4, v, u.rip, t, l);
                }
            }
            assert(gfr(i, u, t)); assert(mfr(i, u, t));
        },
        _ => lemma_fk_xmm(ctx, i, u, t, l),
    }
}

/// `setcc` (on a register or to memory), `bt*` on a register.
#[verifier::spinoff_prover]
proof fn lemma_fk_flag(ctx: Ctx, i: Instr, u: MState, t: MState, l: Seq<crate::sem::Leak>)
    requires kcls(i), i is Setcc || i is Bit, u.gpr.len() == 16, crate::sem_flag::exec_flag(ctx, i, u) == Some((t, l)),
    ensures gfr(i, u, t), mfr(i, u, t),
{
    if let Instr::Setcc { c, dst: Opnd::Mem(m) } = i {
        let v: u64 = if crate::sem_core::cond(c, u.flags)->Some_0 { 1 } else { 0 };
        lemma_wo(u, Opnd::Mem(m), Width::W1, v, u.rip, t, l);
        assert(kst(i) == Some((m, 1nat)));
        assert(t.mem == put_bytes(u.mem, ea(u, kst(i)->Some_0.0, u.rip), kst(i)->Some_0.1, v as nat));
    }
}

/// An ALU op on memory (RMW-KEEP).
#[verifier::spinoff_prover]
proof fn lemma_fk_rmw(ctx: Ctx, i: Instr, u: MState, t: MState, l: Seq<crate::sem::Leak>)
    requires kcls(i), i is Alu, u.gpr.len() == 16, crate::sem::exec_alu(ctx, i, u) == Some((t, l)),
    ensures gfr(i, u, t), mfr(i, u, t),
{
    hide(crate::sem_alu::alu_val);
    hide(crate::sem_alu::alu_flags);
    if let Instr::Alu { op, w, dst: Opnd::Mem(m), src } = i {
        let nb = width_bytes(w);
        assert(kst(i) == Some((m, nb)));
        let x = crate::sem_core::read_opnd(u, Opnd::Mem(m), w, u.rip)->Some_0.0;
        let y = crate::sem_core::read_opnd(u, src, w, u.rip)->Some_0.0;
        let c = match op { Alu::Adc | Alu::Sbb => u.flags.cf, _ => Some(false) }->Some_0;
        let v = crate::sem_alu::alu_val(op, w, x, y, c);
        let (s2, l3) = write_opnd(u, Opnd::Mem(m), w, v, u.rip)->Some_0;
        lemma_wo(u, Opnd::Mem(m), w, v, u.rip, s2, l3);
        assert(t.mem == s2.mem && t.gpr == s2.gpr);
        assert(t.mem == put_bytes(u.mem, ea(u, kst(i)->Some_0.0, u.rip), kst(i)->Some_0.1, v as nat));
    }
}

/// `shld`, `shrd` on a register.
#[verifier::spinoff_prover]
proof fn lemma_fk_shd(ctx: Ctx, i: Instr, u: MState, t: MState, l: Seq<crate::sem::Leak>)
    requires kcls(i), i is Shd, u.gpr.len() == 16, crate::sem_shift::exec_shift(ctx, i, u) == Some((t, l)),
    ensures gfr(i, u, t), mfr(i, u, t),
{
}

/// `xchg` of a register.
#[verifier::spinoff_prover]
proof fn lemma_fk_xchg(i: Instr, u: MState, t: MState, l: Seq<crate::sem::Leak>)
    requires kcls(i), i is Xchg, u.gpr.len() == 16, crate::sem_mov::mov_exec(i, u) == Some((t, l)),
    ensures gfr(i, u, t), mfr(i, u, t),
{
}

/// `mul`, `imul`, `div`, `idiv` (one operand).
#[verifier::spinoff_prover]
proof fn lemma_fk_md(ctx: Ctx, i: Instr, u: MState, t: MState, l: Seq<crate::sem::Leak>)
    requires i is MulDiv, u.gpr.len() == 16, crate::sem_arith::exec_arith(ctx, i, u) == Some((t, l)),
    ensures gfr(i, u, t), mfr(i, u, t),
{
}

/// `rep movs`, `rep stos`.
#[verifier::spinoff_prover]
proof fn lemma_fk_str(ctx: Ctx, i: Instr, u: MState, t: MState, l: Seq<crate::sem::Leak>)
    requires i is RepMovs || i is RepStos, u.gpr.len() == 16, crate::sem_str::exec_str(ctx, i, u) == Some((t, l)),
    ensures gfr(i, u, t), mfr(i, u, t),
{
}

/// What a step of `kcls(i)` writes, from its semantics family.
#[verifier::spinoff_prover]
proof fn lemma_fk(ctx: Ctx, i: Instr, u: MState, t: MState, l: Seq<crate::sem::Leak>)
    requires kcls(i), u.gpr.len() == 16, crate::sem::exec_instr(ctx, i, u) == Some((t, l)),
    ensures gfr(i, u, t), mfr(i, u, t),
{
    match i {
        Instr::Sse { .. } => lemma_fk_sse(ctx, i, u, t, l),
        Instr::Setcc { .. } | Instr::Bit { .. } => lemma_fk_flag(ctx, i, u, t, l),
        Instr::Shd { .. } => lemma_fk_shd(ctx, i, u, t, l),
        Instr::Alu { .. } => lemma_fk_rmw(ctx, i, u, t, l),
        Instr::Xchg { .. } => lemma_fk_xchg(i, u, t, l),
        Instr::MulDiv { .. } => lemma_fk_md(ctx, i, u, t, l),
        _ => lemma_fk_str(ctx, i, u, t, l),
    }
}

/// A step of `kcls(i)` is its semantics family's on the fetched state, whose `rip` is the next instruction's.
#[verifier::spinoff_prover]
pub proof fn lemma_exec_keep(e: Env, f: Frame, pc: u64, s: MState, i: Instr, n: nat, t: MState)
    requires at_pc(e, f, pc, s), insn_at(e.img, pc) == Some((i, n)), kcls(i),
        step(ctx_of(e.img, e.seed, f.b), s) matches StepOut::Next(t1, _) && t1 == t,
    ensures
        crate::sem::exec_instr(ctx_of(e.img, e.seed, f.b), i, s1_alu_mov(s, n)) matches Some((t2, _)) && t2 == t,
        s1_alu_mov(s, n).rip == wrap(f.b + (pc + n) as u64),
{
    hide(crate::sem::exec_instr);
    hide(crate::sem::data_operands);
    assert(moved(i, f.b) == i);
    assert(decoded(s) == Some((i, n)));
    assert(crate::sem::call_target(i) is None);
    lemma_insn_len_alu_mov(e.img, pc, i, n);
    lemma_rip_alu_mov(f, pc, n, s.rip);
}

/// What a step of `kcls(i)` writes, on the state before it.
#[verifier::spinoff_prover]
proof fn lemma_step_keep(e: Env, f: Frame, pc: u64, s: MState, i: Instr, n: nat, t: MState)
    requires at_pc(e, f, pc, s), insn_at(e.img, pc) == Some((i, n)), kcls(i), s.gpr.len() == 16,
        step(ctx_of(e.img, e.seed, f.b), s) matches StepOut::Next(t1, _) && t1 == t,
    ensures
        gfr(i, s, t),
        kall(i) || (kst(i) is None && t.mem == s.mem)
            || (kst(i) is Some && exists|y: nat| t.mem == #[trigger] put_bytes(s.mem, ea(s, kst(i)->Some_0.0, wrap(f.b + (pc + n) as u64)),
                kst(i)->Some_0.1, y)),
{
    hide(step);
    hide(at_pc);
    lemma_exec_keep(e, f, pc, s, i, n, t);
    let u = s1_alu_mov(s, n);
    let l = crate::sem::exec_instr(ctx_of(e.img, e.seed, f.b), i, u)->Some_0.1;
    lemma_fk(ctx_of(e.img, e.seed, f.b), i, u, t, l);
    if let Some((m, nb)) = kst(i) {
        assert(ea(u, m, u.rip) == ea(s, m, wrap(f.b + (pc + n) as u64)));
    }
}

// ---- the slots a store spares ----

/// An `nb`-byte store (`nb <= 16`) at `m` keeps the slots `hit_at` spares (`sound_rel_mem::lemma_st_slots`'s first
/// clause, at the SSE widths).
#[verifier::spinoff_prover]
proof fn lemma_slots_n(e: Env, f: Frame, a: AbsSt, s: MState, t: MState, m: Mem, next: u64, nb: nat, y: nat)
    requires desc(e, f, a, s), rel_ok(e, f, a, s), 0 < nb <= 16, t.mem == put_bytes(s.mem, ea(s, m, wrap(f.b + next)), nb, y),
        acc(e, a, m, next, nb, true) is Some,
    ensures
        forall|p: int| in_slot(e, f, p) && !hit_at(e, a, m, next, nb, p) ==>
            #[trigger] read64(t, addr(f, Region::Stack, p)) == read64(s, addr(f, Region::Stack, p)),
{
    let (r, rg) = acc(e, a, m, next, nb, true)->Some_0;
    let x = ea(s, m, wrap(f.b + next));
    let o = lemma_acc_off(e, f, a, s, m, next, nb, true);
    lemma_span_mapped(e, f, s, r, o, x, nb);
    let u = put_st(s, x, nb, y);
    assert(t.mem == u.mem);
    assert forall|p: int| in_slot(e, f, p) && !hit_at(e, a, m, next, nb, p) implies
        #[trigger] read64(t, addr(f, Region::Stack, p)) == read64(s, addr(f, Region::Stack, p)) by {
        lemma_slot_kept(e, f, s, r, o, x, nb, y, p);
        assert(read64(t, addr(f, Region::Stack, p)) == read64(u, addr(f, Region::Stack, p)));
    }
}

/// `lemma_rep_spare` once the step is the string family's on the fetched state: the slot is kept.
#[verifier::spinoff_prover]
proof fn lemma_rep_spare_x(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, t: MState, p: i128)
    requires
        kall(i), desc(e, f, a, s), rel_ok(e, f, a, s), s.gpr.len() == 16, !rep_hit(e, a, i, p as int), in_slot(e, f, p as int),
        crate::sem_str::exec_str(ctx_of(e.img, e.seed, f.b), i, s1_alu_mov(s, n)) matches Some((t2, _)) && t2 == t,
    ensures read64(t, addr(f, Region::Stack, p as int)) == read64(s, addr(f, Region::Stack, p as int)),
{
    let ctx = ctx_of(e.img, e.seed, f.b);
    let u = s1_alu_mov(s, n);
    let w = rep_w(i);
    let eb = width_bytes(w);
    let (r, h) = rep_reg(e, a, Gpr::Rdi, eb as int, true)->Some_0;
    let lo = gpr(a, Gpr::Rdi).range.lo;
    let k = s.gpr[1] as nat;
    let x = s.gpr[7];
    assert(gpr_index(Gpr::Rcx) == 1 && gpr_index(Gpr::Rdi) == 7 && gpr_index(Gpr::Rsi) == 6);
    let o = crate::sound_sse_rep::lemma_rep_reg(e, f, a, s, Gpr::Rdi, eb, true, x, k);
    let nn = (k * eb) as nat;
    if k > 0 {
        crate::sound_acc::lemma_span_mapped(e, f, s, r, o, x, nn);
        crate::sound_sse_rep::lemma_mapped_dom(s, x, nn);
        if i is RepMovs {
            crate::sound_sse_cp::lemma_copy_props(s.mem, s.gpr[6], x, k, eb);
        } else {
            crate::sound_sse_cp::lemma_fill_props(s.mem, x, k, eb, s.gpr[0] as nat % crate::sem_core::wmod(w));
        }
    } else {
        assert(t.mem =~= s.mem);
    }
    let sl: (i128, AbsVal) = (p, a.gpr[0]);
    crate::sound_sse_rep::lemma_rep_kept(e, f, s, t.mem, r, o, x, nn, lo, h, sl);
    assert(MState { mem: t.mem, ..s }.mem == t.mem);
}

/// A slot outside `rep`'s written span (`!rep_hit`) keeps its bytes (REP-FRAME): the span is `post_rep`'s
/// (`sound_sse_rep::lemma_rep_reg`), and the bytes outside it are as they were (`lemma_copy_props`, `lemma_fill_props`,
/// `sound_sse_rep::lemma_rep_kept`).
#[verifier::spinoff_prover]
proof fn lemma_rep_spare(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, t: MState, p: i128)
    requires
        kall(i), at_pc(e, f, pc, s), insn_at(e.img, pc) == Some((i, n)), desc(e, f, a, s), rel_ok(e, f, a, s), s.gpr.len() == 16,
        step(ctx_of(e.img, e.seed, f.b), s) matches StepOut::Next(t1, _) && t1 == t, !rep_hit(e, a, i, p as int), in_slot(e, f, p as int),
    ensures read64(t, addr(f, Region::Stack, p as int)) == read64(s, addr(f, Region::Stack, p as int)),
{
    hide(step);
    lemma_exec_keep(e, f, pc, s, i, n, t);
    let ctx = ctx_of(e.img, e.seed, f.b);
    let u = s1_alu_mov(s, n);
    assert(crate::sem_str::exec_str(ctx, i, u) == crate::sem::exec_instr(ctx, i, u));
    lemma_rep_spare_x(e, f, pc, a, s, i, n, t, p);
}

/// A variable `kill_keep` spares is unchanged by the step.
#[verifier::spinoff_prover]
pub proof fn lemma_same_keep(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, t: MState, v: Var)
    requires
        kcls(i), at_pc(e, f, pc, s), insn_at(e.img, pc) == Some((i, n)), desc(e, f, a, s), rel_ok(e, f, a, s), s.gpr.len() == 16,
        step(ctx_of(e.img, e.seed, f.b), s) matches StepOut::Next(t1, _) && t1 == t, !kill_keep(e, i, (pc + n) as u64, a)(v),
    ensures same_at(e, f, s, t, v),
{
    hide(step);
    let next = (pc + n) as u64;
    lemma_step_keep(e, f, pc, s, i, n, t);
    match v {
        Var::G(r) => lemma_gpr_of(r),
        Var::S(p) => {
            if in_slot(e, f, p as int) {
                if kall(i) {
                    lemma_rep_spare(e, f, pc, a, s, i, n, t, p);
                } else { match kst(i) {
                    None => {
                        assert(t.mem == s.mem);
                        lemma_read64_frame(s, t, addr(f, Region::Stack, p as int));
                    },
                    Some((m, nb)) => {
                        assert(!hit_at(e, a, m, next, nb, p as int));
                        assert(acc(e, a, m, next, nb, true) is Some);
                        let y = choose|y: nat| t.mem == #[trigger] put_bytes(s.mem, ea(s, m, wrap(f.b + next)), nb, y);
                        lemma_slots_n(e, f, a, s, t, m, next, nb, y);
                    },
                } }
            }
        },
        Var::L(_) => {},
    }
}

/// `b2`'s facts are `kept` through the step, and they hold.
#[verifier::spinoff_prover]
proof fn lemma_keep_kept(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, t: MState, b: AbsSt, b2: AbsSt)
    requires
        kcls(i), at_pc(e, f, pc, s), insn_at(e.img, pc) == Some((i, n)), desc(e, f, a, s), rel_ok(e, f, a, s), s.gpr.len() == 16,
        step(ctx_of(e.img, e.seed, f.b), s) matches StepOut::Next(t1, _) && t1 == t, b.gpr.len() == 16, b2.gpr == b.gpr, b2.stk == b.stk,
        b2.rel == rel_post_keep(e, i, pc, n, a, b),
    ensures rel_ok(e, f, b2, t),
{
    hide(step);
    let kl = kill_keep(e, i, (pc + n) as u64, a);
    assert forall|v: Var| !kl(v) implies #[trigger] same_at(e, f, s, t, v) by {
        lemma_same_keep(e, f, pc, a, s, i, n, t, v);
    }
    lemma_rel_kill(e, f, a, b, b2, s, t, kl);
    reveal(rel_ok);
    assert(b2.rel == kept(a, b, kl));
}

/// `rel_post`'s arm for `kcls`.
#[verifier::spinoff_prover]
proof fn lemma_post_keep(e: Env, i: Instr, pc: u64, n: nat, a: AbsSt, j: int, b: AbsSt)
    requires kcls(i),
    ensures rel_post(e, i, pc, n, a, j, b) == rel_post_keep(e, i, pc, n, a, b),
{
    assert(!crate::rel_mem::mem_cls(i) && !crate::rel_alu::alu_cls(i) && !(i is Jcc || i is Cmov));
}

/// `sound::rel_one` for `rel_keep::kcls`.
#[verifier::spinoff_prover]
pub proof fn lemma_rel_keep(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires
        kcls(i), insn_at(e.img, pc) == Some((i, n)), post(e, i, pc, n, a) == Some(succ),
        at_pc(e, f, pc, s), desc(e, f, a, s), rel_ok(e, f, a, s),
        step(ctx_of(e.img, e.seed, f.b), s) matches StepOut::Next(t1, _) && t1 == t, at_succ(e, f, succ, j, t),
    ensures rel_ok(e, f, succ_at(e, i, pc, n, a, succ, j), t),
{
    hide(post);
    hide(step);
    let b = succ[j].1;
    let b2 = succ_at(e, i, pc, n, a, succ, j);
    assert(s.gpr.len() == 16);
    lemma_post_keep(e, i, pc, n, a, j, b);
    assert(b2.rel == rel_post_keep(e, i, pc, n, a, b));
    if b.gpr.len() != 16 {
        lemma_seed_rel(e, f, b2, t);
        return;
    }
    lemma_keep_kept(e, f, pc, a, s, i, n, t, b, b2);
}

} // verus!
