//! CT-ASM GDOM ADD-SLOT (docs/design/ct-asm.md §16.3 `p_xfer`): 64-bit `add m, d` or `sub m, d` of a stack slot the
//! state names (`gdom_prem::slot_sum`) leaves `d' = d ± S(o)` over the representatives (SDM ADD, SUB).
use crate::gdom::*;
use crate::rel::Var;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_eff::{lemma_ctx_parts, lemma_gl3};
#[cfg(verus_keep_ghost)]
use crate::gdom_prem::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_sound::*;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{acc, Env};
#[cfg(verus_keep_ghost)]
use crate::rel::{rep, val};
#[cfg(verus_keep_ghost)]
use crate::rel_alu::{ex2, gi, Aff};
#[cfg(verus_keep_ghost)]
use crate::rel_mem::reload;
#[cfg(verus_keep_ghost)]
use crate::seed_wit::lemma_gpr_of;
#[cfg(verus_keep_ghost)]
use crate::sem::{step, MState, StepOut};
#[cfg(verus_keep_ghost)]
use crate::sem_core::{ea, read_mem, read_opnd, wrap};
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_alu_mov::s1_alu_mov;
#[cfg(verus_keep_ghost)]
use crate::sound_rel_alu::{lemma_ex2, lemma_exec_alu};
#[cfg(verus_keep_ghost)]
use crate::sound_rel_mem::lemma_ld_slot;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::slot_at;
#[cfg(verus_keep_ghost)]
use crate::theorem::ctx_of;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_small_mod;

verus! {

/// 64-bit ADD and SUB are the sum and the difference mod 2^64.
proof fn lemma_sum_alu(op: Alu, x: u64, y: u64)
    requires op == Alu::Add || op == Alu::Sub,
    ensures crate::sem_alu::alu_val(op, Width::W8, x, y, false) == wrap(1 * x + (if op == Alu::Add { 1int } else { -1int }) * y + 0),
{
    lemma_small_mod(x as nat, 0x1_0000_0000_0000_0000nat);
    lemma_small_mod(y as nat, 0x1_0000_0000_0000_0000nat);
    let m = 0x1_0000_0000_0000_0000int;
    assert(1 * x + (if op == Alu::Add { 1int } else { -1int }) * y + 0 == if op == Alu::Add { x + y } else { x - y })
        by (nonlinear_arith) requires op == Alu::Add || op == Alu::Sub;
    vstd::arithmetic::div_mod::lemma_mod_bound(x + y, m);
    vstd::arithmetic::div_mod::lemma_mod_bound(x - y, m);
}

/// `add m, d` (`sub`) writes the 64-bit sum (difference) of `d` and the eight bytes at `m`.
#[verifier::spinoff_prover]
proof fn lemma_sum_val(u: MState, t: MState, op: Alu, d: Gpr, m: Mem) -> (y: u64)
    requires op == Alu::Add || op == Alu::Sub, u.gpr.len() == 16,
        crate::sem_alu::alu_exec(Instr::Alu { op, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Mem(m) }, u) matches Some((t2, _)) && t2 == t,
    ensures read_mem(u, ea(u, m, u.rip), 8) matches Some(v) && y == v as u64,
        t.gpr[gi(d)] == wrap(1 * u.gpr[gi(d)] + (if op == Alu::Add { 1int } else { -1int }) * y + 0),
{
    hide(read_mem);
    hide(ea);
    hide(crate::sem_alu::alu_flags);
    lemma_gpr_of(d);
    let i = Instr::Alu { op, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Mem(m) };
    let b = read_opnd(u, Opnd::Mem(m), Width::W8, u.rip);
    assert(b is Some);
    let y = b->Some_0.0;
    let x = u.gpr[gi(d)];
    lemma_small_mod(x as nat, 0x1_0000_0000_0000_0000nat);
    lemma_small_mod(y as nat, 0x1_0000_0000_0000_0000nat);
    assert(read_opnd(u, Opnd::Reg(d), Width::W8, u.rip)->Some_0.0 == x);
    let r = crate::sem_alu::alu_val(op, Width::W8, x, y, false);
    lemma_sum_alu(op, x, y);
    assert(t.gpr[gi(d)] == r) by {
        assert(crate::sem_core::merge_gpr(x, Width::W8, r) == r);
    }
    y
}

/// `slot_sum` holds over the step.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_sum(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j),
    ensures forall|q: int| 0 <= q < slot_sum(e, i, (pc + n) as u64, a, succ[j].1).len()
        ==> gzero(nu2(e, f, a, s, succ[j].1, t), #[trigger] slot_sum(e, i, (pc + n) as u64, a, succ[j].1)[q]),
{
    hide(step);
    hide(read_mem);
    hide(crate::sem_alu::alu_exec);
    hide(gctx);
    hide(desc);
    hide(ex2);
    hide(ea);
    hide(nu2);
    let next = (pc + n) as u64;
    if slot_sum(e, i, next, a, succ[j].1).len() > 0 {
        if let Instr::Alu { op, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Mem(m) } = i {
            lemma_slot_sum1(e, f, pc, a, s, i, n, succ, t, j, op, d, m);
        }
    }
}

/// What a `slot_sum` that holds an equation says: the slot `m` names, its value, and the equation.
#[verifier::spinoff_prover]
proof fn lemma_slot_sum_syn(e: Env, i: Instr, next: u64, a: AbsSt, b: AbsSt, op: Alu, d: Gpr, m: Mem) -> (r: (Range, AbsVal))
    requires i == (Instr::Alu { op, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Mem(m) }), slot_sum(e, i, next, a, b).len() > 0,
    ensures op == Alu::Add || op == Alu::Sub,
        acc(e, a, m, next, 8, false) == Some((Region::Stack, r.0)), crate::taint_ops::exact(r.0),
        slot_at(a.stk, r.0.lo as int) == Some(r.1),
        ({ let sz: i64 = if op == Alu::Add { 1 } else { -1i64 };
            &&& ex2(b.gpr[gi(d)], Aff { y: d, sy: 1, z: d, sz, c: 0 }, a.gpr[gi(d)], r.1)
            &&& slot_sum(e, i, next, a, b) == seq![eq0(seq![(EV::Post(Var::G(d)), 1int), (EV::Pre(Var::G(d)), -1int), (EV::Pre(Var::S(r.0.lo)), -(sz as int))], 0)]
        }),
{
    hide(ex2);
    let rg = acc(e, a, m, next, 8, false)->Some_0.1;
    (rg, slot_at(a.stk, rg.lo as int)->Some_0)
}

#[verifier::spinoff_prover]
proof fn lemma_slot_sum1(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int,
    op: Alu, d: Gpr, m: Mem)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j), i == (Instr::Alu { op, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Mem(m) }),
        slot_sum(e, i, (pc + n) as u64, a, succ[j].1).len() > 0,
    ensures gzero(nu2(e, f, a, s, succ[j].1, t), slot_sum(e, i, (pc + n) as u64, a, succ[j].1)[0]),
        slot_sum(e, i, (pc + n) as u64, a, succ[j].1).len() == 1,
{
    hide(step);
    hide(read_mem);
    hide(crate::sem_alu::alu_exec);
    hide(at_pc);
    hide(slot_sum);
    hide(slot_at);
    hide(desc);
    hide(ex2);
    hide(ea);
    hide(rep);
    hide(crate::judge_post::post);
    hide(crate::judge::insn_at);
    let b = succ[j].1;
    let next = (pc + n) as u64;
    lemma_ctx_parts(e, f, pc, a, s, i, n, succ, t, j);
    let (rg, v) = lemma_slot_sum_syn(e, i, next, a, b, op, d, m);
    let y = lemma_sum_step(e, f, pc, s, i, n, t, op, d, m);
    lemma_ld_slot(e, f, a, s, m, next, rg);
    let sz: i64 = if op == Alu::Add { 1 } else { -1i64 };
    let x = Aff { y: d, sy: 1, z: d, sz, c: 0 };
    lemma_gpr_of(d);
    lemma_slot_val(e, f, a, s, rg.lo, v, y);
    let g = gi(d);
    assert(x.sy * s.gpr[g] + x.sz * y + x.c == 1 * s.gpr[g] + (if op == Alu::Add { 1int } else { -1int }) * y + 0);
    lemma_ex2(f, b.gpr[g], x, a.gpr[g], v, t.gpr[g], s.gpr[g], y);
    let nn = nu2(e, f, a, s, b, t);
    lemma_gl3(nn, EV::Post(Var::G(d)), 1, EV::Pre(Var::G(d)), -1, EV::Pre(Var::S(rg.lo)), -(sz as int));
}

/// The step's register `d`: `d ± y`, `y` the eight bytes `m` reads.
#[verifier::spinoff_prover]
proof fn lemma_sum_step(e: Env, f: Frame, pc: u64, s: MState, i: Instr, n: nat, t: MState, op: Alu, d: Gpr, m: Mem) -> (y: u64)
    requires at_pc(e, f, pc, s), crate::judge::insn_at(e.img, pc) == Some((i, n)), s.gpr.len() == 16, op == Alu::Add || op == Alu::Sub,
        i == (Instr::Alu { op, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Mem(m) }),
        step(ctx_of(e.img, e.seed, f.b), s) matches StepOut::Next(t1, _) && t1 == t,
    ensures read_mem(s, ea(s, m, wrap(f.b + (pc + n) as u64)), 8) matches Some(v) && y == v as u64,
        t.gpr[gi(d)] == wrap(1 * s.gpr[gi(d)] + (if op == Alu::Add { 1int } else { -1int }) * y + 0),
{
    hide(step);
    hide(read_mem);
    hide(crate::sem_alu::alu_exec);
    hide(at_pc);
    hide(ea);
    lemma_exec_alu(e, f, pc, s, i, n, t);
    lemma_same_read(e, f, pc, s, i, n, m);
    lemma_sum_val(s1_alu_mov(s, n), t, op, d, m)
}

/// The fetched state reads `m` where `s` does.
#[verifier::spinoff_prover]
proof fn lemma_same_read(e: Env, f: Frame, pc: u64, s: MState, i: Instr, n: nat, m: Mem)
    requires at_pc(e, f, pc, s), crate::judge::insn_at(e.img, pc) == Some((i, n)),
    ensures ({ let u = s1_alu_mov(s, n);
        &&& u.gpr == s.gpr && u.mem == s.mem
        &&& read_mem(u, ea(u, m, u.rip), 8) == read_mem(s, ea(s, m, wrap(f.b + (pc + n) as u64)), 8) }),
{
    crate::sound_alu_mov::lemma_insn_len_alu_mov(e.img, pc, i, n);
    crate::sound_alu_mov::lemma_rip_alu_mov(f, pc, n, s.rip);
}

/// A named slot's value is described by its claim.
#[verifier::spinoff_prover]
proof fn lemma_slot_val(e: Env, f: Frame, a: AbsSt, s: MState, o: i128, v: AbsVal, y: u64)
    requires desc(e, f, a, s), slot_at(a.stk, o as int) == Some(v), crate::rel::in_slot(e, f, o as int),
        crate::seed::read64(s, addr(f, Region::Stack, o as int)) == Some(y),
    ensures val_ok(f, v, y), val(e, f, a, s, Var::S(o)) == rep(f, v, y),
{
    let k = crate::sound_rd::lemma_slot_at(a.stk, o as int);
    assert(slot_ok(e, f, a.stk[k], s));
}

} // verus!
