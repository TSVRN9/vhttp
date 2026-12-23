//! N1 flag facts are sound (docs/design/ct-asm.md §15.4, CT-ASM NUM-F): `judge_fact::fin` keeps `desc` and `agree`.
//! §15.4's `lemma_cmp_keep`, `lemma_res_flags`, `lemma_cmov_ref` and `lemma_setcc_ref` (with `lemma_slot_gen`, the
//! slot fact's) are joined by `lemma_fin1`/`lemma_fin2`, which the AluMov and ShArFl step lemmas call;
//! `lemma_fin_id` is the SseStr group's (no fact).
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_ctl::refine;
#[cfg(verus_keep_ghost)]
use crate::judge_fact::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::*;
#[cfg(verus_keep_ghost)]
use crate::judge_post::post_data;
#[cfg(verus_keep_ghost)]
use crate::seed::read64;
#[cfg(verus_keep_ghost)]
use crate::seed_wit::lemma_gpr_of;
#[cfg(verus_keep_ghost)]
use crate::sem::{exec_instr, Ctx, Flags, MState};
#[cfg(verus_keep_ghost)]
use crate::sem_alu::{alu_exec, alu_flags, alu_val};
#[cfg(verus_keep_ghost)]
use crate::sem_arith::un_val;
#[cfg(verus_keep_ghost)]
use crate::sem_core::*;
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_acc::{lemma_acc_off, lemma_span_mapped};
#[cfg(verus_keep_ghost)]
use crate::sound_alu_mov::lemma_flags_cmp_alu_mov;
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::lemma_read64_le;
#[cfg(verus_keep_ghost)]
use crate::sound_ctl_ref::lemma_refine_desc_ctl;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_cc::lemma_join_val_ok;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_mod_add_multiples_vanish, lemma_small_mod};
#[cfg(verus_keep_ghost)]
use crate::rel::rel_ok;
use vstd::prelude::*;

verus! {

// ---- persistence ----

/// `t` keeps what fact `c` reads of `s`: the flags, the registers it names, and (for a slot fact) memory.
pub open spec fn kept_by(c: CmpFact, s: MState, t: MState) -> bool {
    &&& t.flags == s.flags
    &&& forall|r: Gpr| #[trigger] names(c, r) ==> t.gpr[gpr_index(r) as int] == s.gpr[gpr_index(r) as int]
    &&& (c is Slot || c is SlotImm) ==> t.mem == s.mem
}

/// §15.4 `lemma_cmp_keep`: a step that writes neither the flags nor the fact's operands keeps `cmp_ok`.
pub proof fn lemma_cmp_keep(e: Env, f: Frame, c: CmpFact, s: MState, t: MState)
    requires cmp_ok(e, f, Some(c), s), kept_by(c, s, t),
    ensures cmp_ok(e, f, Some(c), t),
{
    assert(names(c, fact_reg(c)));
    match c {
        CmpFact::Cmp { b, .. } | CmpFact::Car { b, .. } => if let Opnd::Reg(y) = b { assert(names(c, y)); },
        CmpFact::Slot { .. } => {},
        _ => {},
    }
}

/// `lemma_keep_exec` for `Mov`: only this variant's arm of `exec_instr` unfolds.
proof fn lemma_keep_mov(ctx: Ctx, i: Instr, c: CmpFact, s: MState)
    requires i is Mov, keeps(i, c), exec_instr(ctx, i, s) is Some, s.gpr.len() == 16,
    ensures kept_by(c, s, exec_instr(ctx, i, s)->Some_0.0),
{
    let t = exec_instr(ctx, i, s)->Some_0.0;
    if let Instr::Mov { dst: Opnd::Reg(d), .. } = i { lemma_gpr_of(d); }
    assert forall|r: Gpr| #[trigger] names(c, r) implies t.gpr[gpr_index(r) as int] == s.gpr[gpr_index(r) as int] by {
        lemma_gpr_of(r);
    }
}

/// `lemma_keep_exec` for `Setcc`: only this variant's arm of `exec_instr` unfolds.
proof fn lemma_keep_setcc(ctx: Ctx, i: Instr, c: CmpFact, s: MState)
    requires i is Setcc, keeps(i, c), exec_instr(ctx, i, s) is Some, s.gpr.len() == 16,
    ensures kept_by(c, s, exec_instr(ctx, i, s)->Some_0.0),
{
    let t = exec_instr(ctx, i, s)->Some_0.0;
    if let Instr::Setcc { dst: Opnd::Reg(d), .. } = i { lemma_gpr_of(d); }
    assert forall|r: Gpr| #[trigger] names(c, r) implies t.gpr[gpr_index(r) as int] == s.gpr[gpr_index(r) as int] by {
        lemma_gpr_of(r);
    }
}

/// `lemma_keep_exec` for `Movx`: only this variant's arm of `exec_instr` unfolds.
proof fn lemma_keep_movx(ctx: Ctx, i: Instr, c: CmpFact, s: MState)
    requires i is Movx, keeps(i, c), exec_instr(ctx, i, s) is Some, s.gpr.len() == 16,
    ensures kept_by(c, s, exec_instr(ctx, i, s)->Some_0.0),
{
    let t = exec_instr(ctx, i, s)->Some_0.0;
    if let Instr::Movx { dst: d, .. } = i { lemma_gpr_of(d); }
    assert forall|r: Gpr| #[trigger] names(c, r) implies t.gpr[gpr_index(r) as int] == s.gpr[gpr_index(r) as int] by {
        lemma_gpr_of(r);
    }
}

/// `lemma_keep_exec` for `Lea`: only this variant's arm of `exec_instr` unfolds.
proof fn lemma_keep_lea(ctx: Ctx, i: Instr, c: CmpFact, s: MState)
    requires i is Lea, keeps(i, c), exec_instr(ctx, i, s) is Some, s.gpr.len() == 16,
    ensures kept_by(c, s, exec_instr(ctx, i, s)->Some_0.0),
{
    let t = exec_instr(ctx, i, s)->Some_0.0;
    if let Instr::Lea { dst: d, .. } = i { lemma_gpr_of(d); }
    assert forall|r: Gpr| #[trigger] names(c, r) implies t.gpr[gpr_index(r) as int] == s.gpr[gpr_index(r) as int] by {
        lemma_gpr_of(r);
    }
}

/// `lemma_keep_exec` for `Cmov`: only this variant's arm of `exec_instr` unfolds.
proof fn lemma_keep_cmov(ctx: Ctx, i: Instr, c: CmpFact, s: MState)
    requires i is Cmov, keeps(i, c), exec_instr(ctx, i, s) is Some, s.gpr.len() == 16,
    ensures kept_by(c, s, exec_instr(ctx, i, s)->Some_0.0),
{
    let t = exec_instr(ctx, i, s)->Some_0.0;
    if let Instr::Cmov { dst: d, .. } = i { lemma_gpr_of(d); }
    assert forall|r: Gpr| #[trigger] names(c, r) implies t.gpr[gpr_index(r) as int] == s.gpr[gpr_index(r) as int] by {
        lemma_gpr_of(r);
    }
}

/// An instruction `keeps` a fact: its step leaves what the fact reads.
pub proof fn lemma_keep_exec(ctx: Ctx, i: Instr, c: CmpFact, s: MState)
    requires keeps(i, c), exec_instr(ctx, i, s) is Some, s.gpr.len() == 16,
    ensures kept_by(c, s, exec_instr(ctx, i, s)->Some_0.0),
{
    match i {
        Instr::Mov { .. } => lemma_keep_mov(ctx, i, c, s),
        Instr::Setcc { .. } => lemma_keep_setcc(ctx, i, c, s),
        Instr::Movx { .. } => lemma_keep_movx(ctx, i, c, s),
        Instr::Lea { .. } => lemma_keep_lea(ctx, i, c, s),
        Instr::Cmov { .. } => lemma_keep_cmov(ctx, i, c, s),
        _ => {},
    }
}

/// A state that differs only in `rip` keeps the description.
pub proof fn lemma_desc_rip(e: Env, f: Frame, a: AbsSt, s: MState, t: MState)
    requires desc(e, f, a, s), t.gpr == s.gpr, t.xmm == s.xmm, t.flags == s.flags, t.mem == s.mem, t.wr == s.wr,
    ensures desc(e, f, a, t),
{
    assert(frame_ok(e, f, t));
    assert forall|j: int| 0 <= j < a.stk.len() implies slot_ok(e, f, #[trigger] a.stk[j], t) by {
        assert(slot_ok(e, f, a.stk[j], s));
        assert(read64(t, addr(f, Region::Stack, a.stk[j].0 as int)) == read64(s, addr(f, Region::Stack, a.stk[j].0 as int)));
    }
}

// ---- facts an instruction sets ----

/// A 32- or 64-bit write of `v` below `2^(8w)` leaves `v`.
pub proof fn lemma_merge_res(old: u64, w: Width, v: u64)
    requires w == Width::W4 || w == Width::W8, (v as nat) < wmod(w),
    ensures merge_gpr(old, w, v) == v,
{
    if w == Width::W4 {
        lemma_small_mod(v as nat, 0x1_0000_0000);
    }
}

/// ADD, SUB, AND, OR and XOR set ZF from their result.
pub proof fn lemma_alu_zf(op: Alu, w: Width, x: u64, y: u64)
    requires res_alu(op), w == Width::W4 || w == Width::W8,
    ensures
        (alu_val(op, w, x, y, false) as nat) < wmod(w),
        alu_flags(op, w, x, y, false, alu_val(op, w, x, y, false)).zf == Some(alu_val(op, w, x, y, false) as int % wmod(w) as int == 0),
{
    let m = wmod(w);
    let (xm, ym) = (x as nat % m, y as nat % m);
    if op is Add {
        lemma_small_mod(((xm + ym) % m) as nat, m);
    } else if op is Sub {
        assert(0 <= (xm as int - ym as int) % (m as int) < m);
        lemma_small_mod(((xm as int - ym as int) % (m as int)) as nat, m);
    } else {
        let r = alu_val(op, w, x, y, false);
        assert((r as nat) < m);
        lemma_small_mod(r as nat, m);
    }
}

/// INC, DEC and NEG set ZF from their result.
pub proof fn lemma_un_zf(op: Unary, w: Width, v: u64, fl: Flags, reg: bool)
    requires op is Inc || op is Dec || op is Neg, w == Width::W4 || w == Width::W8,
    ensures
        un_val(op, w, v, fl, reg) matches Some((r, g)) && (r as nat) < wmod(w) && g.zf == Some(r as int % wmod(w) as int == 0),
{
    let m = wmod(w);
    let x = v as nat % m;
    lemma_small_mod(1, m);
    lemma_small_mod(0, m);
    if op is Inc {
        lemma_small_mod(((x + 1) % m) as nat, m);
    } else if op is Dec {
        lemma_mod_add_multiples_vanish(x as int - 1, m as int);
        lemma_small_mod(((x + m - 1) as nat % m) as nat, m);
    } else {
        lemma_mod_add_multiples_vanish(-(x as int), m as int);
        lemma_small_mod(((m - x) as nat % m) as nat, m);
    }
}

/// The ALU half of `lemma_res_flags`.
#[verifier::spinoff_prover]
pub proof fn lemma_res_alu(ctx: Ctx, op: Alu, w: Width, r: Gpr, src: Opnd, s: MState)
    requires
        res_alu(op), w == Width::W4 || w == Width::W8, s.gpr.len() == 16,
        exec_instr(ctx, Instr::Alu { op, w, dst: Opnd::Reg(r), src }, s) is Some,
    ensures ({
        let t = exec_instr(ctx, Instr::Alu { op, w, dst: Opnd::Reg(r), src }, s)->Some_0.0;
        t.flags.zf == Some(t.gpr[gpr_index(r) as int] as int % wmod(w) as int == 0)
    }),
{
    lemma_gpr_of(r);
    let v = s.gpr[gpr_index(r) as int];
    let x = (v as nat % wmod(w)) as u64;
    let y = read_opnd(s, src, w, s.rip)->Some_0.0;
    assert(exec_instr(ctx, Instr::Alu { op, w, dst: Opnd::Reg(r), src }, s) == alu_exec(Instr::Alu { op, w, dst: Opnd::Reg(r), src }, s));
    lemma_alu_zf(op, w, x, y);
    lemma_merge_res(v, w, alu_val(op, w, x, y, false));
}

/// The INC/DEC/NEG half of `lemma_res_flags`.
#[verifier::spinoff_prover]
pub proof fn lemma_res_un(ctx: Ctx, op: Unary, w: Width, r: Gpr, s: MState)
    requires
        op is Inc || op is Dec || op is Neg, w == Width::W4 || w == Width::W8, s.gpr.len() == 16,
        exec_instr(ctx, Instr::Un { op, w, dst: Opnd::Reg(r) }, s) is Some,
    ensures ({
        let t = exec_instr(ctx, Instr::Un { op, w, dst: Opnd::Reg(r) }, s)->Some_0.0;
        t.flags.zf == Some(t.gpr[gpr_index(r) as int] as int % wmod(w) as int == 0)
    }),
{
    lemma_gpr_of(r);
    let v = s.gpr[gpr_index(r) as int];
    let x = (v as nat % wmod(w)) as u64;
    lemma_un_zf(op, w, x, s.flags, true);
    lemma_merge_res(v, w, un_val(op, w, x, s.flags, true)->Some_0.0);
}

/// The SHL/SHR half of `lemma_res_flags` (Sh-as-Res, §16.4): a nonzero masked count sets ZF from the result.
#[verifier::spinoff_prover]
pub proof fn lemma_res_sh(ctx: Ctx, op: Shift, w: Width, r: Gpr, count: Count, s: MState)
    requires
        op is Shl || op is Shr, w == Width::W4 || w == Width::W8, sh_nz(w, count), s.gpr.len() == 16,
        exec_instr(ctx, Instr::Sh { op, w, dst: Opnd::Reg(r), count }, s) is Some,
    ensures ({
        let t = exec_instr(ctx, Instr::Sh { op, w, dst: Opnd::Reg(r), count }, s)->Some_0.0;
        t.flags.zf == Some(t.gpr[gpr_index(r) as int] as int % wmod(w) as int == 0)
    }),
{
    hide(crate::sem::exec_alu);
    hide(crate::sem::exec_mov);
    hide(crate::sem::exec_ctl);
    hide(crate::sem::exec_arith);
    hide(crate::sem::exec_flag);
    hide(crate::sem::exec_sse);
    hide(crate::sem::exec_str);
    hide(rcl_ext);
    hide(sx);
    lemma_gpr_of(r);
    let i = Instr::Sh { op, w, dst: Opnd::Reg(r), count };
    let v = s.gpr[gpr_index(r) as int];
    let x = (v as nat % wmod(w)) as u64;
    let cnt = crate::sem_shift::count_val(s, count);
    let t2 = shift_count(w, cnt);
    let m = wmod(w);
    assert(t2 != 0);
    vstd::arithmetic::power2::lemma_pow2_pos(t2);
    let p = vstd::arithmetic::power2::pow2(t2);
    let xn = x as nat % m;
    assert(x as nat == v as nat % m);
    vstd::arithmetic::div_mod::lemma_mod_bound(v as int, m as int);
    lemma_small_mod(x as nat, m);
    let rv: nat = if op is Shl { (xn * p) % m } else { xn / p };
    if op is Shl {
        vstd::arithmetic::div_mod::lemma_mod_bound((xn * p) as int, m as int);
    } else {
        assert(xn / p <= xn) by (nonlinear_arith) requires p >= 1;
    }
    assert(shift_val(op, w, x, cnt, s.flags.cf == Some(true)) as nat == rv);
    let val = shift_val(op, w, x, cnt, s.flags.cf == Some(true));
    assert(exec_instr(ctx, i, s) == crate::sem_shift::exec_shift(ctx, i, s));
    lemma_merge_res(v, w, val);
    assert(flags_shift(op, w, x, cnt, s.flags).zf == Some(rv % m == 0));
    lemma_small_mod(rv, m);
}

/// §15.4 `lemma_res_flags`: after a 32- or 64-bit ADD, SUB, AND, OR, XOR, INC, DEC or NEG, or SHL or SHR by a nonzero
/// constant count, into `r`, ZF is `r == 0`.
pub proof fn lemma_res_flags(e: Env, f: Frame, ctx: Ctx, a: AbsSt, i: Instr, nx: u64, s: MState, w: Width, r: Gpr)
    requires gen(e, a, i, nx) == Some(CmpFact::Res { w, a: r }), exec_instr(ctx, i, s) is Some, s.gpr.len() == 16,
    ensures cmp_ok(e, f, Some(CmpFact::Res { w, a: r }), exec_instr(ctx, i, s)->Some_0.0),
{
    match i {
        Instr::Alu { op, src, .. } => lemma_res_alu(ctx, op, w, r, src, s),
        Instr::Un { op, .. } => lemma_res_un(ctx, op, w, r, s),
        Instr::Sh { op, count, .. } => lemma_res_sh(ctx, op, w, r, count, s),
        _ => {},
    }
}

/// C1's arithmetic (SDM ADD, SUB): the 64-bit sum's carry is `r < y`, the difference's borrow is `r + y >= 2^64`.
pub proof fn lemma_car_arith(sub: bool, x: u64, y: u64)
    ensures ({
        let m = wmod(Width::W8);
        let r: int = if sub { (x as int - y as int) % m as int } else { (x + y) as int % m as int };
        car_cf(sub, r, y as int) == if sub { x < y } else { x + y >= m }
    }),
{
    let m = wmod(Width::W8);
    assert(m == 0x1_0000_0000_0000_0000int);
    if sub {
        if x < y { lemma_mod_add_multiples_vanish(x as int - y as int, m as int); lemma_small_mod((x as int - y as int + m) as nat, m); }
        else { lemma_small_mod((x - y) as nat, m); }
    } else {
        if x + y >= m { lemma_mod_add_multiples_vanish(x + y - m, m as int); lemma_small_mod((x + y - m) as nat, m); }
        else { lemma_small_mod((x + y) as nat, m); }
    }
}

/// C1's step: a 64-bit `add r, b` or `sub r, b` writes the sum or difference to `r`, keeps `b`'s register, and sets
/// CF to the carry or borrow (`sem_alu::alu_exec`, `flags_add`/`flags_sub`).
#[verifier::spinoff_prover]
pub proof fn lemma_car_exec(ctx: Ctx, op: Alu, r: Gpr, b: Opnd, s: MState)
    requires
        op is Add || op is Sub, s.gpr.len() == 16, b is Imm || (b matches Opnd::Reg(q) && q != r),
        exec_instr(ctx, Instr::Alu { op, w: Width::W8, dst: Opnd::Reg(r), src: b }, s) is Some,
    ensures ({
        let t = exec_instr(ctx, Instr::Alu { op, w: Width::W8, dst: Opnd::Reg(r), src: b }, s)->Some_0.0;
        let (x, y) = (s.gpr[gpr_index(r) as int], read_opnd(s, b, Width::W8, s.rip)->Some_0.0);
        &&& t.gpr[gpr_index(r) as int] == alu_val(op, Width::W8, x, y, false)
        &&& opv(b, t.gpr) == Some(y as int)
        &&& t.flags.cf == Some(if op is Sub { x < y } else { x + y >= wmod(Width::W8) })
    }),
{
    hide(crate::sem::exec_mov);
    hide(crate::sem::exec_ctl);
    hide(crate::sem::exec_arith);
    hide(crate::sem::exec_flag);
    hide(crate::sem::exec_sse);
    hide(crate::sem::exec_str);
    hide(crate::sem::exec_shift);
    let w = Width::W8;
    let i = Instr::Alu { op, w, dst: Opnd::Reg(r), src: b };
    lemma_gpr_of(r);
    let m = wmod(w);
    let x = s.gpr[gpr_index(r) as int];
    let y = read_opnd(s, b, w, s.rip)->Some_0.0;
    assert(exec_instr(ctx, i, s) == alu_exec(i, s));
    lemma_small_mod(x as nat, m);
    lemma_small_mod(y as nat, m);
    lemma_merge_res(x, w, alu_val(op, w, x, y, false));
    if let Opnd::Reg(q) = b {
        lemma_gpr_of(q);
    }
}

/// The instruction a carry fact comes from (`gen`).
proof fn lemma_gen_car(e: Env, a: AbsSt, i: Instr, nx: u64, r: Gpr, b: Opnd, sub: bool)
    requires gen(e, a, i, nx) == Some(CmpFact::Car { a: r, b, sub }),
    ensures
        i == (Instr::Alu { op: if sub { Alu::Sub } else { Alu::Add }, w: Width::W8, dst: Opnd::Reg(r), src: b }),
        b is Imm || (b matches Opnd::Reg(q) && q != r),
{
}

/// C1: after a 64-bit `add r, b` or `sub r, b` (`b` a register other than `r`, or an immediate), ZF is `r == 0` and CF
/// is `car_cf` of `r` and `b` (SDM ADD, SUB: CF the carry out, the borrow).
#[verifier::spinoff_prover]
pub proof fn lemma_car_gen(e: Env, f: Frame, ctx: Ctx, a: AbsSt, i: Instr, nx: u64, s: MState, r: Gpr, b: Opnd, sub: bool)
    requires gen(e, a, i, nx) == Some(CmpFact::Car { a: r, b, sub }), exec_instr(ctx, i, s) is Some, s.gpr.len() == 16,
    ensures cmp_ok(e, f, Some(CmpFact::Car { a: r, b, sub }), exec_instr(ctx, i, s)->Some_0.0),
{
    hide(gen);
    hide(exec_instr);
    lemma_gen_car(e, a, i, nx, r, b, sub);
    let op = if sub { Alu::Sub } else { Alu::Add };
    lemma_res_alu(ctx, op, Width::W8, r, b, s);
    lemma_car_exec(ctx, op, r, b, s);
    let (x, y) = (s.gpr[gpr_index(r) as int], read_opnd(s, b, Width::W8, s.rip)->Some_0.0);
    lemma_small_mod(x as nat, wmod(Width::W8));
    lemma_small_mod(y as nat, wmod(Width::W8));
    lemma_car_arith(sub, x, y);
    reveal(car_ok);
}

/// An 8-byte read of `m` at the exact stack slot `o` reads the slot, inside the stack.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_read(e: Env, f: Frame, a: AbsSt, s: MState, m: Mem, nx: u64, o: i128)
    requires desc(e, f, a, s), rel_ok(e, f, a, s), s.rip == wrap(f.b + nx), slot_off(e, a, m, nx) == Some(o),
    ensures
        in_reg(e, f, Region::Stack, o as int) && in_reg(e, f, Region::Stack, o + 7),
        read64(mem_st(s.mem), addr(f, Region::Stack, o as int)) matches Some(y)
            && read_opnd(s, Opnd::Mem(m), Width::W8, s.rip) matches Some((v, _)) && v == y,
{
    let p = lemma_acc_off(e, f, a, s, m, nx, 8, false);
    let ad = ea(s, m, wrap(f.b + nx));
    lemma_span_mapped(e, f, s, Region::Stack, p, ad, 8);
    lemma_read64_le(s, ad);
    lemma_mem_st(s, ad);
    assert(in_reg(e, f, Region::Stack, o + 0) && in_reg(e, f, Region::Stack, o + 7));
}

/// The slot fact: a 64-bit `cmp` of a register with the exact stack slot `o` leaves `slot_cmp`.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_gen(e: Env, f: Frame, ctx: Ctx, a: AbsSt, i: Instr, nx: u64, s: MState, x: Gpr, o: i128, swap: bool)
    requires
        desc(e, f, a, s), rel_ok(e, f, a, s), s.rip == wrap(f.b + nx), gen(e, a, i, nx) == Some(CmpFact::Slot { a: x, o, swap }),
        exec_instr(ctx, i, s) is Some,
    ensures cmp_ok(e, f, Some(CmpFact::Slot { a: x, o, swap }), exec_instr(ctx, i, s)->Some_0.0),
{
    hide(desc);
    reveal(slot_cmp);
    let m: Mem = match i {
        Instr::Alu { dst: Opnd::Mem(m), .. } => m,
        Instr::Alu { src: Opnd::Mem(m), .. } => m,
        _ => arbitrary(),
    };
    lemma_slot_read(e, f, a, s, m, nx, o);
    lemma_gpr_of(x);
    let t = exec_instr(ctx, i, s)->Some_0.0;
    assert(exec_instr(ctx, i, s) == alu_exec(i, s));
    let y = read64(mem_st(s.mem), addr(f, Region::Stack, o as int))->Some_0;
    let xv = s.gpr[gpr_index(x) as int];
    lemma_small_mod(xv as nat, 0x1_0000_0000_0000_0000);
    if swap {
        lemma_flags_cmp_alu_mov(Width::W8, y, xv);
    } else {
        lemma_flags_cmp_alu_mov(Width::W8, xv, y);
    }
    assert(t.mem == s.mem && t.gpr == s.gpr);
}

/// The slot-immediate fact: a 64-bit `cmp` of the exact stack slot `o` with `k` leaves `slot_cmp` against `k`.
#[verifier::spinoff_prover]
pub proof fn lemma_simm_gen(e: Env, f: Frame, ctx: Ctx, a: AbsSt, i: Instr, nx: u64, s: MState, o: i128, k: i64)
    requires
        desc(e, f, a, s), rel_ok(e, f, a, s), s.rip == wrap(f.b + nx), gen(e, a, i, nx) == Some(CmpFact::SlotImm { o, k }),
        exec_instr(ctx, i, s) is Some,
    ensures cmp_ok(e, f, Some(CmpFact::SlotImm { o, k }), exec_instr(ctx, i, s)->Some_0.0),
{
    hide(desc);
    reveal(slot_cmp);
    let m: Mem = match i { Instr::Alu { dst: Opnd::Mem(m), .. } => m, _ => arbitrary() };
    lemma_slot_read(e, f, a, s, m, nx, o);
    let t = exec_instr(ctx, i, s)->Some_0.0;
    assert(exec_instr(ctx, i, s) == alu_exec(i, s));
    let y = read64(mem_st(s.mem), addr(f, Region::Stack, o as int))->Some_0;
    lemma_flags_cmp_alu_mov(Width::W8, y, imm64(k));
    assert(t.mem == s.mem && t.gpr == s.gpr);
}

// ---- CMOVcc and SETcc ----

/// §15.4 `lemma_cmov_ref`: CMOVcc's result is described by the join of the two refined operands.
pub proof fn lemma_cmov_ref(e: Env, f: Frame, ctx: Ctx, a: AbsSt, cc: Cond, w: Width, dst: Gpr, y: Gpr, v1: AbsVal, s: MState)
    requires
        desc(e, f, a, s), exec_instr(ctx, Instr::Cmov { c: cc, w, dst, src: Opnd::Reg(y) }, s) is Some,
        w == Width::W4 || w == Width::W8, nat_in(gpr(refine(a, cc, true), y), w), nat_in(gpr(refine(a, cc, false), dst), w),
    ensures
        val_ok(f, cmov_ref(a, cc, w, dst, y, v1), exec_instr(ctx, Instr::Cmov { c: cc, w, dst, src: Opnd::Reg(y) }, s)->Some_0.0.gpr[gpr_index(dst) as int]),
{
    lemma_gpr_of(dst);
    lemma_gpr_of(y);
    let t = exec_instr(ctx, Instr::Cmov { c: cc, w, dst, src: Opnd::Reg(y) }, s)->Some_0.0;
    let (vt, vf) = (gpr(refine(a, cc, true), y), gpr(refine(a, cc, false), dst));
    let b = cond(cc, s.flags)->Some_0;
    lemma_refine_desc_ctl(e, f, a, s, cc, b);
    let k = if b { gpr_index(y) as int } else { gpr_index(dst) as int };
    let z = s.gpr[k];
    assert(val_ok(f, refine(a, cc, b).gpr[k], z));
    lemma_small_mod(z as nat, wmod(w));
    lemma_merge_res(s.gpr[gpr_index(dst) as int], w, z);
    assert(t.gpr[gpr_index(dst) as int] == z);
    lemma_join_val_ok(f, vt, vf, z);
}

/// §15.4 `lemma_setcc_ref`: as `lemma_cmov_ref`, for SETcc: a decided condition is the run's.
pub proof fn lemma_setcc_ref(e: Env, f: Frame, ctx: Ctx, a: AbsSt, cc: Cond, r: Gpr, v1: AbsVal, s: MState)
    requires
        desc(e, f, a, s), exec_instr(ctx, Instr::Setcc { c: cc, dst: Opnd::Reg(r) }, s) is Some, decided(a, cc) is Some,
        gpr(a, r).kind is Num, 0 <= gpr(a, r).range.lo, gpr(a, r).range.hi < 256,
    ensures
        val_ok(f, setcc_ref(a, cc, r, v1), exec_instr(ctx, Instr::Setcc { c: cc, dst: Opnd::Reg(r) }, s)->Some_0.0.gpr[gpr_index(r) as int]),
{
    lemma_gpr_of(r);
    let t = exec_instr(ctx, Instr::Setcc { c: cc, dst: Opnd::Reg(r) }, s)->Some_0.0;
    let b = cond(cc, s.flags)->Some_0;
    let fc = a.cmp->Some_0;
    lemma_refine_desc_ctl(e, f, a, s, cc, b);
    let rb = refine(a, cc, b);
    lemma_gpr_of(fact_reg(fc));
    let kf = gpr_index(fact_reg(fc)) as int;
    assert(val_ok(f, rb.gpr[kf], s.gpr[kf]));
    if gpr(rb, fact_reg(fc)).kind is Ptr {
        let q = choose|q: int| #[trigger] ptr_off(f, gpr(rb, fact_reg(fc)).kind->Ptr_0, q, s.gpr[kf])
            && gpr(rb, fact_reg(fc)).range.lo <= q <= gpr(rb, fact_reg(fc)).range.hi && lt_ok(f, gpr(rb, fact_reg(fc)).range.lt, q);
    }
    if gpr(rb, fact_reg(fc)).kind is Num { crate::sound_val::lemma_win_val(f, gpr(rb, fact_reg(fc)), s.gpr[kf]); }
    assert(!dead(rb, fc));
    assert(decided(a, cc) == Some(b));
    let old = s.gpr[gpr_index(r) as int];
    assert(val_ok(f, gpr(a, r), old));
    lemma_small_mod(old as nat, 0x100);
}

// ---- `fin` ----

/// `a` with its GPR `d` replaced by a claim that holds still describes the state.
pub proof fn lemma_desc_set(e: Env, f: Frame, a: AbsSt, d: Gpr, v: AbsVal, t: MState)
    requires desc(e, f, a, t), val_ok(f, v, t.gpr[gpr_index(d) as int]),
    ensures desc(e, f, set_gpr(a, d, v), t),
{
    lemma_gpr_of(d);
    let b = set_gpr(a, d, v);
    assert forall|k: int| 0 <= k < 16 implies val_ok(f, #[trigger] b.gpr[k], t.gpr[k]) by {
        if k != gpr_index(d) as int { assert(b.gpr[k] == a.gpr[k]); }
    }
    assert forall|j: int| 0 <= j < b.stk.len() implies slot_ok(e, f, #[trigger] b.stk[j], t) by {
        assert(slot_ok(e, f, a.stk[j], t));
    }
    assert forall|k: int| 0 <= k < 6 implies flag_ok(#[trigger] b.flags[k], flag_at(t.flags, k)) by {
        assert(flag_ok(a.flags[k], flag_at(t.flags, k)));
    }
}

/// The flags' origin `fin` sets holds after the step.
#[verifier::spinoff_prover]
pub proof fn lemma_fin_cmp(e: Env, f: Frame, ctx: Ctx, i: Instr, nx: u64, a: AbsSt, a1: AbsSt, s: MState)
    requires
        desc(e, f, a, s), rel_ok(e, f, a, s), s.rip == wrap(f.b + nx), exec_instr(ctx, i, s) is Some,
        cmp_ok(e, f, a1.cmp, exec_instr(ctx, i, s)->Some_0.0),
    ensures cmp_ok(e, f, fin_cmp(e, a, i, nx, a1.cmp), exec_instr(ctx, i, s)->Some_0.0),
{
    let t = exec_instr(ctx, i, s)->Some_0.0;
    if a1.cmp is None {
        match gen(e, a, i, nx) {
            Some(CmpFact::Res { w, a: r }) => lemma_res_flags(e, f, ctx, a, i, nx, s, w, r),
            Some(CmpFact::Slot { a: x, o, swap }) => lemma_slot_gen(e, f, ctx, a, i, nx, s, x, o, swap),
            Some(CmpFact::SlotImm { o, k }) => lemma_simm_gen(e, f, ctx, a, i, nx, s, o, k),
            Some(CmpFact::Car { a: r, b, sub }) => lemma_car_gen(e, f, ctx, a, i, nx, s, r, b, sub),
            Some(_) => {
                assert(false) by { assert(gen(e, a, i, nx) is None || gen(e, a, i, nx)->Some_0 is Res || gen(e, a, i, nx)->Some_0 is Slot); }
            },
            None => if a.cmp is Some && keeps(i, a.cmp->Some_0) {
                lemma_keep_exec(ctx, i, a.cmp->Some_0, s);
                lemma_cmp_keep(e, f, a.cmp->Some_0, s, t);
            } else if a.cmp is Some && a.cmp->Some_0 is Car {
                let c = CmpFact::Res { w: Width::W8, a: a.cmp->Some_0->Car_a };
                if keeps(i, c) {
                    assert(cmp_ok(e, f, Some(c), s)) by { reveal(car_ok); }
                    lemma_keep_exec(ctx, i, c, s);
                    lemma_cmp_keep(e, f, c, s, t);
                }
            },
        }
    }
}

/// `post_data`'s state with `fin`'s origin: the description of `t` stays.
pub proof fn lemma_desc_cmp(e: Env, f: Frame, a1: AbsSt, c: Option<CmpFact>, t: MState)
    requires desc(e, f, a1, t), cmp_ok(e, f, c, t),
    ensures desc(e, f, AbsSt { cmp: c, ..a1 }, t),
{
    let b = AbsSt { cmp: c, ..a1 };
    assert forall|j: int| 0 <= j < b.stk.len() implies slot_ok(e, f, #[trigger] b.stk[j], t) by {
        assert(slot_ok(e, f, a1.stk[j], t));
    }
}

/// One run: `fin` of `post_data`'s state describes the step's state.
#[verifier::spinoff_prover]
pub proof fn lemma_fin1(e: Env, f: Frame, ctx: Ctx, i: Instr, nx: u64, a: AbsSt, s: MState)
    requires
        desc(e, f, a, s), rel_ok(e, f, a, s), s.rip == wrap(f.b + nx), post_data(e, i, nx, AbsSt { cmp: None, ..a }) is Some,
        exec_instr(ctx, i, s) is Some,
        desc(e, f, post_data(e, i, nx, AbsSt { cmp: None, ..a })->Some_0, exec_instr(ctx, i, s)->Some_0.0),
    ensures
        desc(e, f, fin(e, i, nx, a, post_data(e, i, nx, AbsSt { cmp: None, ..a })->Some_0), exec_instr(ctx, i, s)->Some_0.0),
{
    reveal(fin);
    let a1 = post_data(e, i, nx, AbsSt { cmp: None, ..a })->Some_0;
    let t = exec_instr(ctx, i, s)->Some_0.0;
    let c = fin_cmp(e, a, i, nx, a1.cmp);
    lemma_fin_cmp(e, f, ctx, i, nx, a, a1, s);
    lemma_desc_cmp(e, f, a1, c, t);
    let a2 = AbsSt { cmp: c, ..a1 };
    match i {
        Instr::Cmov { c: cc, w, dst, src: Opnd::Reg(y) } => if a1.gpr.len() == 16 {
            lemma_gpr_of(dst);
            let v1 = gpr(a1, dst);
            if (w == Width::W4 || w == Width::W8) && nat_in(gpr(refine(a, cc, true), y), w) && nat_in(gpr(refine(a, cc, false), dst), w) {
                lemma_cmov_ref(e, f, ctx, a, cc, w, dst, y, v1, s);
            }
            lemma_desc_set(e, f, a2, dst, cmov_ref(a, cc, w, dst, y, v1), t);
        },
        Instr::Setcc { c: cc, dst: Opnd::Reg(r) } => if a1.gpr.len() == 16 {
            lemma_gpr_of(r);
            let v1 = gpr(a1, r);
            let old = gpr(a, r);
            if decided(a, cc) is Some && old.kind is Num && 0 <= old.range.lo && old.range.hi < 256 {
                lemma_setcc_ref(e, f, ctx, a, cc, r, v1, s);
            }
            lemma_desc_set(e, f, a2, r, setcc_ref(a, cc, r, v1), t);
        },
        _ => {},
    }
}

/// Two runs: `fin` changes no claim's lanes, so the runs stay related.
pub proof fn lemma_fin2(e: Env, f: Frame, i: Instr, nx: u64, a: AbsSt, a1: AbsSt, t1: MState, t2: MState)
    requires agree(e, f, a1, t1, t2),
    ensures agree(e, f, fin(e, i, nx, a, a1), t1, t2),
{
    reveal(fin);
    let b = fin(e, i, nx, a, a1);
    assert(b.flags == a1.flags && b.xmm == a1.xmm && b.mem == a1.mem && b.stk == a1.stk);
    assert forall|k: int| 0 <= k < 16 implies lanes_eq((#[trigger] b.gpr[k]).sec, t1.gpr[k], t2.gpr[k]) by {
        assert(lanes_eq(a1.gpr[k].sec, t1.gpr[k], t2.gpr[k]));
        assert(b.gpr[k].sec == a1.gpr[k].sec);
    }
    assert forall|r: Region, o: int| #[trigger] pub_at(b, r, o) && in_reg(e, f, r, o)
        implies t1.mem[addr(f, r, o)] == t2.mem[addr(f, r, o)] by {
        assert(pub_at(a1, r, o));
    }
    assert forall|j: int| 0 <= j < b.stk.len() implies slot_eq(e, f, #[trigger] b.stk[j], t1, t2) by {
        assert(slot_eq(e, f, a1.stk[j], t1, t2));
    }
}

/// SSE, `rep` string, PUSH and POP instructions set no fact: `fin` is `post_data`'s state.
pub proof fn lemma_fin_id(e: Env, i: Instr, nx: u64, a: AbsSt, a1: AbsSt)
    requires i is Sse || i is RepMovs || i is RepStos || i is Push || i is Pop,
    ensures fin(e, i, nx, a, a1) == a1,
{
    reveal(fin);
}

} // verus!
