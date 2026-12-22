//! The values the panic path's checker (`ef_die`) follows through an instruction: moves, LEA, PUSH, POP, the calls and jumps, and
//! ADD, SUB, CMP and INC on whole registers. What an instruction leaves alone is `stk_fx`'s.
#[cfg(verus_keep_ghost)]
use crate::{grp_alu::*, grp_arith::*, grp_arith_val::*, grp_ctl::*, grp_flag::*, grp_mov::*, grp_shift::*, grp_sse::*};
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::exec_instr;
#[cfg(verus_keep_ghost)]
use crate::stk_fx::*;
use vstd::prelude::*;

verus! {

/// `i` may store.
pub open spec fn stores(i: Instr) -> bool {
    match i {
        Instr::Alu { dst, .. } | Instr::Mov { dst, .. } | Instr::Sh { dst, .. } | Instr::Shd { dst, .. } | Instr::Un { dst, .. }
            | Instr::Bit { dst, .. } | Instr::Setcc { dst, .. } | Instr::Sse { dst, .. } => dst is Mem,
        Instr::Xchg { a, .. } => a is Mem,
        _ => false,
    }
}

pub fn stores_x(i: &Instr) -> (r: bool)
    ensures r == stores(*i),
{
    match i {
        Instr::Alu { dst, .. } | Instr::Mov { dst, .. } | Instr::Sh { dst, .. } | Instr::Shd { dst, .. } | Instr::Un { dst, .. }
            | Instr::Bit { dst, .. } | Instr::Setcc { dst, .. } | Instr::Sse { dst, .. } => matches!(dst, Opnd::Mem(_)),
        Instr::Xchg { a, .. } => matches!(a, Opnd::Mem(_)),
        _ => false,
    }
}

broadcast proof fn lemma_wo_mem(s: MState, o: Opnd, w: Width, v: u64, next: u64)
    requires !(o is Mem),
    ensures (#[trigger] write_opnd(s, o, w, v, next)) matches Some((t, _)) ==> t.mem == s.mem,
{
}

#[verifier::spinoff_prover]
proof fn lemma_still_a(fs: u64, i: Instr, s: MState)
    requires !stores(i),
    ensures exec_mov(fs, i, s) matches Some((t, _)) ==> t.mem == s.mem, exec_alu(fs, i, s) matches Some((t, _)) ==> t.mem == s.mem,
{
    hide(write_opnd);
    hide(read_opnd);
    hide(mov_src);
    hide(alu_val);
    hide(alu_flags);
    broadcast use lemma_wo_mem;
}

#[verifier::spinoff_prover]
proof fn lemma_still_b(fs: u64, i: Instr, s: MState)
    requires !stores(i),
    ensures exec_shift(fs, i, s) matches Some((t, _)) ==> t.mem == s.mem, exec_arith(fs, i, s) matches Some((t, _)) ==> t.mem == s.mem,
{
    hide(write_opnd);
    hide(read_opnd);
    hide(crate::grp_shift_val::shift_val);
    hide(crate::grp_shift_val::flags_shift);
    hide(un_val);
    hide(muldiv_val);
    hide(imul_val);
    hide(sx);
    broadcast use lemma_wo_mem;
}

#[verifier::spinoff_prover]
proof fn lemma_still_c(fs: u64, i: Instr, s: MState)
    requires !stores(i),
    ensures exec_flag(fs, i, s) matches Some((t, _)) ==> t.mem == s.mem, exec_sse(fs, i, s) matches Some((t, _)) ==> t.mem == s.mem,
{
    hide(write_opnd);
    hide(read_opnd);
    hide(write_mem);
    hide(read_mem);
    hide(bit_loc);
    hide(bit_new);
    hide(crate::grp_sse_val::sse_val);
    hide(crate::grp_sse_val::ps_val);
    broadcast use lemma_wo_mem;
}

/// A `plain` instruction that does not store leaves memory as it is.
pub proof fn lemma_still(fs: u64, i: Instr, s: MState)
    requires plain(i), !stores(i),
    ensures exec_instr(fs, i, s) matches Some((t, _)) ==> t.mem == s.mem,
{
    hide(exec_alu);
    hide(exec_mov);
    hide(exec_shift);
    hide(exec_arith);
    hide(exec_flag);
    hide(exec_sse);
    lemma_still_a(fs, i, s);
    lemma_still_b(fs, i, s);
    lemma_still_c(fs, i, s);
}

/// `t` is `s` but for a store of `n` bytes at `p`, and maybe registers and flags.
pub open spec fn put(s: MState, t: MState, p: u64, n: nat, v: nat) -> bool {
    t.mem == put_bytes(s.mem, p, n, v)
}

/// A store by MOV: its value; the registers and the flags stay.
pub proof fn lemma_mov_mem(fs: u64, w: Width, m: Mem, src: Opnd, s: MState)
    ensures exec_instr(fs, Instr::Mov { w, dst: Opnd::Mem(m), src }, s) matches Some((t, _)) ==> {
        &&& t.gpr == s.gpr && t.flags == s.flags && w != Width::W16
        &&& mov_src(fs, s, src, w) matches Some((v, _)) && put(s, t, ea(s, m, s.rip), width_bytes(w), v as nat)
    },
{
    hide(mov_src);
    hide(ea);
    hide(put_bytes);
}

broadcast proof fn lemma_wm(s: MState, a: u64, n: nat, v: nat)
    ensures (#[trigger] write_mem(s, a, n, v)) matches Some(t) ==> put(s, t, a, n, v),
{
}

/// The three widths an SSE move stores.
pub open spec fn put_sse(s: MState, t: MState, a: u64) -> bool { exists|n: nat, v: nat| n <= 16 && #[trigger] put(s, t, a, n, v) }

#[verifier::spinoff_prover]
proof fn lemma_sse_put(s: MState, m: Mem, src: Opnd, n: nat, al: bool)
    requires n == 4 || n == 8,
    ensures mov_gx(s, Opnd::Mem(m), src, n) matches Some((t, _)) ==> put_sse(s, t, ea(s, m, s.rip)),
        mov128(s, Opnd::Mem(m), src, al) matches Some((t, _)) ==> put_sse(s, t, ea(s, m, s.rip)),
        mov_scalar(s, Opnd::Mem(m), src, n) matches Some((t, _)) ==> put_sse(s, t, ea(s, m, s.rip)),
        movlps(s, Opnd::Mem(m), src) matches Some((t, _)) ==> put_sse(s, t, ea(s, m, s.rip)),
{
    hide(ea);
    hide(put);
    hide(write_mem);
    hide(read_mem);
    broadcast use lemma_wm;
}

/// A store by an SSE move: at most 16 bytes at its operand.
#[verifier::spinoff_prover]
pub proof fn lemma_sse_mem(fs: u64, i: Instr, s: MState)
    ensures i matches Instr::Sse { dst: Opnd::Mem(m), .. } ==> (exec_instr(fs, i, s) matches Some((t, _)) ==> put_sse(s, t, ea(s, m, s.rip))),
{
    hide(ea);
    hide(put_sse);
    hide(mov_gx);
    hide(mov128);
    hide(mov_scalar);
    hide(movlps);
    hide(crate::grp_sse_val::sse_val);
    hide(crate::grp_sse_val::ps_val);
    if let Instr::Sse { dst: Opnd::Mem(m), src, .. } = i {
        lemma_sse_put(s, m, src, 4, true);
        lemma_sse_put(s, m, src, 8, false);
    }
}

/// MOV into a register.
pub proof fn lemma_mov_gpr(fs: u64, w: Width, g: Gpr, src: Opnd, s: MState)
    requires !(src is MemFs),
    ensures exec_instr(fs, Instr::Mov { w, dst: Opnd::Reg(g), src }, s) matches Some((t, _)) ==> {
        &&& t.flags == s.flags && t.mem == s.mem
        &&& read_opnd(s, src, w, s.rip) matches Some((v, _)) && t.gpr == s.gpr.update(gpr_index(g) as int, merge_gpr(s.gpr[gpr_index(g) as int], w, v))
    },
{
    hide(read_opnd);
    hide(merge_gpr);
}

pub proof fn lemma_lea_gpr(fs: u64, g: Gpr, m: Mem, s: MState)
    ensures exec_instr(fs, Instr::Lea { w: Width::W8, dst: g, m }, s) matches Some((t, _)) ==> t.flags == s.flags && t.mem == s.mem && t.gpr == s.gpr.update(gpr_index(g) as int, ea(s, m, s.rip)),
{
    hide(ea);
}

pub proof fn lemma_push_val(fs: u64, src: Opnd, s: MState)
    ensures exec_instr(fs, Instr::Push { src }, s) matches Some((t, _)) ==> t.flags == s.flags
        && (read_opnd(s, src, Width::W8, s.rip) matches Some((v, _)) && put(s, t, wrap(s.gpr[4] - 8), 8, v as nat)),
{
    hide(read_opnd);
    hide(put_bytes);
}

pub proof fn lemma_call_val(fs: u64, t0: Target, s: MState)
    ensures exec_instr(fs, Instr::Call { t: t0 }, s) matches Some((t, _)) ==> t.flags == s.flags && put(s, t, wrap(s.gpr[4] - 8), 8, s.rip as nat),
{
    hide(target_of);
    hide(put_bytes);
}

/// JMP, Jcc and RET: memory and flags stay; RET goes where the word at `rsp` says; Jcc by its condition.
pub proof fn lemma_jump_val(fs: u64, i: Instr, s: MState)
    requires i is Jmp || i is Jcc || i is Ret,
    ensures exec_instr(fs, i, s) matches Some((t, _)) ==> {
        &&& t.flags == s.flags && t.mem == s.mem
        &&& i is Ret ==> t.rip == le_bytes(s.mem, s.gpr[4], 8) as u64
        &&& (i matches Instr::Jcc { c, t: a } ==> (cond(c, s.flags) matches Some(b) && t.rip == if b { a } else { s.rip }))
    },
{
    hide(target_of);
    hide(cond);
    hide(le_bytes);
}

/// POP into a register other than `rsp`.
pub proof fn lemma_pop_val(fs: u64, g: Gpr, s: MState)
    requires g != Gpr::Rsp, state_ok(s),
    ensures exec_instr(fs, Instr::Pop { dst: Opnd::Reg(g) }, s) matches Some((t, _)) ==> t.flags == s.flags && t.mem == s.mem
        && t.gpr[gpr_index(g) as int] == le_bytes(s.mem, s.gpr[4], 8) as u64,
{
    hide(le_bytes);
}

/// ADD, SUB and CMP of a register and an immediate. The flags of the last two.
#[verifier::spinoff_prover]
pub proof fn lemma_alu_val(fs: u64, op: Alu, g: Gpr, n: i64, s: MState)
    requires op is Add || op is Sub || op is Cmp,
    ensures exec_instr(fs, Instr::Alu { op, w: Width::W8, dst: Opnd::Reg(g), src: Opnd::Imm(n) }, s) matches Some((t, _)) ==> {
        let a = s.gpr[gpr_index(g) as int];
        &&& t.mem == s.mem
        &&& t.gpr == if op is Cmp { s.gpr } else { s.gpr.update(gpr_index(g) as int, wrap(if op is Sub { a - n } else { a + n })) }
        &&& !(op is Add) ==> t.flags.cf == Some(a < wrap(n as int)) && t.flags.zf == Some(a == wrap(n as int))
    },
{
    hide(alu_val);
    hide(alu_flags);
    let k = gpr_index(g) as int;
    let (a, b) = (s.gpr[k], wrap(n as int));
    lemma_bump_val(op is Sub, a, n);
    lemma_cmp_flags(a, b);
    lemma_reads(g, n, s);
    let r = alu_val(op, Width::W8, a, b, false);
    assert(merge_gpr(a, Width::W8, r) == r);
    assert(exec_alu(fs, Instr::Alu { op, w: Width::W8, dst: Opnd::Reg(g), src: Opnd::Imm(n) }, s) matches Some((t, _)) ==>
        t.flags == alu_flags(op, Width::W8, a, b, false, r) && t.gpr == if op is Cmp { s.gpr } else { s.gpr.update(k, r) });
    assert(alu_flags(Alu::Sub, Width::W8, a, b, false, r) == alu_flags(Alu::Cmp, Width::W8, a, b, false, r)) by { reveal(alu_flags); }
}

proof fn lemma_reads(g: Gpr, n: i64, s: MState)
    ensures read_opnd(s, Opnd::Reg(g), Width::W8, s.rip) == Some((s.gpr[gpr_index(g) as int], Seq::<Leak>::empty())),
        read_opnd(s, Opnd::Imm(n), Width::W8, s.rip) == Some((wrap(n as int), Seq::<Leak>::empty())),
{
    vstd::arithmetic::div_mod::lemma_small_mod(s.gpr[gpr_index(g) as int] as nat, 0x1_0000_0000_0000_0000);
}

#[verifier::spinoff_prover]
proof fn lemma_cmp_flags(a: u64, b: u64)
    ensures forall|r: u64| (#[trigger] alu_flags(Alu::Cmp, Width::W8, a, b, false, r)).zf == Some(a == b) && alu_flags(Alu::Cmp, Width::W8, a, b, false, r).cf == Some(a < b),
{
    crate::stk::lemma_sub_zf(a, b);
    vstd::arithmetic::div_mod::lemma_small_mod(a as nat, 0x1_0000_0000_0000_0000);
    vstd::arithmetic::div_mod::lemma_small_mod(b as nat, 0x1_0000_0000_0000_0000);
    assert(flags_sub(Width::W8, a, b, false).cf == Some(a < b));
    assert(forall|r: u64| #[trigger] alu_flags(Alu::Cmp, Width::W8, a, b, false, r) == flags_sub(Width::W8, a, b, false));
}

/// INC of a register: CF stays.
#[verifier::spinoff_prover]
pub proof fn lemma_inc_val(fs: u64, g: Gpr, s: MState)
    ensures exec_instr(fs, Instr::Un { op: Unary::Inc, w: Width::W8, dst: Opnd::Reg(g) }, s) matches Some((t, _)) ==> {
        let r = wrap(s.gpr[gpr_index(g) as int] + 1);
        t.mem == s.mem && t.gpr == s.gpr.update(gpr_index(g) as int, r) && t.flags.cf == s.flags.cf && t.flags.zf == Some(r == 0)
    },
{
    hide(flags_add);
    let k = gpr_index(g) as int;
    let a = s.gpr[k];
    lemma_reads(g, 0, s);
    lemma_inc(a, s.flags);
    let (r, f) = un_val(Unary::Inc, Width::W8, a, s.flags, true)->Some_0;
    assert(merge_gpr(a, Width::W8, r) == r);
    lemma_un_reg(Unary::Inc, g, s, a, r, f);
}

proof fn lemma_un_reg(op: Unary, g: Gpr, s: MState, a: u64, r: u64, f: Flags)
    requires read_opnd(s, Opnd::Reg(g), Width::W8, s.rip) matches Some((v, _)) && v == a, un_val(op, Width::W8, a, s.flags, true) == Some((r, f)),
    ensures exec_un(op, Width::W8, Opnd::Reg(g), s) matches Some((t, _)) ==> t.mem == s.mem && t.gpr == s.gpr.update(gpr_index(g) as int, r) && t.flags == f,
{
    hide(un_val);
    hide(read_opnd);
}

#[verifier::spinoff_prover]
proof fn lemma_inc(a: u64, f: Flags)
    ensures un_val(Unary::Inc, Width::W8, a, f, true) matches Some((r, g)) && r == wrap(a + 1) && g.cf == f.cf && g.zf == Some(r == 0),
{
    let m = 0x1_0000_0000_0000_0000nat;
    vstd::arithmetic::div_mod::lemma_small_mod(a as nat, m);
    vstd::arithmetic::div_mod::lemma_small_mod(1, m);
    vstd::arithmetic::div_mod::lemma_mod_twice(a + 1, m as int);
}

} // verus!
