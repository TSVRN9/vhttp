//! What one instruction leaves alone (`plain`, `writes`, `quiet`): the part of the semantics the stack bound (`stk`) needs. An instruction
//! that is `plain` goes on to the next one, changes no register `writes` does not name, and no byte that is not writable.
#[cfg(verus_keep_ghost)]
use crate::{grp_alu::*, grp_arith::*, grp_arith_val::*, grp_ctl::*, grp_flag::*, grp_mov::*, grp_shift::*, grp_sse::*};
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::exec_instr;
use vstd::prelude::*;

verus! {

/// Operand `o` is (part of) register `r`.
pub open spec fn names(o: Opnd, r: int) -> bool { match o { Opnd::Reg(g) | Opnd::RegH(g) => gpr_index(g) == r, _ => false } }

/// The forms that go on to the next instruction, moves of `rsp` by PUSH and POP left out.
pub open spec fn plain(i: Instr) -> bool {
    match i {
        Instr::Alu { .. } | Instr::Mov { .. } | Instr::Movx { .. } | Instr::Lea { .. } | Instr::Sh { .. } | Instr::Shd { .. } | Instr::Un { .. }
            | Instr::MulDiv { .. } | Instr::Imul { .. } | Instr::Bit { .. } | Instr::Setcc { .. } | Instr::Cmov { .. } | Instr::Xchg { .. }
            | Instr::Nop | Instr::Setdoitm | Instr::Rddoitm { .. } | Instr::Sse { .. } | Instr::Scan { .. } | Instr::Conv { .. } | Instr::Cwd { .. } => true,
        _ => false,
    }
}

/// `i` may change register `r`.
pub open spec fn writes(i: Instr, r: int) -> bool {
    match i {
        Instr::Alu { op, dst, .. } => !(op is Cmp || op is Test) && names(dst, r),
        Instr::Mov { dst, .. } | Instr::Sh { dst, .. } | Instr::Shd { dst, .. } | Instr::Un { dst, .. } | Instr::Bit { dst, .. }
            | Instr::Setcc { dst, .. } | Instr::Sse { dst, .. } => names(dst, r),
        Instr::Movx { dst, .. } | Instr::Lea { dst, .. } | Instr::Imul { dst, .. } | Instr::Cmov { dst, .. } | Instr::Rddoitm { dst }
            | Instr::Scan { dst, .. } => gpr_index(dst) == r,
        Instr::MulDiv { .. } => r == 0 || r == 2,
        Instr::Conv { .. } => r == 0,
        Instr::Cwd { .. } => r == 2,
        Instr::Xchg { a, b, .. } => names(a, r) || gpr_index(b) == r,
        _ => false,
    }
}

fn idx(g: Gpr) -> (r: usize)
    ensures r == gpr_index(g), r < 16,
{
    match g {
        Gpr::Rax => 0, Gpr::Rcx => 1, Gpr::Rdx => 2, Gpr::Rbx => 3, Gpr::Rsp => 4, Gpr::Rbp => 5, Gpr::Rsi => 6, Gpr::Rdi => 7,
        Gpr::R8 => 8, Gpr::R9 => 9, Gpr::R10 => 10, Gpr::R11 => 11, Gpr::R12 => 12, Gpr::R13 => 13, Gpr::R14 => 14, Gpr::R15 => 15,
    }
}

pub fn idx_x(g: Gpr) -> (r: usize)
    ensures r == gpr_index(g), r < 16,
{
    idx(g)
}

fn names_x(o: &Opnd, r: usize) -> (b: bool)
    ensures b == names(*o, r as int),
{
    match o { Opnd::Reg(g) | Opnd::RegH(g) => idx(*g) == r, _ => false }
}

pub fn plain_x(i: &Instr) -> (b: bool)
    ensures b == plain(*i),
{
    match i {
        Instr::Alu { .. } | Instr::Mov { .. } | Instr::Movx { .. } | Instr::Lea { .. } | Instr::Sh { .. } | Instr::Shd { .. } | Instr::Un { .. }
            | Instr::MulDiv { .. } | Instr::Imul { .. } | Instr::Bit { .. } | Instr::Setcc { .. } | Instr::Cmov { .. } | Instr::Xchg { .. }
            | Instr::Nop | Instr::Setdoitm | Instr::Rddoitm { .. } | Instr::Sse { .. } | Instr::Scan { .. } | Instr::Conv { .. } | Instr::Cwd { .. } => true,
        _ => false,
    }
}

pub fn writes_x(i: &Instr, r: usize) -> (b: bool)
    ensures b == writes(*i, r as int),
{
    match i {
        Instr::Alu { op, dst, .. } => !matches!(op, Alu::Cmp | Alu::Test) && names_x(dst, r),
        Instr::Mov { dst, .. } | Instr::Sh { dst, .. } | Instr::Shd { dst, .. } | Instr::Un { dst, .. } | Instr::Bit { dst, .. }
            | Instr::Setcc { dst, .. } | Instr::Sse { dst, .. } => names_x(dst, r),
        Instr::Movx { dst, .. } | Instr::Lea { dst, .. } | Instr::Imul { dst, .. } | Instr::Cmov { dst, .. } | Instr::Rddoitm { dst }
            | Instr::Scan { dst, .. } => idx(*dst) == r,
        Instr::MulDiv { .. } => r == 0 || r == 2,
        Instr::Conv { .. } => r == 0,
        Instr::Cwd { .. } => r == 2,
        Instr::Xchg { a, b, .. } => names_x(a, r) || idx(*b) == r,
        _ => false,
    }
}

/// Every byte that is mapped stays mapped, and every byte outside `wr` stays as it is.
pub open spec fn mem_quiet(m: Map<u64, u8>, m2: Map<u64, u8>, wr: Set<u64>) -> bool {
    &&& forall|a: u64| m.dom().contains(a) ==> #[trigger] m2.dom().contains(a)
    &&& forall|a: u64| !wr.contains(a) ==> #[trigger] m2[a] == m[a]
}

/// `t` has the writable set of `s` and every byte outside it as in `s`.
pub open spec fn quiet(s: MState, t: MState) -> bool { t.wr == s.wr && mem_quiet(s.mem, t.mem, s.wr) }

/// What a `plain` instruction leaves.
pub open spec fn keeps(i: Instr, s: MState, t: MState) -> bool {
    &&& quiet(s, t) && state_ok(t) && t.rip == s.rip
    &&& forall|r: int| 0 <= r < 16 && !writes(i, r) ==> #[trigger] t.gpr[r] == s.gpr[r]
}

proof fn lemma_put_quiet(m: Map<u64, u8>, wr: Set<u64>, a: u64, n: nat, v: nat)
    requires forall|k: int| 0 <= k < n ==> wr.contains(#[trigger] wrap(a + k)),
    ensures mem_quiet(m, put_bytes(m, a, n, v), wr),
    decreases n,
{
    if n > 0 {
        let m1 = m.insert(a, (v % 0x100) as u8);
        assert(wrap(a + 0) == a);
        assert(wr.contains(a));
        assert forall|k: int| 0 <= k < n - 1 implies wr.contains(#[trigger] wrap(wrap(a + 1) + k)) by { assert(wrap(wrap(a + 1) + k) == wrap(a + (k + 1))); }
        lemma_put_quiet(m1, wr, wrap(a + 1), (n - 1) as nat, v / 0x100);
        assert(put_bytes(m, a, n, v) == put_bytes(m1, wrap(a + 1), (n - 1) as nat, v / 0x100));
        assert forall|x: u64| !wr.contains(x) implies #[trigger] put_bytes(m, a, n, v)[x] == m[x] by { assert(put_bytes(m1, wrap(a + 1), (n - 1) as nat, v / 0x100)[x] == m1[x]); }
        assert forall|x: u64| m.dom().contains(x) implies #[trigger] put_bytes(m, a, n, v).dom().contains(x) by { assert(m1.dom().contains(x)); }
    }
}

proof fn lemma_write_mem(s: MState, a: u64, n: nat, v: nat)
    ensures write_mem(s, a, n, v) matches Some(t) ==> quiet(s, t) && t.gpr == s.gpr && t.xmm == s.xmm && t.rip == s.rip,
{
    if writable(s, a, n) { lemma_put_quiet(s.mem, s.wr, a, n, v); }
}

/// `write_opnd`'s effect on everything but the named register.
pub open spec fn wrote(o: Opnd, s: MState, t: MState) -> bool {
    &&& quiet(s, t) && state_ok(t) && t.rip == s.rip
    &&& forall|r: int| 0 <= r < 16 && !names(o, r) ==> #[trigger] t.gpr[r] == s.gpr[r]
}

/// Every write to an operand is quiet and touches the register it names only.
proof fn lemma_write_opnd(s: MState, o: Opnd, w: Width, v: u64, next: u64)
    requires state_ok(s),
    ensures write_opnd(s, o, w, v, next) matches Some((t, _)) ==> wrote(o, s, t),
{
    hide(write_mem);
    if let Opnd::Mem(m) = o { lemma_write_mem(s, ea(s, m, next), width_bytes(w), v as nat); }
}

broadcast proof fn lemma_wo(s: MState, o: Opnd, w: Width, v: u64, next: u64)
    requires state_ok(s),
    ensures (#[trigger] write_opnd(s, o, w, v, next)) matches Some((t, _)) ==> wrote(o, s, t),
{
    lemma_write_opnd(s, o, w, v, next);
}

#[verifier::spinoff_prover]
proof fn lemma_mov(fs: u64, i: Instr, s: MState)
    requires state_ok(s),
    ensures exec_mov(fs, i, s) matches Some((t, _)) ==> keeps(i, s, t),
{
    hide(write_opnd);
    hide(read_opnd);
    hide(mov_src);
    broadcast use lemma_wo;
    if let Instr::Xchg { w, a, b } = i {
        if let (Some((va, _)), Some((vb, _))) = (read_opnd(s, a, w, s.rip), read_opnd(s, Opnd::Reg(b), w, s.rip)) {
            if let Some((s2, _)) = write_opnd(s, a, w, vb, s.rip) { lemma_write_opnd(s2, Opnd::Reg(b), w, va, s.rip); }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_alu(fs: u64, i: Instr, s: MState)
    requires state_ok(s),
    ensures exec_alu(fs, i, s) matches Some((t, _)) ==> keeps(i, s, t),
{
    hide(write_opnd);
    hide(read_opnd);
    hide(alu_val);
    hide(alu_flags);
    broadcast use lemma_wo;
}

#[verifier::spinoff_prover]
proof fn lemma_shift(fs: u64, i: Instr, s: MState)
    requires state_ok(s),
    ensures exec_shift(fs, i, s) matches Some((t, _)) ==> keeps(i, s, t),
{
    hide(write_opnd);
    hide(read_opnd);
    hide(crate::grp_shift_val::shift_val);
    hide(crate::grp_shift_val::flags_shift);
    broadcast use lemma_wo;
}

#[verifier::spinoff_prover]
proof fn lemma_arith(fs: u64, i: Instr, s: MState)
    requires state_ok(s),
    ensures exec_arith(fs, i, s) matches Some((t, _)) ==> keeps(i, s, t),
{
    hide(write_opnd);
    hide(read_opnd);
    hide(un_val);
    hide(muldiv_val);
    hide(imul_val);
    hide(sx);
    broadcast use lemma_wo;
}

#[verifier::spinoff_prover]
proof fn lemma_flag(fs: u64, i: Instr, s: MState)
    requires state_ok(s),
    ensures exec_flag(fs, i, s) matches Some((t, _)) ==> keeps(i, s, t),
{
    hide(write_opnd);
    hide(read_opnd);
    hide(write_mem);
    hide(bit_loc);
    hide(bit_new);
    broadcast use lemma_wo;
    if let Instr::Bit { op, w, dst: Opnd::Mem(m), bit: bo } = i {
        if let Some((word, k)) = bit_loc(s, w, bo, true) {
            let a = wrap(ea(s, m, s.rip) as int + word * width_bytes(w) as int);
            if let Some(x) = read_mem(s, a, width_bytes(w)) { lemma_write_mem(s, a, width_bytes(w), bit_new(op, x, k)); }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_sse(fs: u64, i: Instr, s: MState)
    requires state_ok(s),
    ensures exec_sse(fs, i, s) matches Some((t, _)) ==> keeps(i, s, t),
{
    hide(write_opnd);
    hide(write_mem);
    hide(read_mem);
    hide(crate::grp_sse_val::sse_val);
    hide(crate::grp_sse_val::ps_val);
    broadcast use lemma_wo;
    if let Instr::Sse { op, dst: Opnd::Mem(m), src: Opnd::Xmm(y), .. } = i {
        let a = ea(s, m, s.rip);
        lemma_write_mem(s, a, 16, s.xmm[y as int] as nat);
        lemma_write_mem(s, a, 8, xlow(s, y, 8));
        lemma_write_mem(s, a, 4, xlow(s, y, 4));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_ctl(fs: u64, i: Instr, s: MState)
    requires state_ok(s), i is Nop || i is Setdoitm || i is Rddoitm,
    ensures exec_ctl(fs, i, s) matches Some((t, _)) ==> keeps(i, s, t),
{
}

/// **A `plain` instruction's effect.**
pub proof fn lemma_plain(fs: u64, i: Instr, s: MState)
    requires state_ok(s), plain(i),
    ensures exec_instr(fs, i, s) matches Some((t, _)) ==> keeps(i, s, t),
{
    hide(keeps);
    hide(exec_alu);
    hide(exec_mov);
    hide(exec_ctl);
    hide(exec_shift);
    hide(exec_arith);
    hide(exec_flag);
    hide(exec_sse);
    match i {
        Instr::Alu { .. } => lemma_alu(fs, i, s),
        Instr::Mov { .. } | Instr::Movx { .. } | Instr::Lea { .. } | Instr::Xchg { .. } => lemma_mov(fs, i, s),
        Instr::Sh { .. } | Instr::Shd { .. } => lemma_shift(fs, i, s),
        Instr::Un { .. } | Instr::MulDiv { .. } | Instr::Imul { .. } | Instr::Conv { .. } | Instr::Cwd { .. } => lemma_arith(fs, i, s),
        Instr::Bit { .. } | Instr::Setcc { .. } | Instr::Cmov { .. } | Instr::Scan { .. } => lemma_flag(fs, i, s),
        Instr::Sse { .. } => lemma_sse(fs, i, s),
        _ => lemma_ctl(fs, i, s),
    }
}

// ---- the forms that move rsp ----

/// PUSH: `rsp` is 8 lower.
#[verifier::spinoff_prover]
pub proof fn lemma_push(fs: u64, src: Opnd, s: MState)
    requires state_ok(s),
    ensures exec_instr(fs, Instr::Push { src }, s) matches Some((t, _)) ==> quiet(s, t) && state_ok(t) && t.rip == s.rip && t.gpr[4] == wrap(s.gpr[4] - 8)
        && forall|r: int| 0 <= r < 16 && r != 4 ==> #[trigger] t.gpr[r] == s.gpr[r],
{
    hide(exec_alu);
    hide(exec_mov);
    hide(exec_shift);
    hide(exec_arith);
    hide(exec_flag);
    hide(exec_sse);
    hide(crate::grp_str::exec_str);
    hide(crate::grp_atomic::exec_atomic);
    hide(write_mem);
    hide(read_mem);
    hide(read_opnd);
    lemma_write_mem(s, wrap(s.gpr[4] - 8), 8, read_opnd(s, src, Width::W8, s.rip)->Some_0.0 as nat);
}

/// POP into a register other than `rsp`.
#[verifier::spinoff_prover]
pub proof fn lemma_pop(fs: u64, g: Gpr, s: MState)
    requires state_ok(s), g != Gpr::Rsp,
    ensures exec_instr(fs, Instr::Pop { dst: Opnd::Reg(g) }, s) matches Some((t, _)) ==> quiet(s, t) && state_ok(t) && t.rip == s.rip
        && t.gpr[4] == wrap(s.gpr[4] + 8) && forall|r: int| 0 <= r < 16 && r != 4 && r != gpr_index(g) ==> #[trigger] t.gpr[r] == s.gpr[r],
{
    hide(exec_alu);
    hide(exec_mov);
    hide(exec_shift);
    hide(exec_arith);
    hide(exec_flag);
    hide(exec_sse);
    hide(crate::grp_str::exec_str);
    hide(crate::grp_atomic::exec_atomic);
    hide(write_mem);
    hide(read_mem);
}

/// Adding or subtracting `n` modulo 2^64.
pub proof fn lemma_bump_val(sub: bool, a: u64, n: i64)
    ensures alu_val(if sub { Alu::Sub } else { Alu::Add }, Width::W8, a, wrap(n as int), false) == wrap(if sub { a - n } else { a + n }),
{
    let m = 0x1_0000_0000_0000_0000int;
    let b = n as int % m;
    vstd::arithmetic::div_mod::lemma_small_mod(a as nat, m as nat);
    vstd::arithmetic::div_mod::lemma_small_mod(b as nat, m as nat);
    vstd::arithmetic::div_mod::lemma_add_mod_noop_right(a as int, n as int, m);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop_right(a as int, n as int, m);
}

/// ADD or SUB of an immediate to `rsp`.
#[verifier::spinoff_prover]
pub proof fn lemma_bump(fs: u64, op: Alu, n: i64, s: MState)
    requires state_ok(s), op is Add || op is Sub,
    ensures exec_instr(fs, Instr::Alu { op, w: Width::W8, dst: Opnd::Reg(Gpr::Rsp), src: Opnd::Imm(n) }, s) matches Some((t, _))
        ==> quiet(s, t) && state_ok(t) && t.rip == s.rip && t.gpr[4] == wrap(if op is Sub { s.gpr[4] - n } else { s.gpr[4] + n })
            && forall|r: int| 0 <= r < 16 && r != 4 ==> #[trigger] t.gpr[r] == s.gpr[r],
{
    hide(exec_ctl);
    hide(alu_flags);
    hide(exec_mov);
    hide(exec_shift);
    hide(exec_arith);
    hide(exec_flag);
    hide(exec_sse);
    hide(crate::grp_str::exec_str);
    hide(crate::grp_atomic::exec_atomic);
    hide(write_mem);
    hide(read_mem);
    hide(alu_val);
    lemma_bump_val(op is Sub, s.gpr[4], n);
    let (a, b) = (s.gpr[4], wrap(n as int));
    assert(gpr_index(Gpr::Rsp) == 4);
    assert(read_opnd(s, Opnd::Reg(Gpr::Rsp), Width::W8, s.rip)->Some_0.0 == a);
    assert(read_opnd(s, Opnd::Imm(n), Width::W8, s.rip)->Some_0.0 == b);
    let r = alu_val(op, Width::W8, a, b, false);
    assert(merge_gpr(a, Width::W8, r) == r);
    assert(exec_alu(fs, Instr::Alu { op, w: Width::W8, dst: Opnd::Reg(Gpr::Rsp), src: Opnd::Imm(n) }, s) matches Some((t, _)) ==> t.gpr == s.gpr.update(4, r) && t.mem == s.mem && t.wr == s.wr && t.rip == s.rip);
}

/// CALL: 8 lower, at the target.
#[verifier::spinoff_prover]
pub proof fn lemma_call(fs: u64, t0: Target, s: MState)
    requires state_ok(s),
    ensures exec_instr(fs, Instr::Call { t: t0 }, s) matches Some((t, _)) ==> quiet(s, t) && state_ok(t) && target_of(t0, s) is Some && t.rip == target_of(t0, s)->Some_0.0
        && t.gpr[4] == wrap(s.gpr[4] - 8) && forall|r: int| 0 <= r < 16 && r != 4 ==> #[trigger] t.gpr[r] == s.gpr[r],
{
    hide(exec_alu);
    hide(exec_mov);
    hide(exec_shift);
    hide(exec_arith);
    hide(exec_flag);
    hide(exec_sse);
    hide(crate::grp_str::exec_str);
    hide(crate::grp_atomic::exec_atomic);
    hide(write_mem);
    hide(read_mem);
    hide(target_of);
    lemma_write_mem(s, wrap(s.gpr[4] - 8), 8, s.rip as nat);
}

/// JMP, Jcc and RET change no memory; the first two no register.
#[verifier::spinoff_prover]
pub proof fn lemma_jumps(fs: u64, i: Instr, s: MState)
    requires state_ok(s), i is Jmp || i is Jcc || i is Ret,
    ensures exec_instr(fs, i, s) matches Some((t, _)) ==> quiet(s, t) && state_ok(t) && t.gpr[4] == wrap(s.gpr[4] + if i is Ret { 8int } else { 0 })
        && (forall|r: int| 0 <= r < 16 && r != 4 ==> #[trigger] t.gpr[r] == s.gpr[r])
        && (i matches Instr::Jmp { t: t0 } ==> target_of(t0, s) is Some && t.rip == target_of(t0, s)->Some_0.0)
        && (i matches Instr::Jcc { t: a, .. } ==> t.rip == a || t.rip == s.rip),
{
    hide(exec_alu);
    hide(exec_mov);
    hide(exec_shift);
    hide(exec_arith);
    hide(exec_flag);
    hide(exec_sse);
    hide(crate::grp_str::exec_str);
    hide(crate::grp_atomic::exec_atomic);
    hide(write_mem);
    hide(read_mem);
    hide(target_of);
}

} // verus!
