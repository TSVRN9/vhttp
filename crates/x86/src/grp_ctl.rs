//! Instruction group `ctl` (docs/x86/design.md §3-4): PUSH, POP, CALL, JMP, Jcc, RET, UD2, SYSCALL, NOP, PAUSE, ENDBR64
//! (50-5F, 68, 6A, 70-7F, 8F /0, 90, C3, E8, E9, EB, FF /2 /4 /6, 0F 05, 0F 0B, 0F 1E FA, 0F 1F, 0F 80-8F). Direct targets
//! are relative to the next instruction in `dec_ctl` and absolute in `exec_ctl`. UD2 is `None`, and
//! so is SYSCALL, whose effect `step::run` takes from the environment. AST: `Push`, `Pop`, `Call`, `Jmp`, `Jcc`,
//! `Ret`, `Ud2`, `Syscall`, `Nop`; and `Setdoitm`, `Rddoitm` (F3 0F 1E FC, F3 0F 1E F0-F7), which share ENDBR64's opcode.
//! Bodies from phase ctasm's sem_ctl, decode_ctl (18ce0032).
use crate::isa::*;
use crate::prim::*;
use crate::prim_ops::*;
use crate::state::Doitm;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::xops::*;
use crate::xstate::XState;
use vstd::prelude::*;

verus! {

// ---- decoder ----

/// No prefix of any kind.
pub open spec fn bare(p: Pfx) -> bool { !p.opsize && !p.cs && p.rex is None }

/// A default-64-bit operand form: REX for the registers, but no 66, 2E or W.
pub open spec fn ctl_rex_ok(p: Pfx) -> bool { !p.opsize && !p.cs && rex_bit(p, 3) == 0 }

/// A relative transfer (E8 `call`, E9 `jmp`: `f` 0, 1, 2 for `jcc` with condition `c`): the displacement is read at
/// `at` and kept as the two's complement `u64` `decode::abs_target` adds to the next address. `f` 3 is 68, 6A `push imm` (SDM PUSH: the immediate
/// sign-extended to 64 bits), read the same way.
pub open spec fn rel_row(bs: Seq<u8>, p: Pfx, at: nat, w: Width, f: u8, c: Cond) -> Option<(Instr, nat)> {
    if !bare(p) {
        None
    } else {
        match imm(bs, at, w) {
            Some((v, l)) => {
                let t = u64_of(v);
                Some((if f == 0 { Instr::Call { t: Target::Direct(t) } } else if f == 1 {
                    Instr::Jmp { t: Target::Direct(t) }
                } else if f == 2 {
                    Instr::Jcc { c, t }
                } else {
                    Instr::Push { src: Opnd::Imm(v) }
                }, at + l))
            },
            None => None,
        }
    }
}

/// FF /2 (`call r/m64`), /4 (`jmp r/m64`), /6 (`push r/m64`).
pub open spec fn ind_row(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if !ctl_rex_ok(p) {
        None
    } else {
        match mrm(bs, n + 1, p, Width::W8, false) {
            Some((reg, rm, end)) => if reg % 8 == 2 {
                Some((Instr::Call { t: Target::Ind(rm) }, end))
            } else if reg % 8 == 4 {
                Some((Instr::Jmp { t: Target::Ind(rm) }, end))
            } else if reg % 8 == 6 {
                Some((Instr::Push { src: rm }, end))
            } else {
                None
            },
            None => None,
        }
    }
}

/// 8F /0 (`pop r/m64`).
pub open spec fn pop_row(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if !ctl_rex_ok(p) {
        None
    } else {
        match mrm(bs, n + 1, p, Width::W8, false) {
            Some((reg, rm, end)) => if reg % 8 == 0 { Some((Instr::Pop { dst: rm }, end)) } else { None },
            None => None,
        }
    }
}

/// 0F 1F /0 (`nop r/m`): the operand is parsed for its length only.
pub open spec fn nop1f_row(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    match mrm(bs, n + 2, p, Width::W4, false) {
        Some((reg, _, end)) => if reg % 8 == 0 { Some((Instr::Nop, end)) } else { None },
        None => None,
    }
}

/// F3 0F 1E with ModRM `m`: ENDBR64 (FA), SETDOITM (FC), and RDDOITM (mod 3, reg 6: F0-F7), whose operand is ModRM.rm.
pub open spec fn mode_row(p: Pfx, m: u8, end: nat) -> Option<(Instr, nat)> {
    if bare(p) && m == 0xfa {
        Some((Instr::Nop, end))
    } else if bare(p) && m == 0xfc {
        Some((Instr::Setdoitm, end))
    } else if 0xf0 <= m <= 0xf7 && !p.opsize && !p.cs && rex_bit(p, 2) == 0 && rex_bit(p, 1) == 0 {
        Some((Instr::Rddoitm { dst: plus_reg(p, m) }, end))
    } else {
        None
    }
}

/// The F3 rows: PAUSE (F3 90) and `mode_row`. PAUSE and ENDBR64 have no effect here (SDM Vol. 2 PAUSE, ENDBR64).
pub open spec fn rep_row(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if bare(p) && bs[n as int] == 0x90 {
        Some((Instr::Nop, n + 1))
    } else if n + 2 < bs.len() && bs[n as int] == 0x0f && bs[(n + 1) as int] == 0x1e {
        mode_row(p, bs[(n + 2) as int], n + 3)
    } else {
        None
    }
}

/// The control instruction whose opcode byte is `bs[n]`, after prefixes `p`: the instruction and the index after it.
pub open spec fn dec_ctl(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if n >= bs.len() || p.repne || p.fs || p.lock {
        None
    } else if p.rep {
        rep_row(bs, p, n)
    } else {
        let o = bs[n as int];
        if 0x50 <= o && o <= 0x5f {
            if ctl_rex_ok(p) {
                let r = Opnd::Reg(plus_reg(p, o));
                Some((if o < 0x58 { Instr::Push { src: r } } else { Instr::Pop { dst: r } }, n + 1))
            } else {
                None
            }
        } else if o == 0xe8 {
            rel_row(bs, p, n + 1, Width::W4, 0, Cond::O)
        } else if o == 0xe9 {
            rel_row(bs, p, n + 1, Width::W4, 1, Cond::O)
        } else if o == 0xeb {
            rel_row(bs, p, n + 1, Width::W1, 1, Cond::O)
        } else if 0x70 <= o && o <= 0x7f {
            rel_row(bs, p, n + 1, Width::W1, 2, cond_of(o & 15))
        } else if o == 0x68 {
            rel_row(bs, p, n + 1, Width::W4, 3, Cond::O)
        } else if o == 0x6a {
            rel_row(bs, p, n + 1, Width::W1, 3, Cond::O)
        } else if o == 0xc3 {
            if bare(p) { Some((Instr::Ret, n + 1)) } else { None }
        } else if o == 0x90 {
            if rex_bit(p, 0) == 0 { Some((Instr::Nop, n + 1)) } else { None }
        } else if o == 0xff {
            ind_row(bs, p, n)
        } else if o == 0x8f {
            pop_row(bs, p, n)
        } else if o == 0x0f && n + 1 < bs.len() {
            let o2 = bs[(n + 1) as int];
            if 0x80 <= o2 && o2 <= 0x8f {
                rel_row(bs, p, n + 2, Width::W4, 2, cond_of(o2 & 15))
            } else if o2 == 0x0b {
                if bare(p) { Some((Instr::Ud2, n + 2)) } else { None }
            } else if o2 == 0x05 {
                if bare(p) { Some((Instr::Syscall, n + 2)) } else { None }
            } else if o2 == 0x1f {
                nop1f_row(bs, p, n)
            } else {
                None
            }
        } else {
            None
        }
    }
}

fn bare_x(p: Pfx) -> (r: bool)
    ensures r == bare(p),
{
    !p.opsize && !p.cs && p.rex.is_none()
}

fn ctl_rex_ok_x(p: Pfx) -> (r: bool)
    ensures r == ctl_rex_ok(p),
{
    !p.opsize && !p.cs && rex_bit_x(p, 3) == 0
}

fn rel_row_x(s: &[u8], p: Pfx, at: usize, w: Width, f: u8, c: Cond) -> (r: Option<(Instr, usize)>)
    requires at <= s@.len(),
    ensures r matches Some((i, l)) ==> rel_row(s@, p, at as nat, w, f, c) == Some((i, l as nat)) && at <= l <= s@.len(),
{
    let len = s.len();
    if !bare_x(p) {
        None
    } else {
        match imm_x(s, at, w) {
            Some((v, l)) => {
                let t = u64_of_x(v);
                Some((if f == 0 { Instr::Call { t: Target::Direct(t) } } else if f == 1 {
                    Instr::Jmp { t: Target::Direct(t) }
                } else if f == 2 {
                    Instr::Jcc { c, t }
                } else {
                    Instr::Push { src: Opnd::Imm(v) }
                }, at + l))
            },
            None => None,
        }
    }
}

fn ind_row_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> ind_row(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    if !ctl_rex_ok_x(p) {
        None
    } else {
        match mrm_x(s, n + 1, p, Width::W8, false) {
            Some((reg, rm, end)) => if reg % 8 == 2 {
                Some((Instr::Call { t: Target::Ind(rm) }, end))
            } else if reg % 8 == 4 {
                Some((Instr::Jmp { t: Target::Ind(rm) }, end))
            } else if reg % 8 == 6 {
                Some((Instr::Push { src: rm }, end))
            } else {
                None
            },
            None => None,
        }
    }
}

fn pop_row_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> pop_row(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    if !ctl_rex_ok_x(p) {
        None
    } else {
        match mrm_x(s, n + 1, p, Width::W8, false) {
            Some((reg, rm, end)) => if reg % 8 == 0 { Some((Instr::Pop { dst: rm }, end)) } else { None },
            None => None,
        }
    }
}

fn nop1f_row_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n + 1 < s@.len(),
    ensures r matches Some((i, l)) ==> nop1f_row(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    match mrm_x(s, n + 2, p, Width::W4, false) {
        Some((reg, _, end)) => if reg % 8 == 0 { Some((Instr::Nop, end)) } else { None },
        None => None,
    }
}

fn rep_row_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> rep_row(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    if s[n] == 0x90 && bare_x(p) {
        Some((Instr::Nop, n + 1))
    } else if len - n > 2 && s[n] == 0x0f && s[n + 1] == 0x1e {
        let m = s[n + 2];
        if bare_x(p) && m == 0xfa {
            Some((Instr::Nop, n + 3))
        } else if bare_x(p) && m == 0xfc {
            Some((Instr::Setdoitm, n + 3))
        } else if 0xf0 <= m && m <= 0xf7 && !p.opsize && !p.cs && rex_bit_x(p, 2) == 0 && rex_bit_x(p, 1) == 0 {
            Some((Instr::Rddoitm { dst: plus_reg_x(p, m) }, n + 3))
        } else {
            None
        }
    } else {
        None
    }
}

/// The control instruction at `s[n]` (opcode offset, prefixes `p`), as `dec_ctl` reads it.
pub fn dec_ctl_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> dec_ctl(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    if p.repne || p.fs || p.lock {
        return None;
    }
    if p.rep {
        return rep_row_x(s, p, n);
    }
    let len = s.len();
    let o = s[n];
    if 0x50 <= o && o <= 0x5f {
        if ctl_rex_ok_x(p) {
            let r = Opnd::Reg(plus_reg_x(p, o));
            Some((if o < 0x58 { Instr::Push { src: r } } else { Instr::Pop { dst: r } }, n + 1))
        } else {
            None
        }
    } else if o == 0xe8 {
        rel_row_x(s, p, n + 1, Width::W4, 0, Cond::O)
    } else if o == 0xe9 {
        rel_row_x(s, p, n + 1, Width::W4, 1, Cond::O)
    } else if o == 0xeb {
        rel_row_x(s, p, n + 1, Width::W1, 1, Cond::O)
    } else if 0x70 <= o && o <= 0x7f {
        rel_row_x(s, p, n + 1, Width::W1, 2, cond_of_x(o & 15))
    } else if o == 0x68 {
        rel_row_x(s, p, n + 1, Width::W4, 3, Cond::O)
    } else if o == 0x6a {
        rel_row_x(s, p, n + 1, Width::W1, 3, Cond::O)
    } else if o == 0xc3 {
        if bare_x(p) { Some((Instr::Ret, n + 1)) } else { None }
    } else if o == 0x90 {
        if rex_bit_x(p, 0) == 0 { Some((Instr::Nop, n + 1)) } else { None }
    } else if o == 0xff {
        ind_row_x(s, p, n)
    } else if o == 0x8f {
        pop_row_x(s, p, n)
    } else if o == 0x0f && n + 1 < s.len() {
        let o2 = s[n + 1];
        if 0x80 <= o2 && o2 <= 0x8f {
            rel_row_x(s, p, n + 2, Width::W4, 2, cond_of_x(o2 & 15))
        } else if o2 == 0x0b {
            if bare_x(p) { Some((Instr::Ud2, n + 2)) } else { None }
        } else if o2 == 0x05 {
            if bare_x(p) { Some((Instr::Syscall, n + 2)) } else { None }
        } else if o2 == 0x1f {
            nop1f_row_x(s, p, n)
        } else {
            None
        }
    } else {
        None
    }
}

// ---- effect ----

pub open spec fn rsp_of(s: MState) -> u64 {
    s.gpr[gpr_index(Gpr::Rsp) as int]
}

/// `s` with `rsp` and `rip` replaced.
pub open spec fn with_rsp_rip(s: MState, rsp: u64, rip: u64) -> MState {
    MState { rip, gpr: s.gpr.update(gpr_index(Gpr::Rsp) as int, rsp), ..s }
}

/// A 64-bit push of `v` (SDM Vol. 2 PUSH): `rsp -= 8`, then store at `rsp`; the leak is `Wr(rsp - 8, 8)`.
pub open spec fn push64(s: MState, v: u64) -> Option<(MState, Seq<Leak>)> {
    let a = wrap(rsp_of(s) as int - 8);
    match write_mem(s, a, 8, v as nat) {
        Some(s2) => Some((with_rsp_rip(s2, a, s2.rip), seq![Leak::Wr(a, 8)])),
        None => None,
    }
}

/// A 64-bit pop (SDM Vol. 2 POP): the value at `rsp` and the state with `rsp += 8`; the leak is `Rd(rsp, 8)`.
pub open spec fn pop64(s: MState) -> Option<(u64, MState, Seq<Leak>)> {
    let a = rsp_of(s);
    match read_mem(s, a, 8) {
        Some(v) => Some((v as u64, with_rsp_rip(s, wrap(a as int + 8), s.rip), seq![Leak::Rd(a, 8)])),
        None => None,
    }
}

/// The target of `t` and its leaks: a direct target is known; an indirect one is read at 8 bytes (`Rd` for memory).
pub open spec fn target_of(t: Target, s: MState) -> Option<(u64, Seq<Leak>)> {
    match t {
        Target::Direct(a) => Some((a, seq![])),
        Target::Ind(o) => read_opnd(s, o, Width::W8, s.rip),
    }
}

/// `call` pushes the next `rip`; `ret` pops it; `pop rsp` and a `pop` to memory addressed off `rsp`
/// use the incremented `rsp` (SDM POP); `ud2` faults (#UD) and `syscall` is `step::run`'s: both `None`; a `Jcc` on an undefined flag is `None` (D1).
pub open spec fn exec_ctl(fs: u64, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    match i {
        Instr::Push { src } => match read_opnd(s, src, Width::W8, s.rip) {
            Some((v, l1)) => match push64(s, v) {
                Some((s2, l2)) => Some((s2, l1 + l2)),
                None => None,
            },
            None => None,
        },
        Instr::Pop { dst } => match pop64(s) {
            Some((v, s1, l1)) => match write_opnd(s1, dst, Width::W8, v, s.rip) {
                Some((s2, l2)) => Some((s2, l1 + l2)),
                None => None,
            },
            None => None,
        },
        Instr::Call { t } => match target_of(t, s) {
            Some((a, l1)) => match push64(s, s.rip) {
                Some((s2, l2)) => Some((with_rsp_rip(s2, rsp_of(s2), a), l1 + l2)),
                None => None,
            },
            None => None,
        },
        Instr::Jmp { t } => match target_of(t, s) {
            Some((a, l1)) => Some((with_rsp_rip(s, rsp_of(s), a), l1)),
            None => None,
        },
        Instr::Jcc { c, t } => match cond(c, s.flags) {
            Some(b) => Some((with_rsp_rip(s, rsp_of(s), if b { t } else { s.rip }), seq![])),
            None => None,
        },
        Instr::Ret => match pop64(s) {
            Some((a, s1, l1)) => Some((with_rsp_rip(s1, rsp_of(s1), a), l1)),
            None => None,
        },
        Instr::Nop => Some((s, seq![])),
        // Intel document 370550-001 §7.1.3, §7.2.3
        Instr::Setdoitm => Some((MState { doitm: if s.doitm is Nop { Doitm::Nop } else { Doitm::On }, ..s }, seq![])),
        Instr::Rddoitm { dst } => Some((if s.doitm is Nop { s } else {
            MState { gpr: s.gpr.update(gpr_index(dst) as int, if s.doitm is On { 1 } else { 0 }), ..s }
        }, seq![])),
        _ => None,
    }
}

fn set_rsp(s: &mut XState, v: u64)
    requires old(s).wf(),
    ensures final(s).wf(), final(s)@ == with_rsp_rip(old(s)@, v, old(s).rip),
{
    let ghost s0 = s@;
    s.gpr[4] = v;
    assert(s@.gpr =~= s0.gpr.update(4, v));
}

/// `with_rsp_rip` at the unchanged `rsp` moves `rip` alone.
proof fn lemma_rip(s: MState, rip: u64)
    requires s.gpr.len() == 16,
    ensures with_rsp_rip(s, rsp_of(s), rip) == (MState { rip, ..s }),
{
    assert(s.gpr.update(4, s.gpr[4]) =~= s.gpr);
}

fn push64_x(s: &mut XState, v: u64) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match push64(old(s)@, v) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    let a = add_wrap(s.gpr[4] as u128, -8);
    if !Ops::write_mem_x(s, a, 8, v as u128) {
        return false;
    }
    set_rsp(s, a);
    true
}

fn pop64_x(s: &mut XState) -> (r: Option<u64>)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match pop64(old(s)@) { Some((v, s2, _)) => r == Some(v) && final(s)@ == s2, None => r is None },
{
    let a = s.gpr[4];
    match Ops::read_mem_x(s, a, 8) {
        Some(v) => {
            proof { lemma_le_bound(s@.mem, a, 8); lemma_wmod_pow2(Width::W8); }
            set_rsp(s, add_wrap(a as u128, 8));
            Some(v as u64)
        },
        None => None,
    }
}

fn target_of_x(t: Target, s: &XState) -> (r: Option<u64>)
    requires s.wf(),
    ensures match target_of(t, s@) { Some((v, _)) => r == Some(v), None => r is None },
{
    match t { Target::Direct(a) => Some(a), Target::Ind(o) => Ops::read_opnd_x(s, o, Width::W8, s.rip) }
}

/// `exec_ctl` run on a concrete state: what the differential test compares with the CPU.
pub fn exec_ctl_x(fs: u64, i: &Instr, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_ctl(fs, *i, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    let next = s.rip;
    match i {
        Instr::Push { src } => match Ops::read_opnd_x(s, *src, Width::W8, next) { Some(v) => push64_x(s, v), None => false },
        Instr::Pop { dst } => match pop64_x(s) { Some(v) => Ops::write_opnd_x(s, *dst, Width::W8, v, next), None => false },
        Instr::Call { t } => match target_of_x(*t, s) {
            Some(a) => {
                if !push64_x(s, next) {
                    return false;
                }
                proof { lemma_rip(s@, a); }
                s.rip = a;
                true
            },
            None => false,
        },
        Instr::Jmp { t } => match target_of_x(*t, s) {
            Some(a) => {
                proof { lemma_rip(s@, a); }
                s.rip = a;
                true
            },
            None => false,
        },
        Instr::Jcc { c, t } => match Ops::cond_x(*c, s.flags) {
            Some(b) => {
                proof { lemma_rip(s@, if b { *t } else { next }); }
                if b { s.rip = *t; }
                true
            },
            None => false,
        },
        Instr::Ret => match pop64_x(s) {
            Some(a) => {
                proof { lemma_rip(s@, a); }
                s.rip = a;
                true
            },
            None => false,
        },
        Instr::Nop => true,
        Instr::Setdoitm => {
            if !matches!(s.doitm, Doitm::Nop) { s.doitm = Doitm::On; }
            true
        },
        Instr::Rddoitm { dst } => {
            let ghost s0 = s@;
            let i = Ops::gpr_index_x(*dst);
            match s.doitm {
                Doitm::Nop => {},
                Doitm::Off => { s.gpr[i] = 0; proof { assert(s@.gpr =~= s0.gpr.update(i as int, 0)); } },
                Doitm::On => { s.gpr[i] = 1; proof { assert(s@.gpr =~= s0.gpr.update(i as int, 1)); } },
            }
            true
        },
        _ => false,
    }
}

// ---- witnesses ----

/// Encodings read by hand from SDM Vol. 2: `jae -245`, `push r15`, `push -1`, `call rax`, `ret`, `syscall`, a padded `nopw`, `pause`,
/// `endbr64`; `repz ret` and `push ax` are refused. UD2 and an undefined CF fault.
proof fn witness_ctl(fs: u64, s: MState, a: u64)
    ensures
        exec_ctl(fs, Instr::Ud2, s) is None,
        s.flags.cf is None ==> exec_ctl(fs, Instr::Jcc { c: Cond::Ae, t: a }, s) is None,
{
    assert(dec_ctl(seq![0x0fu8, 0x83u8, 0x0bu8, 0xffu8, 0xffu8, 0xffu8], no_pfx(), 0) == Some((Instr::Jcc { c: Cond::Ae,
        t: 0xffff_ffff_ffff_ff0bu64 }, 6nat))) by (compute);
    assert(dec_ctl(seq![0x41u8, 0x57u8], Pfx { rex: Some(0x41u8), ..no_pfx() }, 1) == Some((Instr::Push { src: Opnd::Reg(Gpr::R15) }, 2nat)))
        by (compute);
    assert(dec_ctl(seq![0x6au8, 0xffu8], no_pfx(), 0) == Some((Instr::Push { src: Opnd::Imm(-1i64) }, 2nat))) by (compute);
    assert(dec_ctl(seq![0xffu8, 0xd0u8], no_pfx(), 0) == Some((Instr::Call { t: Target::Ind(Opnd::Reg(Gpr::Rax)) }, 2nat))) by (compute);
    assert(dec_ctl(seq![0xc3u8], no_pfx(), 0) == Some((Instr::Ret, 1nat))) by (compute);
    assert(dec_ctl(seq![0x0fu8, 0x05u8], no_pfx(), 0) == Some((Instr::Syscall, 2nat))) by (compute);
    assert(dec_ctl(seq![0x66u8, 0x2eu8, 0x0fu8, 0x1fu8, 0x84u8, 0u8, 0u8, 0u8, 0u8, 0u8], Pfx { opsize: true, cs: true, ..no_pfx() }, 2)
        == Some((Instr::Nop, 10nat))) by (compute);
    assert(dec_ctl(seq![0xf3u8, 0x90u8], Pfx { rep: true, ..no_pfx() }, 1) == Some((Instr::Nop, 2nat))) by (compute);
    assert(dec_ctl(seq![0xf3u8, 0x0fu8, 0x1eu8, 0xfau8], Pfx { rep: true, ..no_pfx() }, 1) == Some((Instr::Nop, 4nat))) by (compute);
    assert(dec_ctl(seq![0xf3u8, 0x0fu8, 0x1eu8, 0xfcu8], Pfx { rep: true, ..no_pfx() }, 1) == Some((Instr::Setdoitm, 4nat))) by (compute);
    assert(dec_ctl(seq![0xf3u8, 0x49u8, 0x0fu8, 0x1eu8, 0xf5u8], Pfx { rep: true, rex: Some(0x49u8), ..no_pfx() }, 2)
        == Some((Instr::Rddoitm { dst: Gpr::R13 }, 5nat))) by (compute);
    assert(dec_ctl(seq![0xf3u8, 0xc3u8], Pfx { rep: true, ..no_pfx() }, 1) is None) by (compute);
    assert(dec_ctl(seq![0x66u8, 0x50u8], Pfx { opsize: true, ..no_pfx() }, 1) is None) by (compute);
}

} // verus!
