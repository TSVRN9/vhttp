//! The machine model and its leakage (docs/design/ct-asm.md §5.3-5.4): the x86-64 user state, one step per decoded
//! instruction per the Intel SDM, and the leakage events each step emits. Trusted spec: it is the statement of what
//! "constant time" means for the shipped code (premise v), and P-CPU says the CPU's timing depends on nothing else.
//! An instruction outside the modelled set, an undecodable `rip`, an access outside the mapped or writable set, a
//! read of an undefined flag and a call into an import slot all `Fault`; `theorem::ct_asm` demands no fault, so a
//! placeholder here can only make the pipeline reject.
#[cfg(verus_keep_ghost)]
use crate::decode::{encodes, MAX_LEN};
#[cfg(verus_keep_ghost)]
use crate::doit::doit;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
use vstd::prelude::*;

verus! {

/// The six status flags; `None` is the SDM's "undefined" (CTASM-R22).
pub struct Flags { pub cf: Option<bool>, pub pf: Option<bool>, pub af: Option<bool>, pub zf: Option<bool>,
    pub sf: Option<bool>, pub of: Option<bool> }

/// User-visible state: `gpr` has 16 entries in `gpr_index` order, `xmm` 16; `mem` is the mapped bytes, `wr` the
/// writable addresses.
pub struct MState { pub rip: u64, pub gpr: Seq<u64>, pub xmm: Seq<u128>, pub flags: Flags, pub mem: Map<u64, u8>,
    pub wr: Set<u64> }

/// Leakage events (CTASM-R4): the address of each executed instruction, each access's address and width, the data
/// operands of an instruction off the DOIT list, a declassified value, and a `rep` string op's ranges.
pub enum Leak { Pc(u64), Rd(u64, nat), Wr(u64, nat), Vt(Seq<u64>), Declass(u64) }

/// The addresses that end or annotate a run, fixed by the image at load base `b` (`theorem::ctx_of`): the entry
/// points of `elf`'s terminal std paths, the declassify shims with the width of their argument, and the import slots
/// (GLOB_DAT, JUMP_SLOT).
pub struct Ctx { pub term: Map<u64, nat>, pub declass: Map<u64, crate::isa::Width>, pub import_slots: Set<u64> }

pub enum StepOut { Next(MState, Seq<Leak>), Halt(Seq<Leak>), Fault }

/// The bytes at `rip`, `n` of them, if all are mapped.
pub open spec fn fetch(s: MState, n: nat) -> Option<Seq<u8>> {
    if forall|k: int| 0 <= k < n ==> s.mem.dom().contains(#[trigger] ((s.rip + k) % 0x1_0000_0000_0000_0000) as u64) {
        Some(Seq::new(n, |k: int| s.mem[((s.rip + k) % 0x1_0000_0000_0000_0000) as u64]))
    } else {
        None
    }
}

/// The instruction at `rip` and its length (`lemma_unambiguous` makes the choice unique on the subset).
pub open spec fn decoded(s: MState) -> Option<(Instr, nat)> {
    if exists|i: Instr, n: nat| 1 <= n <= MAX_LEN && fetch(s, n) is Some && #[trigger] encodes(i, s.rip, fetch(s, n)->Some_0) {
        Some(choose|p: (Instr, nat)| 1 <= p.1 <= MAX_LEN && fetch(s, p.1) is Some && encodes(p.0, s.rip, fetch(s, p.1)->Some_0))
    } else {
        None
    }
}

/// One instruction's effect on the state, with `rip` already at the next instruction, and its leakage beyond
/// `Pc`; `None` is a fault. Split by the decoder's groups (the semantics tasks); a group not yet written faults.
pub open spec fn exec_alu(ctx: Ctx, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> { crate::sem_alu::alu_exec(i, s) }
pub open spec fn exec_mov(ctx: Ctx, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> { crate::sem_mov::mov_exec(i, s) }
pub open spec fn exec_ctl(ctx: Ctx, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> { crate::sem_ctl::ctl_exec(ctx, i, s) }
pub open spec fn exec_shift(ctx: Ctx, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> { crate::sem_shift::exec_shift(ctx, i, s) }
pub open spec fn exec_arith(ctx: Ctx, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> { crate::sem_arith::exec_arith(ctx, i, s) }
pub open spec fn exec_flag(ctx: Ctx, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> { crate::sem_flag::exec_flag(ctx, i, s) }
pub open spec fn exec_sse(ctx: Ctx, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> { crate::sem_sse::exec_sse(ctx, i, s) }
pub open spec fn exec_str(ctx: Ctx, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> { crate::sem_str::exec_str(ctx, i, s) }

pub open spec fn exec_instr(ctx: Ctx, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    match i {
        Instr::Alu { .. } => exec_alu(ctx, i, s),
        Instr::Mov { .. } | Instr::Movx { .. } | Instr::Lea { .. } | Instr::Xchg { .. } => exec_mov(ctx, i, s),
        Instr::Push { .. } | Instr::Pop { .. } | Instr::Call { .. } | Instr::Jmp { .. } | Instr::Jcc { .. }
            | Instr::Ret | Instr::Ud2 | Instr::Nop => exec_ctl(ctx, i, s),
        Instr::Sh { .. } | Instr::Shd { .. } => exec_shift(ctx, i, s),
        Instr::Un { .. } | Instr::MulDiv { .. } | Instr::Imul { .. } => exec_arith(ctx, i, s),
        Instr::Bit { .. } | Instr::Setcc { .. } | Instr::Cmov { .. } => exec_flag(ctx, i, s),
        Instr::Sse { .. } => exec_sse(ctx, i, s),
        Instr::RepMovs { .. } | Instr::RepStos { .. } => exec_str(ctx, i, s),
    }
}

/// The data operands of `i` in `s` that a non-DOIT instruction leaks (`Vt`), per the semantics tasks.
pub open spec fn data_operands(i: Instr, s: MState) -> Seq<u64> { crate::sem_data::data_operands(i, s) }

/// A direct call's target, if `i` is one.
pub open spec fn call_target(i: Instr) -> Option<u64> {
    match i { Instr::Call { t: Target::Direct(a) } => Some(a), _ => None }
}

/// The first `n` of the psABI argument registers `rdi, rsi, rdx, rcx, r8, r9`: what a terminal call hands its std
/// entry point of `n` argument words, which formats or reports them (a `panic_bounds_check` index, an
/// `unwrap_failed` error).
pub open spec fn term_args(s: MState, n: nat) -> Seq<u64> {
    seq![s.gpr[7], s.gpr[6], s.gpr[2], s.gpr[1], s.gpr[8], s.gpr[9]].take(if n < 6 { n as int } else { 6 })
}

/// One step: `Pc(rip)`, then the instruction's events. A direct call to a terminal entry point halts, leaking the
/// argument registers its FnAbi has (`ctx.term`) as `Vt` (CTASM-R10); one
/// to a declassify shim of argument width `w` emits `Declass` of `rdi`'s low `w` bytes, the argument the psABI
/// defines, and then runs the shim like any call (CTASM-R13).
pub open spec fn step(ctx: Ctx, s: MState) -> StepOut {
    match decoded(s) {
        None => StepOut::Fault,
        Some((i, n)) => {
            let pc = seq![Leak::Pc(s.rip)];
            if call_target(i) matches Some(a) && ctx.term.dom().contains(a) {
                StepOut::Halt(pc + seq![Leak::Vt(term_args(s, ctx.term[call_target(i)->Some_0]))])
            } else {
                let s1 = MState { rip: ((s.rip + n) % 0x1_0000_0000_0000_0000) as u64, gpr: s.gpr, xmm: s.xmm,
                    flags: s.flags, mem: s.mem, wr: s.wr };
                let dc = if call_target(i) matches Some(a) && ctx.declass.dom().contains(a) {
                    seq![Leak::Declass((s.gpr[7] as nat % crate::sem_core::wmod(ctx.declass[call_target(i)->Some_0])) as u64)]
                } else { seq![] };
                match exec_instr(ctx, i, s1) {
                    None => StepOut::Fault,
                    Some((s2, ev)) => {
                        let vt = if doit(i) { seq![] } else { seq![Leak::Vt(data_operands(i, s1))] };
                        StepOut::Next(s2, pc + dc + vt + ev)
                    },
                }
            }
        },
    }
}

pub enum Outcome { Running(MState), Returned(MState), Halted, Faulted }

pub struct RunOut { pub trace: Seq<Leak>, pub outcome: Outcome }

/// A root run of at most `n` steps from `s`: it stops `Returned` once `rip == ret` and `rsp == rsp0 + 8` (the
/// root's `ret` to its caller), `Halted` at a terminal call, `Faulted` at a fault.
pub open spec fn run_root(ctx: Ctx, s: MState, ret: u64, rsp0: u64, n: nat) -> RunOut
    decreases n,
{
    if s.rip == ret && s.gpr[4] == rsp0 + 8 {
        RunOut { trace: seq![], outcome: Outcome::Returned(s) }
    } else if n == 0 {
        RunOut { trace: seq![], outcome: Outcome::Running(s) }
    } else {
        match step(ctx, s) {
            StepOut::Fault => RunOut { trace: seq![], outcome: Outcome::Faulted },
            StepOut::Halt(ev) => RunOut { trace: ev, outcome: Outcome::Halted },
            StepOut::Next(s2, ev) => {
                let r = run_root(ctx, s2, ret, rsp0, (n - 1) as nat);
                RunOut { trace: ev + r.trace, outcome: r.outcome }
            },
        }
    }
}

} // verus!
