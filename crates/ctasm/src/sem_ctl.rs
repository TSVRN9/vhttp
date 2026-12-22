//! `exec_ctl` (docs/design/ct-asm.md §5.3, plan task A7b): PUSH, POP, CALL, JMP, Jcc, RET, UD2, NOP. Trusted spec
//! under premise (v), a transcription of the Intel SDM (Vol. 2 PUSH, POP, CALL, JMP, Jcc, RET, UD2, NOP Operation
//! sections). `rip` is already the next instruction's address (`sem::step`), and `Pc` carries every transfer's target.
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{Ctx, Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::sem_core::*;
use vstd::prelude::*;

verus! {

pub open spec fn rsp_of(s: MState) -> u64 {
    s.gpr[gpr_index(Gpr::Rsp) as int]
}

/// `s` with `rsp` and `rip` replaced.
pub open spec fn with_rsp_rip(s: MState, rsp: u64, rip: u64) -> MState {
    MState { rip, gpr: s.gpr.update(gpr_index(Gpr::Rsp) as int, rsp), xmm: s.xmm, flags: s.flags, mem: s.mem, wr: s.wr }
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

/// An indirect transfer through memory that overlaps an import slot (GLOB_DAT, JUMP_SLOT) leaves the image
/// (CTASM-R9). Any overlap of the 8-byte read with a slot counts, so an unaligned read cannot slip past.
pub open spec fn hits_slot(ctx: Ctx, a: u64) -> bool {
    exists|d: int| -7 <= d <= 7 && ctx.import_slots.contains(#[trigger] wrap(a as int + d))
}

/// The target of `t` and its leaks: a direct target is known; an indirect one is read at 8 bytes (`Rd` for memory),
/// and a memory operand on an import slot is a fault (CTASM-R9).
pub open spec fn target_of(ctx: Ctx, t: Target, s: MState) -> Option<(u64, Seq<Leak>)> {
    match t {
        Target::Direct(a) => Some((a, seq![])),
        Target::Ind(Opnd::Mem(m)) => if hits_slot(ctx, ea(s, m, s.rip)) {
            None
        } else {
            read_opnd(s, Opnd::Mem(m), Width::W8, s.rip)
        },
        Target::Ind(o) => read_opnd(s, o, Width::W8, s.rip),
    }
}

/// `exec_ctl`'s body. `call` pushes the next `rip`; `ret` pops it; `pop rsp` and a `pop` to memory addressed off `rsp`
/// use the incremented `rsp` (SDM POP); `ud2` is `None` (a fault); a `Jcc` on an undefined flag is `None` (CTASM-R22).
pub open spec fn ctl_exec(ctx: Ctx, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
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
        Instr::Call { t } => match target_of(ctx, t, s) {
            Some((a, l1)) => match push64(s, s.rip) {
                Some((s2, l2)) => Some((with_rsp_rip(s2, rsp_of(s2), a), l1 + l2)),
                None => None,
            },
            None => None,
        },
        Instr::Jmp { t } => match target_of(ctx, t, s) {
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
        _ => None,
    }
}

/// SDM witnesses: `ud2` faults; `jae` on an undefined CF faults; a direct `call` pushes the next `rip` (leaking
/// `Wr(rsp-8, 8)`) and moves `rip` to the target; an indirect call through an import slot faults.
proof fn witness_ctl(ctx: Ctx, s: MState, a: u64, m: Mem)
    ensures
        ctl_exec(ctx, Instr::Ud2, s) is None,
        s.flags.cf is None ==> ctl_exec(ctx, Instr::Jcc { c: Cond::Ae, t: a }, s) is None,
        (s.gpr.len() == 16 && writable(s, wrap(rsp_of(s) as int - 8), 8)) ==> (
            ctl_exec(ctx, Instr::Call { t: Target::Direct(a) }, s) matches Some((s2, ev)) && s2.rip == a
            && ev == seq![Leak::Wr(wrap(rsp_of(s) as int - 8), 8)]),
        hits_slot(ctx, ea(s, m, s.rip)) ==> ctl_exec(ctx, Instr::Call { t: Target::Ind(Opnd::Mem(m)) }, s) is None,
        hits_slot(ctx, ea(s, m, s.rip)) ==> ctl_exec(ctx, Instr::Jmp { t: Target::Ind(Opnd::Mem(m)) }, s) is None,
{
}

} // verus!
