//! Shift, rotate and SHLD/SHRD semantics (docs/design/ct-asm.md §5.3, plan Task A7c): `sem::exec_shift`, over the
//! `sem_core` shift value and flag fns. An RCL/RCR with an undefined CF, and an undefined SHLD/SHRD result, fault.
//! A shift by a masked count of 0 still writes its destination (so a 32-bit register destination zero-extends, as on
//! Intel cores) and leaves every flag as it was.
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{Ctx, Flags, Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::sem_core::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// The raw count: an immediate, `cl` (SDM: the count is the low byte of rcx), or the implicit 1.
pub open spec fn count_val(s: MState, c: Count) -> nat {
    match c { Count::Imm(k) => k as nat, Count::Cl => s.gpr[1] as nat % 256, Count::One => 1 }
}

pub open spec fn with_flags(s: MState, f: Flags) -> MState {
    MState { rip: s.rip, gpr: s.gpr, xmm: s.xmm, flags: f, mem: s.mem, wr: s.wr }
}

pub open spec fn exec_shift(ctx: Ctx, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    match i {
        Instr::Sh { op, w, dst, count } => {
            let cnt = count_val(s, count);
            if (op == Shift::Rcl || op == Shift::Rcr) && s.flags.cf is None {
                None
            } else {
                match read_opnd(s, dst, w, s.rip) {
                    None => None,
                    Some((v, rl)) => match write_opnd(s, dst, w, shift_val(op, w, v, cnt, s.flags.cf == Some(true)), s.rip) {
                        None => None,
                        Some((s2, wl)) => Some((with_flags(s2, flags_shift(op, w, v, cnt, s.flags)), rl + wl)),
                    },
                }
            }
        },
        Instr::Shd { left, w, dst, src, count } => {
            let cnt = count_val(s, count);
            match (read_opnd(s, dst, w, s.rip), read_opnd(s, Opnd::Reg(src), w, s.rip)) {
                (Some((v, rl)), Some((y, _))) => match shd_val(left, w, v, y, cnt) {
                    None => None,
                    Some(r) => match write_opnd(s, dst, w, r, s.rip) {
                        None => None,
                        Some((s2, wl)) => Some((with_flags(s2, flags_shd(left, w, v, y, cnt, s.flags)), rl + wl)),
                    },
                },
                _ => None,
            }
        },
        _ => None,
    }
}

// ---- witnesses (no `requires`) ----

/// `rcl $1, %rax` on an undefined CF faults; `shl $0, %rax` leaves the flags as they were.
proof fn witness_shift(ctx: Ctx, s: MState)
    ensures
        s.flags.cf is None ==> exec_shift(ctx, Instr::Sh { op: Shift::Rcl, w: Width::W8, dst: Opnd::Reg(Gpr::Rax),
            count: Count::One }, s) is None,
        s.gpr.len() == 16 ==> match exec_shift(ctx, Instr::Sh { op: Shift::Shl, w: Width::W8, dst: Opnd::Reg(Gpr::Rax),
            count: Count::Imm(0) }, s) {
            Some((s2, lk)) => s2.flags == s.flags && lk == Seq::<Leak>::empty(),
            None => false,
        },
{
}

} // verus!
