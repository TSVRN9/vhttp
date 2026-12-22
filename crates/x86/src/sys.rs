//! The kernel boundary (docs/x86/design.md §6): what each system call does to the machine state, by the Linux x86-64
//! convention (psABI §A.2.1: number in rax, arguments in rdi, rsi, rdx, r10, r8, r9). These are P-OS's behaviours, and
//! the only place where code outside the executable acts on a run. A call without a row has precondition `false`: a run
//! that makes it faults.
#[cfg(verus_keep_ghost)]
use crate::state::*;
use vstd::prelude::*;

verus! {

/// The system call that `s`, whose `rip` is after the SYSCALL, asks for may be made: its number has a row and its pointer
/// arguments are mapped as the kernel uses them.
// SC-STUB: cl-x86-sys
pub open spec fn sys_pre(s: MState) -> bool {
    false
}

/// What it may have done when it comes back in `s2`: the memory it writes and nothing else (no byte
/// of the stack below `rsp` either), the pages it maps, `rax`.
// SC-STUB: cl-x86-sys
pub open spec fn sys_post(s: MState, s2: MState) -> bool {
    false
}

/// The number and the arguments that number has: what the call leaks.
// SC-STUB: cl-x86-sys
pub open spec fn sys_args(s: MState) -> Seq<u64> {
    s.gpr
}

/// What the program and the kernel exchange in a call, free of addresses and registers: the call's number, its scalar
/// arguments and the bytes it hands over; its result and the bytes it delivers.
pub struct IoCall { pub nr: u64, pub args: Seq<u64>, pub sent: Seq<u8> }

pub struct IoRet { pub ret: u64, pub got: Seq<u8> }

/// The exchange of the call made in `s` that came back in `s2`; `None` for one that only manages memory (`mmap`).
// SC-STUB: cl-x86-sys
pub open spec fn io_abs(s: MState, s2: MState) -> Option<(IoCall, IoRet)> {
    None
}

/// The registers across a system call: only rax, rcx and r11 change (SDM Vol. 2, SYSCALL; psABI §A.2.1).
pub open spec fn sys_ret(s: MState, s2: MState) -> bool {
    &&& s2.rip == s.rip
    &&& s2.xmm == s.xmm
    &&& s2.df == s.df
    &&& forall|j: int| 0 <= j < 16 && j != 0 && j != 1 && j != 11 ==> #[trigger] s2.gpr[j] == s.gpr[j]
}

} // verus!
