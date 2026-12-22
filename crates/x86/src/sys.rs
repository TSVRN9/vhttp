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

/// What it may have done when it comes back in `s2`: the memory it writes and nothing else, the pages it maps, `rax`.
// SC-STUB: cl-x86-sys
pub open spec fn sys_post(s: MState, s2: MState) -> bool {
    false
}

/// The number and the arguments that number has: what the call leaks.
// SC-STUB: cl-x86-sys
pub open spec fn sys_args(s: MState) -> Seq<u64> {
    s.gpr
}

/// The registers across a system call: only rax, rcx and r11 change (SDM Vol. 2, SYSCALL; psABI §A.2.1).
pub open spec fn sys_ret(s: MState, s2: MState) -> bool {
    &&& s2.rip == s.rip
    &&& s2.xmm == s.xmm
    &&& forall|j: int| 0 <= j < 16 && j != 0 && j != 1 && j != 11 ==> #[trigger] s2.gpr[j] == s.gpr[j]
}

} // verus!
