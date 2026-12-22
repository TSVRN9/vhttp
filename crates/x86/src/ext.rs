//! The imports (docs/x86/design.md §6): the functions the executable takes from shared libraries (75 undefined dynamic
//! symbols at e25b2f2c), as contracts on the state at entry and at return. They are P-OS's behaviours read at the C ABI,
//! so this table is where the model meets that premise. An import without a row has precondition `false`: a run that
//! reaches it faults.
#[cfg(verus_keep_ghost)]
use crate::state::*;
use vstd::prelude::*;

verus! {

/// Import `sym` (its dynamic symbol name) may be called in `s`: its pointer arguments are mapped as it needs.
// SC-STUB: cl-x86-ext
pub open spec fn ext_pre(sym: Seq<u8>, s: MState) -> bool {
    false
}

/// What import `sym` called in `s` may do by the time it returns in `s2`: the memory it writes and nothing else, `rax`.
// SC-STUB: cl-x86-ext
pub open spec fn ext_post(sym: Seq<u8>, s: MState, s2: MState) -> bool {
    false
}

/// The argument registers, in psABI order, of the name in `syms` that has the most: what a call to an address with these
/// names leaks.
// SC-STUB: cl-x86-ext
pub open spec fn ext_args(syms: Set<Seq<u8>>, s: MState) -> Seq<u64> {
    s.gpr
}

/// A psABI return from a function entered in `s` (x86-64 psABI §3.2.1-3.2.2): to the address at `[rsp]`, `rsp` 8 higher,
/// rbx, rbp and r12-r15 as they were.
pub open spec fn sysv_ret(s: MState, s2: MState) -> bool {
    &&& s2.rip == le_bytes(s.mem, s.gpr[4], 8)
    &&& s2.gpr[4] == wrap(s.gpr[4] + 8)
    &&& s2.gpr[3] == s.gpr[3] && s2.gpr[5] == s.gpr[5]
    &&& forall|j: int| 12 <= j < 16 ==> #[trigger] s2.gpr[j] == s.gpr[j]
}

} // verus!
