//! How a MIR call and a machine call correspond (docs/x86/design.md §7): the memory and registers that represent the
//! arguments of `ctmir::sem` at entry and its result at return. The pass modes are rustc's own `FnAbi`, delivered through
//! the MIR channel; the registers are the x86-64 psABI's (§3.2.3).
#[cfg(verus_keep_ghost)]
use crate::elf::*;
use crate::elf::Image;
use crate::mem::MemTab;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::Ctx;
use ctcore::sem::{Frame, Val};
use ctmir::mir::MirCrate;
use ctmir::sem::CallPolicy;
use vstd::prelude::*;

verus! {

/// What is checked: the executable, where its byte routines are (`mem`), the crate dump and the policy its MIR runs under.
pub struct World { pub img: Image, pub mem: MemTab, pub m: MirCrate, pub cp: CallPolicy }

/// Every address a run's leakage may depend on besides the MIR trace: the load base, the FS base, the entry's return
/// address, `rsp` and the `stk` stack bytes below it, and the address and length words of each argument.
pub struct Layout { pub base: u64, pub fs: u64, pub ret: u64, pub rsp: u64, pub stk: u64,
    pub ptrs: Seq<Seq<u64>> }

pub open spec fn ctx_of(img: Image, lay: Layout) -> Ctx {
    Ctx { fs: lay.fs, code: code_of(img, lay.base) }
}

/// A psABI return from a function entered in `s` (x86-64 psABI §3.2.1-3.2.2): to the address at `[rsp]`, `rsp` 8 higher,
/// DF clear, rbx, rbp and r12-r15 as they were.
pub open spec fn sysv_ret(s: MState, s2: MState) -> bool {
    &&& s2.rip == le_bytes(s.mem, s.gpr[4], 8)
    &&& s2.gpr[4] == wrap(s.gpr[4] + 8)
    &&& !s2.df
    &&& s2.gpr[3] == s.gpr[3] && s2.gpr[5] == s.gpr[5]
    &&& forall|j: int| 12 <= j < 16 ==> #[trigger] s2.gpr[j] == s.gpr[j]
}

/// `s` is an entry of `insts[i]`, at symbol value `sym`, on arguments `args` with the pointees `slots`: `loaded`, the
/// return address at `[rsp]`, DF clear, the `lay.stk` bytes below `rsp` mapped and writable (P-OS 2), each argument
/// represented where its pass mode puts it, /// `&mut` pointees disjoint from every other argument, the stack and the image.
// SC-STUB: cl-x86-abi
pub open spec fn entry_rel(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, slots: Seq<Val>, s: MState) -> bool {
    false
}

/// `s2` is a return from the entry `s` whose MIR run ended in `fr`: local 0 represented where the return's pass mode puts
/// it, each `&mut` pointee holding its slot's final value, the psABI's callee-saved registers restored, and every other
/// byte outside the callee's frame unchanged. For functions that neither allocate nor write what an argument only leads
/// to; the others are `eff`'s.
// SC-STUB: cl-x86-abi
pub open spec fn exit_rel(w: World, i: nat, lay: Layout, fr: Frame, s: MState, s2: MState) -> bool {
    false
}

} // verus!
