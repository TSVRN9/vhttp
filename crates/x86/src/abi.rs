//! How a MIR call and a machine call correspond (docs/x86/design.md §7): the memory and registers that represent the
//! arguments of `ctmir::sem` at entry and its result at return. The pass modes are rustc's own `FnAbi`, delivered through
//! the MIR channel; the registers are the x86-64 psABI's (§3.2.3).
#[cfg(verus_keep_ghost)]
use crate::elf::*;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::Ctx;
use ctcore::sem::{Frame, Val};
use ctmir::mir::MirCrate;
use ctmir::sem::CallPolicy;
use vstd::prelude::*;

verus! {

/// What is checked: the executable, the crate dump and the policy its MIR runs under.
pub struct World { pub img: Image, pub m: MirCrate, pub cp: CallPolicy }

/// Every address a run's leakage may depend on besides the MIR trace: the load base, the FS base, the import addresses
/// (per entry of `img.rels`), the entry's return address, `rsp` and
/// the `stk` stack bytes below it, and the address and length words of each argument.
pub struct Layout { pub base: u64, pub fs: u64, pub ext: Seq<u64>, pub ret: u64, pub rsp: u64, pub stk: u64,
    pub ptrs: Seq<Seq<u64>> }

pub open spec fn ctx_of(img: Image, lay: Layout) -> Ctx {
    Ctx {
        fs: lay.fs,
        code: code_of(img, lay.base),
        ext: Map::new(lay.ext.to_set(), |a: u64|
            Set::range(0int, lay.ext.len() as int).filter(|j: int| lay.ext[j] == a).map(|j: int| img.rels@[j].sym@)),
    }
}

/// `s` is an entry of `insts[i]`, at symbol value `sym`, on arguments `args` with the pointees `slots`: `loaded`, the
/// return address at `[rsp]`, the `lay.stk` bytes below `rsp` mapped and writable (P-OS 2), each argument represented where its pass mode puts it,
/// `&mut` pointees disjoint from every other argument, the stack and the image.
// SC-STUB: cl-x86-abi
pub open spec fn entry_rel(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, slots: Seq<Val>, s: MState) -> bool {
    false
}

/// `s2` is a return from the entry `s` whose MIR run ended in `fr`: local 0 represented where the return's pass mode puts
/// it, each `&mut` pointee holding its slot's final value, the psABI's callee-saved registers restored, and every other
/// byte outside the callee's frame unchanged.
// SC-STUB: cl-x86-abi
pub open spec fn exit_rel(w: World, i: nat, lay: Layout, fr: Frame, s: MState, s2: MState) -> bool {
    false
}

} // verus!
