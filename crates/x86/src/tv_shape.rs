//! What a return leaves behind besides the result (`tv_ret::RK`), for `tv` (docs/x86/design.md §8.5): the pointee of each `&mut` parameter,
//! whose bytes hold the final value of its slot by a shape (`tv_layout`). `tv_entry` derives the shape from the layout, the explorer checks
//! that the machine's bytes hold the slot's terms.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi_val::mem_rd;
#[cfg(verus_keep_ghost)]
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::tv_layout::holds;
use crate::tv_layout::Sh;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::Frame;
use vstd::prelude::*;

verus! {

/// The `z` bytes at `lay.ptrs[arg][0]` hold the slot of parameter `arg` by `sh` at the return.
pub struct Mu { pub arg: usize, pub z: u64, pub sh: Sh }

pub struct Ends { pub muts: Vec<Mu> }

pub open spec fn mu_ok(u: Mu, lay: Layout, fr: Frame, s2: MState) -> bool {
    holds(u.sh, fr.slots[u.arg as int], mem_rd(s2.mem, lay.ptrs[u.arg as int][0] as int), 0)
}

/// The return state `s2` holds what `en` says of the frame `fr`, and wrote nothing but its stack and the exclusive regions of `gs`.
pub open spec fn ends_ok(en: Ends, gs: Seq<Rg>, fr: Frame, lay: Layout, s0: MState, s2: MState) -> bool {
    &&& same_off(gs, ISet::empty(), lay, s0, s2.mem)
    &&& forall|k: int| 0 <= k < en.muts@.len() ==> mu_ok(#[trigger] en.muts@[k], lay, fr, s2)
}

} // verus!
