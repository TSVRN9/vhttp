//! The second kind of row (docs/x86/design.md §7.5): a routine with no MIR body, written as instructions, whose contract is
//! proved directly on its machine code. `mem` has the byte routines; the start-up code, the system-call wrappers and the
//! allocator's entry points are to use the same form (task cl-x86-rt).
#[cfg(verus_keep_ghost)]
use crate::abi::ctx_of;
use crate::abi::Layout;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
use crate::state::{Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, wrap};
#[cfg(verus_keep_ghost)]
use crate::step::{env_ok, run};
use crate::step::{End, Env};
use vstd::prelude::*;

verus! {

/// `pre` of the entry state; `post` of the entry state, the return state and the system calls made; `leak` the trace,
/// from the routine's load address, `rsp` and the words `pubs` reads at entry. What `pubs` leaves out does not leak.
pub struct Contract {
    pub pre: spec_fn(MState) -> bool,
    pub post: spec_fn(MState, MState, Seq<(MState, MState)>) -> bool,
    pub pubs: spec_fn(MState) -> Seq<u64>,
    pub leak: spec_fn(u64, u64, Seq<u64>) -> Seq<Leak>,
}

/// `s` enters the routine at `sym` in the image loaded as `lay` says.
pub open spec fn asm_entry(img: Image, sym: u64, c: Contract, e: Env, lay: Layout, s: MState) -> bool {
    &&& env_ok(e)
    &&& loaded(img, lay.base, s)
    &&& s.rip == wrap(lay.base + sym)
    &&& lay.rsp == s.gpr[4]
    &&& lay.ret == le_bytes(s.mem, s.gpr[4], 8)
    &&& (c.pre)(s)
}

pub open spec fn asm_returns(img: Image, c: Contract, e: Env, lay: Layout, s: MState, n: nat) -> bool {
    let o = run(ctx_of(img, lay), e, s, lay.ret, lay.rsp, 0, n);
    &&& o.trace == (c.leak)(s.rip, lay.rsp, (c.pubs)(s))
    &&& o.end matches End::Returned(s2) && (c.post)(s, s2, o.calls)
}

/// The code at `sym` does what `c` promises from every entry, and some entry exists.
pub open spec fn asm_row(img: Image, sym: u64, c: Contract) -> bool {
    &&& forall|e: Env, lay: Layout, s: MState| #[trigger] asm_entry(img, sym, c, e, lay, s) ==>
        exists|n: nat| #[trigger] asm_returns(img, c, e, lay, s, n)
    &&& exists|e: Env, lay: Layout, s: MState| #[trigger] asm_entry(img, sym, c, e, lay, s)
}

} // verus!
