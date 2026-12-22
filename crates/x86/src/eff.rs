//! The statement for functions that allocate or make system calls, `main` among them (docs/x86/design.md §7.4). Both sides
//! make the same system calls with the same contents and get the same answers; what each allocates is related, not equal.
//! It covers runs that never return. `ctmir::sem` has no environment and no heap in its runs, so `eff_run` is an
//! interface that `ctmir` is to provide. There is no leakage claim: the trace holds addresses the allocator chose.
use crate::abi::{Layout, World};
#[cfg(verus_keep_ghost)]
use crate::refine::{prefix, run_at};
use crate::refine::Row;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::step::env_ok;
use crate::step::{End, Env};
#[cfg(verus_keep_ghost)]
use crate::sys::io_abs;
use crate::sys::{IoCall, IoRet};
use ctcore::sem::{Frame, Val};
use ctmir::mir::MirCrate;
use ctmir::sem::CallPolicy;
use ctmir::sem_heap::Block;
use vstd::prelude::*;

verus! {

/// `ctmir`'s heap model: the blocks ever allocated, by identity.
pub type Heap = Seq<Block>;

pub type Io = Seq<(IoCall, IoRet)>;

/// The environment as MIR sees it: the answer to a call after the exchanges so far.
pub type MirEnv = spec_fn(Io, IoCall) -> IoRet;

/// A run's outcome; `Fuel` holds the exchanges made before the fuel ran out.
pub enum EffOut { Done(Frame, Heap, Io), Fuel(Io), Panic, Unsup }

/// `ctmir::sem::mir_run` with a heap and system calls, in a subset that holds every function `main` reaches.
// SC-STUB: cl-x86-mir
pub open spec fn eff_run(m: MirCrate, cp: CallPolicy, i: nat, args: Seq<Val>, slots: Seq<Val>, h: Heap, me: MirEnv, fuel: nat) -> EffOut {
    EffOut::Unsup
}

/// `abi::entry_rel` with a heap: every live block of `h` is represented in `s`, disjoint from the others, the stack and
/// the image, and the allocator's own data is well formed.
// SC-STUB: cl-x86-abi
pub open spec fn eff_entry(w: World, r: Row, lay: Layout, a: Seq<Val>, sl: Seq<Val>, h: Heap, s: MState) -> bool {
    false
}

/// `abi::exit_rel` with a heap: the result, the pointees and every live block of `h2` represented in `s2`, the allocator's
/// data well formed; bytes of no live block, of the allocator and below the entry's `rsp` may have changed.
// SC-STUB: cl-x86-abi
pub open spec fn eff_exit(w: World, r: Row, lay: Layout, fr: Frame, h2: Heap, s: MState, s2: MState) -> bool {
    false
}

/// The exchanges of the machine's system calls, leaving out those that only manage memory.
pub open spec fn io_of(calls: Seq<(MState, MState)>) -> Io
    decreases calls.len(),
{
    if calls.len() == 0 { seq![] } else {
        let r = io_of(calls.drop_last());
        match io_abs(calls.last().0, calls.last().1) { Some(x) => r.push(x), None => r }
    }
}

pub open spec fn mach_io(w: World, e: Env, lay: Layout, s: MState, n: nat) -> Io { io_of(run_at(w, e, lay, s, n).calls) }

/// `me` answers every call of the machine's run as `e` did.
pub open spec fn env_sim(w: World, me: MirEnv, e: Env, lay: Layout, s: MState) -> bool {
    forall|n: nat, j: int| 0 <= j < mach_io(w, e, lay, s, n).len() ==>
        me(mach_io(w, e, lay, s, n).take(j), (#[trigger] mach_io(w, e, lay, s, n)[j]).0) == mach_io(w, e, lay, s, n)[j].1
}

pub open spec fn eff_hyp(w: World, r: Row, e: Env, me: MirEnv, lay: Layout, a: Seq<Val>, sl: Seq<Val>, h: Heap, s: MState) -> bool {
    env_ok(e) && r.stk <= lay.stk && eff_entry(w, r, lay, a, sl, h, s) && env_sim(w, me, e, lay, s)
}

pub open spec fn eff_out(w: World, r: Row, a: Seq<Val>, sl: Seq<Val>, h: Heap, me: MirEnv, fuel: nat) -> EffOut {
    eff_run(w.m, w.cp, r.inst as nat, a, sl, h, me, fuel)
}

pub open spec fn eff_returns(w: World, r: Row, e: Env, lay: Layout, s: MState, fr: Frame, h2: Heap, io: Io, n: nat) -> bool {
    let o = run_at(w, e, lay, s, n);
    io_of(o.calls) == io && (o.end matches End::Returned(s2) && eff_exit(w, r, lay, fr, h2, s, s2))
}

/// The machine run makes at least the exchanges `io`.
pub open spec fn makes(w: World, e: Env, lay: Layout, s: MState, io: Io, n: nat) -> bool { prefix(io, mach_io(w, e, lay, s, n)) }

/// Some MIR run makes at least the exchanges `io`, or MIR panics.
pub open spec fn allowed(o: EffOut, io: Io) -> bool {
    match o { EffOut::Done(_, _, x) | EffOut::Fuel(x) => prefix(io, x), EffOut::Panic => true, EffOut::Unsup => false }
}

/// **Refinement with effects**: a run MIR completes returns with its result and exchanges; the machine makes every
/// exchange MIR makes, returning or not (it does not hang); and it makes no other.
pub open spec fn eff_refines(w: World, r: Row) -> bool {
    &&& forall|e: Env, me: MirEnv, lay: Layout, a: Seq<Val>, sl: Seq<Val>, h: Heap, s: MState, fuel: nat|
        #![trigger eff_hyp(w, r, e, me, lay, a, sl, h, s), eff_out(w, r, a, sl, h, me, fuel)]
        eff_hyp(w, r, e, me, lay, a, sl, h, s) ==> match eff_out(w, r, a, sl, h, me, fuel) {
            EffOut::Done(fr, h2, io) => exists|n: nat| #[trigger] eff_returns(w, r, e, lay, s, fr, h2, io, n),
            EffOut::Fuel(io) => exists|n: nat| #[trigger] makes(w, e, lay, s, io, n),
            EffOut::Panic => true,
            EffOut::Unsup => false,
        }
    &&& forall|e: Env, me: MirEnv, lay: Layout, a: Seq<Val>, sl: Seq<Val>, h: Heap, s: MState, n: nat|
        #![trigger eff_hyp(w, r, e, me, lay, a, sl, h, s), mach_io(w, e, lay, s, n)]
        eff_hyp(w, r, e, me, lay, a, sl, h, s) ==>
            exists|fuel: nat| allowed(#[trigger] eff_out(w, r, a, sl, h, me, fuel), mach_io(w, e, lay, s, n))
}

/// Some call meets the hypotheses, and MIR runs it without a panic for every fuel.
pub open spec fn eff_sat(w: World, r: Row) -> bool {
    exists|e: Env, me: MirEnv, lay: Layout, a: Seq<Val>, sl: Seq<Val>, h: Heap, s: MState|
        #[trigger] eff_hyp(w, r, e, me, lay, a, sl, h, s) && forall|fuel: nat| !(#[trigger] eff_out(w, r, a, sl, h, me, fuel) is Panic)
}

} // verus!
