//! The statement for functions that allocate or make system calls, `main` among them (docs/x86/design.md §7.4). Both sides
//! make the same system calls with the same contents and get the same answers; what each allocates is related, not equal.
//! It covers runs that never return. The MIR side is `ctmir::sem_eff` (docs/x86/mir.md). There is no leakage claim: the trace holds addresses the allocator chose.
use crate::abi::{Layout, World};
#[cfg(verus_keep_ghost)]
use crate::refine::{prefix, run_at};
use crate::refine::Row;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::step::env_ok;
use crate::step::{End, Env};
#[cfg(verus_keep_ghost)]
use crate::sys::{io_abs, is_err, SYS_MMAP};
use crate::sys::{IoCall, IoRet};
use ctcore::sem::{Frame, Val};
use ctmir::mir::MirCrate;
use ctmir::sem::CallPolicy;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{EEnv, Er};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_val::{val_run, VOut};
#[cfg(verus_keep_ghost)]
use ctmir::sem_heap::BShape;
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

pub open spec fn call_in(c: ctmir::sem_eff::IoCall) -> IoCall { IoCall { nr: c.nr, args: c.args, sent: c.sent } }

pub open spec fn io_in(io: ctmir::sem_eff::Io) -> Io {
    io.map_values(|x: (ctmir::sem_eff::IoCall, ctmir::sem_eff::IoRet)| (call_in(x.0), IoRet { ret: x.1.ret, got: x.1.got }))
}

/// The address `me` gives for what `args` describes: its answer to an `mmap`, the call that is no exchange (`sys::io_abs`),
/// so `env_sim` leaves it open. `None`: a failure.
pub open spec fn addr_of(me: MirEnv, args: Seq<u64>) -> Option<nat> {
    let r = me(seq![], IoCall { nr: SYS_MMAP, args, sent: seq![] }).ret;
    if is_err(r) { None } else { Some(r as nat) }
}

/// The choices `ctmir::sem_eff` leaves to its environment: the kernel's answers, and the addresses of heap blocks,
/// locals, globals and functions, by the number of objects so far, the size and the alignment; and the number
/// `compare_bytes` returns.
pub open spec fn eenv(me: MirEnv) -> EEnv {
    EEnv {
        io: |io: ctmir::sem_eff::Io, c: ctmir::sem_eff::IoCall| { let r = me(io_in(io), call_in(c)); ctmir::sem_eff::IoRet { ret: r.ret, got: r.got } },
        heap: |sh: Seq<BShape>, n: nat, al: nat| addr_of(me, seq![0u64, sh.len() as u64, n as u64, al as u64]),
        stack: |sh: Seq<BShape>, n: nat, al: nat| addr_of(me, seq![1u64, sh.len() as u64, n as u64, al as u64]),
        glob: |k: nat| me(seq![], IoCall { nr: SYS_MMAP, args: seq![2u64, k as u64], sent: seq![] }).ret as nat,
        func: |i: usize| me(seq![], IoCall { nr: SYS_MMAP, args: seq![3u64, i as u64], sent: seq![] }).ret as nat,
        cmp: |x: Seq<u8>, y: Seq<u8>| me(seq![], IoCall { nr: SYS_MMAP, args: seq![4u64, x.len() as u64], sent: x + y }).ret as nat % 0x1_0000_0000,
        strict: false,
    }
}

/// `ctmir::sem::mir_run` with a heap and system calls, for every function `main` reaches: `ctmir::sem_eff` at the
/// interface of `Val`s. `cp` has no part in it: the bodies of `core` and `alloc` run. A run that ends the process makes no
/// further exchange (`Fuel`). Undefined behaviour, and an environment that gives no usable address, claim nothing, as a
/// panic.
pub open spec fn eff_run(m: MirCrate, cp: CallPolicy, i: nat, args: Seq<Val>, slots: Seq<Val>, h: Heap, me: MirEnv, fuel: nat) -> EffOut {
    match val_run(m, eenv(me), i, args, slots, h, fuel) {
        VOut::Done(fr, h2, io) => EffOut::Done(fr, h2, io_in(io)),
        VOut::Exit(io) | VOut::Fuel(io) => EffOut::Fuel(io_in(io)),
        VOut::Stop(Er::Unsup, _) => EffOut::Unsup,
        VOut::Stop(_, _) => EffOut::Panic,
    }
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
