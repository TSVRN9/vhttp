//! The exchanges of a run with the kernel, on both sides of `whole::theorem_whole`: system calls with what they send and get back. What each side allocates
//! is not compared. The MIR side is `ctmir::sem_eff` (docs/x86/mir.md).
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::sys::io_abs;
use crate::sys::{IoCall, IoRet};
use vstd::prelude::*;

verus! {

pub type Io = Seq<(IoCall, IoRet)>;

/// The kernel as MIR sees it: the answer to a call after the exchanges so far.
pub type MirEnv = spec_fn(Io, IoCall) -> IoRet;

pub open spec fn call_in(c: ctmir::sem_eff::IoCall) -> IoCall { IoCall { nr: c.nr, args: c.args, sent: c.sent } }

pub open spec fn io_in(io: ctmir::sem_eff::Io) -> Io {
    io.map_values(|x: (ctmir::sem_eff::IoCall, ctmir::sem_eff::IoRet)| (call_in(x.0), IoRet { ret: x.1.ret, got: x.1.got }))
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

} // verus!
