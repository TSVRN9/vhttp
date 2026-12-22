//! The exec twins of `state`'s operand, flag and condition functions on `XState` (docs/x86/design.md §4), which every
//! group's `exec_*_x` calls as `Ops::…`. Each equals its spec, so a stub has no body: task cl-x86-xstate implements the
//! trait for `Ops` before the groups start, whose sessions edit only their own module.
use crate::isa::*;
use crate::state::Flags;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::xstate::XState;
use vstd::prelude::*;

verus! {

pub struct Ops;

pub trait XOps {
    // SC-STUB: cl-x86-xstate
    fn width_bytes_x(w: Width) -> (r: usize)
        ensures r == width_bytes(w),
    ;

    // SC-STUB: cl-x86-xstate
    fn gpr_index_x(g: Gpr) -> (r: usize)
        ensures r == gpr_index(g), r < 16,
    ;

    // SC-STUB: cl-x86-xstate
    fn ea_x(s: &XState, m: Mem, next: u64) -> (r: u64)
        ensures r == ea(s@, m, next),
    ;

    /// Up to 16 bytes, so for the XMM forms too.
    // SC-STUB: cl-x86-xstate
    fn read_mem_x(s: &XState, a: u64, n: usize) -> (r: Option<u128>)
        requires s.wf(), n <= 16,
        ensures match read_mem(s@, a, n as nat) { Some(v) => r is Some && r->Some_0 == v, None => r is None },
    ;

    // SC-STUB: cl-x86-xstate
    fn write_mem_x(s: &mut XState, a: u64, n: usize, v: u128) -> (r: bool)
        requires old(s).wf(), n <= 16,
        ensures
            final(s).wf(),
            match write_mem(old(s)@, a, n as nat, v as nat) { Some(s2) => r && final(s)@ == s2, None => !r && final(s)@ == old(s)@ },
    ;

    // SC-STUB: cl-x86-xstate
    fn read_opnd_x(s: &XState, o: Opnd, w: Width, next: u64) -> (r: Option<u64>)
        requires s.wf(),
        ensures match read_opnd(s@, o, w, next) { Some((v, _)) => r == Some(v), None => r is None },
    ;

    // SC-STUB: cl-x86-xstate
    fn write_opnd_x(s: &mut XState, o: Opnd, w: Width, v: u64, next: u64) -> (r: bool)
        requires old(s).wf(),
        ensures
            final(s).wf(),
            match write_opnd(old(s)@, o, w, v, next) { Some((s2, _)) => r && final(s)@ == s2, None => !r && final(s)@ == old(s)@ },
    ;

    // SC-STUB: cl-x86-xstate
    fn flags_res_x(w: Width, r: u64, cf: Option<bool>, of: Option<bool>, af: Option<bool>) -> (f: Flags)
        requires !(w is W16),
        ensures f == flags_res(w, r as nat, cf, of, af),
    ;

    // SC-STUB: cl-x86-xstate
    fn flags_add_x(w: Width, a: u64, b: u64, c: bool) -> (f: Flags)
        requires !(w is W16),
        ensures f == flags_add(w, a, b, c),
    ;

    // SC-STUB: cl-x86-xstate
    fn flags_sub_x(w: Width, a: u64, b: u64, c: bool) -> (f: Flags)
        requires !(w is W16),
        ensures f == flags_sub(w, a, b, c),
    ;

    // SC-STUB: cl-x86-xstate
    fn flags_logic_x(w: Width, r: u64) -> (f: Flags)
        requires !(w is W16),
        ensures f == flags_logic(w, r),
    ;

    // SC-STUB: cl-x86-xstate
    fn cond_x(c: Cond, f: Flags) -> (r: Option<bool>)
        ensures r == cond(c, f),
    ;
}

} // verus!
