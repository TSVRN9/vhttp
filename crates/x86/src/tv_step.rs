//! One symbolic machine step (docs/x86/design.md §8): the per-instruction transfer contract. `sym_step` turns the
//! symbolic state before an instruction into the one after it, for every machine state it describes at once, and gives the
//! instruction's leaks as terms. `None` refuses the instruction, or the access, and claims nothing.
use crate::abi::Layout;
use crate::isa::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::step::step_instr;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// Where the instruction leads: on, at the new state's `pc`; to `t` if the 0/1 term `c` is 1, else to `f`, both image
/// offsets; or back to the caller, by the RET that pops the entry's return address.
pub enum Go { On, Br { c: usize, t: u64, f: u64 }, Ret }

/// The instruction decoded at image offset `o` as it is at `base + o`: direct branch targets move with the load base, the
/// rest is position-independent.
pub open spec fn rebased(base: u64, i: Instr) -> Instr {
    match i {
        Instr::Call { t: Target::Direct(t) } => Instr::Call { t: Target::Direct(wrap(base + t)) },
        Instr::Jmp { t: Target::Direct(t) } => Instr::Jmp { t: Target::Direct(wrap(base + t)) },
        Instr::Jcc { c, t } => Instr::Jcc { c, t: wrap(base + t) },
        _ => i,
    }
}

pub open spec fn stepped(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, go: Go, s: MState) -> bool {
    &&& mrel(ns, q, lay, s0, m, s)
    &&& match go {
        Go::On => at_pc(lay, m.pc, s),
        Go::Br { c, t, f } => val(ns, q, c) <= 1 && at_pc(lay, if val(ns, q, c) == 1 { t } else { f }, s),
        Go::Ret => s.rip == lay.ret && s.gpr[4] == wrap(lay.rsp + 8),
    }
}

/// **The transfer contract** of one instruction `i`, `l` bytes long: from every machine state `m0` describes, the step
/// succeeds, leaks `ls`, and ends in one that `m1` and `go` describe.
pub open spec fn transfers(n0: Seq<Node>, m0: MS, n1: Seq<Node>, m1: MS, stk: u64, i: Instr, l: nat, go: Go, ls: Seq<SL>) -> bool {
    forall|q: Rho, lay: Layout, s0: MState, s: MState| stk <= lay.stk && #[trigger] msim(n0, q, lay, s0, m0, s) ==>
        (step_instr(lay.fs, rebased(lay.base, i), l, s) matches Some((s2, tr)) && tr == sl_vals(n1, q, ls) && stepped(n1, q, lay, s0, m1, go, s2))
}

/// `stk` is the row's stack bound: slots stay within it.
// SC-STUB: cl-x86-tv
pub fn sym_step(a: &mut Arena, stk: u64, m: &mut MS, i: &Instr, l: u64) -> (r: Option<(Go, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), 1 <= l <= 15,
    ensures
        r matches Some((go, ls)) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a))
            &&& ms_in(final(a).ns@, stk, *final(m)) && sls_in(final(a).ns@, ls@)
            &&& go matches Go::Br { c, .. } ==> final(a).has(c)
            &&& transfers(old(a).ns@, *old(m), final(a).ns@, *final(m), stk, *i, l as nat, go, ls@)
        },
{
    None
}

} // verus!
