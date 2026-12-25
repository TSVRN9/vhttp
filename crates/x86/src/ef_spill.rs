//! **Bytes of pointers that go to the kernel.** Of a byte that is part of a pointer MIR knows the address it has given the object, the machine another, so what `write` sends is the same on both
//! sides only where no such byte is sent (`ef_leaves_sys::sent_if`). A function cannot tell this of a buffer that it is handed. `spills` says that the next step of MIR makes such a call; it is a
//! statement on MIR alone, and that no run comes to such a state is a hypothesis of the simulation, as for a copy that cuts a pointer in two (`ef_haul::torn_at`, `ef_tame::tame`).
#[cfg(verus_keep_ghost)]
use crate::ef_leaves_sys::sent_if;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::{ch_le, follows};
use crate::ef_sim::{Ch, Pt, Side};
use ctmir::mir::{BasicBlock, Body, MirCrate};
use ctmir::sem_eff::{Cfg, EEnv, EFr, Er, Mem};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::{leaf_of, num_arg, Leaf};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::stmts;
use ctmir::sem_eff_run::Tgt;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_upto::{at_code, calls_to};
use vstd::prelude::*;

verus! {

/// The next step of `c` calls `t`, from the memory and the activation that the block's statements leave.
pub open spec fn calls_at(m: MirCrate, e: EEnv, c: Cfg, bd: Body, k: BasicBlock, mem: Mem, fr: EFr, t: Tgt) -> bool {
    &&& at_code(m, c, bd, k) && k.terminator.kind is Call
    &&& stmts(m, e, bd, c.mem, c.stk.last(), k.statements@, k.statements@.len()) == Ok::<(Mem, EFr), Er>((mem, fr))
    &&& calls_to(m, e, bd, mem, fr, k.terminator.kind) matches Ok(o) && o.0 == t
}

/// A system call that sends a byte of a pointer.
pub open spec fn spilt(m: MirCrate, mem: Mem, t: Tgt) -> bool {
    t.j < m.insts@.len() && leaf_of(m.insts@[t.j as int]) == Some(Leaf::Syscall) && t.vs.len() > 0 && (num_arg(t.vs[0]) matches Ok(n) && !sent_if(mem, n, t.vs))
}

/// **The next step of `c` sends the kernel a byte of a pointer.**
pub open spec fn spills(m: MirCrate, e: EEnv, c: Cfg) -> bool {
    exists|bd: Body, k: BasicBlock, mem: Mem, fr: EFr, t: Tgt| #[trigger] calls_at(m, e, c, bd, k, mem, fr, t) && spilt(m, mem, t)
}

/// `calls_at` in every environment that goes on from the choices `ch1`.
#[verifier::opaque]
pub open spec fn made_at(w: Side, p: Pt, ch1: Ch, mem: Mem, fr: EFr, t: Tgt) -> bool {
    exists|bd: Body, k: BasicBlock| #[trigger] made_by(w, p, ch1, bd, k, mem, fr, t)
}

pub open spec fn made_by(w: Side, p: Pt, ch1: Ch, bd: Body, k: BasicBlock, mem: Mem, fr: EFr, t: Tgt) -> bool {
    forall|e: EEnv| #[trigger] follows(w.fx, e, ch1, p.c.io) ==> calls_at(w.m, e, p.c, bd, k, mem, fr, t)
}

/// `spills` in every environment that goes on from some choices of `p`.
#[verifier::opaque]
pub open spec fn spills_at(w: Side, p: Pt) -> bool {
    exists|ch1: Ch, mem: Mem, fr: EFr, t: Tgt| ch_le(p.ch, ch1) && #[trigger] made_at(w, p, ch1, mem, fr, t) && spilt(w.m, mem, t)
}

/// Under choices that `spills_at` names, the step does.
pub proof fn lemma_spills(w: Side, p: Pt, ch1: Ch, mem: Mem, fr: EFr, t: Tgt, e: EEnv)
    requires made_at(w, p, ch1, mem, fr, t), spilt(w.m, mem, t), follows(w.fx, e, ch1, p.c.io),
    ensures spills(w.m, e, p.c),
{
    reveal(made_at);
    let (bd, k) = choose|bd: Body, k: BasicBlock| #[trigger] made_by(w, p, ch1, bd, k, mem, fr, t);
    assert(calls_at(w.m, e, p.c, bd, k, mem, fr, t));
}

} // verus!
