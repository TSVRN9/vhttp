//! **The process ends** (docs/x86/calls.md §2.1, stage E7): MIR's step is the call of `rt_exit` (`sem_eff_sys::exit_leaf`) and the machine is at its entry. Both make
//! exit_group with the same status, and nothing after it: the machine comes to a UD2. The kernel's answer, which no real kernel gives, is the machine's in MIR too.
#[cfg(verus_keep_ghost)]
use crate::eff::{call_in, io_in, io_of};
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use crate::ef_run::*;
use crate::ef_sim::*;
use crate::mem_run::*;
#[cfg(verus_keep_ghost)]
use crate::rt_code::exit_code;
#[cfg(verus_keep_ghost)]
use crate::rt_more::{leads, same_run};
#[cfg(verus_keep_ghost)]
use crate::rt_sys::lemma_exit_leads;
use crate::state::{Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::step::{env_ok, run};
#[cfg(verus_keep_ghost)]
use crate::sys::*;
use ctmir::sem_eff::{EEnv, EOut, IoCall, IoRet, St};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_blank::{exits, no_answer};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::step;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_sys as es;
use vstd::prelude::*;

verus! {

/// exit_group with the status in the low half of `v`, as `es::exit_leaf` makes it.
pub open spec fn exit_call(v: nat) -> IoCall { IoCall { nr: es::nr_exit() as u64, args: seq![es::low32(v) as u64], sent: seq![] } }

/// MIR's next step ends the process, with the status in the machine's rdi.
#[verifier::opaque]
pub open spec fn quits(w: Side, p: Pt, ch1: Ch) -> bool { step(w.m, spot(w.fx, ch1), p.c) == St::Halt(EOut::Exit(p.c.io.push((exit_call(p.s.gpr[7] as nat), no_answer())))) }

/// The exchange of the machine's call is MIR's.
#[verifier::spinoff_prover]
proof fn lemma_exit_mach(w: Side, p: Pt, c: MState, a: MState, v: nat, h: How)
    requires c.gpr[0] == SYS_EXIT_GROUP, c.gpr[7] == v, h.cs == seq![(c, a)], leads(w.z, p.s, p.k, a, h.tr, h.cs, h.b),
    ensures mach(w, p, a, p.c.io.push((exit_call(v), IoRet { ret: a.gpr[0], got: io_got(c, a) })), h),
{
    let (io, q, r, cs) = (p.c.io, exit_call(v), IoRet { ret: a.gpr[0], got: io_got(c, a) }, h.cs);
    let io1 = io.push((q, r));
    assert(io_args(c) =~= q.args && io_sent(c) =~= q.sent);
    assert(io_abs(c, a) == Some((call_in(q), crate::sys::IoRet { ret: r.ret, got: r.got })));
    assert(cs.drop_last() =~= seq![]);
    reveal_with_fuel(io_of, 2);
    assert(io_in(io1) =~= io_in(io) + io_of(cs));
    assert(io1.take(io.len() as int) =~= io);
}

proof fn lemma_leads_as(z: Fix, y: Fix, s: MState, k: nat, s2: MState, tr: Seq<Leak>, cs: Seq<(MState, MState)>, m: nat)
    requires leads(y, s, k, s2, tr, cs, m), same_run(z, y),
    ensures leads(z, s, k, s2, tr, cs, m),
{
    hide(run);
    reveal(leads);
}

/// How MIR's run ends when the kernel answers the machine's call `c` with `a`.
pub open spec fn exit_out(p: Pt, c: MState, a: MState) -> EOut { EOut::Exit(p.c.io.push((exit_call(p.s.gpr[7] as nat), IoRet { ret: a.gpr[0], got: io_got(c, a) }))) }

#[verifier::spinoff_prover]
proof fn lemma_exit_end(w: Side, p: Pt, ch1: Ch, c: MState, a: MState, h: How)
    requires
        h == (How { a: 1, b: 2, tr: h.tr, cs: seq![(c, a)] }), leads(w.z, p.s, p.k, a, h.tr, h.cs, 2), c.gpr[0] == SYS_EXIT_GROUP, c.gpr[7] == p.s.gpr[7], ch_le(p.ch, ch1),
        forall|n: nat| (#[trigger] run(w.z.ctx, w.z.e, a, w.z.ret, w.z.rsp0, p.k + h.cs.len(), n)).calls.len() == 0,
        quits(w, p, ch1),
    ensures ending(w, p, ch1, exit_out(p, c, a), a, h),
{
    lemma_exit_mach(w, p, c, a, p.s.gpr[7] as nat, h);
    let (q, r) = (exit_call(p.s.gpr[7] as nat), IoRet { ret: a.gpr[0], got: io_got(c, a) });
    assert forall|e: EEnv| #[trigger] follows(w.fx, e, ch1, io_out(exit_out(p, c, a))) implies adv(w.m, e, p.c, 1) == St::Halt(exit_out(p, c, a)) by { lemma_answered(w, p, ch1, e, q, r); }
    reveal(ending);
}

/// **MIR's exit and the machine's are one end.** `y`: the run `w.z`, with `rt_exit` as the code.
#[verifier::spinoff_prover]
pub proof fn thm_exit(w: Side, inv: spec_fn(Pt) -> bool, y: Fix, p: Pt, ch1: Ch, g: Went)
    requires
        same_run(w.z, y), inside(y, p.s), p.s.rip == y.at, y.bs == exit_code(), env_ok(y.e), ch_le(p.ch, ch1),
        quits(w, p, ch1),
    ensures goal(w, inv, p, g),
{
    let (c, a, tr) = lemma_exit_leads(y, p.s, p.k);
    let h = How { a: 1, b: 2, tr, cs: seq![(c, a)] };
    lemma_leads_as(w.z, y, p.s, p.k, a, tr, h.cs, 2);
    assert forall|n: nat| (#[trigger] run(w.z.ctx, w.z.e, a, w.z.ret, w.z.rsp0, p.k + h.cs.len(), n)).calls.len() == 0 by {
        if n == 0 { reveal(run); } else { assert(run(y.ctx, y.e, a, y.ret, y.rsp0, p.k + 1, n).calls.len() == 0); }
    }
    lemma_exit_end(w, p, ch1, c, a, h);
    lemma_over(w, inv, p, ch1, exit_out(p, c, a), a, h, g);
}

/// Under an environment that answers `r`, MIR's step ends with that answer.
proof fn lemma_answered(w: Side, p: Pt, ch1: Ch, e: EEnv, q: IoCall, r: IoRet)
    requires follows(w.fx, e, ch1, p.c.io.push((q, r))), quits(w, p, ch1), q == exit_call(p.s.gpr[7] as nat),
    ensures adv(w.m, e, p.c, 1) == St::Halt(EOut::Exit(p.c.io.push((q, r)))),
{
    hide(step);
    reveal(quits);
    let (io, u) = (p.c.io, spot(w.fx, ch1));
    let io2 = io.push((q, r));
    lemma_spot(w, p.c, ch1, e, io2);
    lemma_adv_one(w.m, e, p.c);
    assert(io2.take(io.len() as int) =~= io);
    assert((e.io)(io, (io2[io.len() as int]).0) == r);
    let y = io.push((q, no_answer()));
    match step(w.m, e, p.c) {
        St::Halt(EOut::Exit(x)) => {
            let q1 = choose|q1: IoCall| x == io.push((q1, (e.io)(io, q1))) && y == io.push((q1, #[trigger] (u.io)(io, q1)));
            assert(y[io.len() as int].0 == q1);
        },
        _ => {},
    }
}

} // verus!
