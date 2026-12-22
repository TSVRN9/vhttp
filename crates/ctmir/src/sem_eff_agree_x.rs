//! **Agreement for the runs `x86::eff` makes claims about**, those without `EEnv::strict` (docs/x86/mir.md §5): `theorem_agrees`
//! carried over by `thm_strict`, with `Unsup` excluded for the functions of a closed set.
#[allow(unused_imports)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::sem::{CallPolicy, Out};
#[cfg(verus_keep_ghost)]
use crate::sem::{inst_body, mir_entry, mir_run};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[allow(unused_imports)]
use crate::sem_eff_agree::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_y::theorem_agrees;
#[allow(unused_imports)]
use crate::sem_eff_ok::Wit;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ok::{closed, on};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_okp::minv;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_oks::{cls, thm_eff_run_ok};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::eff_run;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_strict::{lax, thm_strict};
#[allow(unused_imports)]
use ctcore::sem::{Frame, Val};
use vstd::prelude::*;

verus! {

/// The number of steps `agrees` promises.
pub proof fn lemma_steps(
    m: MirCrate, pol: CallPolicy, i: nat, e: EEnv, mem: Mem, vs: Seq<EV>, args: Seq<Val>, slots: Seq<Val>, rs: Seq<Option<Rg>>, io: Io, fuel: nat, fr: Frame,
) -> (n: nat)
    requires
        agrees(m, pol, i), e.strict, mem_ok(m, e, mem), args_rep(m, mem, inst_body(m, i)->Some_0, vs, args, slots, rs),
        mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel) matches Out::Done(f, _, _) && f == fr && fr_free(fr, rs),
    ensures ends(m, inst_body(m, i)->Some_0, fr, rs, io, eff_run(m, e, i, vs, mem, io, n)),
{
    hide(mir_run); hide(eff_run); hide(ends); hide(args_rep); hide(mem_ok); hide(fr_free);
    assert(agrees_at(m, pol, i, e, mem, vs, args, slots, rs, io, fuel));
    choose|n: nat| ends(m, inst_body(m, i)->Some_0, fr, rs, io, #[trigger] eff_run(m, e, i, vs, mem, io, n))
}

/// The plain run, from the strict one.
proof fn lemma_carry(m: MirCrate, w: Wit, i: nat, e: EEnv, mem: Mem, vs: Seq<EV>, rs: Seq<Option<Rg>>, io: Io, b: Body, fr: Frame, n: nat)
    requires ends(m, b, fr, rs, io, eff_run(m, e, i, vs, mem, io, n)), closed(m, w), on(w.s@, i), minv(m, w, mem), cls(m, w, vs),
    ensures
        !(eff_run(m, lax(e), i, vs, mem, io, n) matches EOut::Stop(r, _) && r is Unsup),
        ends(m, b, fr, rs, io, eff_run(m, lax(e), i, vs, mem, io, n)) || (eff_run(m, e, i, vs, mem, io, n) matches EOut::Stop(r, _) && r is Ub),
{
    hide(eff_run); hide(ends); hide(closed); hide(minv); hide(cls);
    thm_strict(m, e, i, vs, mem, io, n);
    thm_eff_run_ok(m, w, e, i, vs, mem, io, n);
    thm_eff_run_ok(m, w, lax(e), i, vs, mem, io, n);
}

/// **Agreement without `strict`**, for a function of `sem`'s subset in a closed set: if `sem` completes, the plain run ends in
/// some number of steps with the same result and the same slots, or is undefined, or the environment gave an unusable
/// address; or the strict checks stop the other run.
pub proof fn thm_agrees_plain(
    m: MirCrate, pol: CallPolicy, s: Set<nat>, bs: spec_fn(nat) -> Set<nat>, w: Wit, i: nat, e: EEnv, mem: Mem, vs: Seq<EV>, args: Seq<Val>, slots: Seq<Val>,
    rs: Seq<Option<Rg>>, io: Io, fuel: nat,
) -> (n: nat)
    requires
        plain(m, pol, s, bs), s.contains(i), lay_ok(m), const_mem(m),
        closed(m, w), on(w.s@, i), minv(m, w, mem), cls(m, w, vs),
        e.strict, mem_ok(m, e, mem), args_rep(m, mem, inst_body(m, i)->Some_0, vs, args, slots, rs),
        mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel) matches Out::Done(fr, _, _) && fr_free(fr, rs),
    ensures
        ({
            let fr = mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel)->Done_0;
            let o = eff_run(m, lax(e), i, vs, mem, io, n);
            &&& !(o matches EOut::Stop(r, _) && r is Unsup)
            &&& ends(m, inst_body(m, i)->Some_0, fr, rs, io, o) || (eff_run(m, e, i, vs, mem, io, n) matches EOut::Stop(r, _) && r is Ub)
        }),
{
    hide(mir_run); hide(eff_run); hide(ends); hide(args_rep); hide(mem_ok); hide(plain); hide(lay_ok); hide(const_mem); hide(closed); hide(minv); hide(cls); hide(fr_free); hide(agrees);
    theorem_agrees(m, pol, s, bs, i);
    let fr = mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel)->Done_0;
    let n = lemma_steps(m, pol, i, e, mem, vs, args, slots, rs, io, fuel, fr);
    lemma_carry(m, w, i, e, mem, vs, rs, io, inst_body(m, i)->Some_0, fr, n);
    n
}

} // verus!
