//! From the premise (`contract::meets`) to the runs of `sem` (docs/x86/source.md §2): where `sem` completes a call of `insts[i]`
//! that meets `f`'s `requires`, its result and its slots are the ones in memory at a return that `f`'s `ensures` describes.
//! With `x86::refine::fn_refines`, which speaks of `sem`'s runs, the contract then holds of the machine's result.
use crate::contract::*;
use crate::mir::*;
use crate::sem::{inst_body, mir_entry, mir_run, CallPolicy, Out};
use crate::sem_eff::*;
use crate::sem_eff_agree::*;
use crate::sem_eff_agree_x::lemma_steps;
use crate::sem_eff_agree_y::theorem_agrees;
use crate::sem_eff_ok::*;
use crate::sem_eff_okp::minv;
use crate::sem_eff_oks::*;
use crate::sem_eff_run::eff_run;
use ctcore::sem::{Frame, Val};
use vstd::prelude::*;

verus! {

/// `insts[i]` is in both subsets: `sem`'s, with safe bodies only (`plain`), and `sem_eff`'s.
pub struct Both { pub s: Set<nat>, pub rs: spec_fn(nat) -> Set<nat>, pub w: Wit }

pub open spec fn both(m: MirCrate, pol: CallPolicy, k: Both, i: nat) -> bool {
    &&& plain(m, pol, k.s, k.rs) && k.s.contains(i) && lay_ok(m) && const_mem(m)
    &&& closed(m, k.w) && on(k.w.s@, i)
}

/// One call, in the terms of each side: `a` in Verus, `vs` in the memory `st`, `args` and `slots` in `sem`.
pub open spec fn same_call<A: Args, R: Repr, F: FnOnce<A, Output = R>>(
    m: MirCrate, k: Both, i: nat, f: F, e: EEnv, a: A, vs: Seq<EV>, st: At, args: Seq<Val>, slots: Seq<Val>, rs: Seq<Option<Rg>>,
) -> bool {
    &&& e.strict && call_ok(m, i, f, e, a, vs, st)
    &&& minv(m, k.w, st.mem) && cls(m, k.w, vs)
    &&& inst_body(m, i) matches Some(b) && args_rep(m, st.mem, b, vs, args, slots, rs)
}

/// The run of `sem_eff` returned `sem`'s result and slots, and they are what `f`'s contract says; or the environment gave
/// no usable address.
#[verifier::prophetic]
pub open spec fn as_promised<A: Args, R: Repr, F: FnOnce<A, Output = R>>(
    m: MirCrate, i: nat, f: F, a: A, vs: Seq<EV>, st: At, fr: Frame, rs: Seq<Option<Rg>>, o: EOut,
) -> bool {
    match o {
        EOut::Ret(bs, mem, io) => ends(m, inst_body(m, i)->Some_0, fr, rs, st.io, o) && returned(m, i, f, a, vs, At { mem, io }, bs),
        EOut::Stop(Er::Env, _) => true,
        _ => false,
    }
}

/// A run that ended as `ends` allows, is not `Unsup` and is as `f`'s contract says, is as promised.
proof fn lemma_promised<A: Args, R: Repr, F: FnOnce<A, Output = R>>(
    m: MirCrate, i: nat, f: F, e: EEnv, a: A, vs: Seq<EV>, st: At, fr: Frame, rs: Seq<Option<Rg>>, n: nat,
)
    requires
        ends(m, inst_body(m, i)->Some_0, fr, rs, st.io, eff_run(m, e, i, vs, st.mem, st.io, n)), call_ok(m, i, f, e, a, vs, st), meets_at(m, i, f, e, a, vs, st, n),
        !(eff_run(m, e, i, vs, st.mem, st.io, n) matches EOut::Stop(r, _) && r is Unsup),
    ensures as_promised(m, i, f, a, vs, st, fr, rs, eff_run(m, e, i, vs, st.mem, st.io, n)),
{
}

/// A promise is of a return, where the environment had an address.
pub proof fn lemma_ret<A: Args, R: Repr, F: FnOnce<A, Output = R>>(m: MirCrate, i: nat, f: F, a: A, vs: Seq<EV>, st: At, fr: Frame, rs: Seq<Option<Rg>>, o: EOut)
    requires as_promised(m, i, f, a, vs, st, fr, rs, o), !(o matches EOut::Stop(Er::Env, _)),
    ensures o is Ret,
{
}

/// The instance of the premise.
proof fn lemma_at<A: Args, R: Repr, F: FnOnce<A, Output = R>>(m: MirCrate, i: nat, f: F, e: EEnv, a: A, vs: Seq<EV>, st: At, n: nat)
    requires meets(m, i, f, true),
    ensures meets_at(m, i, f, e, a, vs, st, n),
{
}

/// Without the contract: the run ends as `ends` allows, and not in `Unsup`.
proof fn lemma_ends(m: MirCrate, pol: CallPolicy, k: Both, i: nat, e: EEnv, vs: Seq<EV>, st: At, args: Seq<Val>, slots: Seq<Val>, rs: Seq<Option<Rg>>, fuel: nat) -> (n: nat)
    requires
        both(m, pol, k, i), e.strict, mem_ok(m, e, st.mem), minv(m, k.w, st.mem), cls(m, k.w, vs), args_rep(m, st.mem, inst_body(m, i)->Some_0, vs, args, slots, rs),
        mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel) matches Out::Done(fr, _, _) && fr_free(fr, rs),
    ensures
        ends(m, inst_body(m, i)->Some_0, mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel)->Done_0, rs, st.io, eff_run(m, e, i, vs, st.mem, st.io, n)),
        !(eff_run(m, e, i, vs, st.mem, st.io, n) matches EOut::Stop(r, _) && r is Unsup),
{
    theorem_agrees(m, pol, k.s, k.rs, i);
    let fr = mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel)->Done_0;
    let n = lemma_steps(m, pol, i, e, st.mem, vs, args, slots, rs, st.io, fuel, fr);
    thm_eff_run_ok(m, k.w, e, i, vs, st.mem, st.io, n);
    n
}

/// **The contract holds of `sem`'s run.**
pub proof fn thm_contract_sem<A: Args, R: Repr, F: FnOnce<A, Output = R>>(
    m: MirCrate, pol: CallPolicy, k: Both, i: nat, f: F, e: EEnv, a: A, vs: Seq<EV>, st: At, args: Seq<Val>, slots: Seq<Val>, rs: Seq<Option<Rg>>, fuel: nat,
) -> (n: nat)
    requires
        meets(m, i, f, true), both(m, pol, k, i), same_call(m, k, i, f, e, a, vs, st, args, slots, rs),
        mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel) matches Out::Done(fr, _, _) && fr_free(fr, rs),
    ensures as_promised(m, i, f, a, vs, st, mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel)->Done_0, rs, eff_run(m, e, i, vs, st.mem, st.io, n)),
{
    let fr = mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel)->Done_0;
    let n = lemma_ends(m, pol, k, i, e, vs, st, args, slots, rs, fuel);
    lemma_at(m, i, f, e, a, vs, st, n);
    lemma_promised(m, i, f, e, a, vs, st, fr, rs, n);
    n
}

/// The environment has room for the run: it never lacks an address.
pub open spec fn ample(m: MirCrate, e: EEnv, i: nat, vs: Seq<EV>, st: At) -> bool {
    forall|n: nat| !(#[trigger] eff_run(m, e, i, vs, st.mem, st.io, n) matches EOut::Stop(Er::Env, _))
}

/// `sem_eff` returns after `n` steps with `sem`'s result and slots, and `f`'s `ensures` holds of them.
#[verifier::prophetic]
pub open spec fn honours<A: Args, R: Repr, F: FnOnce<A, Output = R>>(
    m: MirCrate, i: nat, f: F, e: EEnv, a: A, vs: Seq<EV>, st: At, fr: Frame, rs: Seq<Option<Rg>>, n: nat,
) -> bool {
    let o = eff_run(m, e, i, vs, st.mem, st.io, n);
    o is Ret && as_promised(m, i, f, a, vs, st, fr, rs, o)
}

/// `thm_contract_sem` where the environment has room.
pub proof fn thm_honours<A: Args, R: Repr, F: FnOnce<A, Output = R>>(
    m: MirCrate, pol: CallPolicy, k: Both, i: nat, f: F, e: EEnv, a: A, vs: Seq<EV>, st: At, args: Seq<Val>, slots: Seq<Val>, rs: Seq<Option<Rg>>, fuel: nat,
) -> (n: nat)
    requires
        meets(m, i, f, true), both(m, pol, k, i), same_call(m, k, i, f, e, a, vs, st, args, slots, rs), ample(m, e, i, vs, st),
        mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel) matches Out::Done(fr, _, _) && fr_free(fr, rs),
    ensures honours(m, i, f, e, a, vs, st, mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel)->Done_0, rs, n),
{
    let n = thm_contract_sem(m, pol, k, i, f, e, a, vs, st, args, slots, rs, fuel);
    let o = eff_run(m, e, i, vs, st.mem, st.io, n);
    assert(!(o matches EOut::Stop(Er::Env, _)));
    lemma_ret(m, i, f, a, vs, st, mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel)->Done_0, rs, o);
    n
}

} // verus!
