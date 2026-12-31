//! Whether `assembly::unproved` can hold of a run past boot, and not for want of anything to judge. Two of its three premises ask
//! no more than `accounts` does, so every history that the account takes meets them: the GET of `critic::get` for one, served, with a key update, behind a Retry
//! or with its response lost and sent again. The third, `lives_asleep_rest`, is about the server's own schedule: docs/carryovers.tsv, audit-schedule-met.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::act_ok::{act_fine, act_left, acts_left};
#[cfg(verus_keep_ghost)]
use crate::assembly::{came_well, resets_answered, then, there_for};
#[cfg(verus_keep_ghost)]
use crate::critic::get::built::{lemma_good_get_wire, sized, wired_up};
#[cfg(verus_keep_ghost)]
use crate::critic::get::calm::good_run;
#[cfg(verus_keep_ghost)]
use crate::critic::get::lost::waited;
#[cfg(verus_keep_ghost)]
use crate::critic::get::run::*;
#[cfg(verus_keep_ghost)]
use crate::master::handshake::*;
#[cfg(verus_keep_ghost)]
use crate::master::opened::*;
#[cfg(verus_keep_ghost)]
use crate::master::progress::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;

verus! {

/// The premises of `unproved` that are said of the history and the lives alone: `ls`, and `ys`, the same without loss recovery's acts, by which one of
/// them names its corner.
pub open spec fn of_history(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ys: Seq<Life>, ls: Seq<Life>) -> bool {
    &&& forall|held: bool, uncut: spec_fn(int) -> bool| #[trigger] acts_left(h, cfg, ls, held, uncut)
    &&& resets_answered(h, cfg, run, units, ys, ls)
}

/// `life_ok`, by name alone: what is made of it must not unfold it.
#[verifier::opaque]
spec fn life_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    life_ok(h, cfg, l)
}

proof fn lemma_act_allowed(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int)
    requires
        life_fine(h, cfg, l),
        0 <= i < l.acts.len(),
    ensures
        act_fine(h, cfg, l, i),
{
    reveal(life_fine);
    reveal(act_fine);
}

proof fn lemma_acts_allowed(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        forall|j: int| 0 <= j < ls.len() ==> #[trigger] life_fine(h, cfg, ls[j]),
    ensures
        forall|held: bool, uncut: spec_fn(int) -> bool| #[trigger] acts_left(h, cfg, ls, held, uncut),
{
    assert forall|held: bool, uncut: spec_fn(int) -> bool| #[trigger] acts_left(h, cfg, ls, held, uncut) by {
        reveal(acts_left);
        assert forall|j: int, n: int| 0 <= j < ls.len() && 0 <= n < ls[j].acts.len() implies act_fine(h, cfg, ls[j], n) || #[trigger] act_left(h, cfg, ls[j], n)
            || held && crate::act_ok::act_left_held(h, cfg, ls[j], n, uncut(j)) by {
            assert(life_fine(h, cfg, ls[j]));
            lemma_act_allowed(h, cfg, ls[j], n);
        }
    }
}

proof fn lemma_lives_fine(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        forall|j: int| 0 <= j < ls.len() ==> life_ok(h, cfg, #[trigger] ls[j]),
    ensures
        forall|j: int| 0 <= j < ls.len() ==> #[trigger] life_fine(h, cfg, ls[j]),
{
    reveal(life_fine);
}

/// `received_ok` of a life that was there.
#[verifier::spinoff_prover]
proof fn lemma_there_so(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, j: int)
    requires
        received_ok(h, cfg, ls, at),
        came_well(h, ls, at),
        0 <= j < ls.len(),
        there_for(h, ls[j], at),
    ensures
        reset_seen(h, cfg, ls[j], in_turn(h, ls[j], at), at) || opened_by_one(ls, at) || given_to_another(h, ls, at, j),
{
}

/// `received_ok` of every datagram.
#[verifier::opaque]
spec fn all_received(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> received_ok(h, cfg, ls, at)
}

#[verifier::spinoff_prover]
proof fn lemma_one_received(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        all_received(h, cfg, ls),
        came_well(h, ls, at),
    ensures
        received_ok(h, cfg, ls, at),
{
    reveal(all_received);
}

#[verifier::spinoff_prover]
proof fn lemma_resets_met(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ys: Seq<Life>, ls: Seq<Life>)
    requires
        all_received(h, cfg, ls),
    ensures
        resets_answered(h, cfg, run, units, ys, ls),
{
    reveal(resets_answered);
    assert forall|at: int, j: int| came_well(h, ls, at) && 0 <= j < ls.len() && #[trigger] there_for(h, ls[j], at) implies reset_seen(
        h, cfg, ls[j], in_turn(h, ls[j], at), at) || opened_by_one(ls, at) || given_to_another(h, ls, at, j) by {
        lemma_one_received(h, cfg, ls, at);
        lemma_there_so(h, cfg, ls, at, j);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_received_met(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ys: Seq<Life>, ls: Seq<Life>)
    requires
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> received_ok(h, cfg, ls, at),
    ensures
        resets_answered(h, cfg, run, units, ys, ls),
{
    assert(all_received(h, cfg, ls)) by {
        reveal(all_received);
    }
    lemma_resets_met(h, cfg, run, units, ys, ls);
}

/// The two ask no more than the statement they are premises of, whatever lives `ys` the corners are read from.
pub proof fn lemma_no_more_than_accounts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ys: Seq<Life>, ls: Seq<Life>)
    requires
        accounts(h, cfg, ls),
    ensures
        of_history(h, cfg, run, units, ys, ls),
{
    lemma_lives_fine(h, cfg, ls);
    lemma_acts_allowed(h, cfg, ls);
    lemma_received_met(h, cfg, run, units, ys, ls);
}

/// A served GET meets them: a life of sixteen acts and more, with datagrams that came to a life that was there, one that began it, and a clock read between them.
pub proof fn lemma_vacuous_past_boot_rejects(r: Run, run: Seq<SpecServer>, units: Seq<Unit>, ys: Seq<Life>)
    requires
        good_run(r),
        sized(r),
        wired_up(r),
        waited(r),
    ensures
        ({
            let ls = Seq::empty().push(life(r));
            &&& of_history(hist(r), r.cfg, run, units, ys, ls)
            &&& ls[0].acts.len() > 15 && ls[0].acts[13] is Sent
        }),
{
    let ls = Seq::<Life>::empty().push(life(r));
    lemma_good_get_wire(r);
    lemma_no_more_than_accounts(hist(r), r.cfg, run, units, ys, ls);
    assert(life(r).acts[13] == act(r, 13));
}

} // verus!
