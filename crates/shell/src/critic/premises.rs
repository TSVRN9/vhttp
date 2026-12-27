//! Whether `assembly::unproved` can hold of a run past boot, and not for want of anything to judge. Five of its seven premises ask
//! no more than `accounts` does, so every history that the account takes meets them: the GET of `critic::get` for one, served, with a key update, behind a Retry
//! or with its response lost and sent again. The other two are about the server's own schedule: docs/carryovers.tsv, audit-schedule-met.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::act_ok::acts_left;
#[cfg(verus_keep_ghost)]
use crate::assembly::{errors_answered, given_answered, packets_opened, resets_answered};
#[cfg(verus_keep_ghost)]
use crate::critic::alert::act_fine;
#[cfg(verus_keep_ghost)]
use crate::critic::get::built::{lemma_good_get_wire, sized, wired_up};
#[cfg(verus_keep_ghost)]
use crate::critic::get::calm::good_run;
#[cfg(verus_keep_ghost)]
use crate::critic::get::lost::waited;
#[cfg(verus_keep_ghost)]
use crate::critic::get::run::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;

verus! {

/// The premises of `unproved` that are said of the history and the lives alone.
pub open spec fn of_history(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    &&& acts_left(h, cfg, ls)
    &&& packets_opened(h, cfg, ls)
    &&& errors_answered(h, cfg, ls)
    &&& resets_answered(h, cfg, ls)
    &&& given_answered(h, cfg, ls)
}

/// `life_ok`, by name alone: what is made of it must not unfold it.
#[verifier::opaque]
spec fn life_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    life_ok(h, cfg, l)
}

#[verifier::spinoff_prover]
proof fn lemma_act_allowed(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int)
    requires
        life_fine(h, cfg, l),
        0 <= i < l.acts.len(),
    ensures
        act_fine(h, cfg, l, l.acts.take(i), l.acts[i]),
{
    reveal(life_fine);
    reveal(act_fine);
}

#[verifier::spinoff_prover]
proof fn lemma_acts_left(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        forall|j: int| 0 <= j < ls.len() ==> #[trigger] life_fine(h, cfg, ls[j]),
    ensures
        acts_left(h, cfg, ls),
{
    reveal(acts_left);
    assert forall|j: int, i: int| 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() implies crate::act_ok::act_fine(h, cfg, ls[j], i) || #[trigger]
        crate::act_ok::act_left(h, cfg, ls[j], i) by {
        assert(life_fine(h, cfg, ls[j]));
        lemma_act_allowed(h, cfg, ls[j], i);
        reveal(act_fine);
        reveal(crate::act_ok::act_fine);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_lives_fine(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        forall|j: int| 0 <= j < ls.len() ==> life_ok(h, cfg, #[trigger] ls[j]),
    ensures
        forall|j: int| 0 <= j < ls.len() ==> #[trigger] life_fine(h, cfg, ls[j]),
{
    reveal(life_fine);
}

#[verifier::spinoff_prover]
proof fn lemma_received_met(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> received_ok(h, cfg, ls, at),
    ensures
        packets_opened(h, cfg, ls),
        errors_answered(h, cfg, ls),
        resets_answered(h, cfg, ls),
        given_answered(h, cfg, ls),
{
    reveal(packets_opened);
    reveal(errors_answered);
    reveal(resets_answered);
    reveal(given_answered);
}

/// The five ask no more than the statement they are premises of.
pub proof fn lemma_no_more_than_accounts(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        accounts(h, cfg, ls),
    ensures
        of_history(h, cfg, ls),
{
    lemma_lives_fine(h, cfg, ls);
    lemma_acts_left(h, cfg, ls);
    lemma_received_met(h, cfg, ls);
}

/// A served GET meets them: a life of sixteen acts and more, with datagrams that came to a life that was there, one that began it, and a clock read between them.
pub proof fn lemma_vacuous_past_boot_rejects(r: Run)
    requires
        good_run(r),
        sized(r),
        wired_up(r),
        waited(r),
    ensures
        ({
            let ls = Seq::empty().push(life(r));
            &&& of_history(hist(r), r.cfg, ls)
            &&& ls[0].acts.len() > 15 && ls[0].acts[13] is Sent
        }),
{
    let ls = Seq::<Life>::empty().push(life(r));
    lemma_good_get_wire(r);
    lemma_no_more_than_accounts(hist(r), r.cfg, ls);
    assert(life(r).acts[13] == act(r, 13));
}

} // verus!
