//! Whether `assembly::unproved` can hold of a run past boot, and not for want of anything to judge. One of its two premises asks
//! no more than `accounts` does, so every history that the account takes meets it: the GET of `critic::get` for one, served, with a key update, behind a Retry
//! or with its response lost and sent again. The other, `lives_asleep_rest`, is about the server's own schedule: docs/carryovers.tsv, audit-schedule-met.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::act_ok::{act_fine, act_left, acts_left};
#[cfg(verus_keep_ghost)]
use crate::assembly::{came_well, then, there_for};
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

/// The premise of `unproved` that is said of the history and the lives alone.
pub open spec fn of_history(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|uncut: spec_fn(int) -> bool, walked: spec_fn(int, int) -> bool| #[trigger] acts_left(h, cfg, ls, uncut, walked)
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
        forall|uncut: spec_fn(int) -> bool, walked: spec_fn(int, int) -> bool| #[trigger] acts_left(h, cfg, ls, uncut, walked),
{
    assert forall|uncut: spec_fn(int) -> bool, walked: spec_fn(int, int) -> bool| #[trigger] acts_left(h, cfg, ls, uncut, walked) by {
        reveal(acts_left);
        assert forall|j: int, n: int| 0 <= j < ls.len() && 0 <= n < ls[j].acts.len() implies act_fine(h, cfg, ls[j], n) || #[trigger] act_left(h, cfg, ls[j], n, walked(j, n))
            || crate::act_ok::act_left_held(h, cfg, ls[j], n, uncut(j), walked(j, n)) by {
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

/// It asks no more than the statement it is a premise of.
pub proof fn lemma_no_more_than_accounts(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        accounts(h, cfg, ls),
    ensures
        of_history(h, cfg, ls),
{
    lemma_lives_fine(h, cfg, ls);
    lemma_acts_allowed(h, cfg, ls);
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
