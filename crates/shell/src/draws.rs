//! Each random pool a run draws serves one unit (`draws_once`, a clause of `run_ok`): what one unit takes from it, no other
//! unit takes. So connection IDs aside (`drawn_pool` redraws those), two draws of the server are never the same bytes of the
//! operating system's.
use vstd::prelude::*;

use crate::theorem::*;

verus! {

/// Unit `u` takes the random pool drawn just before it.
pub open spec fn draws(u: Unit) -> bool {
    u is Datagram || u is Timer || u is Pump
}

/// Two units that take a pool take two: the history grew between them, and each takes its last event (`unit_turn`).
#[verifier::opaque]
pub open spec fn draws_once(run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < units.len() && draws(#[trigger] units[i]) && draws(#[trigger] units[j]) ==> run[i].hist.len() < run[j].hist.len()
}

/// No unit yet took the last event of the run.
#[verifier::opaque]
pub open spec fn unspent(run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|i: int| 0 <= i < units.len() && draws(#[trigger] units[i]) ==> run[i].hist.len() < run.last().hist.len()
}

pub proof fn lemma_draws_none(run: Seq<SpecServer>)
    ensures
        draws_once(run, Seq::empty()),
{
    reveal(draws_once);
}

/// One more unit: one that takes a pool takes one unspent.
pub proof fn lemma_draws_push(run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer)
    requires
        run.len() == units.len() + 1,
        draws_once(run, units),
        draws(u) ==> unspent(run, units),
    ensures
        draws_once(run.push(new), units.push(u)),
{
    reveal(draws_once);
    reveal(unspent);
    let (run2, units2) = (run.push(new), units.push(u));
    assert forall|i: int, j: int|
        0 <= i < j < units2.len() && draws(#[trigger] units2[i]) && draws(#[trigger] units2[j]) implies run2[i].hist.len()
        < run2[j].hist.len() by {
        assert(units2[i] == units[i] && run2[i] == run[i] && run2[j] == run[j]);
        if j < units.len() {
            assert(units2[j] == units[j]);
        } else {
            assert(run[j] == run.last());
        }
    }
}

/// An event observed was taken by none.
pub proof fn lemma_unspent_observe(run: Seq<SpecServer>, units: Seq<Unit>, e: Ev, new: SpecServer)
    requires
        run.len() == units.len() + 1,
        forall|i: int| 0 <= i < units.len() ==> run[i].hist.len() <= (#[trigger] run[i + 1]).hist.len(),
        new.hist.len() > run.last().hist.len(),
    ensures
        unspent(run.push(new), units.push(Unit::Observe { e })),
{
    reveal(unspent);
    let (run2, units2) = (run.push(new), units.push(Unit::Observe { e }));
    assert forall|i: int| 0 <= i < units2.len() && draws(#[trigger] units2[i]) implies run2[i].hist.len() < run2.last().hist.len() by {
        assert(i < units.len());
        lemma_len_up(run, units.len() as int, i);
    }
}

/// The histories of a run only grow.
proof fn lemma_len_up(run: Seq<SpecServer>, n: int, i: int)
    requires
        run.len() == n + 1,
        0 <= i <= n,
        forall|i: int| 0 <= i < n ==> run[i].hist.len() <= (#[trigger] run[i + 1]).hist.len(),
    ensures
        run[i].hist.len() <= run.last().hist.len(),
    decreases n - i,
{
    if i < n {
        assert(run[i].hist.len() <= run[i + 1].hist.len());
        lemma_len_up(run, n, i + 1);
    }
}

} // verus!
