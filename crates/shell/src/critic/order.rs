//! A run that runs a timer after a transmit which left its connection's timer due, with no clock read between, is no server's
//! (`order::timers_first`): the near lawful ones read the clock between, or had every timer but the ACKs' later than it.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::order::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;

verus! {

pub proof fn lemma_late_timer_rejects(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        0 <= i < j < units.len(),
        units[i] matches Unit::Transmit { slot, now } && early(run[i], slot, now) && !told_before(units.take(i), slot),
        units[j] is Timer,
        forall|k: int| i < k < j ==> !((#[trigger] units[k]) is Observe),
    ensures
        !server_ok_run(h, cfg, run, units),
{
    if server_ok_run(h, cfg, run, units) {
        reveal(timers_first);
        reveal(early_transmit);
        reveal(read_between);
        reveal(clock_unit);
        assert(early_transmit(run, units, i));
        assert(read_between(units, i, j));
        let k = choose|k: int| i < k < j && clock_unit(#[trigger] units[k]);
        assert(units[k] is Observe);
    }
}

} // verus!
