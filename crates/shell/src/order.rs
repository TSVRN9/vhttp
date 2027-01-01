//! The order of a turn's units: a connection is transmitted to with every timer of its own but the ACKs' later than the clock
//! (`wake::ready`: its due timer ran, or none was due), or else no timer runs before the next clock read
//! (`server::serve_again` skips one only for want of randomness, SCT-R10). So what a transmit evicts was not yet due for loss
//! (`home_look`, the second arm of `master::lost_together`; RFC 9002 B.8).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::wake::ready;
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// Unit `u` reads the clock.
#[verifier::opaque]
pub open spec fn clock_unit(u: Unit) -> bool {
    u matches Unit::Observe { e } && e is Clock
}

/// A transmit at `now` to `slot` of `v` comes before its connection's timers are later than `now`.
pub open spec fn early(v: SpecServer, slot: ConnId, now: u64) -> bool {
    now < u64::MAX && v.slots.contains_key(slot) && !ready(v.slots[slot].q, now)
}

/// Unit `i` of `us` is the `Told` of `slot`, and only the shell's own calls on slots follow it.
pub open spec fn told_at(us: Seq<Unit>, slot: ConnId, i: int) -> bool {
    (us[i] matches Unit::Told { c, .. } && c == slot) && forall|m: int| i < m < us.len() ==> (#[trigger] us[m]) is Slot
}

/// The units `us` end in the `Told` of `slot`: its transmit comes next, of a connection that drains and so evicts nothing
/// (RFC 9000 §10.3.1; `told_token`).
pub open spec fn told_before(us: Seq<Unit>, slot: ConnId) -> bool {
    exists|i: int| 0 <= i < us.len() && #[trigger] told_at(us, slot, i)
}

/// Unit `k` is such a transmit, and not the one a `Told` is followed by.
#[verifier::opaque]
pub open spec fn early_transmit(run: Seq<SpecServer>, units: Seq<Unit>, k: int) -> bool {
    units[k] matches Unit::Transmit { slot, now } && early(run[k], slot, now) && !told_before(units.take(k), slot)
}

/// The clock was read between units `i` and `j`.
#[verifier::opaque]
pub open spec fn read_between(units: Seq<Unit>, i: int, j: int) -> bool {
    exists|k: int| i < k < j && clock_unit(#[trigger] units[k])
}

/// No timer unit follows an early transmit before the clock is read again.
#[verifier::opaque]
pub open spec fn timers_first(run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|i: int, j: int| 0 <= i < j < units.len() && #[trigger] early_transmit(run, units, i) && (#[trigger] units[j]) is Timer ==> read_between(units, i, j)
}

/// No early transmit since the last clock read: a timer unit may follow.
#[verifier::opaque]
pub open spec fn clean(run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|i: int| 0 <= i < units.len() && #[trigger] early_transmit(run, units, i) ==> read_between(units, i, units.len() as int)
}

/// From `run0` to `run` no transmit was early: a timer unit may follow there if it might before.
pub open spec fn kept(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    clean(run0, units0) ==> clean(run, units)
}

pub proof fn lemma_order_boot(run: Seq<SpecServer>)
    ensures
        timers_first(run, Seq::<Unit>::empty()),
        clean(run, Seq::<Unit>::empty()),
{
    reveal(timers_first);
    reveal(clean);
}

/// One unit more: a timer unit only where nothing was early.
pub proof fn lemma_order_push(run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer)
    requires
        run.len() == units.len() + 1,
        timers_first(run, units),
        u is Timer ==> clean(run, units),
    ensures
        timers_first(run.push(new), units.push(u)),
{
    reveal(timers_first);
    reveal(clean);
    reveal(early_transmit);
    reveal(read_between);
    reveal(clock_unit);
    let (r, v, n) = (run.push(new), units.push(u), units.len() as int);
    assert forall|i: int, j: int| 0 <= i < j < v.len() && #[trigger] early_transmit(r, v, i) && (#[trigger] v[j]) is Timer implies read_between(v, i, j) by {
        assert(r[i] == run[i] && v[i] == units[i] && v.take(i) =~= units.take(i));
        assert(early_transmit(run, units, i));
        if j < n {
            assert(v[j] == units[j]);
            assert(read_between(units, i, j));
        } else {
            assert(v[j] == u);
            assert(read_between(units, i, n));
        }
        let k = choose|k: int| i < k < j && clock_unit(#[trigger] units[k]);
        assert(v[k] == units[k]);
    }
}

/// A unit that is no early transmit leaves a clean run clean.
pub proof fn lemma_kept_push(run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer)
    requires
        run.len() == units.len() + 1,
        !(u matches Unit::Transmit { slot, now } && early(run.last(), slot, now) && !told_before(units, slot)),
    ensures
        kept(run, units, run.push(new), units.push(u)),
{
    reveal(clean);
    reveal(early_transmit);
    reveal(read_between);
    reveal(clock_unit);
    let (r, v, n) = (run.push(new), units.push(u), units.len() as int);
    if clean(run, units) {
        assert forall|i: int| 0 <= i < v.len() && #[trigger] early_transmit(r, v, i) implies read_between(v, i, v.len() as int) by {
            if i < n {
                assert(r[i] == run[i] && v[i] == units[i] && v.take(i) =~= units.take(i));
                assert(early_transmit(run, units, i));
                let k = choose|k: int| i < k < n && clock_unit(#[trigger] units[k]);
                assert(v[k] == units[k]);
            } else {
                assert(r[n] == run.last() && v[n] == u && v.take(n) =~= units);
            }
        }
    }
}

/// After a clock read the run is clean.
pub proof fn lemma_clean_read(run: Seq<SpecServer>, units: Seq<Unit>, e: Ev, new: SpecServer)
    requires
        e is Clock,
    ensures
        clean(run.push(new), units.push(Unit::Observe { e })),
{
    reveal(clean);
    reveal(early_transmit);
    reveal(read_between);
    reveal(clock_unit);
    let (r, v, n) = (run.push(new), units.push(Unit::Observe { e }), units.len() as int);
    assert forall|i: int| 0 <= i < v.len() && #[trigger] early_transmit(r, v, i) implies read_between(v, i, v.len() as int) by {
        assert(v[n] == (Unit::Observe { e }));
        assert(clock_unit(v[n]));
    }
}

/// Over one send of a transmit's chain a `ready` connection stays so (`theorem::sends_chain`).
#[verifier::opaque]
pub open spec fn chain_ready(chain: Seq<SpecQuicServer>, now: u64) -> bool {
    now < u64::MAX ==> forall|i: int| 0 <= i < chain.len() - 1 && ready(#[trigger] chain[i], now) ==> ready(chain[i + 1], now)
}

/// So over all of them.
pub proof fn lemma_chain_ready(chain: Seq<SpecQuicServer>, now: u64, i: int)
    requires
        chain_ready(chain, now),
        0 <= i < chain.len(),
        now < u64::MAX,
        ready(chain[0], now),
    ensures
        ready(chain[i], now),
    decreases i,
{
    reveal(chain_ready);
    if i > 0 {
        lemma_chain_ready(chain, now, i - 1);
        assert(ready(chain[i - 1], now));
    }
}

/// One send more.
pub proof fn lemma_chain_ready_push(chain: Seq<SpecQuicServer>, now: u64, q: SpecQuicServer)
    requires
        chain.len() > 0,
        chain_ready(chain, now),
        now < u64::MAX && ready(chain.last(), now) ==> ready(q, now),
    ensures
        chain_ready(chain.push(q), now),
{
    reveal(chain_ready);
    let c = chain.push(q);
    if now < u64::MAX {
        assert forall|i: int| 0 <= i < c.len() - 1 && ready(#[trigger] c[i], now) implies ready(c[i + 1], now) by {
            assert(c[i] == chain[i]);
            if i + 1 < chain.len() {
                assert(c[i + 1] == chain[i + 1]);
            }
        }
    }
}

/// A chain of one state.
pub proof fn lemma_chain_ready_one(q: SpecQuicServer, now: u64)
    ensures
        chain_ready(seq![q], now),
{
    reveal(chain_ready);
}

/// And of a beginning of the run.
pub proof fn lemma_order_cut(run: Seq<SpecServer>, units: Seq<Unit>, n: int)
    requires
        run.len() == units.len() + 1,
        timers_first(run, units),
        0 <= n <= units.len(),
    ensures
        timers_first(run.take(n + 1), units.take(n)),
{
    reveal(timers_first);
    reveal(early_transmit);
    reveal(read_between);
    let (r, v) = (run.take(n + 1), units.take(n));
    assert forall|i: int, j: int| 0 <= i < j < v.len() && #[trigger] early_transmit(r, v, i) && (#[trigger] v[j]) is Timer implies read_between(v, i, j) by {
        assert(v.take(i) =~= units.take(i));
        assert(early_transmit(run, units, i));
        assert(v[j] == units[j]);
        let k = choose|k: int| i < k < j && clock_unit(#[trigger] units[k]);
        assert(v[k] == units[k]);
    }
}

} // verus!
