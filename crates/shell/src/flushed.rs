//! Between two turns every connection is as a transmit poll left it that found nothing to send (the shell's half of clause E1):
//! that poll is a step of the run that explains the history, at the server's clock then, and returned no datagram (`flushed`).
//! What time has released since is its timers' (`fair::timers_looked`). A unit breaks it for the slot it touched alone (`others_kept`), and the turn transmits on that slot
//! before it ends. What a poll that returns nothing says of the connection, that a limit an RFC names holds its output back or
//! a timer is set for it, is quic's half.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::compose::{explained, ran};
#[cfg(verus_keep_ghost)]
use crate::fair::Turn;
#[cfg(verus_keep_ghost)]
use crate::theorem::{sent_ok, units_frame};
#[allow(unused_imports)]
use crate::theorem::{SpecServer, Unit};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;
#[allow(unused_imports)]
use quic::route::ConnId;

verus! {

/// Step `k` of the run is a transmit poll on connection `c`, at the server's clock, that found nothing to send.
pub open spec fn spent_at(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    let (a, b) = (run[k], run[k + 1]);
    &&& units[k] == (Unit::Transmit { slot: c, now: a.last_now })
    &&& a.slots.contains_key(c) && b.slots.contains_key(c)
    &&& transmit_step(a.slots[c].q, a.last_now, b.slots[c].q, None, Seq::empty())
}

/// At view `n` of the run every connection is as such a poll left it.
#[verifier::opaque]
pub open spec fn flushed(run: Seq<SpecServer>, units: Seq<Unit>, n: int) -> bool {
    forall|c: ConnId| #[trigger] run[n].slots.contains_key(c) ==> exists|k: int|
        0 <= k < n && #[trigger] spent_at(run, units, k, c) && run[k + 1].slots[c] == run[n].slots[c]
}

/// From `old` to `new` no slot but `t` was made or changed.
#[verifier::opaque]
pub open spec fn others_kept(old: SpecServer, t: Option<ConnId>, new: SpecServer) -> bool {
    forall|c: ConnId| t != Some(c) && #[trigger] new.slots.contains_key(c) ==> old.slots.contains_key(c) && new.slots[c] == old.slots[c]
}

/// No connection's output waits where there is no connection.
pub proof fn lemma_flushed_new(run: Seq<SpecServer>, units: Seq<Unit>, n: int)
    requires
        forall|c: ConnId| !#[trigger] run[n].slots.contains_key(c),
    ensures
        flushed(run, units, n),
{
    reveal(flushed);
}

/// A longer run says the same of its earlier views.
pub proof fn lemma_flushed_prefix(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, n: int)
    requires
        flushed(run0, units0, n),
        0 <= n < run0.len(),
        run0.len() == units0.len() + 1 && run0.len() <= run.len(),
        forall|i: int| 0 <= i < run0.len() ==> #[trigger] run[i] == run0[i],
        forall|i: int| 0 <= i < units0.len() ==> #[trigger] units[i] == units0[i],
    ensures
        flushed(run, units, n),
{
    reveal(flushed);
    assert forall|c: ConnId| #[trigger] run[n].slots.contains_key(c) implies exists|k: int|
        0 <= k < n && #[trigger] spent_at(run, units, k, c) && run[k + 1].slots[c] == run[n].slots[c] by {
        assert(run0[n].slots.contains_key(c));
        let k = choose|k: int| 0 <= k < n && #[trigger] spent_at(run0, units0, k, c) && run0[k + 1].slots[c] == run0[n].slots[c];
        assert(units[k] == units0[k] && run[k] == run0[k] && run[k + 1] == run0[k + 1]);
        assert(spent_at(run, units, k, c));
    }
}

/// Steps, those of turn `tn`, that end in the transmit of the one slot they touched, `t`, if any, keep it.
pub proof fn lemma_flushed_on(
    old: SpecServer,
    run0: Seq<SpecServer>,
    units0: Seq<Unit>,
    new: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    t: Option<ConnId>,
    tn: Option<Turn>,
)
    requires
        flushed(run0, units0, run0.len() - 1),
        explained(old, run0, units0),
        explained(new, run, units),
        ran(run0, units0, run, units, tn),
        others_kept(old, t, new),
        t matches Some(c) ==> units.len() > 0 && spent_at(run, units, units.len() - 1, c),
    ensures
        flushed(run, units, run.len() - 1),
{
    reveal(ran);
    reveal(explained);
    let (m, n) = (run0.len() - 1, run.len() - 1);
    assert forall|i: int| 0 <= i < run0.len() implies #[trigger] run[i] == run0[i] by {
        assert(run.take(run0.len() as int)[i] == run[i]);
    }
    assert forall|i: int| 0 <= i < units0.len() implies #[trigger] units[i] == units0[i] by {
        assert(units.take(units0.len() as int)[i] == units[i]);
    }
    lemma_flushed_prefix(run0, units0, run, units, m);
    reveal(flushed);
    reveal(others_kept);
    assert forall|c: ConnId| #[trigger] run[n].slots.contains_key(c) implies exists|k: int|
        0 <= k < n && #[trigger] spent_at(run, units, k, c) && run[k + 1].slots[c] == run[n].slots[c] by {
        if t == Some(c) {
            assert(spent_at(run, units, n - 1, c));
        } else {
            assert(run[m].slots.contains_key(c));
            let k = choose|k: int| 0 <= k < m && #[trigger] spent_at(run, units, k, c) && run[k + 1].slots[c] == run[m].slots[c];
            assert(spent_at(run, units, k, c));
        }
    }
}

pub proof fn lemma_others_same(old: SpecServer, new: SpecServer)
    requires
        new.slots == old.slots,
    ensures
        others_kept(old, None, new),
{
    reveal(others_kept);
}

pub proof fn lemma_others_frame(old: SpecServer, t: Option<ConnId>, new: SpecServer)
    requires
        units_frame(old, new, t),
    ensures
        others_kept(old, t, new),
{
    reveal(others_kept);
}

/// A unit that leaves slot `t` to transmit (`old` to `v3`), then perhaps another on `t` (to `vm`), then `t`'s transmit.
pub proof fn lemma_others_sent(old: SpecServer, v3: SpecServer, vm: SpecServer, new: SpecServer, t: Option<ConnId>, now: u64)
    requires
        others_kept(old, t, v3),
        vm == v3 || t is Some && units_frame(v3, vm, t),
        match t {
            Some(c) => sent_ok(vm, c, now, new),
            None => new == vm,
        },
    ensures
        others_kept(old, t, new),
{
    reveal(others_kept);
    assert forall|c: ConnId| t != Some(c) && #[trigger] new.slots.contains_key(c) implies old.slots.contains_key(c) && new.slots[c]
        == old.slots[c] by {
        assert(vm.slots.contains_key(c));
        assert(v3.slots.contains_key(c));
    }
}

} // verus!
