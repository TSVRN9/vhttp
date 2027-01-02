//! Between two turns every connection is as a transmit poll left it that found nothing to send (the shell's half of clause E1):
//! that poll is a step of the run that explains the history, at the server's clock then, and returned no datagram (`flushed`).
//! What time has released since is its timers' (`fair::timers_looked`). A unit breaks it for the slot it touched alone (`others_kept`), and the turn transmits on that slot
//! before it ends. The transmit is followed by one poll of the connection's CID updates (`Units::transmit`: the reset token of an ID
//! first used goes to the route table then), which leaves nothing to send either (`swept`). What a poll that returns nothing says of the connection, that a limit an RFC names holds its output back or
//! a timer is set for it, is quic's half.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::compose::{explained, ran};
#[cfg(verus_keep_ghost)]
use crate::fair::Turn;
#[cfg(verus_keep_ghost)]
use crate::theorem::{tokens_synced, units_frame};
#[cfg(verus_keep_ghost)]
use crate::units::{lemma_sent_polled, sent_polled, swept};
#[allow(unused_imports)]
use crate::theorem::{SpecServer, SpecSlot, Unit};
#[cfg(verus_keep_ghost)]
use crate::units::{tail_served, unit_served};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;
#[cfg(verus_keep_ghost)]
use quictls::api::qs_poll_cids_step;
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

/// Step `k` is that poll and step `k + 1` the poll of `c`'s CID updates after it.
#[verifier::opaque]
pub open spec fn swept_at(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    &&& spent_at(run, units, k, c)
    &&& units[k + 1] == (Unit::Slot { c })
    &&& run[k + 2].slots.contains_key(c)
    &&& swept(run[k + 1].slots[c], run[k + 2].slots[c])
}

/// Step `i` of the run is no transmit, or it found nothing to send, or the next step goes on with it.
pub open spec fn poll_goes_on(run: Seq<SpecServer>, units: Seq<Unit>, i: int, n: int) -> bool {
    units[i] matches Unit::Transmit { slot: c, .. } ==> spent_at(run, units, i, c) || i + 1 < n && (units[i + 1] matches Unit::Transmit {
        slot: d,
        ..
    } && d == c)
}

/// The units that move a connection, with the shell's own calls on it after them.
pub open spec fn moves_one(u: Unit) -> bool {
    u is Datagram || u is Timer || u is Pump || u is Part || u is Told
}

/// The shell's own calls after step `i`, up to view `e - 1`, are on connection `c`, and with them it was served (`units::unit_served`).
pub open spec fn work_served(run: Seq<SpecServer>, units: Seq<Unit>, i: int, n: int, c: ConnId, e: int) -> bool {
    &&& i + 1 < e <= n + 1
    &&& forall|k: int| i < k < e - 1 ==> #[trigger] units[k] == (Unit::Slot { c })
    &&& unit_served(run[i], c, run.subrange(i + 1, e))
    // a backlog step is of the queue's head
    &&& units[i] is Pump ==> run[i].backlog.len() > 0 && run[i].backlog[0] == c && tail_served(c, run.subrange(i + 1, e))
}

/// So it is if step `i` is such a unit.
pub open spec fn work_ends(run: Seq<SpecServer>, units: Seq<Unit>, i: int, n: int) -> bool {
    moves_one(units[i]) ==> exists|c: ConnId, e: int| #[trigger] work_served(run, units, i, n, c, e)
}

/// Every transmit among the steps from `m` to `n` went on, step after step, until its connection had nothing to send; and every
/// connection moved was served.
#[verifier::opaque]
pub open spec fn polls_end(run: Seq<SpecServer>, units: Seq<Unit>, m: int, n: int) -> bool {
    &&& forall|i: int| m <= i < n ==> #[trigger] poll_goes_on(run, units, i, n)
    &&& forall|i: int| m <= i < n ==> #[trigger] work_ends(run, units, i, n)
}

/// At view `n` of the run every connection is as such a poll and the one of its CID updates left it, and no transmit before was left off.
#[verifier::opaque]
pub open spec fn flushed(run: Seq<SpecServer>, units: Seq<Unit>, n: int) -> bool {
    &&& forall|c: ConnId| #[trigger] run[n].slots.contains_key(c) ==> exists|k: int|
        0 <= k < n - 1 && #[trigger] swept_at(run, units, k, c) && run[k + 2].slots[c] == run[n].slots[c]
    &&& polls_end(run, units, 0, n)
}

/// `flushed`, but for the connection `t`, which is yet to be swept.
#[verifier::opaque]
pub open spec fn flushed_but(run: Seq<SpecServer>, units: Seq<Unit>, n: int, t: Option<ConnId>) -> bool {
    &&& forall|c: ConnId| t != Some(c) && #[trigger] run[n].slots.contains_key(c) ==> exists|k: int|
        0 <= k < n - 1 && #[trigger] swept_at(run, units, k, c) && run[k + 2].slots[c] == run[n].slots[c]
    &&& polls_end(run, units, 0, n)
}

/// Swept but for none is swept but for any.
pub proof fn lemma_but_any(run: Seq<SpecServer>, units: Seq<Unit>, n: int, t: Option<ConnId>)
    requires
        flushed_but(run, units, n, None),
    ensures
        flushed_but(run, units, n, t),
{
    reveal(flushed_but);
}

pub proof fn lemma_flushed_but(run: Seq<SpecServer>, units: Seq<Unit>, n: int, t: Option<ConnId>)
    requires
        flushed(run, units, n),
    ensures
        flushed_but(run, units, n, t),
{
    reveal(flushed);
    reveal(flushed_but);
}

/// Once the one left is swept, all are.
pub proof fn lemma_flushed_close(run: Seq<SpecServer>, units: Seq<Unit>, n: int, t: Option<ConnId>)
    requires
        flushed_but(run, units, n, t),
        t matches Some(c) ==> n >= 2 && swept_at(run, units, n - 2, c),
    ensures
        flushed(run, units, n),
{
    reveal(flushed_but);
    reveal(flushed);
    assert forall|c: ConnId| #[trigger] run[n].slots.contains_key(c) implies exists|k: int|
        0 <= k < n - 1 && #[trigger] swept_at(run, units, k, c) && run[k + 2].slots[c] == run[n].slots[c] by {
        if t == Some(c) {
            assert(swept_at(run, units, n - 2, c));
        }
    }
}

/// The one left is gone: all are swept.
pub proof fn lemma_flushed_gone(run: Seq<SpecServer>, units: Seq<Unit>, n: int, c: ConnId)
    requires
        flushed_but(run, units, n, Some(c)),
        !run[n].slots.contains_key(c),
    ensures
        flushed(run, units, n),
{
    reveal(flushed_but);
    reveal(flushed);
}

/// What waited to be swept before the stretch from `run` to `run2`, at most the connection `w`, waits after it at most on the
/// one the stretch leaves, `t` (or on `w` still, if it leaves none).
#[verifier::opaque]
pub open spec fn flush_over(run: Seq<SpecServer>, units: Seq<Unit>, run2: Seq<SpecServer>, units2: Seq<Unit>, t: Option<ConnId>) -> bool {
    forall|w: Option<ConnId>|
        (w is Some && t is Some ==> w == t) && #[trigger] flushed_but(run, units, run.len() - 1, w) ==> flushed_but(run2, units2,
            run2.len() - 1, if t is None { w } else { t })
}

pub proof fn lemma_flush_over(run: Seq<SpecServer>, units: Seq<Unit>, run2: Seq<SpecServer>, units2: Seq<Unit>, t: Option<ConnId>, w: Option<ConnId>)
    requires
        flush_over(run, units, run2, units2, t),
        flushed_but(run, units, run.len() - 1, w),
        w is Some && t is Some ==> w == t,
    ensures
        flushed_but(run2, units2, run2.len() - 1, if t is None { w } else { t }),
{
    reveal(flush_over);
}

/// A stretch that made or changed no slot but `t`.
pub proof fn lemma_flush_step(old: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, new: SpecServer, run2: Seq<SpecServer>, units2: Seq<Unit>, t: Option<ConnId>, tn: Option<Turn>)
    requires
        explained(old, run, units),
        explained(new, run2, units2),
        ran(run, units, run2, units2, tn),
        others_kept(old, t, new),
    ensures
        flush_over(run, units, run2, units2, t),
{
    assert forall|w: Option<ConnId>| (w is Some && t is Some ==> w == t) && #[trigger] flushed_but(run, units, run.len() - 1, w)
        implies flushed_but(run2, units2, run2.len() - 1, if t is None { w } else { t }) by {
        let x = if t is None { w } else { t };
        if w != x {
            assert(w is None);
            reveal(flushed_but);
            assert(flushed_but(run, units, run.len() - 1, x));
        }
        lemma_flushed_but_on(old, run, units, new, run2, units2, x, t, tn);
    }
    reveal(flush_over);
}

/// ... and one that then changed only a connection it swept.
pub proof fn lemma_flush_swept(run: Seq<SpecServer>, units: Seq<Unit>, mid: SpecServer, run1: Seq<SpecServer>, units1: Seq<Unit>, new: SpecServer, run2: Seq<SpecServer>, units2: Seq<Unit>, t: Option<ConnId>, j: ConnId)
    requires
        flush_over(run, units, run1, units1, t),
        explained(mid, run1, units1),
        explained(new, run2, units2),
        ran(run1, units1, run2, units2, None),
        others_kept(mid, Some(j), new),
        units2.len() > 1 && swept_at(run2, units2, units2.len() - 2, j),
    ensures
        flush_over(run, units, run2, units2, t),
{
    assert forall|w: Option<ConnId>| (w is Some && t is Some ==> w == t) && #[trigger] flushed_but(run, units, run.len() - 1, w)
        implies flushed_but(run2, units2, run2.len() - 1, if t is None { w } else { t }) by {
        lemma_flush_over(run, units, run1, units1, t, w);
        lemma_flushed_but_on(mid, run1, units1, new, run2, units2, if t is None { w } else { t }, Some(j), None);
    }
    reveal(flush_over);
}

pub proof fn lemma_flushed_polls(run: Seq<SpecServer>, units: Seq<Unit>, n: int)
    requires
        flushed(run, units, n),
    ensures
        polls_end(run, units, 0, n),
{
    reveal(flushed);
}

/// So no reset token waits for the table: the poll that ended each transmit took them all.
pub proof fn lemma_flushed_synced(run: Seq<SpecServer>, units: Seq<Unit>, n: int)
    requires
        flushed(run, units, n),
    ensures
        tokens_synced(run[n]),
{
    reveal(swept_at);
    reveal(flushed);
    reveal(tokens_synced);
    assert forall|c: ConnId| #[trigger] run[n].slots.contains_key(c) implies run[n].slots[c].q.v_conn_spec().v_tokens_in_sync() by {
        let k = choose|k: int| 0 <= k < n - 1 && #[trigger] swept_at(run, units, k, c) && run[k + 2].slots[c] == run[n].slots[c];
        lemma_swept_synced(run[k + 1].slots[c], run[k + 2].slots[c]);
    }
}

proof fn lemma_swept_synced(a: SpecSlot, b: SpecSlot)
    requires
        swept(a, b),
    ensures
        b.q.v_conn_spec().v_tokens_in_sync(),
{
    reveal(qs_poll_cids_step);
}

/// And no update of a connection's IDs waits: that poll took them all.
pub proof fn lemma_flushed_settled(run: Seq<SpecServer>, units: Seq<Unit>, n: int)
    requires
        flushed(run, units, n),
    ensures
        forall|c: ConnId| #[trigger] run[n].slots.contains_key(c) ==> run[n].slots[c].q.v_conn_spec().v_updates_spec().len() == 0,
{
    reveal(swept_at);
    reveal(flushed);
    assert forall|c: ConnId| #[trigger] run[n].slots.contains_key(c) implies run[n].slots[c].q.v_conn_spec().v_updates_spec().len() == 0 by {
        let k = choose|k: int| 0 <= k < n - 1 && #[trigger] swept_at(run, units, k, c) && run[k + 2].slots[c] == run[n].slots[c];
        reveal(qs_poll_cids_step);
    }
}

/// The unit served ahead of a turn's work leaves no reset token waiting: its connection's tail took them, and no other moved.
pub proof fn lemma_ahead_synced(v: SpecServer, w: SpecServer, c: ConnId)
    requires
        tokens_synced(v),
        units_frame(v, w, Some(c)),
        w.slots.contains_key(c) ==> w.slots[c].q.v_conn_spec().v_tokens_in_sync(),
    ensures
        tokens_synced(w),
{
    reveal(tokens_synced);
}

/// The steps of a run that goes on, and those after them.
#[verifier::spinoff_prover]
pub proof fn lemma_polls_join(run1: Seq<SpecServer>, units1: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        run1.len() == units1.len() + 1 && run.len() == units.len() + 1 && run1.len() <= run.len(),
        run.take(run1.len() as int) == run1 && units.take(units1.len() as int) == units1,
        0 <= m <= units1.len(),
        polls_end(run1, units1, m, units1.len() as int),
        polls_end(run, units, units1.len() as int, units.len() as int),
    ensures
        polls_end(run, units, m, units.len() as int),
{
    reveal(polls_end);
    let (k, n) = (units1.len() as int, units.len() as int);
    assert forall|i: int| 0 <= i < run1.len() implies #[trigger] run[i] == run1[i] by {
        assert(run.take(run1.len() as int)[i] == run[i]);
    }
    assert forall|i: int| 0 <= i < k implies #[trigger] units[i] == units1[i] by {
        assert(units.take(k)[i] == units[i]);
    }
    assert forall|i: int| m <= i < n implies #[trigger] poll_goes_on(run, units, i, n) by {
        if i < k {
            assert(poll_goes_on(run1, units1, i, k));
            assert(units[i] == units1[i] && run[i] == run1[i] && run[i + 1] == run1[i + 1]);
            if i + 1 < k {
                assert(units[i + 1] == units1[i + 1]);
            }
        } else {
            assert(poll_goes_on(run, units, i, n));
        }
    }
    assert forall|i: int| m <= i < n implies #[trigger] work_ends(run, units, i, n) by {
        if i < k {
            lemma_work_longer(run1, units1, run, units, i, k, n);
        }
    }
}

/// What step `i` was followed by, in a longer run.
proof fn lemma_work_longer(run1: Seq<SpecServer>, units1: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, n: int)
    requires
        0 <= i < k <= n,
        k < run1.len() && run1.len() == units1.len() + 1 && n < run.len(),
        work_ends(run1, units1, i, k),
        forall|j: int| 0 <= j <= k ==> #[trigger] run[j] == run1[j],
        forall|j: int| 0 <= j < k ==> #[trigger] units[j] == units1[j],
    ensures
        work_ends(run, units, i, n),
{
    assert(units[i] == units1[i] && run[i] == run1[i]);
    if moves_one(units[i]) {
        let (c, e) = choose|c: ConnId, e: int| #[trigger] work_served(run1, units1, i, k, c, e);
        assert(run.subrange(i + 1, e) =~= run1.subrange(i + 1, e));
        assert forall|j: int| i < j < e - 1 implies #[trigger] units[j] == (Unit::Slot { c }) by {
            assert(units1[j] == Unit::Slot { c });
        }
        assert(work_served(run, units, i, n, c, e));
    }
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
        forall|i: int| 0 <= i < n ==> !(#[trigger] units[i] is Transmit) && !moves_one(units[i]),
    ensures
        flushed(run, units, n),
{
    reveal(flushed);
    reveal(polls_end);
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
    reveal(swept_at);
    reveal(flushed);
    assert forall|c: ConnId| #[trigger] run[n].slots.contains_key(c) implies exists|k: int|
        0 <= k < n - 1 && #[trigger] swept_at(run, units, k, c) && run[k + 2].slots[c] == run[n].slots[c] by {
        assert(run0[n].slots.contains_key(c));
        let k = choose|k: int| 0 <= k < n - 1 && #[trigger] swept_at(run0, units0, k, c) && run0[k + 2].slots[c]
            == run0[n].slots[c];
        assert(units[k] == units0[k] && run[k] == run0[k] && run[k + 1] == run0[k + 1]);
        assert(units[k + 1] == units0[k + 1] && run[k + 2] == run0[k + 2]);
        assert(swept_at(run, units, k, c));
    }
    reveal(polls_end);
    assert forall|i: int| 0 <= i < n implies #[trigger] poll_goes_on(run, units, i, n) by {
        assert(poll_goes_on(run0, units0, i, n));
        assert(units[i] == units0[i] && run[i] == run0[i] && run[i + 1] == run0[i + 1]);
        if i + 1 < n {
            assert(units[i + 1] == units0[i + 1]);
        }
    }
    assert forall|i: int| 0 <= i < n implies #[trigger] work_ends(run, units, i, n) by {
        assert(work_ends(run0, units0, i, n));
        lemma_work_longer(run0, units0, run, units, i, n, n);
    }
}

/// Steps, those of turn `tn`, that end in the transmit of the one slot they touched, `t`, if any, keep it.
pub proof fn lemma_flushed_but_on(
    old: SpecServer,
    run0: Seq<SpecServer>,
    units0: Seq<Unit>,
    new: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    t: Option<ConnId>,
    j: Option<ConnId>,
    tn: Option<Turn>,
)
    requires
        flushed_but(run0, units0, run0.len() - 1, t),
        explained(old, run0, units0),
        explained(new, run, units),
        ran(run0, units0, run, units, tn),
        others_kept(old, j, new),
        j matches Some(c) ==> t == j || units.len() > 1 && swept_at(run, units, units.len() - 2, c),
    ensures
        flushed_but(run, units, run.len() - 1, t),
{
    reveal(swept_at);
    reveal(ran);
    reveal(crate::compose::ran_part);
    reveal(explained);
    let (m, n) = (run0.len() - 1, run.len() - 1);
    assert forall|i: int| 0 <= i < run0.len() implies #[trigger] run[i] == run0[i] by {
        assert(run.take(run0.len() as int)[i] == run[i]);
    }
    assert forall|i: int| 0 <= i < units0.len() implies #[trigger] units[i] == units0[i] by {
        assert(units.take(units0.len() as int)[i] == units[i]);
    }
    reveal(flushed_but);
    lemma_polls_join(run0, units0, run, units, 0);
    reveal(others_kept);
    assert forall|c: ConnId| t != Some(c) && #[trigger] run[n].slots.contains_key(c) implies exists|k: int|
        0 <= k < n - 1 && #[trigger] swept_at(run, units, k, c) && run[k + 2].slots[c] == run[n].slots[c] by {
        if j == Some(c) {
            assert(swept_at(run, units, n - 2, c));
        } else {
            assert(run[m].slots.contains_key(c));
            assert(run[m] == run0[m]);
            let k = choose|k: int| 0 <= k < m - 1 && #[trigger] swept_at(run0, units0, k, c) && run0[k + 2].slots[c] == run0[m].slots[c];
            assert(run[k] == run0[k] && run[k + 1] == run0[k + 1] && run[k + 2] == run0[k + 2] && units[k] == units0[k] && units[k + 1] == units0[k + 1]);
            assert(swept_at(run, units, k, c));
        }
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
        t matches Some(c) ==> units.len() > 1 && swept_at(run, units, units.len() - 2, c),
    ensures
        flushed(run, units, run.len() - 1),
{
    lemma_flushed_but(run0, units0, run0.len() - 1, t);
    lemma_flushed_but_on(old, run0, units0, new, run, units, t, t, tn);
    reveal(flushed_but);
    reveal(flushed);
    let n = run.len() - 1;
    reveal(ran);
    reveal(crate::compose::ran_part);
    assert forall|c: ConnId| #[trigger] run[n].slots.contains_key(c) implies exists|k: int|
        0 <= k < n - 1 && #[trigger] swept_at(run, units, k, c) && run[k + 2].slots[c] == run[n].slots[c] by {
        if t == Some(c) {
            reveal(explained);
            assert(swept_at(run, units, n - 2, c));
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
            Some(c) => sent_polled(vm, c, now, new),
            None => new == vm,
        },
    ensures
        others_kept(old, t, new),
{
    reveal(others_kept);
    if let Some(c) = t {
        lemma_sent_polled(vm, c, now, new);
    }
    assert forall|c: ConnId| t != Some(c) && #[trigger] new.slots.contains_key(c) implies old.slots.contains_key(c) && new.slots[c]
        == old.slots[c] by {
        assert(vm.slots.contains_key(c));
        assert(v3.slots.contains_key(c));
    }
}

} // verus!
