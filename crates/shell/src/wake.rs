//! The wake contract (docs/rca/catalog.md C9), the composition of `on_timeout`, the transmit loop and `next_timeout` through
//! the shell's units. Each connection contract is proved on its own; here they are joined over the server's view:
//! - `timers_armed`: the timer index holds, for every slot, a `next_timeout` of its connection as it is now
//!   (`next_timeout_ok`: it covers every deadline the connection acts on), so a wait until the earliest timer sleeps
//!   past no deadline;
//! - `woke_ok`: a turn with a timer due runs `on_timeout` on a due slot and leaves that slot's timer later than the
//!   turn's clock, so the wait cannot spin, unless the turn sent `MAX_POLLS` datagrams (the loop's end is carryover
//!   sc-cf-poll-termination) or its random pool gave no fresh connection IDs (`starved`; the next turn draws again).
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::theorem::*;
#[allow(unused_imports)]
use quic::route::ConnId;
#[allow(unused_imports)]
use quictls::api_spec::qs_view::SpecQuicServer;

#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::next_timeout_ok;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::trans::lemma_keeps_later_timers;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_phase_spec, lemma_unfold_v_timers_later};
#[cfg(verus_keep_ghost)]
use quic::conn::later;
#[allow(unused_imports)]
use quic::datagram::PathId;
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quictls::api::{qs_poll_cids_step, qs_retire_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::{respond_step, timeout_step, transmit_step};

verus! {

/// Slot `c`'s timer.
pub open spec fn timer_of(s: SpecServer, c: ConnId) -> Option<u64> {
    if s.timers.contains_key(c) {
        Some(s.timers[c])
    } else {
        None
    }
}

/// Slot `c`'s timer is its connection's `next_timeout`.
pub open spec fn armed(s: SpecServer, c: ConnId) -> bool {
    next_timeout_ok(s.slots[c].q.v_conn_spec(), timer_of(s, c))
}

pub open spec fn timers_armed(s: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> armed(s, c)
}

/// `on_timeout(now)` ran and nothing since moved a timer back: every timer but the ACKs' is later than `now`.
pub open spec fn woken(q: SpecQuicServer, now: u64) -> bool {
    &&& now <= q.v_conn_spec().v_now_spec()
    &&& q.v_conn_spec().v_timers_later(now)
}

/// A timer unit at `now` ran the due slot `c`, still there, its timers but the ACKs' later than `now`.
pub open spec fn timer_ran(old: SpecServer, now: u64, r: Option<ConnId>, new: SpecServer) -> bool {
    r matches Some(c) && old.timers.contains_key(c) && old.timers[c] <= now && new.slots.contains_key(c)
        && new.slots[c].q.v_conn_spec().v_timers_later(now)
}

/// What a transmit unit adds: with every other timer later than `now`, a loop that ended (fewer than `MAX_POLLS`
/// sends) leaves the slot's timer later too.
pub open spec fn sent_later(old: SpecServer, slot: ConnId, now: u64, new: SpecServer) -> bool {
    now < u64::MAX && old.slots[slot].q.v_conn_spec().v_timers_later(now) && new.hist.len() < old.hist.len() + MAX_POLLS
        ==> later(timer_of(new, slot), now)
}

/// Slot `c` was due at the turn's clock and is not any more.
pub open spec fn timer_served(v0: SpecServer, v1: SpecServer, c: ConnId) -> bool {
    &&& v0.timers.contains_key(c) && v0.timers[c] <= v1.last_now
    &&& later(timer_of(v1, c), v1.last_now)
}

/// A turn from `v0` to `v1` with a timer due (the module doc).
pub open spec fn woke_ok(v0: SpecServer, v1: SpecServer) -> bool {
    let n = v0.hist.len() as int;
    ||| exists|c: ConnId| #[trigger] timer_served(v0, v1, c)
    ||| v1.hist.len() >= n + 2 + MAX_POLLS
    ||| v1.hist.len() > n + 1 && (v1.hist[n + 1] matches Ev::Rand { bytes } && starved(bytes, v0.route, None))
}

pub proof fn lemma_timeout_woken(a: SpecQuicServer, now: u64, rand: Seq<u8>, b: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(a, now, rand, b, ev),
        now < u64::MAX,
    ensures
        woken(b, now),
{
    reveal(timeout_step);
}

/// The CID poll and a response keep every timer later (`v_keeps_later`).
pub proof fn lemma_shell_woken(a: SpecQuicServer, b: SpecQuicServer)
    requires
        (exists|out: Seq<quic::route::CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out)) || (exists|
            id: u64,
            resp: h3::message::SpecResponse,
            fin: bool,
            ev: Seq<AppEvent>,
            r: Result<(), quic::h3_server_api::SendError>,
        | #[trigger]
            respond_step(a, id, resp, fin, b, ev, r)),
    ensures
        forall|t: u64| t < u64::MAX && #[trigger] woken(a, t) ==> woken(b, t),
{
    reveal(qs_poll_cids_step);
    reveal(respond_step);
    reveal(quic::api_spec::h3s_compose::h3s_step_send_response);
    assert(b.v_conn_spec().v_keeps_later(a.v_conn_spec()));
    assert forall|t: u64| t < u64::MAX && #[trigger] woken(a, t) implies woken(b, t) by {
        lemma_keeps_later_timers(b.v_conn_spec(), a.v_conn_spec(), t);
    }
}

/// A Closed connection has no timer, so its retiring moves none.
pub proof fn lemma_retire_later(a: SpecQuicServer, b: SpecQuicServer)
    requires
        qs_retire_step(a, b),
        a.v_conn_spec().v_phase_spec() is Closed,
    ensures
        forall|t: u64| #[trigger] b.v_conn_spec().v_timers_later(t),
{
    lemma_unfold_v_phase_spec(b.v_conn_spec());
    assert forall|t: u64| #[trigger] b.v_conn_spec().v_timers_later(t) by {
        lemma_unfold_v_timers_later(b.v_conn_spec(), t);
    }
}

/// One transmit: the timers stay later; the call that finds nothing to send leaves the ACK timers later too.
pub proof fn lemma_transmit_later(a: SpecQuicServer, now: u64, b: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(a, now, b, p, out),
    ensures
        now < u64::MAX && a.v_conn_spec().v_timers_later(now) ==> b.v_conn_spec().v_timers_later(now),
        p is None ==> b.v_conn_spec().v_acks_later(now),
{
    reveal(transmit_step);
}

} // verus!
