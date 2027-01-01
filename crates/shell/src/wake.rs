//! The wake contract (docs/rca/catalog.md C9), the composition of `on_timeout`, the transmit loop and `next_timeout` through
//! the shell's units. Each connection contract is proved on its own; here they are joined over the server's view:
//! - `timers_armed`: the timer index holds, for every slot, a `next_timeout` of its connection as it is now
//!   (`qs_next_timeout_kp`: it covers every deadline the connection and its key phase act on), so a wait until the earliest timer sleeps
//!   past no deadline;
//! - `woke_ok`: a turn with a timer due runs `on_timeout` on a due slot and leaves that slot's timer later than the
//!   turn's clock, so the wait cannot spin, unless its random pool gave no fresh connection IDs (`starved`; the next turn draws again).
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::theorem::*;
#[allow(unused_imports)]
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use crate::served_paths::{may_send, paths_served};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::units::{deadline_ok, timer_due};
#[allow(unused_imports)]
use quictls::api_spec::qs_view::SpecQuicServer;

#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::h3s_step_transmit;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecOutDatagram;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::trans::{lemma_keeps_later_timers, lemma_polled_later};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_kp::{qs_poll_close, qs_updated, qs_kp_deadline, qs_next_timeout_kp, qs_tx_kp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_phase_spec, lemma_unfold_v_timers_cover, lemma_unfold_v_timers_later};
#[cfg(verus_keep_ghost)]
use quic::conn::later;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[allow(unused_imports)]
use quic::datagram::PathId;
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quictls::api::qs_poll_cids_step;
#[cfg(verus_keep_ghost)]
use quictls::qsg::kp::lemma_protect_keeps;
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
    qs_next_timeout_kp(s.slots[c].q, timer_of(s, c))
}

pub open spec fn timers_armed(s: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> armed(s, c)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.4
//# Endpoints SHOULD abandon path validation based on a timer.
/// Slot `c`'s connection has no timer but the ACKs' at or before `now`, a path's validation among them: what was due has been
/// served. Nothing is said at the clock's last value, or of a slot there is not.
pub open spec fn timers_run(s: SpecServer, c: ConnId, now: u64) -> bool {
    now < u64::MAX && s.slots.contains_key(c) ==> s.slots[c].q.v_conn_spec().v_timers_later(now)
}

/// The connection a datagram's route names had its due timers served.
#[verifier::opaque]
pub open spec fn routed_run(old: SpecServer, d: Seq<u8>, now: u64) -> bool {
    forall|c: ConnId| route_spec(old.route, d) == quic::route::SpecRoute::Existing(c) ==> #[trigger] timers_run(old, c, now)
}

/// The connection a backlog's unit moved from `old` to `new` had its due timers served.
#[verifier::opaque]
pub open spec fn moved_run(old: SpecServer, now: u64, new: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] new.slots.contains_key(c) && old.slots.contains_key(c) && new.slots[c] != old.slots[c]
        ==> timers_run(old, c, now)
}

/// An open connection that a transmit's unit sent on had no validation over on any of its paths.
#[verifier::opaque]
pub open spec fn sent_run(old: SpecServer, c: ConnId, now: u64, new: SpecServer) -> bool {
    now < u64::MAX && new.hist.len() > old.hist.len() && old.slots.contains_key(c) && conn_open(old.slots[c].q)
        ==> paths_served(old.slots[c].q, now)
}

/// A transmit that records no send needs nothing.
pub proof fn lemma_sent_none(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        new.hist.len() <= old.hist.len(),
    ensures
        sent_run(old, c, now, new),
{
    reveal(sent_run);
}

/// `sent_run` from what may be sent (`served_paths::may_send`).
pub proof fn lemma_sent_run(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        now < u64::MAX && old.slots.contains_key(c) ==> may_send(old.slots[c].q, now),
    ensures
        sent_run(old, c, now, new),
{
    reveal(sent_run);
}

/// The connection a datagram's or a backlog's unit works for had its due timers served before it: the datagram's is the one
/// its route names, the backlog's the one the unit moved. So before a send: no path's validation is over (`served_paths`).
pub open spec fn worked_run(old: SpecServer, u: Unit, new: SpecServer) -> bool {
    match u {
        Unit::Datagram { d, now, .. } => routed_run(old, d, now),
        Unit::Pump { now, .. } => moved_run(old, now, new),
        Unit::Transmit { slot, now } => sent_run(old, slot, now, new),
        _ => true,
    }
}

/// A timer that is not due has no deadline of its connection's due (`armed`).
pub proof fn lemma_armed_run(s: SpecServer, c: ConnId, now: u64)
    requires
        s.slots.contains_key(c) ==> armed(s, c),
        !crate::units::slot_due(s, c, now),
    ensures
        timers_run(s, c, now),
{
    if now < u64::MAX && s.slots.contains_key(c) {
        lemma_cover_later(s.slots[c].q.v_conn_spec(), timer_of(s, c), now);
    }
}

/// The wait a turn began with from state `s` (`Ev::Clock`'s `slept`): it waited only with nothing to do (`at_rest`: nothing backlogged,
/// no connection with work left, no timer due), and at most until the earliest timer.
pub open spec fn slept_ok(s: SpecServer, slept: Option<Option<u64>>) -> bool {
    slept matches Some(until) ==> {
        &&& crate::requests::at_rest(s)
        &&& deadline_ok(s, until)
    }
}

/// The converse of `slept_ok`: a turn from `s` did not wait (`slept` is `None`) only with a datagram held, something backlogged or a
/// timer due at the clock it had. So a server with none of the three cannot take turn upon turn without waiting (row
/// `rt4-turns-free`). It bounds no number of turns: what stays backlogged, or falls due again, is not counted.
#[verifier::opaque]
pub open spec fn unslept_why(s: SpecServer, held: bool, slept: Option<Option<u64>>) -> bool {
    slept is None ==> held || s.backlog.len() > 0 || timer_due(s, s.last_now)
}

/// Every timer but the ACKs' is later than `now`: the connection's and the key phase's (RFC 9001 §6.5's previous keys).
pub open spec fn all_later(q: SpecQuicServer, now: u64) -> bool {
    &&& q.v_conn_spec().v_timers_later(now)
    &&& later(qs_kp_deadline(q), now)
}

/// `on_timeout(now)` ran and nothing since moved a timer back.
pub open spec fn woken(q: SpecQuicServer, now: u64) -> bool {
    &&& now <= q.v_conn_spec().v_now_spec()
    &&& all_later(q, now)
}

/// What a transmit at `now` needs of the timers to leave every one later than `now`: all later (`all_later`), but for the key
/// phase's once the connection is Closed, where `next_timeout` leaves it out.
pub open spec fn ready(q: SpecQuicServer, now: u64) -> bool {
    &&& q.v_conn_spec().v_timers_later(now)
    &&& q.v_conn_spec().v_phase_spec() is Closed || later(qs_kp_deadline(q), now)
}

/// No redraw of an ID is armed and due at `now` (`redue::wait_over` is false), whatever the clock says: at its last value, too.
pub open spec fn redraw_calm(q: SpecQuicServer, now: u64) -> bool {
    q.h3s.conn.v_phase_spec() is Open ==> q.h3s.conn.redraw_at == u64::MAX || q.h3s.conn.redraw_at > now
}

/// The slot the timer's part served has no redraw left due: one atom for the callers, whose contexts make the open form dear.
#[verifier::opaque]
pub open spec fn served_calm(served: Option<ConnId>, v: SpecServer, now: u64) -> bool {
    served matches Some(d) ==> redraw_calm(v.slots[d].q, now)
}

/// `on_timeout` draws what is due and arms the next draw after a wait, or none where the clock has no later value.
pub proof fn lemma_timeout_calm(a: SpecQuicServer, now: u64, rand: Seq<u8>, b: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(a, now, rand, b, ev),
    ensures
        redraw_calm(b, now),
{
    quictls::redraw::lemma_short_timeout(a, now, rand, b, ev);
}

/// A timer unit at `now` ran the due slot `c`, still there, its timers but the ACKs' later than `now` (before the clock's last value).
pub open spec fn timer_ran(old: SpecServer, now: u64, r: Option<ConnId>, new: SpecServer) -> bool {
    r matches Some(c) && old.timers.contains_key(c) && old.timers[c] <= now && new.slots.contains_key(c)
        && served_calm(r, new, now) && (now < u64::MAX ==> ready(new.slots[c].q, now))
}

/// What a transmit unit adds: with every other timer later than `now`, a loop that ended (fewer than `MAX_POLLS`
/// sends) leaves the slot's timer later too.
pub open spec fn sent_later(old: SpecServer, slot: ConnId, now: u64, new: SpecServer) -> bool {
    now < u64::MAX && ready(old.slots[slot].q, now) && new.hist.len() < old.hist.len() + MAX_POLLS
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

/// The CID poll moves no timer.
pub proof fn lemma_polled_timers(a: SpecQuicServer, b: SpecQuicServer, now: u64)
    requires
        exists|out: Seq<quic::route::CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out),
    ensures
        ready(a, now) ==> ready(b, now),
        b.v_conn_spec().v_acks_later(now) == a.v_conn_spec().v_acks_later(now),
{
    reveal(qs_poll_cids_step);
    let out = choose|out: Seq<quic::route::CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out);
    lemma_polled_later(a.v_conn_spec(), b.v_conn_spec(), Seq::empty(), out, now);
}

/// A `next_timeout` later than `now` leaves every timer it covers later than `now`.
proof fn lemma_cover_later(c: SpecConn, r: Option<u64>, now: u64)
    requires
        c.v_timers_cover(r),
        later(r, now),
    ensures
        c.v_timers_later(now),
{
    lemma_unfold_v_timers_cover(c, r);
    lemma_unfold_v_timers_later(c, now);
}

/// A slot whose timer is its connection's `next_timeout` and not due is `ready`.
pub proof fn lemma_not_due_ready(s: SpecServer, c: ConnId, now: u64)
    requires
        armed(s, c),
        later(timer_of(s, c), now),
    ensures
        ready(s.slots[c].q, now),
{
    lemma_cover_later(s.slots[c].q.v_conn_spec(), timer_of(s, c), now);
}

/// `next_timeout` of a `ready` connection with no ACK due is later than `now`; a Closed one has none.
pub proof fn lemma_ready_timer(q: SpecQuicServer, r: Option<u64>, now: u64)
    requires
        qs_next_timeout_kp(q, r),
        ready(q, now),
        q.v_conn_spec().v_acks_later(now),
    ensures
        later(r, now),
{
    lemma_unfold_v_timers_cover(q.v_conn_spec(), r);
    lemma_unfold_v_phase_spec(q.v_conn_spec());
}

/// `conn_inv`'s floor on the probe timeout (RFC 9002 §6.2.1).
proof fn lemma_pto_pos(c: SpecConn)
    requires
        conn_inv(c),
    ensures
        c.v_pto_spec() > 0,
{
}

/// A key update keeps the timers later: the previous keys' deadline is three PTOs from `now` (RFC 9001 §6.5).
proof fn lemma_initiate_later(a: SpecQuicServer, now: u64, sends: bool)
    requires
        now < u64::MAX,
        a.v_conn_spec().v_pto_spec() > 0,
        ready(a, now),
    ensures
        ready(qs_updated(a, now, sends), now),
{
}

/// The AEAD limit's close keeps them later, and leaves the key phase.
proof fn lemma_aead_close_later(i: SpecQuicServer, m: SpecQuicServer, now: u64)
    requires
        now < u64::MAX,
        ready(i, now),
        qs_poll_close(i, m, now),
    ensures
        ready(m, now),
{
    if m != i {
        lemma_keeps_later_timers(m.v_conn_spec(), i.v_conn_spec(), now);
    }
}

/// The poll's own facts: the clock, the timers, and the ACK timers once nothing is left to send.
proof fn lemma_poll_later(m: SpecQuicServer, now: u64, b: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        qs_tx_kp(m, now, b, p, out),
    ensures
        b.v_conn_spec().v_phase_spec() is Open ==> now <= b.v_conn_spec().v_now_spec(),
        now < u64::MAX && m.v_conn_spec().v_timers_later(now) ==> b.v_conn_spec().v_timers_later(now),
        p is None ==> b.v_conn_spec().v_acks_later(now),
        m.v_conn_spec().v_phase_spec() is Closed ==> b.v_conn_spec().v_phase_spec() is Closed,
{
    reveal(qs_tx_kp);
    reveal(h3s_step_transmit);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, b.h3s, now, dg) && (p is Some <==> dg is Some)
        && (dg matches Some(x) ==> p == Some(x.path));
    assert(h3s_step_transmit(m.h3s, b.h3s, now, dg));
}

/// Sealing leaves the previous keys and their deadline (or the key phase goes with the 1-RTT keys).
proof fn lemma_seal_later(m: SpecQuicServer, now: u64, b: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        qs_tx_kp(m, now, b, p, out),
        later(qs_kp_deadline(m), now),
    ensures
        later(qs_kp_deadline(b), now),
{
    reveal(qs_tx_kp);
    if p is Some {
        lemma_protect_keeps(b.v_conn_spec().v_out_log().last(), m.keys, m.kp);
    }
}

/// `transmit_step`'s state before the poll.
proof fn lemma_transmit_mid(a: SpecQuicServer, now: u64, b: SpecQuicServer, p: Option<PathId>, out: Seq<u8>) -> (m: SpecQuicServer)
    requires
        transmit_step(a, now, b, p, out),
    ensures
        qs_poll_close(qs_updated(a, now, p is Some), m, now),
        qs_tx_kp(m, now, b, p, out),
{
    reveal(transmit_step);
    choose|m: SpecQuicServer| #[trigger] qs_poll_close(qs_updated(a, now, p is Some), m, now) && qs_tx_kp(m, now, b, p, out)
}

/// The key update and the close, both.
proof fn lemma_open_later(a: SpecQuicServer, m: SpecQuicServer, now: u64, sends: bool)
    requires
        now < u64::MAX,
        a.v_conn_spec().v_pto_spec() > 0,
        ready(a, now),
        qs_poll_close(qs_updated(a, now, sends), m, now),
    ensures
        ready(m, now),
{
    lemma_initiate_later(a, now, sends);
    lemma_aead_close_later(qs_updated(a, now, sends), m, now);
}

/// One transmit (`transmit_step`: a key update when due, then the AEAD limit's close when due, then the poll): the timers
/// stay later, the key phase's too; the call that finds nothing to send leaves the ACK timers later too.
pub proof fn lemma_transmit_later(a: SpecQuicServer, now: u64, b: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(a, now, b, p, out),
        conn_inv(a.v_conn_spec()),
    ensures
        now < u64::MAX && ready(a, now) ==> ready(b, now),
        p is None ==> b.v_conn_spec().v_acks_later(now),
{
    let m = lemma_transmit_mid(a, now, b, p, out);
    lemma_poll_later(m, now, b, p, out);
    if now < u64::MAX && ready(a, now) {
        lemma_pto_pos(a.v_conn_spec());
        lemma_open_later(a, m, now, p is Some);
        if !(b.v_conn_spec().v_phase_spec() is Closed) {
            lemma_seal_later(m, now, b, p, out);
        }
    }
}

} // verus!
