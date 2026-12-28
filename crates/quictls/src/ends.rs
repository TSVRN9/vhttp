//! RFC 9000 §10: what ended a connection, read off one call. A call that starts the draining period took the peer's CONNECTION_CLOSE or a
//! datagram that ends in the peer's token (§10.2.2, §10.3.1); one that closes the connection for good and without a word took a packet that
//! retires the last connection ID (§5.1.2), found a space with no packet number left (§12.3), or was a timer's (`call_over`, of every
//! call by `lemma_ends`; `timer_over`). A clause over a whole life follows by induction (crates/shell, gone.rs).
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use quic::api_spec::h3s_view::SpecH3Server;
use vstd::prelude::*;

use crate::api::qs_reset_step;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
use crate::resets::*;
use crate::shut::{call_at, still_call};
use quic::api_spec::conn_step::{conn_step_on_timeout, conn_step_poll_transmit};
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_out_log, lemma_unfold_v_phase_spec, lemma_unfold_v_send_ends, lemma_unfold_v_timed_out};
use quic::api_spec::h3s_compose::*;
use quic::api_spec::ld_run::clamped;
use quic::api_spec::numbered::{lemma_end_count, lemma_numbered_kept, lemma_numbered_sent, numbered, spent_all};
use quic::conn::log_grown;
use quic::datagram::{PathId, SpecOutDatagram};
use quic::h3s_event::AppEvent;
use quic::lifecycle::Phase;
use quic::path::expired;
use quic::rfc_tokens::token_told;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-10
//# An established QUIC connection can be terminated in one of three ways:
//#
//# *  idle timeout (Section 10.1)
//#
//# *  immediate close (Section 10.2)
//#
//# *  stateless reset (Section 10.3)
/// From `a` to `b` in one call that heard a datagram ending in `t`, or was a timer's (`timed`): what the connection's end, if this call
/// brought it nearer, came from. The packets heard and sent before stay as they were.
#[verifier::opaque]
pub open spec fn call_over(a: SpecConn, b: SpecConn, t: Option<Seq<u8>>, timed: bool) -> bool {
    &&& b.v_phase_spec() is Open ==> a.v_phase_spec() is Open
    &&& b.v_phase_spec() is Closing ==> a.v_phase_spec() is Open || a.v_phase_spec() is Closing
    &&& a.v_phase_spec() is Closed ==> b.v_phase_spec() is Closed
    &&& b.v_phase_spec() is Draining && !(a.v_phase_spec() is Draining) ==> peer_closed(a, b) || (t matches Some(x) && token_told(b.rx_log, x))
    &&& b.v_phase_spec() is Closed && !(a.v_phase_spec() is Closed) ==> last_retires(a, b) || spent_all(b.out_log) || timed
    &&& !(a.v_phase_spec() is Open) ==> b.rx_log == a.rx_log
    &&& log_grown(a.out_log, b.out_log)
    // RFC 9000 §10.2: a connection that starts to close has its close
    &&& b.v_phase_spec() is Closing && (a.v_phase_spec() is Open || a.v_phase_spec() is Closing && a.v_close_spec() is Some)
        ==> b.v_close_spec() is Some
    // RFC 9000 §10.2.2: a connection that drains, or is over, sends nothing
    &&& !(a.v_phase_spec() is Open) && !(a.v_phase_spec() is Closing) ==> b.out_log == a.out_log
}

/// A timer closed `a` at `now`: a deadline of its own had passed, or the validation of the path it sends on had failed.
pub open spec fn timer_over(a: SpecConn, now: u64) -> bool {
    ||| a.v_deadline_passed(clamped(now, a.now))
    ||| expired(a.paths.paths.path(a.paths.paths.active_spec()), clamped(now, a.now), a.v_pto_spec())
}

/// A call that sends nothing and is no timer's.
proof fn lemma_over_drained(a: SpecConn, b: SpecConn, t: Option<Seq<u8>>)
    requires
        drained_by(a, b, t),
    ensures
        call_over(a, b, t, false),
{
    reveal(call_over);
}

/// `on_timeout`.
pub proof fn lemma_over_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        call_over(old.h3s.conn, new.h3s.conn, None, true),
        new.h3s.conn.v_phase_spec() is Closed && !(old.h3s.conn.v_phase_spec() is Closed) ==> timer_over(old.h3s.conn, now),
{
    lemma_timeout_drained(old, now, rand, new, ev);
    crate::shut::lemma_timed_ends(old, now, rand, new, ev);
    crate::closing::lemma_close_kept(old, new);
    // RFC 9000 §10.2: the timer starts no close; what the pump after it closes, it records
    assert(old.h3s.conn.v_phase_spec() is Open && new.h3s.conn.v_phase_spec() is Closing ==> new.h3s.conn.v_close_spec() is Some) by {
        reveal(timeout_step);
        reveal(h3s_step_on_timeout);
        let m = choose|m: SpecH3Server| #[trigger] quic::api_spec::conn_step::conn_step_on_timeout(old.h3s.conn, m.conn, now, rand)
            && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
        crate::resets::lemma_drained_pump(m, new.h3s, Seq::empty(), ev);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_timed_out(m.conn, old.h3s.conn, now);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(old.h3s.conn);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(m.conn);
    }
    reveal(call_over);
}

/// `transmit`: the close an AEAD limit makes, then the poll.
#[verifier::spinoff_prover]
pub proof fn lemma_over_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        call_over(old.h3s.conn, new.h3s.conn, None, false),
        new.h3s.conn.rx_log == old.h3s.conn.rx_log,
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    let (a, b, c) = (old.h3s.conn, m.h3s.conn, new.h3s.conn);
    lemma_over_closed(i, m, now);
    lemma_over_polled(b, c, now, dg);
    reveal(call_over);
}

/// After a transmit too the packets of each space have the numbers from 0 on, and a connection that sent is not over for good.
#[verifier::spinoff_prover]
pub proof fn lemma_numbered_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
        p is Some,
    ensures
        numbered(new.h3s.conn),
        !(new.h3s.conn.v_phase_spec() is Closed),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    lemma_over_closed(i, m, now);
    lemma_numbered_polled(m.h3s.conn, new.h3s.conn, now, dg->Some_0);
}

proof fn lemma_numbered_polled(b: SpecConn, c: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        numbered(b),
        conn_step_poll_transmit(b, c, now, Some(d)),
    ensures
        numbered(c),
        !(c.v_phase_spec() is Closed),
{
    lemma_unfold_v_out_log(b);
    lemma_unfold_v_out_log(c);
    lemma_numbered_sent(b, c, d);
}

/// The close an AEAD limit makes: from open to closing.
proof fn lemma_over_closed(i: SpecQuicServer, m: SpecQuicServer, now: u64)
    requires
        qs_aead_close(i, m, now),
        numbered(i.h3s.conn),
    ensures
        numbered(m.h3s.conn),
        m.h3s.conn.out_log == i.h3s.conn.out_log,
        m.h3s.conn.rx_log == i.h3s.conn.rx_log,
        m.h3s.conn == i.h3s.conn || i.h3s.conn.v_phase_spec() is Open && m.h3s.conn.v_phase_spec() is Closing,
{
    if m.h3s.conn != i.h3s.conn {
        lemma_unfold_v_out_log(i.h3s.conn);
        lemma_unfold_v_out_log(m.h3s.conn);
        lemma_numbered_kept(i.h3s.conn, m.h3s.conn);
    }
}

/// The poll.
proof fn lemma_over_polled(b: SpecConn, c: SpecConn, now: u64, dg: Option<SpecOutDatagram>)
    requires
        numbered(b),
        conn_step_poll_transmit(b, c, now, dg),
    ensures
        call_over(b, c, None, false),
        c.rx_log == b.rx_log,
{
    lemma_unfold_v_out_log(b);
    lemma_unfold_v_out_log(c);
    lemma_unfold_v_send_ends(c, b, dg is Some);
    crate::shut::lemma_polled_close(b, c, now, dg);
    if c.v_phase_spec() is Closed && !(b.v_phase_spec() is Closed) {
        lemma_end_count(b, c);
    }
    assert(c.v_phase_spec() is Open ==> b.v_phase_spec() is Open);
    assert(c.v_phase_spec() is Closing ==> b.v_phase_spec() is Open || b.v_phase_spec() is Closing);
    assert(b.v_phase_spec() is Closed ==> c.v_phase_spec() is Closed);
    assert(c.v_phase_spec() is Draining ==> b.v_phase_spec() is Draining);
    assert(log_grown(b.out_log, c.out_log));
    reveal(call_over);
}

/// The calls that read no clock and hear nothing.
pub proof fn lemma_over_still(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    requires
        crate::api::qs_end_step(old, new, t) || still_call(old, new),
    ensures
        call_over(old.h3s.conn, new.h3s.conn, None, false),
{
    crate::shut::lemma_still_ends(old, new, t);
    crate::closing::lemma_close_kept(old, new);
    // RFC 9000 §10.2: of these calls only the shutdown starts a close, and records it
    if still_call(old, new) {
        crate::shut::lemma_still_open(old, new);
    } else {
        assert(old.h3s.conn.v_phase_spec() is Open && new.h3s.conn.v_phase_spec() is Closing ==> new.h3s.conn.v_close_spec() is Some);
    }
    reveal(call_over);
}

pub proof fn lemma_over_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        call_over(old.h3s.conn, new.h3s.conn, tail_of(d), false),
{
    lemma_receive_drained(old, d, path, now, r, new, ev);
    lemma_over_drained(old.h3s.conn, new.h3s.conn, tail_of(d));
}

/// `accept`: `c0` is the connection as it was before its first datagram.
pub proof fn lemma_over_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: quic::tp::TransportParams, new: SpecQuicServer,
    ev: Seq<AppEvent>) -> (c0: SpecConn)
    requires
        accepted_ok(d, path, now, r, tp, Some(new), ev),
    ensures
        c0.v_phase_spec() is Open,
        c0.v_closes() == 0,
        c0.now == now,
        c0.rx_log.len() == 0,
        c0.out_log.len() == 0,
        call_over(c0, new.h3s.conn, None, false),
        crate::shut::conn_shut(c0, new.h3s.conn, now),
{
    let c0 = lemma_accept_drained(d, path, now, r, tp, new, ev);
    lemma_over_drained(c0, new.h3s.conn, None);
    c0
}

pub proof fn lemma_over_reset(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, tail, now, new, ev),
    ensures
        call_over(old.h3s.conn, new.h3s.conn, Some(tail), false),
{
    lemma_reset_drained(old, tail, now, new, ev);
    lemma_over_drained(old.h3s.conn, new.h3s.conn, Some(tail));
}

pub proof fn lemma_over_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, p: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, p),
    ensures
        call_over(old.h3s.conn, new.h3s.conn, None, false),
{
    lemma_pump_drained(old, now, r, new, ev, p);
    lemma_over_drained(old.h3s.conn, new.h3s.conn, None);
}

/// What it refuses: a connection that is over for no reason.
pub proof fn lemma_over_rejects(a: SpecConn, b: SpecConn, t: Option<Seq<u8>>)
    requires
        a.v_phase_spec() is Open,
        b.v_phase_spec() is Closed,
        !last_retires(a, b),
        !spent_all(b.out_log),
    ensures
        !call_over(a, b, t, false),
{
    reveal(call_over);
}

// =====================================================================================================================
// How long the end that began in a turn lasts
// =====================================================================================================================

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2
//# These states SHOULD persist for at least three times the current PTO
//# interval as defined in [QUIC-RECOVERY].
/// `b` came of the open connection `a` by calls at `now`. If it is not open, it is kept for three times its PTO from `now` on, or it was
/// forgotten at once: no packet number was left, a timer closed it (`timed`), or the client had us retire the last connection ID it had given.
#[verifier::opaque]
pub open spec fn ended_in(a: SpecConn, b: SpecConn, now: u64, timed: bool) -> bool {
    let ph = b.v_phase_spec();
    &&& ph is Open ==> a.now <= b.now <= clamped(now, a.now)
    &&& ph is Closing || ph is Draining ==> (b.lc.lc.deadline_spec() matches Some(x) && x >= quic::lifecycle::spec_sat_add(
        clamped(now, a.now), quic::lifecycle::spec_sat3(b.v_pto_spec())))
    &&& ph is Closed ==> last_retires(a, b) || spent_all(b.out_log) || timed
}

/// One call.
pub proof fn lemma_ended_call(a: SpecConn, b: SpecConn, now: u64, t: Option<Seq<u8>>, timed: bool)
    requires
        a.v_phase_spec() is Open,
        call_over(a, b, t, timed),
        crate::shut::conn_shut(a, b, now),
    ensures
        ended_in(a, b, now, timed),
{
    reveal(ended_in);
    reveal(call_over);
    reveal(crate::shut::conn_shut);
}

/// One more, that sends.
pub proof fn lemma_ended_next(a: SpecConn, b: SpecConn, c: SpecConn, now: u64)
    requires
        a.v_phase_spec() is Open,
        ended_in(a, b, now, false),
        call_over(b, c, None, false),
        crate::shut::conn_shut(b, c, now),
        c.rx_log == b.rx_log,
    ensures
        ended_in(a, c, now, false),
{
    reveal(ended_in);
    reveal(call_over);
    reveal(crate::shut::conn_shut);
    if spent_all(b.out_log) {
        quic::api_spec::numbered::lemma_spent_grown(b.out_log, c.out_log);
    }
}

pub proof fn lemma_ended_refl(a: SpecConn, now: u64)
    requires
        a.v_phase_spec() is Open,
    ensures
        ended_in(a, a, now, false),
{
    reveal(ended_in);
}

} // verus!
