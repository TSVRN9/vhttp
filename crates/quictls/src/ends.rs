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
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_live, lemma_unfold_v_no_pn, lemma_unfold_v_no_pn_for, lemma_unfold_v_sent, lemma_unfold_v_tx_live};
use quic::api_spec::conn_step::frame_poll_transmit;
use quic::payload::PacketKind;
use crate::shut::closes_it;
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_out_log, lemma_unfold_v_phase_spec, lemma_unfold_v_send_ends, lemma_unfold_v_timed_out};
use quic::api_spec::h3s_compose::*;
use quic::api_spec::ld_run::clamped;
use quic::api_spec::numbered::{dry_space, lemma_end_count, lemma_numbered_kept, numbered, spent_all};
use vstd::arithmetic::power2::pow2;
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
    &&& b.v_phase_spec() is Closed && !(a.v_phase_spec() is Closed) ==> last_retires(a, b) && quic::conn::conn_stranded(b) || a.v_phase_spec() is Open
        && spent_all(b.out_log) || timed
    &&& !(a.v_phase_spec() is Open) ==> b.rx_log == a.rx_log
    // RFC 9000 §12.3, §10.2: a closing connection that can number no packet in some space sends nothing more
    &&& a.v_phase_spec() is Closing && a.v_pn_dry() ==> b.out_log == a.out_log && !(b.v_phase_spec() is Open) && (b.v_phase_spec() is Closing
        ==> b.v_pn_dry())
    &&& b.hs.ids@.client_scid == a.hs.ids@.client_scid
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
    ||| expired(a.paths.paths.path(a.paths.paths.active_spec()), clamped(now, a.now))
}

/// What `call_over` says of a closing connection that can number nothing, of a call that sends nothing.
proof fn lemma_over_dry(a: SpecConn, b: SpecConn)
    requires
        quic::api_spec::numbered::shut_kept(a, b),
    ensures
        a.v_phase_spec() is Closing && a.v_pn_dry() ==> !(b.v_phase_spec() is Open) && (b.v_phase_spec() is Closing ==> b.v_pn_dry()),
{
    reveal(quic::api_spec::numbered::shut_kept);
    if a.v_phase_spec() is Closing && a.v_pn_dry() && b.v_phase_spec() is Closing {
        quic::api_spec::numbered::lemma_dry_stays(a, b);
    }
}

/// A call that sends nothing and is no timer's.
proof fn lemma_over_drained(a: SpecConn, b: SpecConn, t: Option<Seq<u8>>)
    requires
        drained_by(a, b, t),
    ensures
        call_over(a, b, t, false),
{
    lemma_over_dry(a, b);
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
    lemma_over_dry(old.h3s.conn, new.h3s.conn);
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
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    let (a, b, c) = (old.h3s.conn, m.h3s.conn, new.h3s.conn);
    lemma_over_closed(i, m, now);
    lemma_over_polled(b, c, now, dg);
    reveal(call_over);
}

/// `transmit` calls no TLS: the log is as it was.
pub proof fn lemma_transmit_log(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        new.log == old.log,
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    reveal(qs_tx_kp);
    lemma_over_closed(i, m, now);
}

/// What a `transmit` that closes a connection for good, or starts to close it, was.
#[verifier::spinoff_prover]
pub proof fn lemma_dry_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        quic::api::conn::conn_inv(old.h3s.conn),
        quic::conn::conn_ld_ok(old.h3s.conn),
        numbered(old.h3s.conn),
        // RFC 9001 §4.9: no space in use of an open connection is behind it
        crate::api_spec::qs_nums::live_ahead(old),
        forall|k: PacketKind| #[trigger] new.h3s.conn.v_live(k) == old.h3s.conn.v_live(k),
        // a datagram goes from a connection that stays open, or it is the CONNECTION_CLOSE of one closing
        p is Some && !(new.h3s.conn.v_phase_spec() is Open) ==> new.h3s.conn.v_out_log().len() > 0 && closes_it(new.h3s.conn.v_out_log().last()),
        // RFC 9000 §12.3: an open connection is closed for good by the poll that finds a space with no number left, and sends nothing
        old.h3s.conn.v_phase_spec() is Open && new.h3s.conn.v_phase_spec() is Closed ==> p is None && new.h3s.conn.v_out_log()
            == old.h3s.conn.v_out_log() && exists|k: PacketKind| #[trigger] old.h3s.conn.v_no_pn(k) && (!(k is OneRtt) ==> old.h3s.conn.v_live(k)),
{
    hide(quic::api::conn::conn_inv);
    lemma_dry_inv(old, now, new, p, o);
    let (m, dg) = lemma_dry_parts(old, now, new, p, o);
    let (a, b, c) = (old.h3s.conn, m, new.h3s.conn);
    lemma_dry_kept(a, b, c, now, dg);
    if a.v_phase_spec() is Open && c.v_phase_spec() is Closed {
        lemma_dry_closed(a, b, c, now, dg);
    }
}

/// What a `transmit`'s connections keep.
#[verifier::spinoff_prover]
proof fn lemma_dry_inv(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        quic::api::conn::conn_inv(old.h3s.conn),
        quic::conn::conn_ld_ok(old.h3s.conn),
        quic::conn::conn_ld_ok(new.h3s.conn),
        numbered(old.h3s.conn),
        crate::api_spec::qs_nums::live_ahead(old),
{
    hide(quic::api::conn::conn_inv);
    reveal(transmit_step);
    reveal(both_kept);
}

/// Its two steps: `b` is the connection once the AEAD limits' close, if one was due, was made, `dg` what the poll gave.
#[verifier::spinoff_prover]
proof fn lemma_dry_parts(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>) -> (r: (
    SpecConn,
    Option<SpecOutDatagram>,
))
    requires
        transmit_step(old, now, new, p, o),
    ensures
        numbered(r.0),
        conn_step_poll_transmit(r.0, new.h3s.conn, now, r.1),
        r.0 == old.h3s.conn || r.0.v_phase_spec() is Closing,
        r.0.spaces == old.h3s.conn.spaces && r.0.live == old.h3s.conn.live && r.0.ld == old.h3s.conn.ld,
        r.0.v_out_log() == old.h3s.conn.v_out_log(),
        p is Some <==> r.1 is Some,
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    assert(i.h3s.conn == old.h3s.conn);
    lemma_over_closed(i, m, now);
    (m.h3s.conn, dg)
}

/// A `transmit` neither grants keys nor discards any: what was live before it is what is live after it (RFC 9001 §4.9).
pub proof fn lemma_transmit_live_same(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        forall|k: PacketKind| #[trigger] new.h3s.conn.v_live(k) == old.h3s.conn.v_live(k),
{
    let (b, dg) = lemma_dry_parts(old, now, new, p, o);
    lemma_dry_kept(old.h3s.conn, b, new.h3s.conn, now, dg);
}

/// What the two steps of a `transmit` leave as it was: `b` is `a` once the AEAD limits' close, if one was due, was made.
#[verifier::spinoff_prover]
proof fn lemma_dry_kept(a: SpecConn, b: SpecConn, c: SpecConn, now: u64, dg: Option<SpecOutDatagram>)
    requires
        conn_step_poll_transmit(b, c, now, dg),
        b.live == a.live,
    ensures
        forall|k: PacketKind| #[trigger] c.v_live(k) == a.v_live(k),
        dg is Some && !(c.v_phase_spec() is Open) ==> c.v_out_log().len() > 0 && closes_it(c.v_out_log().last()),
{
    lemma_dry_poll(b, c, now, dg);
    assert forall|k: PacketKind| #[trigger] c.v_live(k) == a.v_live(k) by {
        lemma_unfold_v_live(a, k);
        lemma_unfold_v_live(c, k);
    }
    crate::shut::lemma_polled_close(b, c, now, dg);
    if dg is Some && !(c.v_phase_spec() is Open) {
        lemma_unfold_v_send_ends(c, b, true);
    }
}

/// The poll's clauses on the numbers.
proof fn lemma_dry_poll(b: SpecConn, c: SpecConn, now: u64, dg: Option<SpecOutDatagram>)
    requires
        conn_step_poll_transmit(b, c, now, dg),
    ensures
        frame_poll_transmit(b, c),
        b.v_phase_spec() is Open ==> c.v_send_ends(b, dg is Some),
        dg is Some ==> !(c.v_phase_spec() is Closed),
        c.live == b.live,
{
    hide(quic::api_spec::conn_vocab::v_transmit_ok);
}

/// An open connection that the transmit left closed for good.
#[verifier::spinoff_prover]
proof fn lemma_dry_closed(a: SpecConn, b: SpecConn, c: SpecConn, now: u64, dg: Option<SpecOutDatagram>)
    requires
        numbered(b),
        quic::conn::conn_ld_ok(a),
        quic::conn::conn_ld_ok(c),
        conn_step_poll_transmit(b, c, now, dg),
        b == a || b.v_phase_spec() is Closing,
        b.spaces == a.spaces && b.live == a.live && b.ld == a.ld,
        b.v_out_log() == a.v_out_log(),
        a.v_phase_spec() is Open,
        c.v_phase_spec() is Closed,
    ensures
        dg is None && c.v_out_log() == a.v_out_log(),
        exists|k: PacketKind| #[trigger] a.v_no_pn(k) && (!(k is OneRtt) ==> a.v_live(k)),
{
    lemma_dry_poll(b, c, now, dg);
    assert(dg is None);
    crate::shut::lemma_polled_close(b, c, now, dg);
    lemma_unfold_v_phase_spec(c);
    if b.v_phase_spec() is Open {
        assert(c.v_send_ends(b, false));
    }
    lemma_unfold_v_send_ends(c, b, false);
    if !(b.v_phase_spec() is Open) {
        assert(c.v_tx_pns_same(b));
    }
    lemma_end_count(b, c);
    let k = choose|k: PacketKind| #[trigger] dry_space(b, c, k);
    lemma_unfold_v_live(a, k);
    lemma_unfold_v_live(b, k);
    lemma_unfold_v_live(c, k);
    lemma_unfold_v_sent(a, k);
    lemma_unfold_v_sent(b, k);
    lemma_unfold_v_no_pn(a, k);
    lemma_unfold_v_no_pn(b, k);
    lemma_unfold_v_no_pn(c, k);
    if !b.v_no_pn(k) {
        // the largest number acknowledged only rose, so what finds no number by it now did by the one before
        assert(pow2(32) == 0x1_0000_0000) by {
            vstd::arithmetic::power2::lemma2_to64();
        }
        assert(c.ld.grew(a.ld)) by {
            reveal(quic::api_spec::ld_run::ld_polled);
        }
        if k is OneRtt {
            quic::api_spec::ld_acked::lemma_la_grew(a, c);
        }
    }
    assert(a.v_no_pn(k));
}

/// The glue's close before a poll: from open to closing.
proof fn lemma_over_closed(i: SpecQuicServer, m: SpecQuicServer, now: u64)
    requires
        qs_poll_close(i, m, now),
        numbered(i.h3s.conn),
    ensures
        numbered(m.h3s.conn),
        m.h3s.conn.out_log == i.h3s.conn.out_log,
        m.h3s.conn.rx_log == i.h3s.conn.rx_log,
        m.h3s.conn == i.h3s.conn || i.h3s.conn.v_phase_spec() is Open && m.h3s.conn.v_phase_spec() is Closing,
        m.h3s.conn.spaces == i.h3s.conn.spaces && m.h3s.conn.live == i.h3s.conn.live,
        m.h3s.conn.ld == i.h3s.conn.ld && m.h3s.conn.v_out_log() == i.h3s.conn.v_out_log(),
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
    quic::api_spec::conn_vocab::trans::lemma_pn_dry_out(b);
    quic::api_spec::conn_vocab::trans::lemma_pn_dry_out(c);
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
        // RFC 9000 §5.1.2: of these calls only a packet that retires the last connection ID closes for good
        new.h3s.conn.v_phase_spec() is Closed && !(old.h3s.conn.v_phase_spec() is Closed) ==> last_retires(old.h3s.conn, new.h3s.conn) && quic::conn::conn_stranded(new.h3s.conn),
{
    crate::shut::lemma_still_ends(old, new, t);
    crate::closing::lemma_close_kept(old, new);
    // RFC 9000 §10.2: of these calls only the shutdown starts a close, and records it
    if still_call(old, new) {
        crate::shut::lemma_still_open(old, new);
    } else {
        assert(old.h3s.conn.v_phase_spec() is Open && new.h3s.conn.v_phase_spec() is Closing ==> new.h3s.conn.v_close_spec() is Some);
    }
    crate::shut::lemma_still_shut(old, new, t);
    lemma_over_dry(old.h3s.conn, new.h3s.conn);
    reveal(call_over);
}

pub proof fn lemma_over_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        call_over(old.h3s.conn, new.h3s.conn, tail_of(d), false),
        // RFC 9000 §5.1.2: of these calls only a packet that retires the last connection ID closes for good
        new.h3s.conn.v_phase_spec() is Closed && !(old.h3s.conn.v_phase_spec() is Closed) ==> last_retires(old.h3s.conn, new.h3s.conn) && quic::conn::conn_stranded(new.h3s.conn),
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
        // RFC 9000 §5.1.2: of these calls only a packet that retires the last connection ID closes for good
        new.h3s.conn.v_phase_spec() is Closed && !(c0.v_phase_spec() is Closed) ==> last_retires(c0, new.h3s.conn) && quic::conn::conn_stranded(new.h3s.conn),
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
        // RFC 9000 §5.1.2: of these calls only a packet that retires the last connection ID closes for good
        new.h3s.conn.v_phase_spec() is Closed && !(old.h3s.conn.v_phase_spec() is Closed) ==> last_retires(old.h3s.conn, new.h3s.conn) && quic::conn::conn_stranded(new.h3s.conn),
{
    lemma_reset_drained(old, tail, now, new, ev);
    lemma_over_drained(old.h3s.conn, new.h3s.conn, Some(tail));
}

pub proof fn lemma_over_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, p: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, p),
    ensures
        call_over(old.h3s.conn, new.h3s.conn, None, false),
        // RFC 9000 §5.1.2: of these calls only a packet that retires the last connection ID closes for good
        new.h3s.conn.v_phase_spec() is Closed && !(old.h3s.conn.v_phase_spec() is Closed) ==> last_retires(old.h3s.conn, new.h3s.conn) && quic::conn::conn_stranded(new.h3s.conn),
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

/// And a closing one that is over for its numbers: it keeps its period (RFC 9000 §12.3, §10.2).
pub proof fn lemma_over_dry_rejects(a: SpecConn, b: SpecConn, t: Option<Seq<u8>>)
    requires
        a.v_phase_spec() is Closing,
        b.v_phase_spec() is Closed,
        !last_retires(a, b),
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
/// `b` came of the open connection `a` by calls at `now`. If it is not open, it is kept for three times its PTO from `now` on, and no longer, or it was
/// forgotten at once: no packet number was left, a timer closed it (`timed`), or the client had us retire the last connection ID it had given.
#[verifier::opaque]
pub open spec fn ended_in(a: SpecConn, b: SpecConn, now: u64, timed: bool) -> bool {
    let ph = b.v_phase_spec();
    &&& ph is Open ==> a.now <= b.now
    &&& !(ph is Closed) ==> b.now <= clamped(now, a.now)
    &&& ph is Closing || ph is Draining ==> (b.lc.lc.deadline_spec() matches Some(x) && x >= quic::lifecycle::spec_sat_add(
        clamped(now, a.now), quic::lifecycle::spec_sat3(b.v_pto_spec())) && x <= quic::lifecycle::spec_sat_add(clamped(now, a.now),
        quic::lifecycle::spec_sat3(b.v_pto_spec())))
    // by retiring IDs only with nowhere left to send, which takes a second path
    &&& ph is Closed ==> last_retires(a, b) && quic::conn::conn_two_paths(b) || spent_all(b.out_log) || timed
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
        forall|p: PathId| #[trigger] b.paths.paths.has(p) ==> c.paths.paths.has(p),
    ensures
        ended_in(a, c, now, false),
{
    reveal(ended_in);
    reveal(call_over);
    reveal(crate::shut::conn_shut);
    if quic::conn::conn_two_paths(b) {
        let (p, q) = choose|p: PathId, q: PathId| #[trigger] b.paths.paths.has(p) && #[trigger] b.paths.paths.has(q) && p != q;
        assert(c.paths.paths.has(p) && c.paths.paths.has(q));
    }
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
