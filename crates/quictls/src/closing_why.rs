//! D1 (docs/master-theorem.md): why a call closed a connection. Every call of the server's that leaves an Open connection
//! Closing recorded a code for one of a closed list of reasons, each an RFC's: a packet in error or a frame that breaks a
//! rule (`rx_why`), what TLS refuses (`tls_why`), the AEAD's limits (`aead_why`), an HTTP/3 or QPACK error (`h3_why`), or
//! the server's own end (H3_NO_ERROR). The converse, that a violation does close, is `closing`, `closing_h3` and
//! `closing_tls`.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::qs_ensures::{initial_fed, qs_ensures_feed, qs_ensures_settle, qs_ensures_tls_step};
use crate::api_spec::qs_kp::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::qs_refused::{initial_trace, rfc_crypto_late};
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::tls_stop::{feed_stop, first_level, initial_superseded};
#[cfg(verus_keep_ghost)]  // the lemmas are erased in a plain build
use crate::cids::{lemma_refeed_cids, lemma_settle_cids};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::closing::{accepted_rx, ended_with, error_stops, lemma_after_pipe, lemma_pipe_states, received_rx};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::closing_h3::{h3_trace_ok, lemma_h3_violation, lemma_pump_h3_closes, lemma_settle_h3_closes};
#[cfg(verus_keep_ghost)]  // the lemmas are erased in a plain build
use crate::qsg::kp::lemma_aead_close_kept;
use h3::api_spec::h3_view::SpecH3;
use h3::codes::{H3_GENERAL_PROTOCOL_ERROR, H3_NO_ERROR};
use h3::conn::Output;
use h3::message::SpecResponse;
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_step::{conn_step_on_reset_candidate, conn_step_on_timeout};
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::h3s_closes::h3_reports;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::h3s_compose::{h3s_conn_only, h3s_step_on_timeout, h3s_step_pump, h3s_step_transmit};
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p4d_pipe::{h3s_step_receive_kp, h3s_step_refeed_kp, rx_of_kp};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::pipe_step::{accept_counted, accept_cx, accept_datagram_step, accept_mid, pass_cx, pipe_mid};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_step::conn_step_on_datagram;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use quic::api_spec::passes::{lemma_passes_ended, open_next_kp, pass_at, pass_due, passes, PassCx};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p4d::SpecKeyPhase;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p4d_pipe::{accept_failed, rfc_unprotect_kp};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api::conn::conn_inv;
use quic::codes::{AEAD_LIMIT_REACHED, INTERNAL_ERROR, PROTOCOL_VIOLATION};
#[cfg(verus_keep_ghost)]
use quic::conn::conn_table_stuck;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::conn::conn_close_kept;
use quic::datagram::{PathId, SpecOutDatagram, SpecPlain};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::h3_server_api::{allowed_h3s_start_err, h3s_peer_uni};
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::protect::SpecRx;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::rfc_conn::conn_rx_logged;
use quic::route::CidUpdate;
use quic::tp::TransportParams;
use tls::flight::Level;

verus! {

// =====================================================================================================================
// The reasons
// =====================================================================================================================

/// `n` is Closing with the close `(app, code)`, which carries no reason text.
pub open spec fn closing_with(n: SpecConn, app: bool, code: u64) -> bool {
    n.v_phase_spec() is Closing && n.v_close_spec() == Some((app, code, Seq::<u8>::empty()))
}

/// Connection `c`, open, given the datagram opened as `rx`, closes with `code` (to `c1`): `c1`'s log is `c`'s and the
/// packets of `rx` it processed (`conn_rx_logged`), in order up to the first that ends the connection. Either a frame of
/// that packet breaks a rule an RFC gives `code` for, over the packets received and the datagrams sent (`frame_may`, in
/// `conn_frames_lawful`), or every packet was fine and the one in error after them has `code`, and is one to process
/// (`err_taken`, in `conn_frames_judged`).
pub open spec fn rx_why(c: SpecConn, rx: SpecRx, path: PathId, len: usize, now: u64, code: u64) -> bool {
    c.v_phase_spec() is Open && exists|c1: SpecConn| #[trigger] conn_rx_logged(c, c1, path, len, now, rx.packets, rx.error)
        && error_stops(c, c1, rx, path, len) && closing_with(c1, false, code)
}

/// The packet that a further pass read at its offset (`open_next_kp`), as `rx_why` reads a datagram's.
pub open spec fn pass_rx(r: (Seq<SpecPlain>, Option<(u64, SpecPlain)>, Option<SpecKeyPhase>, nat, nat)) -> SpecRx {
    SpecRx { packets: r.0, error: r.1, reset_tail: None, end: r.4 }
}

/// RFC 9000 §12.2: one of the passes over the packets behind the first in error, from `m` at `off` (`passes`), closes with `code`:
/// that pass, from the open connection the passes before it left (to `b`), processed its packet, or judged its error, as `rx_why` says.
pub open spec fn passes_why(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, code: u64) -> bool
    decreases w.d.len() - off,
{
    pass_due(w, m, off, kp, f) && {
        let r = open_next_kp(w, off, kp, f);
        if r.0.len() == 0 && r.1 is None {
            passes_why(w, m, r.4, r.2, r.3, code)
        } else {
            exists|b: SpecConn| #[trigger] pass_at(w, m, off, kp, f, b) && ({
                ||| conn_rx_logged(m, b, w.path, w.d.len() as usize, w.now, r.0, r.1) && error_stops(m, b, pass_rx(r), w.path, w.d.len() as usize)
                    && closing_with(b, false, code)
                ||| passes_why(w, b, r.4, r.2, r.3, code)
            })
        }
    }
}

/// The open connection `c0`, given a datagram whose first walk opened `rx`, closes with `code`: in the pass over those packets
/// (`rx_why`), or in one behind it (`passes_why`), from the connection `m` that the first left.
pub open spec fn pipe_why(w: PassCx, c0: SpecConn, rx: SpecRx, kp: Option<SpecKeyPhase>, f: nat, code: u64) -> bool {
    ||| rx_why(c0, rx, w.path, w.d.len() as usize, w.now, code)
    ||| c0.v_phase_spec() is Open && exists|m: SpecConn| conn_step_on_datagram(c0, m, w.path, w.d.len() as usize, rx.packets, rx.error, w.now, w.rand)
        && conn_inv(m) && #[trigger] passes_why(w, m, rx.end, kp, f, code)
}

/// `pipe_why` of the datagram `d` that `receive` took from `old`.
pub open spec fn datagram_why(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, code: u64) -> bool {
    let x = rx_of_kp(old.h3s.conn, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now);
    pipe_why(pass_cx(old.h3s.conn, old.keys, qs_nn(old), d, path, now, rand), old.h3s.conn, x.0, x.1, x.2, code)
}

/// `pipe_why` of the accepting datagram, under the Initial keys `k` (no key phase, so `nn` is not read).
pub open spec fn accept_conn_why(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, k: Seq<Option<SpecKeyPair>>, c0: SpecConn, code: u64) -> bool {
    exists|nn: SpecKeyPair| #[trigger] pipe_why(accept_cx(d, path, now, rand, k, nn), c0, accepted_rx(d, k), None, accept_failed(d, k), code)
}

/// TLS's step on `s` gives `code`: data at a level TLS had left (RFC 9001 §4.1.3), or what TLS, given the next CRYPTO bytes
/// of the level it reads, refuses (`feed_stop`: its alert, a key change over unread bytes, bad transport parameters); after
/// an Initial feed that went on, the Handshake level's.
pub open spec fn tls_why(s: SpecQuicServer, now: u64, r: SpecRand, max: nat, code: u64) -> bool {
    ||| code == PROTOCOL_VIOLATION && initial_superseded(s) && rfc_crypto_late(initial_trace(s))
    ||| feed_why(s, first_level(s, s.v_conn_spec().v_live(PacketKind::OneRtt)), r, max, code)
    ||| exists|m: SpecQuicServer| #[trigger] initial_fed(s, m, now, r, max) && feed_why(m, Level::Handshake, r, max, code)
}

/// TLS refuses with `code` the next bytes, at most `max`, that `s` holds of level `l`.
pub open spec fn feed_why(s: SpecQuicServer, l: Level, r: SpecRand, max: nat, code: u64) -> bool {
    feed_stop(s, l, max, r.tls) == Some(code)
}

/// RFC 9001 §6.6's limits are reached on `s`.
pub open spec fn aead_why(s: SpecQuicServer, now: u64, code: u64) -> bool {
    &&& code == AEAD_LIMIT_REACHED
    &&& qs_close_due(s, now)
    &&& allowed_qs_aead_err(s.failed_lh, s.kp, s.kp is Some && qs_may(s, s.kp->Some_0, now))
}

/// h3, pumped from `m` to `n`, gives `code`: an error it reported on an event held (`h3_trace_ok`), or, not started, fewer
/// unidirectional streams than RFC 9114 §6.2 needs.
pub open spec fn h3_why(m: SpecH3Server, n: SpecH3Server, code: u64) -> bool {
    if n.started {
        exists|t: (Seq<SpecH3>, Seq<Seq<Output>>)| #[trigger] h3_trace_ok(m, n, t) && h3_reports(t.1, code)
    } else {
        h3s_peer_uni(m.conn) matches Some(l) && allowed_h3s_start_err(l, code)
    }
}

/// The datagram completed TLS: its 1-RTT packets are opened then (RFC 9000 §12.2's coalescing).
pub open spec fn refeeds(old: SpecQuicServer, s2: SpecQuicServer) -> bool {
    !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
}

/// The datagram `d`'s 1-RTT packets, opened from `s` once TLS has given their keys.
pub open spec fn refeed_rx(s: SpecQuicServer, d: Seq<u8>, now: u64) -> SpecRx {
    rx_of_kp(s.h3s.conn, seq![None, None, s.keys[2]], s.kp, s.failed_lh, qs_nn(s), d, now).0
}

/// The code `(app, code)` of a close made by a `receive`, whose states between its steps these are (`receive_mid_kp`).
pub open spec fn receive_why_at(
    old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, s1: SpecQuicServer, s2: SpecQuicServer,
    s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer, app: bool, code: u64,
) -> bool {
    if app {
        h3_why(s3c.h3s, new.h3s, code)
    } else {
        ||| datagram_why(old, d, path, now, r.conn, code)
        ||| tls_why(s1, now, r, feed_max(d), code)
        ||| refeeds(old, s2) && rx_why(s2.h3s.conn, refeed_rx(s2, d, now), path, quic::api_spec::pipe_step::again_len(s2.h3s.conn, path, d), now, code)
        ||| refeeds(old, s2) && feed_why(s2b, Level::OneRtt, r, feed_max(d), code)
        ||| aead_why(s3, now, code)
    }
}

/// D1 at `receive`.
pub open spec fn receive_why(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer) -> bool {
    old.h3s.conn.v_phase_spec() is Open && new.h3s.conn.v_phase_spec() is Closing ==> exists|ev: Seq<AppEvent>,
        s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer, app: bool,
        code: u64| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c) && closing_with(
        new.h3s.conn, app, code) && #[trigger] receive_why_at(old, d, path, now, r, new, s1, s2, s2b, s3, s3c, app, code)
}

/// D1 at `accept`: the new connection `q` came out Closing.
pub open spec fn accept_why(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer) -> bool {
    q.h3s.conn.v_phase_spec() is Closing ==> exists|ev: Seq<AppEvent>, k: Seq<Option<SpecKeyPair>>, c0: SpecConn, c: SpecConn,
        s1: SpecQuicServer, s2: SpecQuicServer, app: bool, code: u64| #[trigger]
        accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2) && closing_with(q.h3s.conn, app, code) && #[trigger]
        accept_why_at(d, path, now, r, tp, q, k, c0, c, s1, s2, app, code)
}

pub open spec fn accept_why_at(
    d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, k: Seq<Option<SpecKeyPair>>,
    c0: SpecConn, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer, app: bool, code: u64,
) -> bool {
    if app {
        h3_why(s2.h3s, q.h3s, code)
    } else {
        // `c0`, the connection as the client's first Initial opened it
        ||| accept_mid(d, path, now, r.conn, tp, k, c0, c, s1.failed_lh) && accept_conn_why(d, path, now, r.conn, k, c0, code)
        ||| tls_why(s1, now, r, d.len(), code)
    }
}

/// D1 at `pump_backlog`, whose states between its steps these are (`pump_mid`).
pub open spec fn pump_why(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer) -> bool {
    old.h3s.conn.v_phase_spec() is Open && new.h3s.conn.v_phase_spec() is Closing ==> exists|ev: Seq<AppEvent>,
        v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer, app: bool, code: u64| #[trigger]
        pump_mid(old, now, r, new, ev, v1, v2, v3) && closing_with(new.h3s.conn, app, code) && #[trigger]
        pump_why_at(now, r, new, v1, v2, v3, app, code)
}

pub open spec fn pump_why_at(
    now: u64, r: SpecRand, new: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer, app: bool,
    code: u64,
) -> bool {
    if app {
        h3_why(v3.h3s, new.h3s, code)
    } else {
        ||| exists|l: Level| pump_level(v1, l) && #[trigger] feed_why(v1, l, r, quic::conn::B_PUMP as nat, code)
        // the datagram stashed until TLS completed
        ||| exists|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && stash_why(v2, d, p, now, r, s2b, s3, code)
    }
}

pub open spec fn stash_why(
    v2: SpecQuicServer, d: Seq<u8>, p: PathId, now: u64, r: SpecRand, s2b: SpecQuicServer, s3: SpecQuicServer, code: u64,
) -> bool {
    ||| rx_why(v2.h3s.conn, refeed_rx(v2, d, now), p, quic::api_spec::pipe_step::again_len(v2.h3s.conn, p, d), now, code)
    ||| feed_why(s2b, Level::OneRtt, r, d.len(), code)
    ||| aead_why(s3, now, code)
}

/// D1 at `on_timeout`: the only close is h3's pump's, from `m`, `old` with the connection's own step on its deadlines made.
pub open spec fn timeout_why(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer) -> bool {
    old.h3s.conn.v_phase_spec() is Open && new.h3s.conn.v_phase_spec() is Closing ==> exists|m: SpecH3Server, code: u64|
        conn_step_on_timeout(old.h3s.conn, m.conn, now, rand) && h3s_conn_only(old.h3s, m) && closing_with(
            new.h3s.conn, true, code) && #[trigger] h3_why(m, new.h3s, code)
}

/// D1 at `on_reset_candidate`: the same, `m` with the connection's own step on the datagram's last 16 bytes made.
pub open spec fn reset_why(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer) -> bool {
    old.h3s.conn.v_phase_spec() is Open && new.h3s.conn.v_phase_spec() is Closing ==> exists|m: SpecH3Server, code: u64|
        conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now) && h3s_conn_only(old.h3s, m) && closing_with(
            new.h3s.conn, true, code) && #[trigger] h3_why(m, new.h3s, code)
}

/// D1 at `transmit`: the call closes only for the AEAD's limits, after a key update that is due if it `sends` a datagram, or for a
/// full table of packets sent (`conn_table_stuck`).
pub open spec fn transmit_why(old: SpecQuicServer, now: u64, sends: bool, new: SpecQuicServer) -> bool {
    old.h3s.conn.v_phase_spec() is Open && new.h3s.conn.v_phase_spec() is Closing ==> closing_with(
        new.h3s.conn, false, AEAD_LIMIT_REACHED) && aead_why(qs_updated(old, now, sends), now, AEAD_LIMIT_REACHED) || closing_with(
        new.h3s.conn, false, INTERNAL_ERROR) && conn_table_stuck(old.h3s.conn)
}

/// D1 at `end`: the server's own.
pub open spec fn end_why(old: SpecQuicServer, new: SpecQuicServer) -> bool {
    old.h3s.conn.v_phase_spec() is Open && new.h3s.conn.v_phase_spec() is Closing ==> closing_with(new.h3s.conn, true, H3_NO_ERROR)
}

/// D1 at every other call: it closes nothing.
pub open spec fn no_close(old: SpecQuicServer, new: SpecQuicServer) -> bool {
    new.h3s.conn.v_phase_spec() is Closing ==> old.h3s.conn.v_phase_spec() is Closing
}

// =====================================================================================================================
// The steps
// =====================================================================================================================

/// The pipeline, from the open `c0` to `c1`, then a reset tail to `c2`.
proof fn lemma_pipe_why(w: PassCx, c0: SpecConn, rx: SpecRx, kp: Option<SpecKeyPhase>, f: nat, m: SpecConn, c1: SpecConn, c2: SpecConn,
    kp1: Option<SpecKeyPhase>, f1: nat) -> (code: u64)
    requires
        pipe_mid(w, c0, rx, kp, f, m, c1, c2, kp1, f1),
        c0.v_phase_spec() is Open,
        c2.v_phase_spec() is Closing,
    ensures
        closing_with(c2, false, code),
        pipe_why(w, c0, rx, kp, f, code),
{
    assert(conn_close_kept(c1, c2));
    if m.v_phase_spec() is Open {
        assert(c1.v_phase_spec() is Closing);
        let code = lemma_passes_why(w, m, rx.end, kp, f, c1, kp1, f1);
        assert(passes_why(w, m, rx.end, kp, f, code));
        code
    } else {
        lemma_passes_ended(w, m, rx.end, kp, f, c1, kp1, f1);
        assert(error_stops(c0, m, rx, w.path, w.d.len() as usize));
        lemma_rx_why(c0, m, rx, w.path, w.d.len() as usize, w.now)
    }
}

/// The passes that left an open connection Closing: the one that closed it says why.
proof fn lemma_passes_why(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>,
    f1: nat) -> (code: u64)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        m.v_phase_spec() is Open,
        n.v_phase_spec() is Closing,
    ensures
        closing_with(n, false, code),
        passes_why(w, m, off, kp, f, code),
    decreases w.d.len() - off,
{
    hide(rfc_unprotect_kp);
    assert(pass_due(w, m, off, kp, f));
    let r = open_next_kp(w, off, kp, f);
    if r.0.len() == 0 && r.1 is None {
        lemma_passes_why(w, m, r.4, r.2, r.3, n, kp1, f1)
    } else {
        let b = choose|b: SpecConn| #[trigger] pass_at(w, m, off, kp, f, b) && passes(w, b, r.4, r.2, r.3, n, kp1, f1);
        if b.v_phase_spec() is Open {
            let code = lemma_passes_why(w, b, r.4, r.2, r.3, n, kp1, f1);
            assert(passes_why(w, m, off, kp, f, code));
            code
        } else {
            lemma_passes_ended(w, b, r.4, r.2, r.3, n, kp1, f1);
            let code = (n.v_close_spec()->0).1;
            assert(conn_rx_logged(m, b, w.path, w.d.len() as usize, w.now, r.0, r.1));
            assert(error_stops(m, b, pass_rx(r), w.path, w.d.len() as usize));
            assert(passes_why(w, m, off, kp, f, code));
            code
        }
    }
}

proof fn lemma_rx_why(c0: SpecConn, c1: SpecConn, rx: SpecRx, path: PathId, len: usize, now: u64) -> (code: u64)
    requires
        conn_rx_logged(c0, c1, path, len, now, rx.packets, rx.error),
        error_stops(c0, c1, rx, path, len),
        c0.v_phase_spec() is Open,
        c1.v_phase_spec() is Closing,
    ensures
        closing_with(c1, false, code),
        rx_why(c0, rx, path, len, now, code),
{
    (c1.v_close_spec()->0).1
}

/// One TLS feed.
pub(crate) proof fn lemma_feed_why(o: SpecQuicServer, n: SpecQuicServer, l: Level, now: u64, r: SpecRand, was: bool, max: nat, ok: bool, w: SpecQuicServer, wb: Seq<u8>) -> (code: u64)
    requires
        qs_ensures_feed(o, n, l, now, r, was, max, ok, w, wb),
        o.h3s.conn.v_phase_spec() is Open,
        n.h3s.conn.v_phase_spec() is Closing,
    ensures
        closing_with(n.h3s.conn, false, code),
        feed_why(o, l, r, max, code),
{
    assert(!ok);
    let s = feed_stop(o, l, max, r.tls);
    assert(s is Some);
    s->0
}

/// TLS's step.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_tls_why(o: SpecQuicServer, n: SpecQuicServer, now: u64, r: SpecRand, max: nat) -> (code: u64)
    requires
        qs_ensures_tls_step(o, n, now, r, max),
        o.h3s.conn.v_phase_spec() is Open,
        n.h3s.conn.v_phase_spec() is Closing,
    ensures
        closing_with(n.h3s.conn, false, code),
        tls_why(o, now, r, max, code),
{
    if initial_superseded(o) {
        PROTOCOL_VIOLATION
    } else {
        let was = o.v_conn_spec().v_live(PacketKind::OneRtt);
        let (m, x, l, w, wb) = choose|m: SpecQuicServer, x: SpecQuicServer, l: Level, w: SpecQuicServer, wb: Seq<u8>|
            #[trigger] qs_ensures_feed(m, x, l, now, r, was, max, false, w, wb) && m.v_conn_spec().v_phase_spec() is Open
            && x.h3s == n.h3s && x.tls == n.tls && (m == o && l == first_level(o, was) || l is Handshake && exists|wi: SpecQuicServer, bi: Seq<u8>|
            #[trigger] qs_ensures_feed(o, m, Level::Initial, now, r, false, max, true, wi, bi));
        let code = lemma_feed_why(m, x, l, now, r, was, max, false, w, wb);
        if !(m == o && l == first_level(o, was)) {
            assert(initial_fed(o, m, now, r, max));
        }
        code
    }
}

/// The AEAD limits' step.
pub proof fn lemma_aead_why(o: SpecQuicServer, n: SpecQuicServer, now: u64)
    requires
        qs_aead_close(o, n, now),
        o.h3s.conn.v_phase_spec() is Open,
        n.h3s.conn.v_phase_spec() is Closing,
    ensures
        closing_with(n.h3s.conn, false, AEAD_LIMIT_REACHED),
        aead_why(o, now, AEAD_LIMIT_REACHED),
{
}

/// The glue's closes before a poll.
pub proof fn lemma_poll_why(o: SpecQuicServer, n: SpecQuicServer, now: u64)
    requires
        qs_poll_close(o, n, now),
        o.h3s.conn.v_phase_spec() is Open,
        n.h3s.conn.v_phase_spec() is Closing,
    ensures
        closing_with(n.h3s.conn, false, AEAD_LIMIT_REACHED) && aead_why(o, now, AEAD_LIMIT_REACHED) || closing_with(n.h3s.conn, false,
            INTERNAL_ERROR) && conn_table_stuck(o.h3s.conn),
{
    if !(conn_table_stuck(o.h3s.conn) && !qs_close_due(o, now)) {
        lemma_aead_why(o, n, now);
    }
}

/// h3's pump, once its clause is known.
proof fn lemma_h3_why(m: SpecH3Server, n: SpecH3Server) -> (code: u64)
    requires
        quic::api_spec::h3s_closes::h3s_pump_closes(m, n),
        m.conn.v_phase_spec() is Open,
        n.conn.v_phase_spec() is Closing,
    ensures
        closing_with(n.conn, true, code),
        h3_why(m, n, code),
{
    if n.started {
        let t = lemma_h3_violation(m, n);
        let c = choose|c: u64| #[trigger] h3_reports(t.1, c) && quic::api_spec::p9c::closed_with(m.conn, n.conn, true, c);
        c
    } else {
        reveal(quic::api_spec::h3s_closes::h3s_pump_closes);
        H3_GENERAL_PROTOCOL_ERROR
    }
}

/// `settle` is h3's pump, then a drop of CRYPTO bytes.
pub proof fn lemma_settle_why(o: SpecQuicServer, n: SpecQuicServer, ev: Seq<AppEvent>) -> (code: u64)
    requires
        qs_ensures_settle(o, n, Seq::empty(), ev),
        o.h3s.conn.v_phase_spec() is Open,
        n.h3s.conn.v_phase_spec() is Closing,
    ensures
        closing_with(n.h3s.conn, true, code),
        h3_why(o.h3s, n.h3s, code),
{
    lemma_settle_h3_closes(o, n, Seq::empty(), ev);
    lemma_h3_why(o.h3s, n.h3s)
}

/// The refeed's pipeline.
proof fn lemma_refeed_why(s: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, b: SpecQuicServer) -> (code: u64)
    requires
        h3s_step_refeed_kp(s.h3s, s.keys, s.kp, s.failed_lh, qs_nn(s), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        s.h3s.conn.v_phase_spec() is Open,
        b.h3s.conn.v_phase_spec() is Closing,
    ensures
        closing_with(b.h3s.conn, false, code),
        rx_why(s.h3s.conn, refeed_rx(s, d, now), path, quic::api_spec::pipe_step::again_len(s.h3s.conn, path, d), now, code),
{
    reveal(h3s_step_refeed_kp);
    lemma_rx_why(s.h3s.conn, b.h3s.conn, refeed_rx(s, d, now), path, quic::api_spec::pipe_step::again_len(s.h3s.conn, path, d), now)
}

// =====================================================================================================================
// The calls
// =====================================================================================================================

/// `receive`: the step that left the connection Closing gives the reason.
#[verifier::spinoff_prover]
pub proof fn lemma_receive_why(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        receive_why(old, d, path, now, r, new),
{
    if old.h3s.conn.v_phase_spec() is Open && new.h3s.conn.v_phase_spec() is Closing {
        let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
            s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        assert(receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c)) by {
            reveal(receive_step);
        }
        let (app, code) = lemma_receive_mid_why(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        assert(receive_why_at(old, d, path, now, r, new, s1, s2, s2b, s3, s3c, app, code));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_receive_mid_why(
    old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer,
) -> (res: (bool, u64))
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        old.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.v_phase_spec() is Closing,
    ensures
        closing_with(new.h3s.conn, res.0, res.1),
        receive_why_at(old, d, path, now, r, new, s1, s2, s2b, s3, s3c, res.0, res.1),
{
    lemma_after_pipe(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    let n = new.h3s.conn;
    if !(s1.h3s.conn.v_phase_spec() is Open) {
        let x = rx_of_kp(old.h3s.conn, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now);
        let w = pass_cx(old.h3s.conn, old.keys, qs_nn(old), d, path, now, r.conn);
        let (m, c1) = lemma_pipe_states(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh);
        let code = lemma_pipe_why(w, old.h3s.conn, x.0, x.1, x.2, m, c1, s1.h3s.conn, s1.kp, s1.failed_lh);
        assert(datagram_why(old, d, path, now, r.conn, code));
        (false, code)
    } else if !(s2.h3s.conn.v_phase_spec() is Open) {
        (false, lemma_tls_why(s1, s2, now, r, feed_max(d)))
    } else if !(s3.h3s.conn.v_phase_spec() is Open) {
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(
            s2b, s3, Level::OneRtt, now, r, true, feed_max(d), ok, w, wb);
        if s2b.h3s.conn.v_phase_spec() is Open {
            (false, lemma_feed_why(s2b, s3, Level::OneRtt, now, r, true, feed_max(d), ok, w, wb))
        } else {
            (false, lemma_refeed_why(s2, d, path, now, r.refeed, s2b))
        }
    } else {
        let s4 = SpecQuicServer { stash: new.stash, ..s3c };
        lemma_settle_cids(s4, new, Seq::empty(), ev);
        if !(s3c.h3s.conn.v_phase_spec() is Open) {
            lemma_aead_why(s3, s3c, now);
            (false, AEAD_LIMIT_REACHED)
        } else {
            (true, lemma_settle_why(s4, new, ev))
        }
    }
}

/// `accept`.
pub proof fn lemma_accept_why(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        accept_why(d, path, now, r, tp, q),
{
    if q.h3s.conn.v_phase_spec() is Closing {
        let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
            #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
        assert(accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2)) by {
            reveal(accepted_ok);
        }
        let (c0, app, code) = lemma_accept_mid_why(d, path, now, r, tp, q, ev, k, c, s1, s2);
        assert(accept_why_at(d, path, now, r, tp, q, k, c0, c, s1, s2, app, code));
    }
}

/// The first datagram's own passes, on the fresh connection `res.0`.
proof fn lemma_accept_first_why(
    d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, k: Seq<Option<SpecKeyPair>>, c: SpecConn, f: nat,
) -> (res: (SpecConn, u64))
    requires
        accept_counted(d, path, now, rand, tp, k, c, f),
        c.v_phase_spec() is Closing,
    ensures
        closing_with(c, false, res.1),
        accept_mid(d, path, now, rand, tp, k, res.0, c, f),
        accept_conn_why(d, path, now, rand, k, res.0, res.1),
{
    reveal(accept_counted);
    let c0 = choose|c0: SpecConn| #[trigger] accept_mid(d, path, now, rand, tp, k, c0, c, f);
    let rx = accepted_rx(d, k);
    let (m, kp, nn) = choose|m: SpecConn, kp: Option<SpecKeyPhase>, nn: SpecKeyPair| conn_step_on_datagram(c0, m, path, d.len() as usize,
        rx.packets, rx.error, now, rand) && conn_inv(m) && #[trigger] passes(accept_cx(d, path, now, rand, k, nn), m, rx.end, None,
        accept_failed(d, k), c, kp, f);
    let w = accept_cx(d, path, now, rand, k, nn);
    let code = if m.v_phase_spec() is Open {
        let code = lemma_passes_why(w, m, rx.end, None, accept_failed(d, k), c, kp, f);
        assert(passes_why(w, m, rx.end, None, accept_failed(d, k), code));
        code
    } else {
        lemma_passes_ended(w, m, rx.end, None, accept_failed(d, k), c, kp, f);
        assert(error_stops(c0, m, rx, path, d.len() as usize));
        lemma_rx_why(c0, m, rx, path, d.len() as usize, now)
    };
    assert(pipe_why(w, c0, rx, None, accept_failed(d, k), code));
    (c0, code)
}

#[verifier::spinoff_prover]
proof fn lemma_accept_mid_why(
    d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>,
    k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer,
) -> (res: (SpecConn, bool, u64))
    requires
        accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2),
        q.h3s.conn.v_phase_spec() is Closing,
    ensures
        closing_with(q.h3s.conn, res.1, res.2),
        accept_why_at(d, path, now, r, tp, q, k, res.0, c, s1, s2, res.1, res.2),
{
    reveal(accept_mid_kp);
    lemma_settle_cids(s2, q, Seq::empty(), ev);
    if s2.h3s.conn.v_phase_spec() is Open {
        (c, true, lemma_settle_why(s2, q, ev))
    } else if c.v_phase_spec() is Open {
        (c, false, lemma_tls_why(s1, s2, now, r, d.len()))
    } else {
        let (c0, code) = lemma_accept_first_why(d, path, now, r.conn, tp, k, c, s1.failed_lh);
        (c0, false, code)
    }
}

/// `pump_backlog`.
#[verifier::spinoff_prover]
pub proof fn lemma_pump_why(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
    ensures
        pump_why(old, now, r, new),
{
    if old.h3s.conn.v_phase_spec() is Open && new.h3s.conn.v_phase_spec() is Closing {
        let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer|
            #[trigger] pump_mid(old, now, r, new, ev, v1, v2, v3);
        assert(pump_mid(old, now, r, new, ev, v1, v2, v3)) by {
            reveal(pump_step);
        }
        let (app, code) = lemma_pump_mid_why(old, now, r, new, ev, v1, v2, v3);
        assert(pump_why_at(now, r, new, v1, v2, v3, app, code));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_pump_mid_why(
    old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, v1: SpecQuicServer,
    v2: SpecQuicServer, v3: SpecQuicServer,
) -> (res: (bool, u64))
    requires
        pump_mid(old, now, r, new, ev, v1, v2, v3),
        old.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.v_phase_spec() is Closing,
    ensures
        closing_with(new.h3s.conn, res.0, res.1),
        pump_why_at(now, r, new, v1, v2, v3, res.0, res.1),
{
    lemma_settle_cids(v3, new, Seq::empty(), ev);
    if v3.h3s.conn.v_phase_spec() is Open {
        (true, lemma_settle_why(v3, new, ev))
    } else if v2.h3s.conn.v_phase_spec() is Open {
        (false, lemma_stash_why(v2, v3, now, r))
    } else {
        assert(conn_close_kept(v2.h3s.conn, v3.h3s.conn)) by {
            lemma_stash_kept(v2, v3, now, r);
        }
        reveal(pump_feed);
        let was = v1.v_conn_spec().v_live(PacketKind::OneRtt);
        let (l, ok, w, wb) = choose|l: Level, ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(
            v1, v2, l, now, r, was, quic::conn::B_PUMP as nat, ok, w, wb) && pump_level(v1, l);
        let code = lemma_feed_why(v1, v2, l, now, r, was, quic::conn::B_PUMP as nat, ok, w, wb);
        assert(feed_why(v1, l, r, quic::conn::B_PUMP as nat, code));
        (false, code)
    }
}

/// The stash's refeed keeps a close.
#[verifier::spinoff_prover]
proof fn lemma_stash_kept(v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand)
    requires
        pump_refeed(v2, v3, now, r),
    ensures
        conn_close_kept(v2.h3s.conn, v3.h3s.conn),
{
    reveal(pump_refeed);
    if !(v3 == (SpecQuicServer { stash: v3.stash, ..v2 })) {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer|
            #[trigger] pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        lemma_aead_close_kept(s3, v3, now);
        lemma_refeed_cids(v2.h3s, v2.keys, v2.kp, v2.failed_lh, qs_nn(v2), d, p, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh);
    }
}

/// The stash's refeed, when it left the connection Closing.
#[verifier::spinoff_prover]
proof fn lemma_stash_why(v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand) -> (code: u64)
    requires
        pump_refeed(v2, v3, now, r),
        v2.h3s.conn.v_phase_spec() is Open,
        v3.h3s.conn.v_phase_spec() is Closing,
    ensures
        closing_with(v3.h3s.conn, false, code),
        exists|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && stash_why(v2, d, p, now, r, s2b, s3, code),
{
    reveal(pump_refeed);
    let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer|
        #[trigger] pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
    lemma_aead_close_kept(s3, v3, now);
    let code = if s3.h3s.conn.v_phase_spec() is Open {
        lemma_aead_why(s3, v3, now);
        AEAD_LIMIT_REACHED
    } else {
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(
            s2b, s3, Level::OneRtt, now, r, true, d.len(), ok, w, wb);
        if s2b.h3s.conn.v_phase_spec() is Open {
            lemma_feed_why(s2b, s3, Level::OneRtt, now, r, true, d.len(), ok, w, wb)
        } else {
            lemma_refeed_why(v2, d, p, now, r.refeed, s2b)
        }
    };
    assert(stash_why(v2, d, p, now, r, s2b, s3, code));
    code
}

/// `on_timeout`: a deadline closes silently or not at all, so a close is h3's pump's.
pub proof fn lemma_timeout_why(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        timeout_why(old, now, rand, new),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    if old.h3s.conn.v_phase_spec() is Open && new.h3s.conn.v_phase_spec() is Closing {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_timed_out(m.conn, old.h3s.conn, now);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(m.conn);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(old.h3s.conn);
        let code = lemma_pumped(m, new, ev);
    }
}

/// h3's pump alone, from `m`.
proof fn lemma_pumped(m: SpecH3Server, new: SpecQuicServer, ev: Seq<AppEvent>) -> (code: u64)
    requires
        h3s_step_pump(m, new.h3s, Seq::empty(), ev),
        !(m.conn.v_phase_spec() is Closing),
        new.h3s.conn.v_phase_spec() is Closing,
    ensures
        closing_with(new.h3s.conn, true, code),
        h3_why(m, new.h3s, code),
{
    lemma_pump_h3_closes(m, new.h3s, Seq::empty(), ev);
    assert(conn_close_kept(m.conn, new.h3s.conn)) by {
        reveal(h3s_step_pump);
    }
    lemma_h3_why(m, new.h3s)
}

/// `on_reset_candidate`: a Stateless Reset drains the connection, so a close is h3's pump's.
pub proof fn lemma_reset_why(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, tail, now, new, ev),
    ensures
        reset_why(old, tail, now, new),
{
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    if old.h3s.conn.v_phase_spec() is Open && new.h3s.conn.v_phase_spec() is Closing {
        let code = lemma_pumped(m, new, ev);
    }
}

/// `transmit`.
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_why(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        transmit_why(old, now, p is Some, new),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg) && (p is Some
        <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    if old.h3s.conn.v_phase_spec() is Open && new.h3s.conn.v_phase_spec() is Closing {
        // a poll ends an Open connection only silently (`v_send_ends`)
        assert(!(m.h3s.conn.v_phase_spec() is Open));
        lemma_poll_why(i, m, now);
    }
}

/// A close takes no packet number and ends no space: a connection with a number left has one after it.
proof fn lemma_close_numbers(a: SpecConn, b: SpecConn)
    requires
        quic::api_spec::conn_step::frame_close(a, b),
        !a.v_pn_out(),
    ensures
        !b.v_pn_out(),
{
    quic::api_spec::conn_vocab::trans::lemma_pn_dry_out(a);
    quic::api_spec::conn_vocab::trans::lemma_pn_dry_out(b);
    if b.v_pn_dry() {
        let k = choose|k: quic::payload::PacketKind| #[trigger] b.v_tx_live(k) && b.v_no_pn(k);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tx_live(a, k);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tx_live(b, k);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tx_open(a);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tx_open(b);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(a, k);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(b, k);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_sent(a, k);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_sent(b, k);
        assert(b.v_sent(k) == a.v_sent(k));
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_no_pn(a, k);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_no_pn(b, k);
        assert(a.v_tx_live(k) && a.v_no_pn(k));
    }
}

/// The close for a full table goes out (RFC 9000 §10.2.3): `transmit` from an open connection that is stuck with HANDSHAKE_DONE
/// owed counts a close as sent (`done_owed` asks that the path takes one and a packet number is left).
#[verifier::spinoff_prover]
pub proof fn lemma_stuck_closes(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
        old.h3s.conn.v_phase_spec() is Open,
        conn_table_stuck(old.h3s.conn),
        quic::conn::done_owed(old.h3s.conn),
    ensures
        new.h3s.conn.v_closes() > 0 || new.h3s.conn.v_phase_spec() is Closed,
        !(new.h3s.conn.v_phase_spec() is Open),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    assert(i.h3s == old.h3s);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg) && (p is Some
        <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    let (a, b, c) = (old.h3s.conn, m.h3s.conn, new.h3s.conn);
    assert(b.v_phase_spec() is Closing && b.v_paths_kept(a));
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_paths_kept(b, a);
    let id = b.paths.paths.active_spec();
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_budget_at(b, id);
    assert(b.v_budget_at(id) >= quic::conn::CLOSE_DATAGRAM_MAX);
    lemma_close_numbers(a, b);
    if dg is Some {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_close_sent(c, b, quic::datagram::out_datagram_len(dg->0));
    }
}

/// `end`.
pub proof fn lemma_end_why(old: SpecQuicServer, new: SpecQuicServer, now: u64)
    requires
        qs_end_step(old, new, now),
    ensures
        end_why(old, new),
{
    assert(quic::conn::reason_cap(Seq::<u8>::empty()) =~= Seq::<u8>::empty());
}

/// Every other call closes nothing.
pub proof fn lemma_no_close(old: SpecQuicServer, new: SpecQuicServer)
    ensures
        forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) ==> no_close(old, new),
        qs_retire_step(old, new) ==> no_close(old, new),
        crate::api::qs_count_step(old, new) ==> no_close(old, new),
        forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x) ==> no_close(old, new),
        forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
            send_body_step(old, id, data, fin, new, e, x) ==> no_close(old, new),
        forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) ==> no_close(old, new),
{
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(old.h3s.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(new.h3s.conn);
    reveal(respond_step);
    reveal(send_body_step);
    reveal(qs_goaway_step);
    reveal(quic::api_spec::h3s_compose::h3s_step_send_response);
    reveal(quic::api_spec::h3s_compose::h3s_step_send_body);
    reveal(quic::api_spec::h3s_compose::h3s_step_shutdown);
}

} // verus!
