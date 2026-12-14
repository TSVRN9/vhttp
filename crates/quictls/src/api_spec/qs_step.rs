//! `QuicServerApi`'s step relations (design §9.3, §9.10): each composes `H3ServerApi`'s steps (quic's h3s_compose.rs)
//! with the TLS glue's (today's `QuicServer::tls_step`/`refeed`/`settle` ensures, qs_ensures.rs), with frames.
//! `receive_step` is spike S8's shape over the real views. Composed relations are opaque (S8 finding 4).
//! Named gaps (fills, not stated here): the TLS transcript relation of the glue (every byte `crypto_read` takes is fed
//! to `on_crypto` and its events applied: QT-*, the 9c lift); `accepted_ok`'s Retry clauses (§9.11, SH-9/QT).
use vstd::prelude::*;

use super::qs_ensures::*;
use super::qs_view::*;
use h3::message::SpecResponse;
use quic::aead::{SpecKeyPair, MAX_UDP_PAYLOAD};
use quic::api_spec::conn_view::SpecConn;
#[allow(unused_imports)]
use quic::api_spec::conn_vocab::*;
use quic::api_spec::h3s_compose::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::pipe_step::accept_datagram_step;
use quic::datagram::{PathId, SpecOutDatagram};
use quic::h3_server_api::SendError;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::h3s_held_ok;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::tp::TransportParams;
use tls::flight::Level;

verus! {

/// The CRYPTO bytes one TLS step may take per level: the datagram's own (`receive`'s `max`).
pub open spec fn feed_max(d: Seq<u8>) -> nat {
    if d.len() <= crate::glue::MAX_FEED {
        d.len()
    } else {
        crate::glue::MAX_FEED as nat
    }
}

/// Only the h3-over-QUIC glue and the key slots moved (a call that forwards to `H3ServerApi`, then forgets failed
/// keys and syncs discarded ones).
pub open spec fn qs_h3s_only(old: SpecQuicServer, new: SpecQuicServer) -> bool {
    new == (SpecQuicServer { h3s: new.h3s, keys: new.keys, ..old })
}

/// D13's stash rule: a datagram that leaves CRYPTO backlog while the handshake is incomplete is kept (its 1-RTT
/// packets had no keys yet); anything else clears the stash.
pub open spec fn stash_after(s: SpecQuicServer, d: Seq<u8>, path: PathId) -> Option<(Seq<u8>, PathId)> {
    if !s.v_conn_spec().v_live(PacketKind::OneRtt) && d.len() <= MAX_UDP_PAYLOAD && s.v_conn_spec().v_phase_spec() is Open
        && s.v_crypto_pending_spec() {
        Some((d, path))
    } else {
        None
    }
}

/// N6 (UNITS-C): the most events one `QuicServerApi` call returns. h3's glue sizes a pump's batch at 7 events per
/// stream event it feeds (`h3s_pump_ev_cap`: `7 * EV_CAP`, `h3s_drive::pump_core`), and each event-returning call runs
/// one pump: `settle`'s (`accept`, `receive`, `pump_backlog`), `H3ServerApi::on_timeout`'s or `on_reset_candidate`'s.
pub open spec fn qs_ev_cap() -> nat {
    qs_pumps_per_call() * quic::h3_server_api::h3s_pump_ev_cap()
}

/// The h3 pumps one event-returning `QuicServerApi` call composes (N6).
pub open spec fn qs_pumps_per_call() -> nat {
    1
}

/// `receive`'s intermediate states: `s1` after the pipeline, `s2` after TLS's step, `s2b` after the refeed's pipeline
/// pass and `s3` after its 1-RTT feed (both `s2` when there is no refeed).
pub open spec fn receive_mid(
    old: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
    s1: SpecQuicServer,
    s2: SpecQuicServer,
    s2b: SpecQuicServer,
    s3: SpecQuicServer,
) -> bool {
    // the pipeline, under the keys held before the datagram; only the connection moves
    &&& h3s_step_receive(old.h3s, old.keys, d, path, now, r.conn, s1.h3s)
    &&& s1 == (SpecQuicServer { h3s: s1.h3s, ..old })
    // TLS's step on the CRYPTO bytes the datagram added (`sync_keys`, then `tls_step`); it keeps the stash
    &&& qs_ensures_tls_step(s1, s2, now, r, feed_max(d))
    &&& s2.stash == s1.stash
    // the refeed, once TLS completed on this datagram: the 1-RTT packet under the new keys, then its CRYPTO bytes
    &&& if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        &&& qs_ensures_refeed(s2, s3, d, path, now, r, feed_max(d))
        // the 1-RTT packet again, under the keys TLS just installed; only the connection moves
        &&& h3s_step_refeed(s2.h3s, s2.keys, d, path, now, r.refeed, s2b.h3s)
        &&& s2b == (SpecQuicServer { h3s: s2b.h3s, ..s2 })
        // then the 1-RTT CRYPTO bytes that packet added, to TLS (`sync_keys`, `feed(OneRtt)`)
        &&& exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, feed_max(d), ok, w, wb)
        &&& s3.stash == s2.stash
    } else {
        s2b == s2 && s3 == s2
    }
    // the stash (D13), then `settle` (h3's pump, a closed connection's CRYPTO bytes dropped, the key slots synced)
    &&& new.stash == stash_after(s3, d, path)
    &&& qs_ensures_settle(SpecQuicServer { stash: new.stash, ..s3 }, new, Seq::empty(), ev)
}

/// `receive(d, path, now, r) -> ev`: today's `QuicServer::receive` ensures, and the composition above.
#[verifier::opaque]
pub open spec fn receive_step(
    old: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
) -> bool {
    &&& qs_ensures_receive(old, new, d, path, now, r, Seq::empty(), ev)
    // N6: one pump's events (`settle`).
    &&& ev.len() <= qs_ev_cap()
    &&& exists|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
        receive_mid(old, d, path, now, r, new, ev, s1, s2, s2b, s3)
    // C34 (ruling COORD-R6): every request h3 lets the application answer is held.
    &&& h3s_held_ok(new.h3s)
}

/// `transmit(now, out) -> r`: the connection's `poll_transmit` through `H3ServerApi`, protected under the keys held
/// (today's ensures: `out` is `rfc_protect_datagram` of the logged datagram); only the glue and key slots move.
#[verifier::opaque]
pub open spec fn transmit_step(
    old: SpecQuicServer,
    now: u64,
    new: SpecQuicServer,
    r: Option<PathId>,
    out: Seq<u8>,
) -> bool {
    &&& qs_ensures_transmit(old, new, now, Seq::empty(), out, r)
    &&& qs_h3s_only(old, new)
    &&& exists|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(old.h3s, new.h3s, now, dg)
        && (r is Some <==> dg is Some) && (dg matches Some(x) ==> r == Some(x.path))
}

/// `accept`'s fresh glue state around the accepted connection `c`: TLS at its start, nothing fed, no stash, no log.
pub open spec fn accept_fresh(s: SpecQuicServer, c: SpecConn) -> bool {
    &&& s.v_conn_spec() == c
    &&& s.level is Initial
    &&& s.init_end == 0
    &&& s.fed_i == 0
    &&& s.fed_h == 0
    &&& s.stash is None
    &&& s.log == Seq::<crate::glue::TlsCall>::empty()
}

/// `accept(d, path, now, r, tp) -> (q, ev)`: today's ensures; and a connection only through `accept_datagram` under
/// the Initial keys (`keys[0]` only, RFC 9001 §5.2), then TLS's first step, then `settle`.
#[verifier::opaque]
pub open spec fn accepted_ok(
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    tp: TransportParams,
    res: Option<SpecQuicServer>,
    ev: Seq<AppEvent>,
) -> bool {
    &&& qs_ensures_accept(d, path, now, r, tp, Seq::empty(), ev, res)
    // N6: one pump's events (`settle`), none when refused.
    &&& ev.len() <= qs_ev_cap()
    &&& res matches Some(q) ==> exists|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid(d, path, now, r, tp, q, ev, k, c, s1, s2)
    // C34 (ruling COORD-R6): nothing owed yet is lost.
    &&& res matches Some(q) ==> h3s_held_ok(q.h3s)
}

pub open spec fn accept_mid(
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    tp: TransportParams,
    q: SpecQuicServer,
    ev: Seq<AppEvent>,
    k: Seq<Option<SpecKeyPair>>,
    c: SpecConn,
    s1: SpecQuicServer,
    s2: SpecQuicServer,
) -> bool {
    &&& k.len() == 3 && k[1] is None && k[2] is None
    &&& accept_datagram_step(d, path, now, r.conn, tp, k, Some(c))
    &&& accept_fresh(s1, c)
    &&& s1.keys == k
    &&& qs_ensures_tls_step(s1, s2, now, r, d.len())
    // N7 (COORD-R3b): TLS's step keeps the stash (empty here).
    &&& s2.stash == s1.stash
    &&& qs_ensures_settle(s2, q, Seq::empty(), ev)
}

/// `on_timeout(now, rand) -> ev`: the glue's timers (connection, then pump), the key slots synced.
#[verifier::opaque]
pub open spec fn timeout_step(
    old: SpecQuicServer,
    now: u64,
    rand: Seq<u8>,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
) -> bool {
    &&& qs_ensures_on_timeout(old, new, now, rand, Seq::empty(), ev)
    // N6: one pump's events (`H3ServerApi::on_timeout`).
    &&& ev.len() <= qs_ev_cap()
    &&& qs_h3s_only(old, new)
    &&& h3s_step_on_timeout(old.h3s, new.h3s, now, rand, Seq::empty(), ev)
    // C34 (ruling COORD-R6): every request h3 lets the application answer is held.
    &&& h3s_held_ok(new.h3s)
}

/// `pump_backlog(now, r) -> (ev, progress)`: today's ensures (D13's progress and measure). The composition of the
/// CRYPTO feed, the refeed of the stash and `backlog_step` is the fill QT-*'s.
#[verifier::opaque]
pub open spec fn pump_step(
    old: SpecQuicServer,
    now: u64,
    r: SpecRand,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
    prog: (nat, nat, nat),
) -> bool {
    &&& qs_ensures_pump_backlog(old, new, now, r, Seq::empty(), ev, prog)
    // N6: one pump's events (`settle`).
    &&& ev.len() <= qs_ev_cap()
    // N7 (COORD-R3b): no path the connection has not received on (the stash's refeed may admit the stash's).
    &&& qs_paths(new).subset_of(qs_paths(old))
    // C34 (ruling COORD-R6): every request h3 lets the application answer is held.
    &&& h3s_held_ok(new.h3s)
}

/// `send_response(id, resp) -> (r, ev)`: through `H3ServerApi::send_response`, the key slots synced.
#[verifier::opaque]
pub open spec fn respond_step(
    old: SpecQuicServer,
    id: u64,
    resp: SpecResponse,
    fin: bool,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
    r: Result<(), SendError>,
) -> bool {
    &&& qs_ensures_send_response(old, new, id, resp, fin, Seq::empty(), ev, r)
    &&& qs_h3s_only(old, new)
    &&& h3s_step_send_response(old.h3s, new.h3s, id, resp, fin, Seq::empty(), ev, r)
    // C34 (ruling COORD-R6): every request h3 lets the application answer is held.
    &&& h3s_held_ok(new.h3s)
}

/// `send_body(id, data, fin) -> (r, ev)`: through `H3ServerApi::send_body`, the key slots synced.
#[verifier::opaque]
pub open spec fn send_body_step(
    old: SpecQuicServer,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
    r: Result<usize, SendError>,
) -> bool {
    &&& qs_ensures_send_body(old, new, id, data, fin, Seq::empty(), ev, r)
    &&& qs_h3s_only(old, new)
    &&& h3s_step_send_body(old.h3s, new.h3s, id, data, fin, Seq::empty(), ev, r)
    // C34 (ruling COORD-R6): every request h3 lets the application answer is held.
    &&& h3s_held_ok(new.h3s)
}


} // verus!
