//! S4 at `QuicServerApi`: what TLS refuses of the CRYPTO bytes received closes the connection with the code the RFC
//! gives it (`tls_stop`): the alert as 0x0100 + alert (RFC 9001 §4.8), PROTOCOL_VIOLATION for a key change over unread
//! bytes or for more bytes at a superseded level (§4.1.3), TRANSPORT_PARAMETER_ERROR for the client's parameters
//! (RFC 9000 §7.3, §7.4). At `receive`, `accept` and `pump_backlog`, each of which hands TLS bytes; the close is kept
//! and is all that is sent after (closing.rs).
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::qs_ensures::{initial_fed, qs_ensures_feed, qs_ensures_settle};
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::tls_stop::{feed_stop, tls_stop};
#[cfg(verus_keep_ghost)]  // the lemmas are erased in a plain build
use crate::cids::{lemma_refeed_cids, lemma_settle_cids};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::closing::{ended_with, lemma_after_pipe};
#[cfg(verus_keep_ghost)]  // the lemmas are erased in a plain build
use crate::qsg::kp::lemma_aead_close_kept;
use quic::aead::SpecKeyPair;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::conn::conn_close_kept;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::tp::TransportParams;
use tls::flight::Level;

verus! {

/// The connection `c` ended with `stop`'s code, when `stop` is one.
pub open spec fn ended_at(c: SpecConn, stop: Option<u64>) -> bool {
    stop matches Some(code) ==> ended_with(c, false, code)
}

/// TLS's step on the open state `s`, with at most `max` bytes at each level, then the rest of the call up to `new`: what
/// TLS refuses at the level it reads ended the connection, and so did what it refuses at Handshake's after an Initial
/// feed (`m`) that went on.
pub open spec fn tls_ended(s: SpecQuicServer, now: u64, r: SpecRand, max: nat, new: SpecQuicServer) -> bool {
    s.v_conn_spec().v_phase_spec() is Open ==> {
        &&& ended_at(new.v_conn_spec(), tls_stop(s, max, r.tls))
        &&& !s.v_conn_spec().v_live(PacketKind::OneRtt) && s.level is Initial && tls_stop(s, max, r.tls) is None
            ==> exists|m: SpecQuicServer| #[trigger] initial_fed(s, m, now, r, max) && (!(m.level is OneRtt) ==> ended_at(
            new.v_conn_spec(),
            feed_stop(m, Level::Handshake, max, r.tls),
        ))
    }
}

/// The 1-RTT feed of a refeed from the open state `s`.
pub open spec fn refeed_ended(s: SpecQuicServer, r: SpecRand, max: nat, new: SpecQuicServer) -> bool {
    s.v_conn_spec().v_phase_spec() is Open ==> ended_at(new.v_conn_spec(), feed_stop(s, Level::OneRtt, max, r.tls))
}

/// `receive`'s two TLS steps: on the state `s1` the packets left, and on `s2b` when the datagram completed TLS and its
/// 1-RTT packets were opened.
pub open spec fn receive_tls_ok(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer) -> bool {
    exists|ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c)
        && tls_ended(s1, now, r, feed_max(d), new) && (!old.v_conn_spec().v_live(PacketKind::OneRtt)
        && s2.v_conn_spec().v_live(PacketKind::OneRtt) ==> refeed_ended(s2b, r, feed_max(d), new))
}

/// `accept`'s TLS step, on the state `s1` its datagram left.
pub open spec fn accept_tls_ok(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer) -> bool {
    exists|ev: Seq<AppEvent>, k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2) && tls_ended(s1, now, r, d.len(), q)
}

/// The one feed of a pump, from `v1` to `v2`: none, or at the level `l`.
pub open spec fn pump_feed_ended(v1: SpecQuicServer, v2: SpecQuicServer, r: SpecRand, new: SpecQuicServer) -> bool {
    v2 == v1 || !(v1.v_conn_spec().v_phase_spec() is Open) || exists|l: Level| ended_at(
        new.v_conn_spec(),
        #[trigger] feed_stop(v1, l, quic::conn::B_PUMP as nat, r.tls),
    ) && v2.tls.hs == crate::api_spec::tls_stop::feed_hs(v1, l, quic::conn::B_PUMP as nat, r.tls)
}

/// `pump_backlog`'s TLS steps: its feed, and the 1-RTT feed after it opened a stashed datagram again.
pub open spec fn pump_tls_ok(old: SpecQuicServer, now: u64, new: SpecQuicServer) -> bool {
    forall|r: SpecRand, ev: Seq<AppEvent>, v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer|
        #[trigger] pump_mid(old, now, r, new, ev, v1, v2, v3) ==> pump_feed_ended(v1, v2, r, new) && (v3 == (SpecQuicServer {
            stash: v3.stash,
            ..v2
        }) || exists|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer|
            #[trigger] pump_refed(v2, s3, now, r, d, p, s2b) && refeed_ended(s2b, r, d.len(), new))
}

/// `receive`: a CRYPTO byte TLS refuses ends the connection with the refusal's code.
pub proof fn lemma_receive_tls_closes(
    old: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        receive_tls_ok(old, d, path, now, r, new),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_after_pipe(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_tls_step_ended(s1, s2, now, r, feed_max(d), new);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(
            s2b, s3, Level::OneRtt, now, r, true, feed_max(d), ok, w, wb);
        assert(refeed_ended(s2b, r, feed_max(d), new));
    }
}

/// TLS's step then steps that keep a close.
proof fn lemma_tls_step_ended(s1: SpecQuicServer, s2: SpecQuicServer, now: u64, r: SpecRand, max: nat, new: SpecQuicServer)
    requires
        crate::api_spec::qs_ensures::qs_ensures_tls_step(s1, s2, now, r, max),
        conn_close_kept(s2.v_conn_spec(), new.v_conn_spec()),
    ensures
        tls_ended(s1, now, r, max, new),
{
}

/// `accept`: the first datagram's CRYPTO bytes, the ClientHello's.
pub proof fn lemma_accept_tls_closes(
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    tp: TransportParams,
    q: SpecQuicServer,
    ev: Seq<AppEvent>,
)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        accept_tls_ok(d, path, now, r, tp, q),
{
    reveal(accepted_ok);
    reveal(accept_mid_kp);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_settle_cids(s2, q, Seq::empty(), ev);
    lemma_tls_step_ended(s1, s2, now, r, d.len(), q);
}

/// `pump_tls_ok` holds of every two states.
pub proof fn lemma_pump_tls_closes(old: SpecQuicServer, now: u64, new: SpecQuicServer)
    ensures
        pump_tls_ok(old, now, new),
{
    assert forall|r: SpecRand, ev: Seq<AppEvent>, v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer|
        #[trigger] pump_mid(old, now, r, new, ev, v1, v2, v3) implies pump_feed_ended(v1, v2, r, new) && (v3 == (SpecQuicServer {
            stash: v3.stash,
            ..v2
        }) || exists|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer|
            #[trigger] pump_refed(v2, s3, now, r, d, p, s2b) && refeed_ended(s2b, r, d.len(), new)) by {
        lemma_pump_mid_tls(old, now, r, new, ev, v1, v2, v3);
    }
}

proof fn lemma_pump_mid_tls(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer)
    requires
        pump_mid(old, now, r, new, ev, v1, v2, v3),
    ensures
        pump_feed_ended(v1, v2, r, new),
        v3 == (SpecQuicServer { stash: v3.stash, ..v2 }) || exists|d: Seq<u8>, p: PathId, s2b: SpecQuicServer,
            s3: SpecQuicServer| #[trigger] pump_refed(v2, s3, now, r, d, p, s2b) && refeed_ended(s2b, r, d.len(), new),
{
    lemma_settle_cids(v3, new, Seq::empty(), ev);
    if !(v3 == (SpecQuicServer { stash: v3.stash, ..v2 })) {
        lemma_pump_refed_tls(v2, v3, now, r, new);
    }
    lemma_pump_feed_tls(v1, v2, now, r, new);
}

/// The pump's CRYPTO feed, then steps that keep a close.
proof fn lemma_pump_feed_tls(v1: SpecQuicServer, v2: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer)
    requires
        pump_feed(v1, v2, now, r),
        conn_close_kept(v2.v_conn_spec(), new.v_conn_spec()),
    ensures
        pump_feed_ended(v1, v2, r, new),
{
    reveal(pump_feed);
    if v2 != v1 && v1.v_conn_spec().v_phase_spec() is Open {
        let (l, ok, w, wb) = choose|l: Level, ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(
            v1, v2, l, now, r, v1.v_conn_spec().v_live(PacketKind::OneRtt), quic::conn::B_PUMP as nat, ok, w, wb);
        assert(ended_at(new.v_conn_spec(), feed_stop(v1, l, quic::conn::B_PUMP as nat, r.tls)));
    }
}

/// The pump's refeed of a stashed datagram.
proof fn lemma_pump_refed_tls(v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer)
    requires
        pump_refeed(v2, v3, now, r),
        v3 != (SpecQuicServer { stash: v3.stash, ..v2 }),
        conn_close_kept(v3.v_conn_spec(), new.v_conn_spec()),
    ensures
        conn_close_kept(v2.v_conn_spec(), new.v_conn_spec()),
        exists|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer|
            #[trigger] pump_refed(v2, s3, now, r, d, p, s2b) && refeed_ended(s2b, r, d.len(), new),
{
    reveal(pump_refeed);
    let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer|
        #[trigger] pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
    lemma_aead_close_kept(s3, v3, now);
    lemma_refeed_cids(v2.h3s, v2.keys, v2.kp, v2.failed_lh, qs_nn(v2), d, p, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh);
    let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(
        s2b, s3, Level::OneRtt, now, r, true, d.len(), ok, w, wb);
    assert(refeed_ended(s2b, r, d.len(), new));
}

} // verus!
