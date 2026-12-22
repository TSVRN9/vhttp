//! S3 at `QuicServerApi`: an HTTP/3 or QPACK connection error closes the connection with that code. Every call that runs
//! h3's pump (`receive`, `pump_backlog`, `on_timeout`, `on_reset_candidate`, `accept`) carries the pump's clause
//! `h3s_pump_closes` (quic h3s_closes.rs) from the state `m` its own steps left to the call's end: an error h3 reports on
//! the held stream events closes an Open connection with an application close carrying exactly that code. `m` is Open
//! unless an earlier step of the call closed the connection first, and its h3 state is the one the call found.
//! `lemma_h3_violation` reads the clause out per violating event (RFC 9114, RFC 9204: `h3_violates`), and
//! `h3_receive_ok` and its siblings are the statement per call, composed with closing.rs: every later datagram is that
//! close.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::{qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]  // the lemmas are erased in a plain build
use crate::closing::{close_dgram_ok, lemma_close_dgram, lemma_close_kept};
use h3::api_spec::h3_view::SpecH3;
use h3::conn::Output;
use h3::message::SpecResponse;
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p4d_pipe::{h3s_step_receive_kp, h3s_step_refeed_kp};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api::conn::conn_step_crypto_drop;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_step::{conn_step_on_reset_candidate, conn_step_on_timeout};
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::h3s_closes::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::h3s_compose::{h3s_conn_only, h3s_step_on_timeout, h3s_step_pump};
use quic::api_spec::h3s_view::SpecH3Server;
use quic::api_spec::p4d::SpecKeyPhase;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p9c::closed_with;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::conn::conn_close_kept;
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::h3_server_api::h3s_start_ok;
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::recv_stream::event_views;
use quic::payload::PacketKind;
use quic::route::CidUpdate;
use quic::tp::TransportParams;
use tls::flight::Level;

verus! {

/// h3's pump has the clause (`h3s_step_pump`), and `crypto_drop` after it keeps it.
pub proof fn lemma_settle_h3_closes(o: SpecQuicServer, n: SpecQuicServer, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        qs_ensures_settle(o, n, a0, a1),
    ensures
        h3s_pump_closes(o.h3s, n.h3s),
{
    let m = choose|m: SpecH3Server| #[trigger] h3s_step_pump(o.h3s, m, a0, a1) && h3s_start_ok(o.h3s, m) && (n.h3s == m
        || !(m.conn.v_phase_spec() is Open) && conn_step_crypto_drop(m.conn, n.h3s.conn) && h3s_conn_only(m, n.h3s));
    lemma_pump_h3_closes(o.h3s, m, a0, a1);
    if n.h3s != m {
        reveal(h3s_pump_closes);
        if m.started {
            let evs = event_views(o.h3s.conn.v_events_spec());
            let h = choose|h: SpecH3| #[trigger]
                h3s_pump_from(o.h3s, h) && h3s_run(h, evs, m.h3, o.h3s.conn, m.conn);
            lemma_run_frame(h, evs, m.h3, o.h3s.conn, m.conn, o.h3s.conn, n.h3s.conn);
        }
    }
}

proof fn lemma_pump_h3_closes(o: SpecH3Server, n: SpecH3Server, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        h3s_step_pump(o, n, a0, a1),
    ensures
        h3s_pump_closes(o, n),
{
    reveal(h3s_step_pump);
}

/// A call from `old` to `new` whose h3 pump ran from `m`: `m` is `old`'s h3 glue but for the connection, so h3 met the
/// held events in the state the caller had it in; and the pump's clause.
pub open spec fn h3_pump_at(old: SpecQuicServer, m: SpecH3Server, new: SpecQuicServer) -> bool {
    &&& h3s_conn_only(old.h3s, m)
    &&& h3s_pump_closes(m, new.h3s)
}

/// S3 for a call from `old` to `new` whose pump ran from `m`: once h3 has started, `h3_error_closes` of a trace `t`.
/// (An unstarted h3 is fed nothing.)
pub open spec fn h3_closes_from(old: SpecQuicServer, m: SpecH3Server, new: SpecQuicServer) -> bool {
    &&& h3_pump_at(old, m, new)
    &&& new.h3s.started ==> exists|t: (Seq<SpecH3>, Seq<Seq<Output>>)| #[trigger] h3_error_closes(old, m, new, t)
}

/// S3 at `receive`: h3's pump ran from `s3c`, after the pipeline, TLS's step, the refeed and the AEAD limit's close.
pub open spec fn h3_receive_ok(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, new: SpecQuicServer) -> bool {
    exists|r: SpecRand, ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer,
        s3: SpecQuicServer, s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3,
        s3c) && receive_events(old, s1, s2, s2b, s3c) && h3_closes_from(old, s3c.h3s, new)
}

/// S3 at `pump_backlog`: on an Open connection h3's pump ran from `v3`, after the backlog's delivery, the CRYPTO feed
/// and the refeed. On any other the close was made before (`lemma_close_kept`).
pub open spec fn h3_backlog_ok(old: SpecQuicServer, now: u64, new: SpecQuicServer) -> bool {
    old.v_conn_spec().v_phase_spec() is Open ==> exists|r: SpecRand, ev: Seq<AppEvent>, v1: SpecQuicServer,
        v2: SpecQuicServer, v3: SpecQuicServer| #[trigger] pump_mid(old, now, r, new, ev, v1, v2, v3) && h3_closes_from(
        old, v3.h3s, new)
}

/// S3 at `on_timeout`: h3's pump ran from `m`, `old` with the connection's timers run.
pub open spec fn h3_timeout_ok(old: SpecQuicServer, now: u64, new: SpecQuicServer) -> bool {
    exists|rand: Seq<u8>, m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand)
        && h3_closes_from(old, m, new)
}

/// S3 at `on_reset_candidate`: h3's pump ran from `m`, `old` with the connection's step on the tail.
pub open spec fn h3_reset_ok(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer) -> bool {
    exists|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now) && h3_closes_from(
        old, m, new)
}

/// S3 at `accept`: h3's pump ran from `s2`, the accepted connection `s1` after TLS's first step.
pub open spec fn h3_accept_ok(d: Seq<u8>, path: PathId, now: u64, q: SpecQuicServer) -> bool {
    exists|r: SpecRand, tp: TransportParams, ev: Seq<AppEvent>, k: Seq<Option<SpecKeyPair>>, c: SpecConn,
        s1: SpecQuicServer, s2: SpecQuicServer| #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2)
        && h3_closes_from(s1, s2.h3s, q)
}

/// The stream events `receive`'s pump feeds h3, on a connection its own steps left Open: those the pipeline left on the
/// datagram (`s1`), or, when TLS completed on it, the refeed's (`s2b`).
pub open spec fn receive_events(
    old: SpecQuicServer,
    s1: SpecQuicServer,
    s2: SpecQuicServer,
    s2b: SpecQuicServer,
    s3c: SpecQuicServer,
) -> bool {
    s3c.h3s.conn.v_phase_spec() is Open ==> s3c.h3s.conn.v_events_spec() == if !old.v_conn_spec().v_live(
        PacketKind::OneRtt,
    ) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        s2b.h3s.conn.v_events_spec()
    } else {
        s1.h3s.conn.v_events_spec()
    }
}

/// `h3s_conn_only` composes.
#[verifier::spinoff_prover]
proof fn lemma_conn_only_trans(a: SpecH3Server, b: SpecH3Server, c: SpecH3Server)
    requires
        h3s_conn_only(a, b),
        h3s_conn_only(b, c),
    ensures
        h3s_conn_only(a, c),
{
}

#[verifier::spinoff_prover]
proof fn lemma_conn_only_refl(a: SpecH3Server)
    ensures
        h3s_conn_only(a, a),
{
}

/// One TLS feed leaves h3's state alone and queues no stream event.
#[verifier::spinoff_prover]
proof fn lemma_feed_h3(o: SpecQuicServer, n: SpecQuicServer, l: Level, now: u64, r: SpecRand, was: bool, max: nat,
    ok: bool, w: SpecQuicServer, wb: Seq<u8>)
    requires
        qs_ensures_feed(o, n, l, now, r, was, max, ok, w, wb),
    ensures
        h3s_conn_only(o.h3s, n.h3s),
        n.h3s.conn.v_events_spec() == o.h3s.conn.v_events_spec(),
{
    lemma_unfold_v_events_spec(o.h3s.conn);
    lemma_unfold_v_events_spec(n.h3s.conn);
}

/// `lemma_feed_h3` of TLS's step.
#[verifier::spinoff_prover]
proof fn lemma_tls_h3(o: SpecQuicServer, n: SpecQuicServer, now: u64, r: SpecRand, max: nat)
    requires
        qs_ensures_tls_step(o, n, now, r, max),
    ensures
        h3s_conn_only(o.h3s, n.h3s),
        n.h3s.conn.v_events_spec() == o.h3s.conn.v_events_spec(),
{
    lemma_unfold_v_events_spec(o.h3s.conn);
    lemma_unfold_v_events_spec(n.h3s.conn);
}

/// AEAD_LIMIT_REACHED's step leaves h3's state alone, and everything when the connection stays Open.
#[verifier::spinoff_prover]
proof fn lemma_aead_h3(o: SpecQuicServer, n: SpecQuicServer, now: u64)
    requires
        qs_aead_close(o, n, now),
    ensures
        h3s_conn_only(o.h3s, n.h3s),
        n.h3s.conn.v_phase_spec() is Open ==> n == o,
{
}

/// The pipeline leaves h3's state alone.
#[verifier::spinoff_prover]
proof fn lemma_pipe_h3(o: SpecH3Server, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat,
    nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, n: SpecH3Server, kp1: Option<SpecKeyPhase>,
    f1: nat)
    requires
        h3s_step_receive_kp(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1),
    ensures
        h3s_conn_only(o, n),
{
    reveal(h3s_step_receive_kp);
}

/// The refeed's pipeline leaves h3's state alone.
#[verifier::spinoff_prover]
proof fn lemma_repipe_h3(o: SpecH3Server, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat,
    nn: SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, n: SpecH3Server, kp1: Option<SpecKeyPhase>,
    f1: nat)
    requires
        h3s_step_refeed_kp(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1),
    ensures
        h3s_conn_only(o, n),
{
    reveal(h3s_step_refeed_kp);
}

/// `receive`'s steps before its pump leave h3's state alone, and TLS's queue no stream event.
#[verifier::spinoff_prover]
proof fn lemma_receive_kept(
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
    s3c: SpecQuicServer,
)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        h3s_conn_only(old.h3s, s3c.h3s),
        receive_events(old, s1, s2, s2b, s3c),
{
    lemma_pipe_h3(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp,
        s1.failed_lh);
    lemma_tls_h3(s1, s2, now, r, feed_max(d));
    lemma_aead_h3(s3, s3c, now);
    lemma_conn_only_trans(old.h3s, s1.h3s, s2.h3s);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_repipe_h3(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp,
            s2b.failed_lh);
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, feed_max(d), ok, w, wb);
        lemma_feed_h3(s2b, s3, Level::OneRtt, now, r, true, feed_max(d), ok, w, wb);
        lemma_conn_only_trans(old.h3s, s2.h3s, s2b.h3s);
        lemma_conn_only_trans(old.h3s, s2b.h3s, s3.h3s);
    }
    lemma_conn_only_trans(old.h3s, s3.h3s, s3c.h3s);
}

/// The stash's refeed in a pump leaves h3's state alone.
#[verifier::spinoff_prover]
proof fn lemma_refed_h3(v2: SpecQuicServer, s3: SpecQuicServer, now: u64, r: SpecRand, d: Seq<u8>, p: PathId,
    s2b: SpecQuicServer)
    requires
        pump_refed(v2, s3, now, r, d, p, s2b),
    ensures
        h3s_conn_only(v2.h3s, s3.h3s),
{
    lemma_repipe_h3(v2.h3s, v2.keys, v2.kp, v2.failed_lh, qs_nn(v2), d, p, now, r.refeed, s2b.h3s, s2b.kp,
        s2b.failed_lh);
    let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
        qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, d.len(), ok, w, wb);
    lemma_feed_h3(s2b, s3, Level::OneRtt, now, r, true, d.len(), ok, w, wb);
    lemma_conn_only_trans(v2.h3s, s2b.h3s, s3.h3s);
}

/// `pump_backlog`'s CRYPTO feed leaves h3's state alone.
#[verifier::spinoff_prover]
proof fn lemma_pump_feed_h3(v1: SpecQuicServer, v2: SpecQuicServer, now: u64, r: SpecRand)
    requires
        pump_feed(v1, v2, now, r),
    ensures
        h3s_conn_only(v1.h3s, v2.h3s),
{
    reveal(pump_feed);
    let was = v1.v_conn_spec().v_live(PacketKind::OneRtt);
    let max = quic::conn::B_PUMP as nat;
    if exists|l: Level, ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
        qs_ensures_feed(v1, v2, l, now, r, was, max, ok, w, wb) {
        let (l, ok, w, wb) = choose|l: Level, ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(v1, v2, l, now, r, was, max, ok, w, wb);
        lemma_feed_h3(v1, v2, l, now, r, was, max, ok, w, wb);
    } else {
        lemma_conn_only_refl(v1.h3s);
    }
}

/// `pump_backlog`'s refeed step leaves h3's state alone.
#[verifier::spinoff_prover]
proof fn lemma_pump_refeed_h3(v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand)
    requires
        pump_refeed(v2, v3, now, r),
    ensures
        h3s_conn_only(v2.h3s, v3.h3s),
{
    reveal(pump_refeed);
    if exists|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
        pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now) {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        lemma_refed_h3(v2, s3, now, r, d, p, s2b);
        lemma_aead_h3(s3, v3, now);
        lemma_conn_only_trans(v2.h3s, s3.h3s, v3.h3s);
    } else {
        lemma_conn_only_refl(v2.h3s);
    }
}

/// `pump_backlog`'s steps before its pump leave h3's state alone.
#[verifier::spinoff_prover]
proof fn lemma_pump_step_kept(
    old: SpecQuicServer,
    now: u64,
    r: SpecRand,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
    v1: SpecQuicServer,
    v2: SpecQuicServer,
    v3: SpecQuicServer,
)
    requires
        pump_mid(old, now, r, new, ev, v1, v2, v3),
    ensures
        h3s_conn_only(old.h3s, v3.h3s),
{
    lemma_pump_feed_h3(v1, v2, now, r);
    lemma_pump_refeed_h3(v2, v3, now, r);
    lemma_conn_only_trans(old.h3s, v1.h3s, v2.h3s);
    lemma_conn_only_trans(old.h3s, v2.h3s, v3.h3s);
}

/// `h3_closes_from` from the pump's clause.
#[verifier::spinoff_prover]
proof fn lemma_closes_from(old: SpecQuicServer, m: SpecH3Server, new: SpecQuicServer)
    requires
        h3_pump_at(old, m, new),
    ensures
        h3_closes_from(old, m, new),
{
    if new.h3s.started {
        let t = lemma_error_closes(old, m, new);
        assert(h3_error_closes(old, m, new, t));
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-8
//# Similar to stream errors, an HTTP/3 implementation can terminate a
//# QUIC connection and communicate the reason using an error code from
//# Section 8.1.
/// S3 at `receive`.
#[verifier::spinoff_prover]
pub proof fn lemma_receive_h3_closes(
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
        h3_receive_ok(old, d, path, now, new),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_settle_h3_closes(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
    lemma_receive_kept(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_closes_from(old, s3c.h3s, new);
}

/// S3 at `pump_backlog`.
#[verifier::spinoff_prover]
pub proof fn lemma_backlog_h3_closes(
    old: SpecQuicServer,
    now: u64,
    r: SpecRand,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
    prog: (nat, nat, nat),
)
    requires
        pump_step(old, now, r, new, ev, prog),
    ensures
        h3_backlog_ok(old, now, new),
{
    reveal(pump_step);
    if old.v_conn_spec().v_phase_spec() is Open {
        let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer| #[trigger]
            pump_mid(old, now, r, new, ev, v1, v2, v3);
        lemma_settle_h3_closes(v3, new, Seq::empty(), ev);
        lemma_pump_step_kept(old, now, r, new, ev, v1, v2, v3);
        lemma_closes_from(old, v3.h3s, new);
    }
}

/// S3 at `on_timeout`.
#[verifier::spinoff_prover]
pub proof fn lemma_timeout_h3_closes(
    old: SpecQuicServer,
    now: u64,
    rand: Seq<u8>,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        h3_timeout_ok(old, now, new),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger]
        conn_step_on_timeout(old.h3s.conn, m.conn, now, rand) && h3s_conn_only(old.h3s, m) && h3s_step_pump(
            m,
            new.h3s,
            Seq::empty(),
            ev,
        );
    lemma_pump_h3_closes(m, new.h3s, Seq::empty(), ev);
    lemma_closes_from(old, m, new);
}

/// S3 at `on_reset_candidate`.
#[verifier::spinoff_prover]
pub proof fn lemma_reset_h3_closes(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, tail, now, new, ev),
    ensures
        h3_reset_ok(old, tail, now, new),
{
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger]
        conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now) && h3s_conn_only(old.h3s, m) && h3s_step_pump(
            m,
            new.h3s,
            Seq::empty(),
            ev,
        );
    lemma_pump_h3_closes(m, new.h3s, Seq::empty(), ev);
    lemma_closes_from(old, m, new);
}

/// S3 at `accept`.
#[verifier::spinoff_prover]
pub proof fn lemma_accept_h3_closes(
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
        h3_accept_ok(d, path, now, q),
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    assert(qs_ensures_settle(s2, q, Seq::empty(), ev) && h3s_conn_only(s1.h3s, s2.h3s)) by {
        reveal(accept_mid_kp);
    }
    lemma_settle_h3_closes(s2, q, Seq::empty(), ev);
    lemma_closes_from(s1, s2.h3s, q);
}

/// What the clause says of a pump that ended with h3 started: the trace `t` of h3's states and outputs over the held
/// events, in order; each error h3 reports, and each event that violates a MUST of RFC 9114 or RFC 9204 at the state h3
/// met it in, closes an Open connection with its code; and an Open connection leaves Open only for a reported error.
pub open spec fn h3_trace_ok(m: SpecH3Server, n: SpecH3Server, t: (Seq<SpecH3>, Seq<Seq<Output>>)) -> bool {
    let evs = event_views(m.conn.v_events_spec());
    &&& h3s_pump_from(m, t.0[0])
    &&& h3_calls(t.0, evs, t.1)
    &&& t.0.last() == n.h3
    &&& forall|c: u64| #[trigger] h3_reports(t.1, c) ==> closed_with(m.conn, n.conn, true, c)
    &&& forall|i: int, c: u64|
        0 <= i < evs.len() && #[trigger] h3_violates(t.0[i], evs[i], c) ==> h3_reports(t.1, c) && closed_with(
            m.conn,
            n.conn,
            true,
            c,
        )
    &&& m.conn.v_phase_spec() is Open && !(n.conn.v_phase_spec() is Open) ==> exists|c: u64| #[trigger]
        h3_reports(t.1, c) && closed_with(m.conn, n.conn, true, c)
}

pub proof fn lemma_h3_violation(m: SpecH3Server, n: SpecH3Server) -> (t: (Seq<SpecH3>, Seq<Seq<Output>>))
    requires
        h3s_pump_closes(m, n),
        n.started,
    ensures
        h3_trace_ok(m, n, t),
{
    reveal(h3s_pump_closes);
    reveal(h3s_run);
    let evs = event_views(m.conn.v_events_spec());
    let h = choose|h: SpecH3| #[trigger] h3s_pump_from(m, h) && h3s_run(h, evs, n.h3, m.conn, n.conn);
    let (hs, os) = choose|hs: Seq<SpecH3>, os: Seq<Seq<Output>>| #[trigger]
        h3s_run_by(h, evs, n.h3, m.conn, n.conn, hs, os);
    assert forall|i: int, c: u64| 0 <= i < evs.len() && #[trigger] h3_violates(hs[i], evs[i], c) implies h3_reports(os, c)
        && closed_with(m.conn, n.conn, true, c) by {
        lemma_violation_closes(h, evs, n.h3, m.conn, n.conn, hs, os, i, c);
    }
    (hs, os)
}

// =============================================================================
// Every later datagram
// =============================================================================

/// `n` is `o` after one `QuicServerApi` call (every method that moves the state), with these arguments and results.
#[verifier::opaque]
pub open spec fn server_call(
    o: SpecQuicServer,
    n: SpecQuicServer,
    out: Seq<CidUpdate>,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    rand: Seq<u8>,
    ev: Seq<AppEvent>,
    prog: (nat, nat, nat),
    p: Option<PathId>,
    x: Seq<u8>,
) -> bool {
    ||| receive_step(o, d, path, now, r, n, ev)
    ||| timeout_step(o, now, rand, n, ev)
    ||| pump_step(o, now, r, n, ev, prog)
    ||| qs_reset_step(o, d, now, n, ev)
    ||| transmit_step(o, now, n, p, x)
    ||| qs_retire_step(o, n)
    ||| qs_poll_cids_step(o, n, out)
    ||| exists|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, y: Result<(), SendError>| #[trigger]
        respond_step(o, id, resp, fin, n, e, y)
    ||| exists|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, y: Result<usize, SendError>| #[trigger]
        send_body_step(o, id, data, fin, n, e, y)
}

/// `n` is `o` after one `QuicServerApi` call.
pub open spec fn server_step(o: SpecQuicServer, n: SpecQuicServer) -> bool {
    exists|
        out: Seq<CidUpdate>,
        d: Seq<u8>,
        path: PathId,
        now: u64,
        r: SpecRand,
        rand: Seq<u8>,
        ev: Seq<AppEvent>,
        prog: (nat, nat, nat),
        p: Option<PathId>,
        x: Seq<u8>,
    | #[trigger] server_call(o, n, out, d, path, now, r, rand, ev, prog, p, x)
}

/// `lemma_close_kept` of one call.
#[verifier::spinoff_prover]
proof fn lemma_step_kept(o: SpecQuicServer, n: SpecQuicServer)
    requires
        server_step(o, n),
    ensures
        conn_close_kept(o.v_conn_spec(), n.v_conn_spec()),
{
    reveal(server_call);
    let (out, d, path, now, r, rand, ev, prog, p, x) = choose|
        out: Seq<CidUpdate>,
        d: Seq<u8>,
        path: PathId,
        now: u64,
        r: SpecRand,
        rand: Seq<u8>,
        ev: Seq<AppEvent>,
        prog: (nat, nat, nat),
        p: Option<PathId>,
        x: Seq<u8>,
    | #[trigger] server_call(o, n, out, d, path, now, r, rand, ev, prog, p, x);
    lemma_close_kept(o, n, out, d, path, now, r, rand, ev, prog, p, x);
}

/// `vs` are a server's states over a run of calls.
pub open spec fn server_steps(vs: Seq<SpecQuicServer>) -> bool {
    forall|i: int| 0 <= i < vs.len() - 1 ==> server_step(#[trigger] vs[i], vs[i + 1])
}

/// The recorded close stays through a run of calls.
proof fn lemma_steps_kept(vs: Seq<SpecQuicServer>, i: int)
    requires
        server_steps(vs),
        0 <= i < vs.len(),
    ensures
        conn_close_kept(vs[0].v_conn_spec(), vs[i].v_conn_spec()),
    decreases i,
{
    if i > 0 {
        lemma_steps_kept(vs, i - 1);
        assert(server_step(vs[i - 1], vs[i - 1 + 1]));
        lemma_step_kept(vs[i - 1], vs[i]);
    }
}

/// Every later datagram is the close `k`: over any run of calls `vs` from `v`, one that `transmit` then returns carries
/// `k`'s CONNECTION_CLOSE in each packet and nothing else, sealed (`close_dgram_ok`).
#[verifier::opaque]
pub open spec fn sends_only_close(v: SpecQuicServer, k: (bool, u64, Seq<u8>)) -> bool {
    forall|vs: Seq<SpecQuicServer>, now: u64, n: SpecQuicServer, p: PathId, out: Seq<u8>|
        vs.len() > 0 && vs[0] == v && server_steps(vs) && #[trigger] transmit_step(vs.last(), now, n, Some(p), out)
            ==> close_dgram_ok(qs_initiate(vs.last(), now), n.v_conn_spec().v_out_log().last(), k, out)
}

/// `lemma_close_dgram` after a run of calls.
#[verifier::spinoff_prover]
proof fn lemma_close_sent(
    vs: Seq<SpecQuicServer>,
    k: (bool, u64, Seq<u8>),
    now: u64,
    n: SpecQuicServer,
    r: Option<PathId>,
    out: Seq<u8>,
)
    requires
        vs.len() > 0,
        !(vs[0].v_conn_spec().v_phase_spec() is Open),
        vs[0].v_conn_spec().v_close_spec() == Some(k),
        server_steps(vs),
        transmit_step(vs.last(), now, n, r, out),
    ensures
        r is Some ==> close_dgram_ok(qs_initiate(vs.last(), now), n.v_conn_spec().v_out_log().last(), k, out),
{
    lemma_steps_kept(vs, vs.len() - 1);
    lemma_close_dgram(vs.last(), now, n, r, out);
}

/// `sends_only_close` of a recorded close.
#[verifier::spinoff_prover]
proof fn lemma_sends_only_close(v: SpecQuicServer, k: (bool, u64, Seq<u8>))
    requires
        !(v.v_conn_spec().v_phase_spec() is Open),
        v.v_conn_spec().v_close_spec() == Some(k),
    ensures
        sends_only_close(v, k),
{
    reveal(sends_only_close);
    assert forall|vs: Seq<SpecQuicServer>, now: u64, n: SpecQuicServer, p: PathId, out: Seq<u8>|
        vs.len() > 0 && vs[0] == v && server_steps(vs) && #[trigger] transmit_step(vs.last(), now, n, Some(p), out)
        implies close_dgram_ok(qs_initiate(vs.last(), now), n.v_conn_spec().v_out_log().last(), k, out) by {
        lemma_close_sent(vs, k, now, n, Some(p), out);
    }
}

// =============================================================================
// The statement per call
// =============================================================================

/// S3 for one call from `old` to `new` whose pump ran from `m` with the trace `t`. While the connection was Open when
/// the pump began, an error `c` h3 reports closes the call's connection with an application close carrying exactly `c`,
/// and every later datagram is that close.
pub open spec fn h3_error_closes(
    old: SpecQuicServer,
    m: SpecH3Server,
    new: SpecQuicServer,
    t: (Seq<SpecH3>, Seq<Seq<Output>>),
) -> bool {
    &&& h3s_conn_only(old.h3s, m)
    &&& h3_trace_ok(m, new.h3s, t)
    &&& m.conn.v_phase_spec() is Open ==> forall|c: u64| #[trigger] h3_reports(t.1, c) ==> closed_with(
        old.h3s.conn,
        new.h3s.conn,
        true,
        c,
    ) && sends_only_close(new, (true, c, Seq::<u8>::empty()))
}

/// `h3_error_closes` from the pump's clause.
#[verifier::spinoff_prover]
proof fn lemma_error_closes(old: SpecQuicServer, m: SpecH3Server, new: SpecQuicServer) -> (t: (
    Seq<SpecH3>,
    Seq<Seq<Output>>,
))
    requires
        h3_pump_at(old, m, new),
        new.h3s.started,
    ensures
        h3_error_closes(old, m, new, t),
{
    let t = lemma_h3_violation(m, new.h3s);
    if m.conn.v_phase_spec() is Open {
        assert forall|c: u64| #[trigger] h3_reports(t.1, c) implies closed_with(old.h3s.conn, new.h3s.conn, true, c)
            && sends_only_close(new, (true, c, Seq::<u8>::empty())) by {
            lemma_trace_closed(m, new, t, c);
            lemma_sends_only_close(new, (true, c, Seq::<u8>::empty()));
        }
    }
    t
}

#[verifier::spinoff_prover]
proof fn lemma_trace_closed(m: SpecH3Server, n: SpecQuicServer, t: (Seq<SpecH3>, Seq<Seq<Output>>), c: u64)
    requires
        m.conn.v_phase_spec() is Open,
        h3_trace_ok(m, n.h3s, t),
        h3_reports(t.1, c),
    ensures
        closed_with(m.conn, n.h3s.conn, true, c),
        n.v_conn_spec().v_phase_spec() is Closing,
        n.v_conn_spec().v_close_spec() == Some((true, c, Seq::<u8>::empty())),
{
    assert(closed_with(m.conn, n.h3s.conn, true, c));
}

} // verus!
