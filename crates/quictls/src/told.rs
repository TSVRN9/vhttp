//! The graceful shutdown across the connection's life (RFC 9114 §5.2): a client told that no further request is accepted
//! (`qs_told`) stays told, and a connection that left Open never returns to it, by every `QuicServerApi` relation.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
use h3::message::SpecResponse;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api::conn::conn_step_crypto_drop;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_step::{conn_step_on_reset_candidate, conn_step_on_timeout};
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::h3s_compose::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::h3s_ensures::{h3s_h3_grew, h3s_h3_told, lemma_h3s_fed_grew};
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::pipe_step::pass_cx;
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::h3_server_api::h3s_start_ok;
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use quic::h3s_once::{h3s_once, lemma_once_same, lemma_once_trans};
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::recv_stream::event_views;
use quic::route::CidUpdate;
use tls::flight::Level;

verus! {

/// If the connection is still Open after a step it was before it. Whatever its phase, a started h3 stays started, and what h3
/// told only grew. Transitive (`lemma_told_trans`).
pub open spec fn h3s_told_kept(o: SpecH3Server, n: SpecH3Server) -> bool {
    &&& n.conn.v_phase_spec() is Open ==> o.conn.v_phase_spec() is Open
    &&& o.started ==> n.started && h3s_h3_grew(o.h3, n.h3)
    // RFC 9114 §4.1: a request the application was given, answered or refused, never comes back.
    &&& h3s_once(o, n)
}

pub proof fn lemma_told_trans(a: SpecH3Server, b: SpecH3Server, c: SpecH3Server)
    requires
        h3s_told_kept(a, b),
        h3s_told_kept(b, c),
    ensures
        h3s_told_kept(a, c),
{
    lemma_once_trans(a, b, c);
}

/// `qs_told_kept` from the glue's part.
pub proof fn lemma_told_of(a: SpecQuicServer, b: SpecQuicServer)
    requires
        h3s_told_kept(a.h3s, b.h3s),
    ensures
        qs_told_kept(a, b),
{
}

/// A step of the connection alone that does not reopen it.
pub proof fn lemma_told_conn(o: SpecH3Server, n: SpecH3Server)
    requires
        h3s_conn_only(o, n),
        n.conn.v_phase_spec() is Open ==> o.conn.v_phase_spec() is Open,
    ensures
        h3s_told_kept(o, n),
{
    lemma_once_same(o, n);
}

/// h3's pump: every event fed to a started h3 only grows what it told.
pub proof fn lemma_told_pump(o: SpecH3Server, n: SpecH3Server, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        h3s_step_pump(o, n, a0, a1),
    ensures
        h3s_told_kept(o, n),
{
    reveal(h3s_step_pump);
    if o.started {
        lemma_h3s_fed_grew(o.h3, event_views(o.conn.v_events_spec()), n.h3);
    }
}

/// `settle`: h3's pump, then at most `crypto_drop`.
proof fn lemma_told_settle(o: SpecQuicServer, n: SpecQuicServer, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        qs_ensures_settle(o, n, a0, a1),
    ensures
        h3s_told_kept(o.h3s, n.h3s),
{
    let m = choose|m: SpecH3Server| #[trigger] h3s_step_pump(o.h3s, m, a0, a1) && h3s_start_ok(o.h3s, m) && (n.h3s == m
        || !(m.conn.v_phase_spec() is Open) && conn_step_crypto_drop(m.conn, n.h3s.conn) && h3s_conn_only(m, n.h3s));
    lemma_told_pump(o.h3s, m, a0, a1);
    lemma_once_same(m, n.h3s);
    lemma_once_trans(o.h3s, m, n.h3s);
}

/// AEAD_LIMIT_REACHED's check: nothing, or the connection's close.
proof fn lemma_told_aead(o: SpecQuicServer, n: SpecQuicServer, now: u64)
    requires
        qs_aead_close(o, n, now) || qs_poll_close(o, n, now),
    ensures
        h3s_told_kept(o.h3s, n.h3s),
{
    crate::qsg::kp::lemma_aead_close_kept(o, n, now);
    lemma_once_same(o.h3s, n.h3s);
}

/// The pipeline's pass and its refeed move the connection alone.
proof fn lemma_told_pipe(o: SpecH3Server, keys: Seq<Option<quic::aead::SpecKeyPair>>, kp: Option<quic::api_spec::p4d::SpecKeyPhase>,
    f: nat, nn: quic::aead::SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, n: SpecH3Server,
    kp1: Option<quic::api_spec::p4d::SpecKeyPhase>, f1: nat)
    ensures
        h3s_step_receive_kp(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1) ==> h3s_told_kept(o, n),
        h3s_step_refeed_kp(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1) ==> h3s_told_kept(o, n),
{
    reveal(h3s_step_receive_kp);
    reveal(h3s_step_refeed_kp);
    if n.h3 == o.h3 && n.heard == o.heard {
        lemma_once_same(o, n);
    }
    if h3s_step_receive_kp(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1) {
        let x = rx_of_kp(o.conn, keys, kp, f, nn, d, now);
        let w = pass_cx(o.conn, keys, nn, d, path, now, rand);
        let (m, c1) = crate::closing::lemma_pipe_states(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1);
        assert(m.v_phase_spec() is Open ==> o.conn.v_phase_spec() is Open);
        crate::closing::lemma_passes_close_kept(w, m, x.0.end, x.1, x.2, c1, kp1, f1);
        assert(c1.v_phase_spec() is Open ==> o.conn.v_phase_spec() is Open);
        assert(n.conn.v_phase_spec() is Open ==> c1.v_phase_spec() is Open);
    }
}

/// `receive`.
#[verifier::spinoff_prover]
proof fn lemma_told_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        h3s_told_kept(old.h3s, new.h3s),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_told_pipe(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp,
        s1.failed_lh);
    lemma_told_conn(s1.h3s, s2.h3s);
    lemma_told_trans(old.h3s, s1.h3s, s2.h3s);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_told_pipe(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp,
            s2b.failed_lh);
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, feed_max(d), ok, w, wb);
        lemma_told_conn(s2b.h3s, s3.h3s);
        lemma_told_trans(s2.h3s, s2b.h3s, s3.h3s);
        lemma_told_trans(old.h3s, s2.h3s, s3.h3s);
    }
    lemma_told_aead(s3, s3c, now);
    lemma_told_trans(old.h3s, s3.h3s, s3c.h3s);
    lemma_told_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
    lemma_told_trans(old.h3s, s3c.h3s, new.h3s);
}

/// `transmit`.
proof fn lemma_told_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        h3s_told_kept(old.h3s, new.h3s),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    lemma_told_aead(i, m, now);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<quic::datagram::SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    lemma_told_conn(m.h3s, new.h3s);
    lemma_told_trans(old.h3s, m.h3s, new.h3s);
}

/// It moves the connection alone: HTTP/3, what waits to be written and the requests held stay.
pub proof fn lemma_transmit_rests(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        new.h3s == (SpecH3Server { conn: new.h3s.conn, ..old.h3s }),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    crate::qsg::kp::lemma_aead_close_kept(i, m, now);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<quic::datagram::SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
}

/// `on_timeout` and `on_reset_candidate`: the connection's step, then h3's pump.
proof fn lemma_told_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        h3s_told_kept(old.h3s, new.h3s),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    lemma_told_conn(old.h3s, m);
    lemma_told_pump(m, new.h3s, Seq::empty(), ev);
    lemma_told_trans(old.h3s, m, new.h3s);
}

proof fn lemma_told_reset(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, tail, now, new, ev),
    ensures
        h3s_told_kept(old.h3s, new.h3s),
{
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    lemma_told_conn(old.h3s, m);
    lemma_told_pump(m, new.h3s, Seq::empty(), ev);
    lemma_told_trans(old.h3s, m, new.h3s);
}

/// `pump_backlog`'s steps from `v0` (`lemma_quiet_backlog`).
#[verifier::spinoff_prover]
pub proof fn lemma_told_pumped(v0: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer, v4: SpecQuicServer, now: u64,
    r: SpecRand, ev: Seq<AppEvent>)
    requires
        h3s_told_kept(v0.h3s, v1.h3s),
        pump_feed(v1, v2, now, r),
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
    ensures
        h3s_told_kept(v0.h3s, v4.h3s),
{
    assert(h3s_told_kept(v1.h3s, v2.h3s)) by {
        reveal(pump_feed);
        lemma_once_same(v1.h3s, v2.h3s);
    }
    assert(h3s_told_kept(v2.h3s, v3.h3s)) by {
        reveal(pump_refeed);
        lemma_once_same(v2.h3s, v2.h3s);
        if !(v3 == (SpecQuicServer { stash: v3.stash, ..v2 })) {
            let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
                pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
            lemma_told_pipe(v2.h3s, v2.keys, v2.kp, v2.failed_lh, qs_nn(v2), d, p, now, r.refeed, s2b.h3s, s2b.kp,
                s2b.failed_lh);
            lemma_told_conn(s2b.h3s, s3.h3s);
            lemma_told_aead(s3, v3, now);
            lemma_told_trans(v2.h3s, s2b.h3s, s3.h3s);
            lemma_told_trans(v2.h3s, s3.h3s, v3.h3s);
        }
    }
    lemma_told_settle(v3, v4, Seq::empty(), ev);
    lemma_told_trans(v0.h3s, v1.h3s, v2.h3s);
    lemma_told_trans(v0.h3s, v2.h3s, v3.h3s);
    lemma_told_trans(v0.h3s, v3.h3s, v4.h3s);
}

/// `pump_backlog`: only an Open connection can be Open after it.
proof fn lemma_told_backlog(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
    ensures
        h3s_told_kept(old.h3s, new.h3s),
{
    reveal(pump_step);
}

/// Every relation of a live connection keeps `qs_told` and what h3 told (`h3s_told_kept`), and none reopens a connection.
pub proof fn lemma_told(old: SpecQuicServer, new: SpecQuicServer)
    ensures
        forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, now, r, new, ev) ==> qs_told_kept(old, new) && h3s_told_kept(old.h3s, new.h3s),
        forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger]
            timeout_step(old, now, rand, new, ev) ==> qs_told_kept(old, new) && h3s_told_kept(old.h3s, new.h3s),
        forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
            pump_step(old, now, r, new, ev, p) ==> qs_told_kept(old, new) && h3s_told_kept(old.h3s, new.h3s),
        forall|tail: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger]
            qs_reset_step(old, tail, now, new, ev) ==> qs_told_kept(old, new) && h3s_told_kept(old.h3s, new.h3s),
        forall|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger]
            transmit_step(old, now, new, p, o) ==> qs_told_kept(old, new) && h3s_told_kept(old.h3s, new.h3s),
        forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) ==> qs_told_kept(old, new) && h3s_told_kept(old.h3s, new.h3s),
        qs_retire_step(old, new) ==> qs_told_kept(old, new) && h3s_told_kept(old.h3s, new.h3s),
        crate::api::qs_count_step(old, new) ==> qs_told_kept(old, new) && h3s_told_kept(old.h3s, new.h3s),
        forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x) ==> qs_told_kept(old, new) && h3s_told_kept(old.h3s, new.h3s),
        forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
            send_body_step(old, id, data, fin, new, e, x) ==> qs_told_kept(old, new) && h3s_told_kept(old.h3s, new.h3s),
        forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) ==> qs_told_kept(old, new) && h3s_told_kept(old.h3s, new.h3s),
        forall|t: u64| #[trigger] qs_end_step(old, new, t) ==> qs_told_kept(old, new) && h3s_told_kept(old.h3s, new.h3s),
{
    if h3s_conn_only(old.h3s, new.h3s) {
        lemma_once_same(old.h3s, new.h3s);
    }
    assert forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
        receive_step(old, d, path, now, r, new, ev) implies qs_told_kept(old, new)
        && h3s_told_kept(old.h3s, new.h3s) by {
        lemma_told_receive(old, d, path, now, r, new, ev);
        lemma_told_of(old, new);
    }
    assert forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger]
        timeout_step(old, now, rand, new, ev) implies qs_told_kept(old, new)
        && h3s_told_kept(old.h3s, new.h3s) by {
        lemma_told_timeout(old, now, rand, new, ev);
        lemma_told_of(old, new);
    }
    assert forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
        pump_step(old, now, r, new, ev, p) implies qs_told_kept(old, new)
        && h3s_told_kept(old.h3s, new.h3s) by {
        lemma_told_backlog(old, now, r, new, ev, p);
        lemma_told_of(old, new);
    }
    assert forall|tail: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger]
        qs_reset_step(old, tail, now, new, ev) implies qs_told_kept(old, new)
        && h3s_told_kept(old.h3s, new.h3s) by {
        lemma_told_reset(old, tail, now, new, ev);
        lemma_told_of(old, new);
    }
    assert forall|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger]
        transmit_step(old, now, new, p, o) implies qs_told_kept(old, new)
        && h3s_told_kept(old.h3s, new.h3s) by {
        lemma_told_transmit(old, now, new, p, o);
        lemma_told_of(old, new);
    }
    assert forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) implies qs_told_kept(old, new)
        && h3s_told_kept(old.h3s, new.h3s) by {
        quic::api_spec::conn_vocab::trans::lemma_keeps_later_live_drained(new.h3s.conn, old.h3s.conn);
        lemma_told_conn(old.h3s, new.h3s);
        lemma_told_of(old, new);
    }
    assert forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) implies qs_told_kept(old, new)
        && h3s_told_kept(old.h3s, new.h3s) by {
        reveal(respond_step);
        reveal(h3s_step_send_response);
        if new.h3s.conn.v_phase_spec() is Open {
            assert forall|y: u64| #[trigger] new.h3s.h3.v_req_answerable(y) implies old.h3s.h3.v_req_answerable(y) by {
                if y != id {
                    assert(new.h3s.h3.v_req_state(y) == old.h3s.h3.v_req_state(y));
                }
            }
        }
        lemma_once_same(old.h3s, new.h3s);
        lemma_told_of(old, new);
    }
    assert forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
        send_body_step(old, id, data, fin, new, e, x) implies qs_told_kept(old, new)
        && h3s_told_kept(old.h3s, new.h3s) by {
        reveal(send_body_step);
        reveal(h3s_step_send_body);
        lemma_told_of(old, new);
    }
    assert forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) implies qs_told_kept(old, new)
        && h3s_told_kept(old.h3s, new.h3s) by {
        reveal(h3s_step_shutdown);
        assert forall|y: u64| #[trigger] new.h3s.h3.v_req_answerable(y) implies old.h3s.h3.v_req_answerable(y) by {
            assert(new.h3s.h3.v_req_state(y) == old.h3s.h3.v_req_state(y));
        }
        lemma_once_same(old.h3s, new.h3s);
        lemma_told_of(old, new);
    }
}

} // verus!
