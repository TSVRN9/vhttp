//! RFC 9002 and RFC 9000 §8 across the server's calls (master clauses B6 to B8, B10): each call but `transmit` goes on with
//! the histories of loss recovery and of the paths and sends nothing (`conn_on`), and `transmit` is that, then one poll of
//! the connection. So over a run the history is one history, its packets sent those of the datagrams returned.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::api_spec::qs_ensures::*;
#[allow(unused_imports)]
use crate::api_spec::qs_kp::*;
#[allow(unused_imports)]
use crate::api_spec::qs_step::*;
#[allow(unused_imports)]
use crate::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
#[cfg(verus_keep_ghost)]
use h3::message::SpecResponse;
#[allow(unused_imports)]
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::api::conn::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_on::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec;
#[allow(unused_imports)]
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::*;
#[allow(unused_imports)]
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::sents;
#[cfg(verus_keep_ghost)]
use quic::api_spec::acks::owes_probe;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::unfired;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::sent_more;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pinged::probes_paid;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::rec_at::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::accept_datagram_step;
#[cfg(verus_keep_ghost)]
use quic::conn::conn_accept_ld;
#[allow(unused_imports)]
use quic::datagram::{PathId, SpecOutDatagram};
#[allow(unused_imports)]
use quic::h3_server_api::SendError;
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[allow(unused_imports)]
use quic::route::CidUpdate;
#[allow(unused_imports)]
use quic::tp::TransportParams;
#[allow(unused_imports)]
use tls::flight::Level;

verus! {

/// The histories go on from `a` to `b`, and nothing is sent.
pub open spec fn recs_on(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    conn_on(a.h3s.conn, b.h3s.conn)
}

/// `settle`: h3's pump, then at most `crypto_drop` on a connection not open.
proof fn lemma_recs_settle(o: SpecQuicServer, n: SpecQuicServer, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        qs_ensures_settle(o, n, a0, a1),
    ensures
        timed_to(o.h3s.conn, n.h3s.conn, 0),
        recs_on(o, n),
{
    reveal(h3s_step_pump);
    let m = choose|m: SpecH3Server| #[trigger] h3s_step_pump(o.h3s, m, a0, a1) && quic::h3_server_api::h3s_start_ok(o.h3s, m)
        && (n.h3s == m || !(m.conn.v_phase_spec() is Open) && conn_step_crypto_drop(m.conn, n.h3s.conn) && h3s_conn_only(m, n.h3s));
    lemma_on_kept(o.h3s.conn, m.conn);
    if n.h3s != m {
        lemma_on_kept(m.conn, n.h3s.conn);
        lemma_on_trans(o.h3s.conn, m.conn, n.h3s.conn);
    }
}

/// AEAD_LIMIT_REACHED's check: nothing, or a close.
proof fn lemma_recs_aead(o: SpecQuicServer, n: SpecQuicServer, now: u64)
    requires
        qs_aead_close(o, n, now),
    ensures
        timed_to(o.h3s.conn, n.h3s.conn, 0),
        recs_on(o, n),
{
    if n == o {
        lemma_on_refl(o.h3s.conn);
    } else {
        lemma_on_kept(o.h3s.conn, n.h3s.conn);
    }
}

proof fn lemma_recs_refeed(o: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, n: SpecQuicServer)
    requires
        o.h3s.conn.rs is Some,
        h3s_step_refeed_kp(o.h3s, o.keys, o.kp, o.failed_lh, qs_nn(o), d, path, now, rand, n.h3s, n.kp, n.failed_lh),
    ensures
        timed_to(o.h3s.conn, n.h3s.conn, now),
        recs_on(o, n),
{
    reveal(h3s_step_refeed_kp);
    let (c0, c1) = (o.h3s.conn, n.h3s.conn);
    let rx = rx_of_kp(c0, seq![None, None, o.keys[2]], o.kp, o.failed_lh, qs_nn(o), d, now).0;
    if c1 == c0 {
        lemma_on_refl(c0);
    } else {
        lemma_on_datagram(c0, c1, path, 0, rx.packets, rx.error, now, rand);
        lemma_timed_datagram(c0, c1, path, 0, rx.packets, rx.error, now, rand);
    }
}

/// The feed after the refeed (split from `lemma_recs_receive` for the rlimit).
proof fn lemma_recs_feed(o: SpecQuicServer, n: SpecQuicServer, now: u64, r: SpecRand, max: nat)
    requires
        exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(o, n, Level::OneRtt, now, r, true, max, ok, w, wb),
    ensures
        timed_to(o.h3s.conn, n.h3s.conn, 0),
        recs_on(o, n),
{
    let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
        qs_ensures_feed(o, n, Level::OneRtt, now, r, true, max, ok, w, wb);
}

/// One step, then another.
proof fn lemma_recs_then(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer, t: u64, u: u64)
    requires
        recs_on(a, b) && timed_to(a.h3s.conn, b.h3s.conn, t),
        recs_on(b, c) && timed_to(b.h3s.conn, c.h3s.conn, u),
        u <= t,
    ensures
        recs_on(a, c) && timed_to(a.h3s.conn, c.h3s.conn, t),
{
    lemma_on_trans(a.h3s.conn, b.h3s.conn, c.h3s.conn);
}

/// The pipeline, and TLS's step on what it took (split from `lemma_recs_receive`, as the next two are).
#[verifier::spinoff_prover]
proof fn lemma_recs_piped(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        old.h3s.conn.rs is Some,
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        recs_on(old, s2) && timed_to(old.h3s.conn, s2.h3s.conn, now),
{
    let (c0, c1) = (old.h3s.conn, s1.h3s.conn);
    assert(conn_on(c0, c1) && timed_to(c0, c1, now)) by {
        reveal(h3s_step_receive_kp);
        let rx = rx_of_kp(c0, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now).0;
        lemma_on_pipe(c0, rx, d, path, now, r.conn, c1);
        lemma_timed_pipe(c0, rx, d, path, now, r.conn, c1);
    }
    lemma_recs_then(old, s1, s2, now, 0);
}

/// The refeed, if TLS completed on this datagram.
#[verifier::spinoff_prover]
proof fn lemma_recs_refed(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        s2.h3s.conn.rs is Some,
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        recs_on(s2, s3) && timed_to(s2.h3s.conn, s3.h3s.conn, now),
{
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_recs_refeed(s2, d, path, now, r.refeed, s2b);
        lemma_recs_feed(s2b, s3, now, r, feed_max(d));
        lemma_recs_then(s2, s2b, s3, now, 0);
    } else {
        lemma_on_refl(s2.h3s.conn);
    }
}

/// The AEAD limit's check and what settles.
proof fn lemma_recs_closed(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        old.h3s.conn.rs is Some,
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        recs_on(s3, new) && timed_to(s3.h3s.conn, new.h3s.conn, 0),
{
    lemma_recs_aead(s3, s3c, now);
    lemma_recs_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
    lemma_recs_then(s3, s3c, new, 0, 0);
}

#[verifier::spinoff_prover]
pub proof fn lemma_recs_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        old.h3s.conn.rs is Some,
        receive_step(old, d, path, now, r, new, ev),
    ensures
        timed_to(old.h3s.conn, new.h3s.conn, now),
        recs_on(old, new),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_recs_piped(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_on_some(old.h3s.conn, s2.h3s.conn);
    lemma_recs_refed(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_recs_closed(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_recs_then(old, s2, s3, now, now);
    lemma_recs_then(old, s3, new, now, 0);
}

/// `transmit`: the histories go on to some `m` with nothing sent, then the connection is polled once, for datagram `dg`.
pub open spec fn recs_polled(old: SpecQuicServer, m: SpecConn, new: SpecQuicServer, now: u64, dg: Option<SpecOutDatagram>) -> bool {
    conn_on(old.h3s.conn, m) && conn_step_poll_transmit(m, new.h3s.conn, now, dg)
}

pub proof fn lemma_recs_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>) -> (r: (SpecConn,
    Option<SpecOutDatagram>))
    requires
        transmit_step(old, now, new, p, out),
    ensures
        recs_polled(old, r.0, new, now, r.1),
        timed_to(old.h3s.conn, r.0, 0),
        p is Some <==> r.1 is Some,
        r.1 matches Some(x) ==> p == Some(x.path),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, out);
    lemma_recs_aead(i, m, now);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    (m.h3s.conn, dg)
}

pub proof fn lemma_recs_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        timed_to(old.h3s.conn, new.h3s.conn, now),
        recs_on(old, new),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand) && h3s_conn_only(old.h3s, m)
        && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
    lemma_on_timeout(old.h3s.conn, m.conn, now, rand);
    lemma_timed_timeout(old.h3s.conn, m.conn, now, rand);
    lemma_on_kept(m.conn, new.h3s.conn);
    lemma_on_trans(old.h3s.conn, m.conn, new.h3s.conn);
}

/// The stash's refeed in a pump.
#[verifier::spinoff_prover]
proof fn lemma_recs_stash(v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand)
    requires
        v2.h3s.conn.rs is Some,
        pump_refeed(v2, v3, now, r),
    ensures
        timed_to(v2.h3s.conn, v3.h3s.conn, now),
        recs_on(v2, v3),
{
    reveal(pump_refeed);
    if v3 == (SpecQuicServer { stash: v3.stash, ..v2 }) {
        lemma_on_refl(v2.h3s.conn);
    } else {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        lemma_recs_refeed(v2, d, p, now, r.refeed, s2b);
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, d.len(), ok, w, wb);
        lemma_recs_aead(s3, v3, now);
        lemma_on_trans(v2.h3s.conn, s2b.h3s.conn, s3.h3s.conn);
        lemma_on_trans(v2.h3s.conn, s3.h3s.conn, v3.h3s.conn);
    }
}

/// A pump's steps (`pump_step`'s clause).
#[verifier::spinoff_prover]
pub proof fn lemma_pump_recs(v0: SpecQuicServer, va: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer,
    v4: SpecQuicServer, drained: bool, now: u64, r: SpecRand, ev: Seq<AppEvent>)
    requires
        v0.h3s.conn.rs is Some,
        super::pump::drain_post(v0, va, drained),
        super::pump::step_post(va, v1),
        v1.h3s.conn.now == quic::api_spec::ld_run::clamped(now, v0.h3s.conn.now),
        pump_feed(v1, v2, now, r),
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
    ensures
        timed_to(v0.h3s.conn, v4.h3s.conn, now),
        recs_on(v0, v4),
{
    let (c0, c1, c2) = (v0.h3s.conn, v1.h3s.conn, v2.h3s.conn);
    assert(conn_on(c0, c1) && timed_to(c0, c1, now)) by {
        reveal(super::pump::drain_post);
        reveal(super::pump::step_post);
        lemma_on_backlog(c0, c1);
    }
    assert(conn_on(c1, c2) && timed_to(c1, c2, 0)) by {
        reveal(pump_feed);
        lemma_on_refl(c1);
    }
    lemma_on_trans(c0, c1, c2);
    lemma_on_some(c0, c2);
    lemma_recs_stash(v2, v3, now, r);
    lemma_recs_settle(v3, v4, Seq::empty(), ev);
    lemma_on_trans(c0, c2, v3.h3s.conn);
    lemma_on_trans(c0, v3.h3s.conn, v4.h3s.conn);
}

pub proof fn lemma_recs_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
    ensures
        timed_to(old.h3s.conn, new.h3s.conn, now),
        recs_on(old, new),
{
    reveal(pump_step);
}

pub proof fn lemma_recs_reset(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, tail, now, new, ev),
    ensures
        timed_to(old.h3s.conn, new.h3s.conn, now),
        recs_on(old, new),
{
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
    lemma_on_kept(old.h3s.conn, m.conn);
    lemma_timed_reset(old.h3s.conn, m.conn, tail, now);
    lemma_on_kept(m.conn, new.h3s.conn);
    lemma_on_trans(old.h3s.conn, m.conn, new.h3s.conn);
}

/// The shell's own calls (`poll_cid_updates`, `retire`, `send_response`, `send_body`; a stopping server's `goaway`, `end`).
pub proof fn lemma_recs_shell(old: SpecQuicServer, new: SpecQuicServer, out: Seq<CidUpdate>, id: u64, resp: SpecResponse, data: Seq<u8>,
    fin: bool, ev: Seq<AppEvent>, rr: Result<(), SendError>, rb: Result<usize, SendError>, now: u64)
    ensures
        qs_poll_cids_step(old, new, out) ==> recs_on(old, new),
        qs_retire_step(old, new) ==> recs_on(old, new),
        respond_step(old, id, resp, fin, new, ev, rr) ==> recs_on(old, new),
        send_body_step(old, id, data, fin, new, ev, rb) ==> recs_on(old, new),
        qs_goaway_step(old, new, ev) ==> recs_on(old, new),
        qs_end_step(old, new, now) ==> recs_on(old, new),
        qs_poll_cids_step(old, new, out) || qs_retire_step(old, new) || respond_step(old, id, resp, fin, new, ev, rr) || send_body_step(
            old,
            id,
            data,
            fin,
            new,
            ev,
            rb,
        ) || qs_goaway_step(old, new, ev) || qs_end_step(old, new, now) ==> timed_to(old.h3s.conn, new.h3s.conn, 0),
{
    reveal(respond_step);
    reveal(send_body_step);
    reveal(h3s_step_send_response);
    reveal(h3s_step_send_body);
    reveal(h3s_step_shutdown);
    if qs_poll_cids_step(old, new, out) || qs_end_step(old, new, now) {
        lemma_on_kept(old.h3s.conn, new.h3s.conn);
    }
    if qs_retire_step(old, new) {
        assert(timed_to(old.h3s.conn, new.h3s.conn, 0));
    }
    if qs_poll_cids_step(old, new, out) {
        lemma_unfold_v_phase_spec(old.h3s.conn);
        lemma_unfold_v_phase_spec(new.h3s.conn);
        assert(timed_to(old.h3s.conn, new.h3s.conn, 0));
    }
    if qs_end_step(old, new, now) {
        assert(timed_to(old.h3s.conn, new.h3s.conn, 0));
    }
    if qs_goaway_step(old, new, ev) {
        assert(timed_to(old.h3s.conn, new.h3s.conn, 0));
    }
    if send_body_step(old, id, data, fin, new, ev, rb) {
        assert(timed_to(old.h3s.conn, new.h3s.conn, 0));
    }
    if respond_step(old, id, resp, fin, new, ev, rr) {
        assert(timed_to(old.h3s.conn, new.h3s.conn, 0));
    }
}

/// `accept`: the histories go on from the accepted connection's, whose recovery took no step yet (`conn_accept_ld`).
#[verifier::spinoff_prover]
pub proof fn lemma_recs_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    -> (c0: SpecConn)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        conn_accept_ld(Some(c0), path, now),
        conn_on(c0, q.h3s.conn),
        timed_to(c0, q.h3s.conn, now),
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    let c0 = lemma_recs_first(d, path, now, r.conn, tp, k, c);
    lemma_recs_settle(s2, q, Seq::empty(), ev);
    lemma_on_trans(c0, c, s2.h3s.conn);
    lemma_on_trans(c0, s2.h3s.conn, q.h3s.conn);
    c0
}

proof fn lemma_recs_first(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, k: Seq<Option<SpecKeyPair>>, c: SpecConn)
    -> (c0: SpecConn)
    requires
        accept_datagram_step(d, path, now, rand, tp, k, Some(c)),
    ensures
        conn_accept_ld(Some(c0), path, now),
        conn_on(c0, c),
        timed_to(c0, c, now),
{
    reveal(accept_datagram_step);
    let c0 = choose|c0: SpecConn| #[trigger] quic::api_spec::pipe_step::accept_mid(d, path, now, rand, tp, k, c0, c);
    let rx = quic::protect::rfc_open_datagram(d, quic::pipeline::rx_keys(k, false), seq![None, None, None]);
    lemma_on_datagram(c0, c, path, d.len() as usize, rx.packets, rx.error, now, rand);
    lemma_timed_datagram(c0, c, path, d.len() as usize, rx.packets, rx.error, now, rand);
    c0
}

/// From `a` to `b` by one call at `t` that is no `transmit`: a connection still open was open, and loss recovery sent nothing.
pub open spec fn rec_on(a: SpecQuicServer, b: SpecQuicServer, t: u64) -> bool {
    b.h3s.conn.v_phase_spec() is Open ==> recs_on(a, b) && timed_to(a.h3s.conn, b.h3s.conn, t)
}

pub proof fn lemma_rec_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        old.h3s.conn.v_phase_spec() is Open ==> old.h3s.conn.rs is Some,
        receive_step(old, d, path, now, r, new, ev),
    ensures
        rec_on(old, new, now),
{
    if old.h3s.conn.v_phase_spec() is Open {
        lemma_recs_receive(old, d, path, now, r, new, ev);
    } else {
        crate::closing::lemma_close_kept(old, new);
    }
}

/// The last datagram connection `q` sent.
pub open spec fn last_dgram(q: SpecQuicServer) -> SpecOutDatagram {
    q.h3s.conn.v_out_log().last()
}

/// One `transmit` at `now`: the packets in flight of the datagram it returns were sent then, on its path, and nothing else
/// was; once the connection is not open, the datagram is a close.
pub proof fn lemma_rec_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
        old.h3s.conn.v_phase_spec() is Open ==> rec_at(old.h3s.conn, now),
    ensures
        new.h3s.conn.v_phase_spec() is Open ==> old.h3s.conn.v_phase_spec() is Open && rec_at(new.h3s.conn, now),
        new.h3s.conn.v_phase_spec() is Open ==> new.h3s.conn.ld.grew(old.h3s.conn.ld),
        p matches Some(q) ==> (quic::conn::only_close(last_dgram(new)) && !(new.h3s.conn.v_phase_spec() is Open)) || (
        old.h3s.conn.v_phase_spec() is Open && rec_at(new.h3s.conn, now) && sent_more(
            sents(old.h3s.conn.ld.steps),
            sents(new.h3s.conn.ld.steps),
            last_dgram(new).packets,
            path_slot(q),
            now,
        ) && new.h3s.conn.ld.grew(old.h3s.conn.ld)),
        p is None && new.h3s.conn.v_phase_spec() is Open ==> sents(new.h3s.conn.ld.steps) == sents(old.h3s.conn.ld.steps),
{
    hide(conn_step_poll_transmit);
    crate::closing::lemma_close_kept(old, new);
    let (m, dg) = lemma_recs_transmit(old, now, new, p, out);
    let c = new.h3s.conn;
    lemma_polled_last(m, c, now, dg);
    if m.v_phase_spec() is Open {
        lemma_at_on(old.h3s.conn, m, now);
        if dg is Some || c.v_phase_spec() is Open {
            lemma_at_poll(m, c, now, dg);
            lemma_on_grew(old.h3s.conn, m);
            quic::api_spec::ld_run::lemma_grew_trans(old.h3s.conn.ld, m.ld, c.ld);
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.1
//# In
//# that case, an endpoint MUST NOT send an ack-eliciting frame in all
//# packets that would otherwise be non-ack-eliciting, to avoid an
//# infinite feedback loop of acknowledgments.
/// One `transmit`: each PING of the datagram it returns is a probe owed when it began, by a connection open then, and what a connection still
/// open owes after it, it owed before, and no probe of a space of which the datagram has an ack-eliciting packet that does more than validate a path.
pub proof fn lemma_ping_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
        old.h3s.conn.v_phase_spec() is Open ==> rec_at(old.h3s.conn, now),
    ensures
        ({
            let (a, b, ps) = (old.h3s.conn, new.h3s.conn, last_dgram(new).packets);
            &&& p is Some ==> forall|i: int, j: int|
                0 <= i < ps.len() && 0 <= j < ps[i].frames.len() && #[trigger] ps[i].frames[j] is Ping ==> a.v_phase_spec() is Open && owes_probe(a.ld, ps[i].kind)
            &&& b.v_phase_spec() is Open ==> {
                &&& a.v_phase_spec() is Open && b.ld.grew(a.ld) && unfired(b.ld, a.ld.steps.len() as int)
                &&& forall|k: PacketKind| #[trigger] owes_probe(b.ld, k) ==> owes_probe(a.ld, k)
                &&& p is Some ==> probes_paid(b.ld, ps)
            }
        }),
{
    hide(conn_step_poll_transmit);
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, out);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    let (a, b) = (m.h3s.conn, new.h3s.conn);
    assert(a.v_phase_spec() is Open ==> a == old.h3s.conn);
    lemma_polled_last(a, b, now, dg);
    quic::api_spec::pinged::lemma_poll_pings(a, b, now, dg);
}

/// A call that sends nothing leaves the history's steps, and sends none.
pub proof fn lemma_on_grew(a: SpecConn, b: SpecConn)
    requires
        conn_on(a, b),
    ensures
        b.ld.grew(a.ld),
        sents(b.ld.steps) == sents(a.ld.steps),
{
    reveal(conn_on);
    quic::api_spec::ld_run::lemma_quiet_sents(a.ld, b.ld);
    reveal(quic::api_spec::ld_run::ld_quiet);
}

/// What a poll that gave a datagram logged, and what it is from a connection not open.
pub proof fn lemma_polled_last(m: SpecConn, c: SpecConn, now: u64, dg: Option<SpecOutDatagram>)
    requires
        conn_step_poll_transmit(m, c, now, dg),
    ensures
        !(m.v_phase_spec() is Open) ==> !(c.v_phase_spec() is Open),
        dg matches Some(d) ==> c.v_out_log().last() == d && (m.v_phase_spec() is Open || quic::conn::only_close(d)),
{
}

} // verus!
