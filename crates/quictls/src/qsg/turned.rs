//! No stream waits for ever behind the others, across the server's calls (docs/master-theorem.md, E6): what waits to be handed over to
//! HTTP/3 is no further from it after any call (`conn_turned`), and nearer after a pump (`conn_served`). A pump serves the head of the
//! queue before anything else, when HTTP/3 has all the events made so far (`rested::pumped`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
use crate::why_known::app_call;
use h3::message::SpecResponse;
use quic::api::conn::*;
use quic::api_spec::conn_rx::*;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_events_spec, lemma_unfold_v_phase_spec};
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::api_spec::p4d_pipe::*;
use quic::api_spec::pipe_step::pipe_mid;
use quic::datagram::{PathId, SpecOutDatagram};
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::CidUpdate;
use tls::flight::Level;
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::{lemma_passes_keep, open_next_kp, pass_at, passes, PassCx};
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::pass_cx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::lemma_pass_moved;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::SpecKeyPhase;

verus! {

proof fn lemma_turned_settle(o: SpecQuicServer, n: SpecQuicServer, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        qs_ensures_settle(o, n, a0, a1),
    ensures
        conn_turned(o.h3s.conn, n.h3s.conn),
{
    reveal(h3s_step_pump);
    let m = choose|m: SpecH3Server| #[trigger] h3s_step_pump(o.h3s, m, a0, a1) && quic::h3_server_api::h3s_start_ok(o.h3s, m)
        && (n.h3s == m || !(m.conn.v_phase_spec() is Open) && conn_step_crypto_drop(m.conn, n.h3s.conn) && h3s_conn_only(m, n.h3s));
    if n.h3s != m {
        reveal(conn_turned);
    }
}

proof fn lemma_turned_aead(o: SpecQuicServer, n: SpecQuicServer, now: u64)
    requires
        qs_aead_close(o, n, now) || qs_poll_close(o, n, now),
    ensures
        conn_turned(o.h3s.conn, n.h3s.conn),
{
    if n == o {
        lemma_turned_refl(o.h3s.conn);
    } else {
        lemma_turned_op(o.h3s.conn, n.h3s.conn);
    }
}

/// The passes over the packets behind the first in error turn no queue back.
proof fn lemma_turned_passes(o: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        conn_turned(o, m),
    ensures
        conn_turned(o, n),
{
    let inv = |x: SpecConn| conn_turned(o, x);
    assert forall|a: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, b: SpecConn| inv(a) && #[trigger] pass_at(w, a, z, k, g, b) implies inv(b) by {
        let r = open_next_kp(w, z, k, g);
        lemma_pass_moved(a, b, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
        lemma_turned_op(a, b);
        lemma_turned_trans(o, a, b);
    }
    lemma_passes_keep(w, m, off, kp, f, n, kp1, f1, inv);
}

proof fn lemma_turned_pass(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s1: SpecQuicServer)
    requires
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
    ensures
        conn_turned(old.h3s.conn, s1.h3s.conn),
{
    reveal(h3s_step_receive_kp);
    let c0 = old.h3s.conn;
    let x = rx_of_kp(c0, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now);
    let w = pass_cx(c0, old.keys, qs_nn(old), d, path, now, rand);
    let (m, c1) = choose|m: SpecConn, c1: SpecConn| #[trigger] pipe_mid(w, c0, x.0, x.1, x.2, m, c1, s1.h3s.conn, s1.kp, s1.failed_lh);
    lemma_turned_op(c0, m);
    lemma_turned_passes(c0, w, m, x.0.end, x.1, x.2, c1, s1.kp, s1.failed_lh);
    if x.0.reset_tail is Some {
        lemma_turned_op(c1, s1.h3s.conn);
    } else {
        lemma_turned_refl(c1);
    }
    lemma_turned_trans(c0, c1, s1.h3s.conn);
}

proof fn lemma_turned_refeed(o: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, n: SpecQuicServer)
    requires
        h3s_step_refeed_kp(o.h3s, o.keys, o.kp, o.failed_lh, qs_nn(o), d, path, now, rand, n.h3s, n.kp, n.failed_lh),
    ensures
        conn_turned(o.h3s.conn, n.h3s.conn),
{
    reveal(h3s_step_refeed_kp);
    if n.h3s.conn == o.h3s.conn {
        lemma_turned_refl(o.h3s.conn);
    } else {
        lemma_turned_op(o.h3s.conn, n.h3s.conn);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_turned_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        conn_turned(old.h3s.conn, new.h3s.conn),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    let (c0, c2) = (old.h3s.conn, s2.h3s.conn);
    lemma_turned_pass(old, d, path, now, r.conn, s1);
    lemma_turned_trans(c0, s1.h3s.conn, c2);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_turned_refeed(s2, d, path, now, r.refeed, s2b);
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, feed_max(d), ok, w, wb);
        lemma_turned_trans(c0, c2, s2b.h3s.conn);
        lemma_turned_trans(c0, s2b.h3s.conn, s3.h3s.conn);
    }
    lemma_turned_aead(s3, s3c, now);
    lemma_turned_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
    lemma_turned_trans(c0, s3.h3s.conn, s3c.h3s.conn);
    lemma_turned_trans(c0, s3c.h3s.conn, new.h3s.conn);
}

pub proof fn lemma_turned_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        conn_turned(old.h3s.conn, new.h3s.conn),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, out);
    lemma_turned_aead(i, m, now);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    lemma_turned_op(m.h3s.conn, new.h3s.conn);
    lemma_turned_trans(old.h3s.conn, m.h3s.conn, new.h3s.conn);
}

pub proof fn lemma_turned_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        conn_turned(old.h3s.conn, new.h3s.conn),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand) && h3s_conn_only(old.h3s, m)
        && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
    lemma_turned_op(old.h3s.conn, m.conn);
    lemma_turned_trans(old.h3s.conn, m.conn, new.h3s.conn);
}

pub proof fn lemma_turned_reset(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, tail, now, new, ev),
    ensures
        conn_turned(old.h3s.conn, new.h3s.conn),
{
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
    lemma_turned_op(old.h3s.conn, m.conn);
    lemma_turned_trans(old.h3s.conn, m.conn, new.h3s.conn);
}

/// The shell's own calls, and a stop's.
pub proof fn lemma_turned_app(old: SpecQuicServer, new: SpecQuicServer)
    requires
        app_call(old, new),
    ensures
        conn_turned(old.h3s.conn, new.h3s.conn),
{
    let (a, b) = (old.h3s.conn, new.h3s.conn);
    if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) {
        lemma_unfold_v_phase_spec(a);
        lemma_unfold_v_phase_spec(b);
        lemma_turned_same(a, b);
    } else if qs_retire_step(old, new) {
        if old.v_conn_spec().v_phase_spec() is Closed {
            reveal(conn_turned);
        } else {
            lemma_turned_refl(a);
        }
    } else if crate::api::qs_count_step(old, new) {
        lemma_turned_op(a, b);
    } else if exists|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev) {
        reveal(h3s_step_shutdown);
    } else if exists|now: u64| #[trigger] qs_end_step(old, new, now) {
        reveal(conn_turned);
    } else if exists|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) {
        reveal(respond_step);
        reveal(h3s_step_send_response);
    } else {
        reveal(send_body_step);
        reveal(h3s_step_send_body);
    }
}

/// A pump of an open connection, through its steps' states.
#[verifier::spinoff_prover]
proof fn lemma_served_mid(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, v1: SpecQuicServer,
    v2: SpecQuicServer, v3: SpecQuicServer)
    requires
        pump_mid(old, now, r, new, ev, v1, v2, v3),
        conn_inv(old.h3s.conn),
        old.h3s.conn.streams.events.len() == 0,
    ensures
        conn_served(old.h3s.conn, new.h3s.conn),
{
    let c0 = old.h3s.conn;
    quic::h3s_rest::lemma_handed(c0);
    lemma_served_op(c0, v1.h3s.conn);
    if v2 == v1 {
        lemma_turned_refl(v1.h3s.conn);
    } else {
        reveal(pump_feed);
    }
    lemma_turned_trans(c0, v1.h3s.conn, v2.h3s.conn);
    if v3 == (SpecQuicServer { stash: v3.stash, ..v2 }) {
        lemma_turned_refl(v2.h3s.conn);
    } else {
        reveal(pump_refeed);
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        lemma_turned_refeed(v2, d, p, now, r.refeed, s2b);
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, d.len(), ok, w, wb);
        lemma_turned_aead(s3, v3, now);
        lemma_turned_trans(v2.h3s.conn, s2b.h3s.conn, s3.h3s.conn);
        lemma_turned_trans(v2.h3s.conn, s3.h3s.conn, v3.h3s.conn);
    }
    lemma_turned_trans(c0, v2.h3s.conn, v3.h3s.conn);
    lemma_turned_settle(v3, new, Seq::empty(), ev);
    lemma_turned_trans(c0, v3.h3s.conn, new.h3s.conn);
}

/// `pump_backlog` brings all that waits to be read nearer.
#[verifier::spinoff_prover]
pub proof fn lemma_served_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
        conn_inv(old.h3s.conn),
        old.h3s.conn.streams.events.len() == 0,
    ensures
        conn_served(old.h3s.conn, new.h3s.conn),
{
    reveal(pump_step);
    if old.v_conn_spec().v_phase_spec() is Open {
        let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer| #[trigger]
            pump_mid(old, now, r, new, ev, v1, v2, v3);
        lemma_served_mid(old, now, r, new, ev, v1, v2, v3);
    } else {
        reveal(conn_served);
    }
}

} // verus!
