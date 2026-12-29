//! A handshake once complete stays so: every `QuicServerApi` step from `a` to `b` keeps `live_kept(a, b)`. The shell
//! bounds the handshakes in progress over its run with it (`shell::share`).
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use h3::message::SpecResponse;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api::conn::conn_step_crypto_drop;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_step::{conn_step_on_reset_candidate, conn_step_on_timeout};
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::pipe_step::pass_cx;
#[cfg(verus_keep_ghost)]  // proof fns: erased in a plain build
use quic::api_spec::passes::{lemma_pass_moved, lemma_passes_moved};
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::h3_server_api::h3s_start_ok;
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::CidUpdate;

verus! {

/// Complete in `a` is complete in `b`.
pub open spec fn live_kept(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    a.v_conn_spec().v_live(PacketKind::OneRtt) ==> b.v_conn_spec().v_live(PacketKind::OneRtt)
}

/// `live_kept` of the connections, on the field the frames name.
spec fn latched(o: SpecConn, n: SpecConn) -> bool {
    o.live.complete ==> n.live.complete
}

/// `latched` is `live_kept`.
proof fn lemma_latched(o: SpecConn, n: SpecConn)
    ensures
        latched(o, n) == (o.v_live(PacketKind::OneRtt) ==> n.v_live(PacketKind::OneRtt)),
{
    lemma_unfold_v_live(o, PacketKind::OneRtt);
    lemma_unfold_v_live(n, PacketKind::OneRtt);
}

/// A step that keeps the CRYPTO state keeps the completion.
proof fn lemma_latched_kept(o: SpecConn, n: SpecConn)
    requires
        n.v_crypto_kept(o),
    ensures
        latched(o, n),
{
    lemma_unfold_v_crypto_kept(n, o);
    lemma_unfold_v_crypto_kept_g(n, o, 0);
    lemma_unfold_v_crypto_kept_bg(n, o, None, 0);
    lemma_unfold_v_crypto_recv_kept(n, o, None, 0);
}

/// h3's pump, then `crypto_drop`.
pub proof fn lemma_live_settle(o: SpecQuicServer, n: SpecQuicServer, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        qs_ensures_settle(o, n, a0, a1),
    ensures
        live_kept(o, n),
{
    let m = choose|m: SpecH3Server| #[trigger] h3s_step_pump(o.h3s, m, a0, a1) && h3s_start_ok(o.h3s, m) && (n.h3s == m
        || !(m.conn.v_phase_spec() is Open) && conn_step_crypto_drop(m.conn, n.h3s.conn) && h3s_conn_only(m, n.h3s));
    lemma_live_pump_h3(o.h3s, m, a0, a1);
    lemma_latched(o.h3s.conn, n.h3s.conn);
}

proof fn lemma_live_pump_h3(o: SpecH3Server, n: SpecH3Server, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        h3s_step_pump(o, n, a0, a1),
    ensures
        latched(o.conn, n.conn),
{
    reveal(h3s_step_pump);
    lemma_latched(o.conn, n.conn);
}

/// `receive`: the pipeline, TLS's step, the refeed and its feed, AEAD_LIMIT_REACHED's close, `settle`.
#[verifier::spinoff_prover]
pub proof fn lemma_live_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand,
    new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        live_kept(old, new),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    assert(latched(old.h3s.conn, s1.h3s.conn)) by {
        let c0 = old.h3s.conn;
        let x = rx_of_kp(c0, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now);
        let w = pass_cx(c0, old.keys, qs_nn(old), d, path, now, r.conn);
        let (m, c1) = crate::closing::lemma_pipe_states(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s,
            s1.kp, s1.failed_lh);
        lemma_pass_moved(c0, m, path, d.len() as usize, x.0.packets, x.0.error, now, r.conn, true);
        lemma_passes_moved(c0, w, m, x.0.end, x.1, x.2, c1, s1.kp, s1.failed_lh);
    }
    lemma_latched(old.h3s.conn, s1.h3s.conn);
    // TLS's step (`v_fed_kept`); a refeed runs only where `old` was not complete
    crate::qsg::kp::lemma_aead_close_kept(s3, s3c, now);
    let s4 = SpecQuicServer { stash: new.stash, ..s3c };
    lemma_live_settle(s4, new, Seq::empty(), ev);
}

pub proof fn lemma_live_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        live_kept(old, new),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    lemma_latched_kept(old.h3s.conn, new.h3s.conn);
    lemma_latched(old.h3s.conn, new.h3s.conn);
}

pub proof fn lemma_live_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    p: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, p),
    ensures
        live_kept(old, new),
{
    reveal(pump_step);
}

pub proof fn lemma_live_reset(old: SpecQuicServer, d: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, d, now, new, ev),
    ensures
        live_kept(old, new),
{
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, d, now)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    lemma_live_pump_h3(m, new.h3s, Seq::empty(), ev);
    lemma_latched(old.h3s.conn, new.h3s.conn);
}

pub proof fn lemma_live_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        live_kept(old, new),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    crate::qsg::kp::lemma_aead_close_kept(i, m, now);
    reveal(qs_tx_kp);
    reveal(h3s_step_transmit);
    lemma_latched(m.h3s.conn, new.h3s.conn);
}

pub proof fn lemma_live_retire(old: SpecQuicServer, new: SpecQuicServer)
    requires
        qs_retire_step(old, new),
    ensures
        live_kept(old, new),
{
}

pub proof fn lemma_live_poll(old: SpecQuicServer, new: SpecQuicServer, out: Seq<CidUpdate>)
    requires
        qs_poll_cids_step(old, new, out),
    ensures
        live_kept(old, new),
{
    lemma_latched(old.h3s.conn, new.h3s.conn);
}

pub proof fn lemma_live_respond(old: SpecQuicServer, id: u64, resp: SpecResponse, fin: bool, new: SpecQuicServer,
    ev: Seq<AppEvent>, r: Result<(), SendError>)
    requires
        respond_step(old, id, resp, fin, new, ev, r),
    ensures
        live_kept(old, new),
{
    reveal(respond_step);
    reveal(h3s_step_send_response);
    lemma_latched_kept(old.h3s.conn, new.h3s.conn);
    lemma_latched(old.h3s.conn, new.h3s.conn);
}

pub proof fn lemma_live_body(old: SpecQuicServer, id: u64, data: Seq<u8>, fin: bool, new: SpecQuicServer,
    ev: Seq<AppEvent>, r: Result<usize, SendError>)
    requires
        send_body_step(old, id, data, fin, new, ev, r),
    ensures
        live_kept(old, new),
{
    reveal(send_body_step);
    reveal(h3s_step_send_body);
    lemma_latched_kept(old.h3s.conn, new.h3s.conn);
    lemma_latched(old.h3s.conn, new.h3s.conn);
}

pub proof fn lemma_live_goaway(old: SpecQuicServer, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_goaway_step(old, new, ev),
    ensures
        live_kept(old, new),
{
    reveal(h3s_step_shutdown);
    lemma_latched_kept(old.h3s.conn, new.h3s.conn);
    lemma_latched(old.h3s.conn, new.h3s.conn);
}

pub proof fn lemma_live_end(old: SpecQuicServer, new: SpecQuicServer, now: u64)
    requires
        qs_end_step(old, new, now),
    ensures
        live_kept(old, new),
{
    lemma_latched(old.h3s.conn, new.h3s.conn);
}

} // verus!
