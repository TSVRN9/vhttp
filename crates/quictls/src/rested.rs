//! Between two calls nothing the client sent is left with the transport by mistake (docs/master-theorem.md, E2): while a connection is
//! open, HTTP/3 has every stream event the transport made, and it has started once the handshake completed (`pumped`). Every call of
//! `QuicServerApi` keeps it (`lemma_pumped_step`), and `accept` begins with it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api::*;
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
use crate::why_known::*;
use h3::message::SpecResponse;
use quic::api::conn::{conn_inv, conn_step_crypto_drop};
use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_ate::*;
use crate::api_spec::qs_link::lemma_ran_done;
use crate::api_spec::qs_taken::*;
use crate::api_spec::qs_tls::*;
use crate::api_spec::qs_undone::*;
use crate::api_spec::tls_broke::*;
use quic::api_spec::conn_rx::conn_rx_run;
use quic::h3s_rxall::h3s_read;
use quic::reassembly::{lemma_contiguous_le, rfc_contiguous, rfc_received};
use quic::recv_stream::rfc_recv;
use quic::streams::{chunks_in, cut_off, fin_in};
use tls::flight::Level;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::datagram::PathId;
use quic::h3_server_api::h3s_start_ok;
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::CidUpdate;

verus! {

/// While the connection is open HTTP/3 was fed every event the streams made, and runs once the handshake is complete.
pub open spec fn pumped(v: SpecH3Server) -> bool {
    v.conn.v_phase_spec() is Open ==> {
        &&& v.started ==> v.conn.v_events_spec().len() == 0
        &&& v.conn.v_live(PacketKind::OneRtt) && v.conn.streams.streams is Some ==> v.started
    }
}

/// `settle`: h3's pump, then at most `crypto_drop` on a connection not open.
proof fn lemma_pumped_settle(o: SpecQuicServer, n: SpecQuicServer, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        qs_ensures_settle(o, n, a0, a1),
    ensures
        pumped(n.h3s),
{
    let m = choose|m: SpecH3Server| #[trigger] h3s_step_pump(o.h3s, m, a0, a1) && h3s_start_ok(o.h3s, m) && (n.h3s == m
        || !(m.conn.v_phase_spec() is Open) && conn_step_crypto_drop(m.conn, n.h3s.conn) && h3s_conn_only(m, n.h3s));
    lemma_pumped_by(o.h3s, m, a0, a1);
}

#[verifier::spinoff_prover]
proof fn lemma_pumped_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        pumped(new.h3s),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_pumped_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
}

proof fn lemma_pumped_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, p: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, p),
    ensures
        pumped(new.h3s),
{
    reveal(pump_step);
    if old.v_conn_spec().v_phase_spec() is Open {
        let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer|
            #[trigger] pump_mid(old, now, r, new, ev, v1, v2, v3);
        lemma_pumped_settle(v3, new, Seq::empty(), ev);
    }
}

pub proof fn lemma_pumped_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: quic::tp::TransportParams, q: SpecQuicServer,
    ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        pumped(q.h3s),
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<quic::aead::SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    lemma_pumped_settle(s2, q, Seq::empty(), ev);
}

/// A pump alone does it.
proof fn lemma_pumped_by(o: SpecH3Server, n: SpecH3Server, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        h3s_step_pump(o, n, a0, a1),
    ensures
        pumped(n),
{
    reveal(h3s_step_pump);
    reveal(quic::api_spec::h3s_closes::h3s_pump_closes);
}

proof fn lemma_pumped_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        pumped(new.h3s),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand) && h3s_conn_only(old.h3s, m)
        && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    lemma_pumped_by(m, new.h3s, Seq::empty(), ev);
}

proof fn lemma_pumped_reset(old: SpecQuicServer, d: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, d, now, new, ev),
    ensures
        pumped(new.h3s),
{
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, d, now)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    lemma_pumped_by(m, new.h3s, Seq::empty(), ev);
}

/// The fields `pumped` reads.
pub proof fn lemma_calm(o: SpecConn, n: SpecConn)
    ensures
        n.streams.events == o.streams.events ==> n.v_events_spec() == o.v_events_spec(),
        n.live == o.live ==> n.v_live(PacketKind::OneRtt) == o.v_live(PacketKind::OneRtt),
{
    lemma_unfold_v_events_spec(o);
    lemma_unfold_v_events_spec(n);
    lemma_unfold_v_live(o, PacketKind::OneRtt);
    lemma_unfold_v_live(n, PacketKind::OneRtt);
    lemma_unfold_v_phase_spec(o);
    lemma_unfold_v_phase_spec(n);
}

#[verifier::spinoff_prover]
pub proof fn lemma_pumped_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        pumped(old.h3s),
        transmit_step(old, now, new, p, o),
    ensures
        pumped(new.h3s),
{
    reveal(transmit_step);
    reveal(qs_tx_kp);
    reveal(h3s_step_transmit);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(qs_updated(old, now, p is Some), m, now) && qs_tx_kp(m, now, new, p, o);
    lemma_calm(old.h3s.conn, m.h3s.conn);
    lemma_calm(m.h3s.conn, new.h3s.conn);
}

/// The application's calls.
#[verifier::spinoff_prover]
proof fn lemma_pumped_app(old: SpecQuicServer, new: SpecQuicServer)
    requires
        pumped(old.h3s),
        app_call(old, new),
    ensures
        pumped(new.h3s),
{
    let (a, b) = (old.h3s.conn, new.h3s.conn);
    lemma_calm(a, b);
    if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) {
        quic::api_spec::conn_vocab::trans::lemma_keeps_later_live_drained(b, a);
        assert(pumped(new.h3s));
    } else if qs_retire_step(old, new) {
        assert(pumped(new.h3s));
    } else if crate::api::qs_count_step(old, new) {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec(a);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec(b);
        assert(b.v_phase_spec() == a.v_phase_spec());
        assert(b.v_live(PacketKind::OneRtt) == a.v_live(PacketKind::OneRtt));
        assert(b.v_events_spec() == a.v_events_spec());
        assert(b.streams.streams is Some ==> a.streams.streams is Some);
        assert(pumped(new.h3s));
    } else if exists|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev) {
        reveal(h3s_step_shutdown);
        quic::api_spec::conn_vocab::trans::lemma_keeps_later_live_drained(b, a);
        assert(pumped(new.h3s));
    } else if exists|now: u64| #[trigger] qs_end_step(old, new, now) {
        assert(pumped(new.h3s));
    } else if exists|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) {
        reveal(respond_step);
        reveal(h3s_step_send_response);
        quic::api_spec::conn_vocab::trans::lemma_keeps_later_live_drained(b, a);
        assert(pumped(new.h3s));
    } else {
        reveal(send_body_step);
        reveal(h3s_step_send_body);
    }
}

/// Every call of `QuicServerApi` leaves a connection `pumped`.
pub proof fn lemma_pumped_step(old: SpecQuicServer, new: SpecQuicServer)
    requires
        pumped(old.h3s),
        one_call(old, new),
    ensures
        pumped(new.h3s),
{
    if exists|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(old, d, path, now, r, new, ev) {
        let (d, path, now, r, ev) = choose|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, now, r, new, ev);
        lemma_pumped_receive(old, d, path, now, r, new, ev);
    } else if exists|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev) {
        let (now, rand, ev) = choose|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev);
        lemma_pumped_timeout(old, now, rand, new, ev);
    } else if exists|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, now, r, new, ev, p) {
        let (now, r, ev, p) = choose|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
            pump_step(old, now, r, new, ev, p);
        lemma_pumped_pump(old, now, r, new, ev, p);
    } else if exists|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev) {
        let (d, now, ev) = choose|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev);
        lemma_pumped_reset(old, d, now, new, ev);
    } else if exists|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o) {
        let (now, p, o) = choose|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o);
        lemma_pumped_transmit(old, now, new, p, o);
    } else {
        lemma_pumped_app(old, new);
    }
}

/// HTTP/3 read of stream `x` every byte that came in order, and its end once a FIN is there: said of a stream that no reset of the client's cut off,
/// and not read to its end.
pub open spec fn read_all(v: SpecQuicServer, x: u64) -> bool {
    let fs = got_frames(v.log, 0);
    !cut_off(rfc_recv(x, 0, Seq::empty()), fs, x) && !h3s_read(v.h3s, x).1 ==> rfc_contiguous(rfc_received(chunks_in(fs, x))) <= h3s_read(v.h3s, x).0 && !fin_in(
        fs,
        x,
        h3s_read(v.h3s, x).0,
    )
}

/// An open connection with no work left has used all it received: TLS every CRYPTO byte, HTTP/3 every byte and end of a stream.
pub open spec fn all_used(v: SpecQuicServer) -> bool {
    v.h3s.conn.v_phase_spec() is Open && !v.v_has_backlog_spec() ==> {
        &&& forall|l: Level| #[trigger] ate(v.log, l)
        &&& forall|x: u64| #[trigger] read_all(v, x)
    }
}

/// While the handshake is not complete no packet carried a stream's bytes.
#[verifier::spinoff_prover]
pub proof fn lemma_no_data(v: SpecQuicServer)
    requires
        acts_ok(v.tls.cfg, v.tls.tp, v.log),
        ran_ok(v.log, v.tls),
        unbroken(v),
        v.h3s.conn.v_phase_spec() is Open,
        !(v.tls.hs.phase is Complete),
    ensures
        no_data(got_frames(v.log, 0)),
{
    let c = v.h3s.conn;
    let (cfg, tp) = (v.tls.cfg, v.tls.tp);
    lemma_ran_done(v);
    assert(!done_at(cfg, tp, v.log));
    assert(tls_fold(cfg, tp, v.log).2 is None) by {
        reveal(clean);
        reveal(tls_broke);
        if let Some(e) = tls_fold(cfg, tp, v.log).2 {
            assert(tls_broke(cfg, tp, v.log, c.v_client_scid_spec(), v_report_code(e)));
        }
    }
    lemma_undone_frames(cfg, tp, v.log, v.log.len() as int);
    assert(v.log.take(v.log.len() as int) =~= v.log);
}

#[verifier::spinoff_prover]
proof fn lemma_read_none(v: SpecQuicServer, x: u64)
    requires
        no_data(got_frames(v.log, 0)),
    ensures
        read_all(v, x),
{
    let fs = got_frames(v.log, 0);
    lemma_no_chunks(fs, x);
    let m = rfc_received(chunks_in(fs, x));
    assert(!m.contains_key(0));
    lemma_contiguous_le(m, 0);
}

/// Once the handshake is complete HTTP/3 runs.
pub proof fn lemma_runs(v: SpecQuicServer)
    requires
        qs_inv(v),
        conn_inv(v.h3s.conn),
        pumped(v.h3s),
        v.h3s.conn.v_phase_spec() is Open,
        v.tls.hs.phase is Complete,
    ensures
        v.h3s.started,
{
    lemma_unfold_v_streams_known_spec(v.h3s.conn);
}

/// Something of stream `x` waits to be read: HTTP/3 has started, and was fed every event made so far.
pub proof fn lemma_unread(v: SpecQuicServer, x: u64)
    requires
        qs_inv(v),
        conn_inv(v.h3s.conn),
        pumped(v.h3s),
        unbroken(v),
        acts_ok(v.tls.cfg, v.tls.tp, v.log),
        ran_ok(v.log, v.tls),
        v.h3s.conn.v_phase_spec() is Open,
        !read_all(v, x),
    ensures
        v.h3s.started,
        v.h3s.conn.streams.events.len() == 0,
{
    if !v.h3s.started {
        if v.tls.hs.phase is Complete {
            lemma_runs(v);
        }
        lemma_no_data(v);
        lemma_read_none(v, x);
    }
    lemma_unfold_v_events_spec(v.h3s.conn);
}

/// Of a started HTTP/3 in an open connection: it was fed every event made so far.
pub proof fn lemma_pumped_fed(v: SpecH3Server)
    requires
        pumped(v),
        v.started,
        v.conn.v_phase_spec() is Open,
    ensures
        v.conn.streams.events.len() == 0,
{
    lemma_unfold_v_events_spec(v.conn);
}

pub proof fn lemma_all_used(v: SpecQuicServer)
    requires
        qs_inv(v),
        conn_inv(v.h3s.conn),
        pumped(v.h3s),
        unbroken(v),
        ran_ok(v.log, v.tls),
        streams_took_log(v.h3s.conn, v.log),
    ensures
        all_used(v),
{
    if v.h3s.conn.v_phase_spec() is Open && !v.v_has_backlog_spec() {
        assert forall|l: Level| #[trigger] ate(v.log, l) by {
            reveal(all_ate);
        }
        let fs = got_frames(v.log, 0);
        let c0 = choose|c0: SpecConn| c0.streams.streams is None && #[trigger] conn_rx_run(c0, v.h3s.conn, fs);
        assert(c0.streams.streams is None && conn_rx_run(c0, v.h3s.conn, fs)) by {
            reveal(streams_took_log);
        }
        assert forall|x: u64| #[trigger] read_all(v, x) by {
            if !v.h3s.started {
                lemma_unfold_v_streams_known_spec(v.h3s.conn);
                assert(!v.h3s.conn.v_live(PacketKind::OneRtt));
                assert(acts_ok(v.tls.cfg, v.tls.tp, v.log)) by {
                    reveal(qs_kp_inv);
                }
                lemma_no_data(v);
                lemma_read_none(v, x);
            } else if !cut_off(rfc_recv(x, 0, Seq::empty()), fs, x) && !h3s_read(v.h3s, x).1 {
                quic::h3s_rest::lemma_all_read(c0, v.h3s, fs, x);
            }
        }
    }
}

} // verus!
