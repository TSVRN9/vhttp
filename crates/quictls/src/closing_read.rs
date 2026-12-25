//! D1 (docs/master-theorem.md) for HTTP/3's reasons, over the frames that the connection's log has: a call that closes a connection
//! with an HTTP/3 or QPACK error had read of each stream a first part of what the packets carry there, from where the call began, and
//! with those bytes RFC 9114 or RFC 9204 gives the code (`quic::h3s_cut::h3_ended`); or HTTP/3 could not start (RFC 9114 §6.2).
//! `closing_h3` has the same of the events that a pump was given, from a state in the middle of the call.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use crate::api::qs_reset_step;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::qs_credit::{few_told, log_done, log_few};
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::*;
use crate::api_spec::qs_view::*;
use crate::api_spec::tls_broke::*;
#[cfg(verus_keep_ghost)]  // the lemmas are erased in a plain build
use crate::cids::{lemma_pipe_cids, lemma_refeed_cids, lemma_settle_cids};
#[cfg(verus_keep_ghost)]  // the lemmas are erased in a plain build
use crate::closing_h3::{lemma_pump_h3_closes, lemma_settle_h3_closes};
use crate::glue::TlsCall;
#[cfg(verus_keep_ghost)]  // the lemmas are erased in a plain build
use crate::qsg::got::*;
#[cfg(verus_keep_ghost)]  // the lemmas are erased in a plain build
use crate::qsg::reads::lemma_reads_feed;
#[cfg(verus_keep_ghost)]  // the lemmas are erased in a plain build
use crate::why_known::*;
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use quic::api_spec::conn_rx::*;
use quic::api_spec::conn_step::{conn_step_on_reset_candidate, conn_step_on_timeout};
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use quic::api_spec::credit::few_uni;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::h3s_closes::*;
use quic::api_spec::h3s_compose::{h3s_step_transmit, h3s_conn_only, h3s_step_on_timeout, h3s_step_pump};
use quic::api_spec::h3s_view::SpecH3Server;
use quic::conn::conn_close_kept;
use quic::datagram::{PathId, SpecOutDatagram};
use quic::frame::SpecFrame;
use quic::h3_server_api::h3s_held_ok;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use quic::h3s_cut::*;
use quic::h3s_event::AppEvent;
use quic::h3s_rxall::{h3s_read, h3s_rx_ok};
use quic::payload::PacketKind;
use quic::recv_stream::event_views;
use quic::tp::TransportParams;
use h3::codes::H3_GENERAL_PROTOCOL_ERROR;
use tls::flight::Level;

verus! {

/// What HTTP/3 of the connection had read of each stream before a call: nothing, if the call made the connection.
pub open spec fn read_before(p: Option<SpecQuicServer>) -> spec_fn(u64) -> (nat, bool) {
    |x: u64| match p {
        Some(o) => h3s_read(o.h3s, x),
        None => (0nat, false),
    }
}

/// The client allows us fewer than HTTP/3's three streams, by its ClientHello and the packets in the log, which completed the handshake.
pub open spec fn too_few_uni(q: SpecQuicServer) -> bool {
    log_few(q.tls.cfg, q.tls.tp, q.log) && log_done(q.tls.cfg, q.tls.tp, q.log)
}

/// The call that made `q` of `p`, or began it, closed it with the application error `c` for one of HTTP/3's reasons.
pub open spec fn closed_for(p: Option<SpecQuicServer>, q: SpecQuicServer, c: u64) -> bool {
    ||| q.h3s.started && exists|r: spec_fn(u64) -> (nat, bool)| #[trigger] h3_ended(read_before(p), got_frames(q.log, 0), r, c)
    ||| c == H3_GENERAL_PROTOCOL_ERROR && too_few_uni(q)
}

/// If the call left `q` closing with an application error, it closed it for one of HTTP/3's reasons.
#[verifier::opaque]
pub open spec fn app_closed(p: Option<SpecQuicServer>, q: SpecQuicServer) -> bool {
    q.h3s.conn.v_phase_spec() is Closing && (p matches Some(o) ==> o.h3s.conn.v_phase_spec() is Open) ==> (q.h3s.conn.v_close_spec() matches Some(
        (app, c, _),
    ) ==> app ==> closed_for(p, q, c))
}

/// `v` is not closing with an application error.
pub open spec fn no_app(v: SpecConn) -> bool {
    v.v_phase_spec() is Closing ==> (v.v_close_spec() matches Some((app, _, _)) && !app)
}

// =====================================================================================================================
// The pump
// =====================================================================================================================

/// h3's pump from `m` to `n`, on the streams of `m`, which took the frames of `q`'s log.
#[verifier::spinoff_prover]
proof fn lemma_pump_closed(p: Option<SpecQuicServer>, o: SpecH3Server, m: SpecH3Server, n: SpecH3Server, q: SpecQuicServer, gs: Seq<SpecFrame>)
    requires
        h3s_pump_closes(m, n),
        no_app(m.conn),
        !(m.conn.v_phase_spec() is Open) && m.conn.v_phase_spec() is Closing ==> n.conn.v_close_spec() == m.conn.v_close_spec(),
        n.conn.v_phase_spec() is Closing ==> m.conn.v_phase_spec() is Open || m.conn.v_phase_spec() is Closing,
        streams_took_log(m.conn, q.log),
        q.h3s.conn == n.conn,
        q.h3s.started == n.started,
        few_told(q),
        !m.h3.v_closed(),
        // `o`: the connection before the call, or as it was made
        conn_rx_run(o.conn, m.conn, gs),
        o.conn.streams.streams is Some ==> h3s_rx_ok(o) && !o.h3.v_closed(),
        match p {
            Some(x) => o == x.h3s,
            None => o.conn.streams.streams is None,
        },
    ensures
        app_closed(p, q),
{
    reveal(app_closed);
    if n.conn.v_phase_spec() is Closing && m.conn.v_phase_spec() is Open {
        reveal(h3s_pump_closes);
        reveal(h3s_cut);
        if n.started {
            let evs = event_views(m.conn.v_events_spec());
            assert(n.h3.v_closed()) by { lemma_same_lc(m.conn, n.conn) }
            let (k, c) = choose|k: int, c: u64| #[trigger] cut_why(m.heard, evs, k, c) && quic::api_spec::p9c::closed_with(m.conn, n.conn, true, c);
            reveal(streams_took_log);
            let fs = got_frames(q.log, 0);
            let c0 = choose|c0: SpecConn| c0.streams.streams is None && #[trigger] conn_rx_run(c0, m.conn, fs);
            let r = lemma_cut_ended(c0, o, m, fs, gs, k, c);
            assert(read_before(p) =~= (|x: u64| h3s_read(o, x)));
        } else {
            assert(few_uni(q.h3s.conn) && q.h3s.conn.v_live(PacketKind::OneRtt));
        }
    }
}

/// The same lifecycle, the same phase.
proof fn lemma_same_lc(a: SpecConn, b: SpecConn)
    ensures
        a.lc == b.lc ==> a.v_phase_spec() == b.v_phase_spec(),
{
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(a);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(b);
}

/// `settle`, from `s`, whose log has the packets that its streams took.
#[verifier::spinoff_prover]
proof fn lemma_settle_closed(p: Option<SpecQuicServer>, o: SpecH3Server, s: SpecQuicServer, q: SpecQuicServer, ev: Seq<AppEvent>, gs: Seq<SpecFrame>)
    requires
        qs_ensures_settle(s, q, Seq::empty(), ev),
        few_told(q),
        no_app(s.h3s.conn),
        streams_took_log(s.h3s.conn, s.log),
        !s.h3s.h3.v_closed(),
        conn_rx_run(o.conn, s.h3s.conn, gs),
        o.conn.streams.streams is Some ==> h3s_rx_ok(o) && !o.h3.v_closed(),
        match p {
            Some(x) => o == x.h3s,
            None => o.conn.streams.streams is None,
        },
    ensures
        app_closed(p, q),
{
    lemma_settle_h3_closes(s, q, Seq::empty(), ev);
    lemma_settle_cids(s, q, Seq::empty(), ev);
    lemma_pump_closed(p, o, s.h3s, q.h3s, q, gs);
}

// =====================================================================================================================
// The steps before it close with no application error
// =====================================================================================================================

proof fn lemma_tls_plain(o: SpecQuicServer, n: SpecQuicServer)
    requires
        no_app(o.h3s.conn),
        tls_told(o, n),
    ensures
        no_app(n.h3s.conn),
{
    reveal(tls_told);
    reveal(closed_by_tls);
}

proof fn lemma_aead_plain(o: SpecQuicServer, n: SpecQuicServer, now: u64)
    requires
        no_app(o.h3s.conn),
        qs_aead_close(o, n, now),
    ensures
        no_app(n.h3s.conn),
{
    if o.h3s.conn.v_phase_spec() is Open && n.h3s.conn.v_phase_spec() is Closing {
        crate::closing_why::lemma_aead_why(o, n, now);
    }
}

/// Packets close with no application error.
proof fn lemma_rx_plain(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>)
    requires
        no_app(o.h3s.conn),
        rx_logged(o, n, d),
        end_kept(o, n),
        n.h3s.conn.v_phase_spec() is Closing ==> o.h3s.conn.v_phase_spec() is Open || o.h3s.conn.v_phase_spec() is Closing,
    ensures
        no_app(n.h3s.conn),
{
    reveal(rx_logged);
}

/// The refeed, from `s2` to `s3c`.
#[verifier::spinoff_prover]
proof fn lemma_refed_plain(s2: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s2b: SpecQuicServer, s3: SpecQuicServer,
    s3c: SpecQuicServer)
    requires
        no_app(s2.h3s.conn),
        quic::api_spec::p4d_pipe::h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, rand, s2b.h3s, s2b.kp,
            s2b.failed_lh),
        rx_logged(s2, s2b, d),
        tls_told(s2b, s3),
        qs_aead_close(s3, s3c, now),
    ensures
        no_app(s3c.h3s.conn),
{
    lemma_refeed_cids(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, rand, s2b.h3s, s2b.kp, s2b.failed_lh);
    lemma_rx_plain(s2, s2b, d);
    lemma_tls_plain(s2b, s3);
    lemma_aead_plain(s3, s3c, now);
}

// =====================================================================================================================
// The calls
// =====================================================================================================================

/// `receive`'s steps before its pump.
#[verifier::spinoff_prover]
proof fn lemma_receive_plain(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        old.h3s.conn.v_phase_spec() is Open,
    ensures
        no_app(s3c.h3s.conn),
{
    lemma_pipe_cids(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh);
    lemma_rx_plain(old, s1, d);
    lemma_tls_plain(s1, s2);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_refed_plain(s2, d, path, now, r.refeed, s2b, s3, s3c);
    } else {
        lemma_aead_plain(s3, s3c, now);
    }
}

/// `settle`, from a state `took_logged` made of `old`, whose HTTP/3 it left alone.
#[verifier::spinoff_prover]
proof fn lemma_settle_took(old: SpecQuicServer, s: SpecQuicServer, st: SpecQuicServer, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        old.h3s.conn.v_phase_spec() is Open,
        streams_took_log(old.h3s.conn, old.log),
        h3s_held_ok(old.h3s),
        took_logged(old, s),
        h3s_conn_only(old.h3s, s.h3s),
        no_app(s.h3s.conn),
        st == (SpecQuicServer { stash: st.stash, ..s }),
        qs_ensures_settle(st, new, Seq::empty(), ev),
        few_told(new),
    ensures
        app_closed(Some(old), new),
{
    lemma_took_log_step(old, s);
    assert(conn_rx_run(old.h3s.conn, s.h3s.conn, got_frames(s.log, old.log.len() as int))) by { reveal(took_logged) }
    lemma_settle_closed(Some(old), old.h3s, st, new, ev, got_frames(s.log, old.log.len() as int));
}

/// `receive`.
#[verifier::spinoff_prover]
pub proof fn lemma_receive_closed(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        streams_took_log(old.h3s.conn, old.log),
        h3s_held_ok(old.h3s),
    ensures
        app_closed(Some(old), new),
{
    if old.h3s.conn.v_phase_spec() is Open {
        reveal(receive_step);
        let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
            s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        lemma_got_mid(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        crate::closing_h3::lemma_receive_kept(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        lemma_receive_plain(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        lemma_settle_took(old, s3c, SpecQuicServer { stash: new.stash, ..s3c }, new, ev);
    } else {
        reveal(app_closed);
    }
}

/// `pump_backlog`.
#[verifier::spinoff_prover]
pub proof fn lemma_backlog_closed(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
        streams_took_log(old.h3s.conn, old.log),
        h3s_held_ok(old.h3s),
    ensures
        app_closed(Some(old), new),
{
    if old.h3s.conn.v_phase_spec() is Open {
        reveal(pump_step);
        let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer| #[trigger]
            pump_mid(old, now, r, new, ev, v1, v2, v3);
        lemma_got_pump_mid(old, now, r, new, ev, v1, v2, v3);
        crate::closing_h3::lemma_pump_step_kept(old, now, r, new, ev, v1, v2, v3);
        lemma_took_log_step(old, v3);
        lemma_pump_plain(old, now, r, new, ev, v1, v2, v3);
        reveal(took_logged);
        lemma_settle_closed(Some(old), old.h3s, v3, new, ev, got_frames(v3.log, old.log.len() as int));
    } else {
        reveal(app_closed);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_feed_plain(o: SpecQuicServer, n: SpecQuicServer, now: u64, r: SpecRand, was: bool, max: nat)
    requires
        no_app(o.h3s.conn),
        exists|l: Level, ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(o, n, l, now, r, was, max, ok, w, wb),
    ensures
        no_app(n.h3s.conn),
{
}

#[verifier::spinoff_prover]
proof fn lemma_pump_plain(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, v1: SpecQuicServer,
    v2: SpecQuicServer, v3: SpecQuicServer)
    requires
        pump_mid(old, now, r, new, ev, v1, v2, v3),
        old.h3s.conn.v_phase_spec() is Open,
    ensures
        no_app(v3.h3s.conn),
{
    assert(no_app(v2.h3s.conn)) by { reveal(pump_feed) }
    reveal(pump_refeed);
    if !(v3 == (SpecQuicServer { stash: v3.stash, ..v2 })) {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        lemma_refeed_cids(v2.h3s, v2.keys, v2.kp, v2.failed_lh, qs_nn(v2), d, p, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh);
        lemma_rx_plain(v2, s2b, d);
        assert(no_app(s3.h3s.conn)) by { lemma_feed_plain(s2b, s3, now, r, true, d.len()) }
        lemma_aead_plain(s3, v3, now);
    }
}

/// h3's pump alone, from `m`: `old`'s glue with its connection's own step made, which took no frame.
#[verifier::spinoff_prover]
proof fn lemma_alone_closed(old: SpecQuicServer, m: SpecH3Server, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        old.h3s.conn.v_phase_spec() is Open,
        h3s_conn_only(old.h3s, m),
        h3s_step_pump(m, new.h3s, Seq::empty(), ev),
        !(m.conn.v_phase_spec() is Closing),
        conn_rx_run(old.h3s.conn, m.conn, Seq::empty()),
        streams_took_log(old.h3s.conn, old.log),
        h3s_held_ok(old.h3s),
        new.log == old.log,
        few_told(new),
    ensures
        app_closed(Some(old), new),
{
    lemma_pump_h3_closes(m, new.h3s, Seq::empty(), ev);
    assert(quic::conn::conn_close_kept(m.conn, new.h3s.conn)) by { reveal(h3s_step_pump) }
    let q = SpecQuicServer { h3s: m, ..old };
    assert(took_logged(old, q)) by {
        crate::api_spec::qs_acts::lemma_no_rx_refl(old.log);
        lemma_logged_quiet(old, q);
    }
    lemma_took_log_step(old, q);
    lemma_pump_closed(Some(old), old.h3s, m, new.h3s, new, Seq::empty());
}

/// `on_timeout`.
#[verifier::spinoff_prover]
pub proof fn lemma_timeout_closed(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
        streams_took_log(old.h3s.conn, old.log),
        h3s_held_ok(old.h3s),
    ensures
        app_closed(Some(old), new),
{
    if old.h3s.conn.v_phase_spec() is Open {
        reveal(timeout_step);
        reveal(h3s_step_on_timeout);
        let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand) && h3s_conn_only(old.h3s, m)
            && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_timed_out(m.conn, old.h3s.conn, now);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(m.conn);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(old.h3s.conn);
        lemma_rx_run_op(old.h3s.conn, m.conn, None, None, None);
        lemma_alone_closed(old, m, new, ev);
    } else {
        reveal(app_closed);
    }
}

/// `on_reset_candidate`.
#[verifier::spinoff_prover]
pub proof fn lemma_reset_closed(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, tail, now, new, ev),
        streams_took_log(old.h3s.conn, old.log),
        h3s_held_ok(old.h3s),
    ensures
        app_closed(Some(old), new),
{
    if old.h3s.conn.v_phase_spec() is Open {
        reveal(qs_reset_step);
        let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now)
            && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
        lemma_rx_run_op(old.h3s.conn, m.conn, None, None, None);
        lemma_alone_closed(old, m, new, ev);
    } else {
        reveal(app_closed);
    }
}

/// `accept`.
#[verifier::spinoff_prover]
pub proof fn lemma_accept_closed(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        app_closed(None, q),
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    assert(streams_took_log(s1.h3s.conn, s1.log) && no_app(s1.h3s.conn)) by { reveal(born_logged) }
    lemma_reads_feed(s1.h3s.conn, s2.h3s.conn);
    lemma_logged_quiet(s1, s2);
    lemma_took_log_step(s1, s2);
    lemma_tls_plain(s1, s2);
    reveal(streams_took_log);
    let fs = got_frames(s2.log, 0);
    let c0 = choose|c0: SpecConn| c0.streams.streams is None && #[trigger] conn_rx_run(c0, s2.h3s.conn, fs);
    lemma_settle_closed(None, SpecH3Server { conn: c0, ..s2.h3s }, s2, q, ev, fs);
}

// =====================================================================================================================
// After the close
// =====================================================================================================================

/// TLS keeps what it was made with.
proof fn lemma_fed_same(old: SpecQuicServer, new: SpecQuicServer, r: SpecRand)
    ensures
        tls::rfc8446_run::tls_fed_by(old.tls, new.tls, r.tls) ==> new.tls.cfg == old.tls.cfg && new.tls.tp == old.tls.tp,
{
    if tls::rfc8446_run::tls_fed_by(old.tls, new.tls, r.tls) {
        tls::rfc8446_run::lemma_fed_same(old.tls, new.tls, r.tls);
    }
}

/// `receive` on a connection that has ended logs nothing.
#[verifier::spinoff_prover]
proof fn lemma_receive_mute(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        !(old.h3s.conn.v_phase_spec() is Open),
    ensures
        new.log == old.log,
        new.tls.cfg == old.tls.cfg && new.tls.tp == old.tls.tp,
{
    lemma_fed_same(old, new, r);
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_pipe_cids(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh);
    assert(s1.log == old.log) by { reveal(rx_logged) }
    assert(s2.log == s1.log) by { reveal(tls_told) }
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_refeed_cids(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh);
        lemma_refed_mute(s2, d, s2b, s3);
    }
    lemma_aead_aside(s3, s3c, now);
    reveal(aside_told);
    lemma_settle_aside(SpecQuicServer { stash: new.stash, ..s3c }, new, ev);
}

/// The refeed on one.
proof fn lemma_refed_mute(s2: SpecQuicServer, d: Seq<u8>, s2b: SpecQuicServer, s3: SpecQuicServer)
    requires
        !(s2.h3s.conn.v_phase_spec() is Open),
        rx_logged(s2, s2b, d),
        end_kept(s2, s2b),
        tls_told(s2b, s3),
    ensures
        s3.log == s2.log,
{
    reveal(rx_logged);
    reveal(tls_told);
}

/// And `pump_backlog`.
#[verifier::spinoff_prover]
proof fn lemma_backlog_mute(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
        !(old.h3s.conn.v_phase_spec() is Open),
    ensures
        new.log == old.log,
        new.tls.cfg == old.tls.cfg && new.tls.tp == old.tls.tp,
{
    lemma_fed_same(old, new, r);
    reveal(pump_step);
    let (s2, s2b, s3, s3c) = choose|s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c);
    assert(s2.log == old.log) by { reveal(tls_told) }
    if pump_refeeds(old, s2) {
        let (d, path) = old.stash->Some_0;
        lemma_refeed_cids(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh);
        lemma_refed_mute(s2, d, s2b, s3);
        lemma_aead_aside(s3, s3c, now);
    }
    reveal(aside_told);
}

/// A connection that has ended logs nothing more, whatever is called on it.
#[verifier::spinoff_prover]
pub proof fn lemma_ended_mute(old: SpecQuicServer, new: SpecQuicServer)
    requires
        one_call(old, new),
        why_told(old),
        !(old.h3s.conn.v_phase_spec() is Open),
    ensures
        new.log == old.log,
        new.tls.cfg == old.tls.cfg && new.tls.tp == old.tls.tp,
{
    if exists|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(old, d, path, now, r, new, ev) {
        let (d, path, now, r, ev) = choose|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, now, r, new, ev);
        lemma_receive_mute(old, d, path, now, r, new, ev);
    } else if exists|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev) {
        let (now, rand, ev) = choose|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev);
        lemma_timeout_known(false, true, old, now, rand, new, ev);
    } else if exists|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, now, r, new, ev, p) {
        let (now, r, ev, p) = choose|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
            pump_step(old, now, r, new, ev, p);
        lemma_backlog_mute(old, now, r, new, ev, p);
    } else if exists|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev) {
        let (d, now, ev) = choose|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev);
        lemma_reset_known(false, true, old, d, now, new, ev);
    } else if exists|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o) {
        let (now, p, o) = choose|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o);
        lemma_transmit_known(false, true, old, now, new, p, o);
    } else {
        lemma_app_known(false, true, old, new);
    }
}

/// A `transmit` after which the connection is closing, or that sent a CONNECTION_CLOSE, closed nothing with an application error: the
/// connection was closing with it before.
#[verifier::spinoff_prover]
pub proof fn lemma_app_sent(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
        new.h3s.conn.v_phase_spec() is Closing || p is Some && !quic::conn::no_close(new.h3s.conn.v_out_log().last()),
        new.h3s.conn.v_close_spec() matches Some((app, _, _)) && app,
    ensures
        old.h3s.conn.v_phase_spec() is Closing,
        old.h3s.conn.v_close_spec() == new.h3s.conn.v_close_spec(),
{
    crate::closing::lemma_close_kept(old, new);
    crate::closing_why::lemma_transmit_why(old, now, new, p, o);
    if !(new.h3s.conn.v_phase_spec() is Closing) {
        reveal(transmit_step);
        let i = qs_updated(old, now, p is Some);
        let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
        reveal(qs_tx_kp);
        let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg) && (p is Some <==> dg is Some) && (
        dg matches Some(x) ==> p == Some(x.path));
        reveal(h3s_step_transmit);
        let d = dg->0;
        let (c, n) = (m.h3s.conn, new.h3s.conn);
        assert(n.v_out_log().last() == d);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_transmit_ok(c, n, d);
        assert(c.v_phase_spec() is Closing);
        assert(conn_close_kept(c, n));
        if i.h3s.conn.v_phase_spec() is Open {
            crate::closing_why::lemma_aead_why(i, m, now);
        }
    }
}

} // verus!
