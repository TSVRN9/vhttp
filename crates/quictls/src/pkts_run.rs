//! Whatever call is made, the packets the connection processed (`rx_log`) are those the glue's log took, in order (`pkts_told`): a
//! datagram enters each packet processed (`rx_logged`), and nothing else moves either. So the server's run can say of an entry of the
//! one where it is in the other.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_acts::{got_pkts, is_tls, lemma_got_push, no_rx};
use crate::api_spec::qs_held::log_ext;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_link::{pkts_told, rx_pkts};
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::{born_logged, rx_logged};
use crate::api_spec::qs_view::*;
use crate::cids::*;
use crate::glue::TlsCall;
use crate::one_short::{lemma_logged_ext, lemma_mid_short, lemma_none_short, lemma_refeed_short, lemma_short_entries, short_at_end};
use crate::why_known::{app_call, one_call};
use h3::message::SpecResponse;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_crypto_kept;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::api_spec::p4d_pipe::{h3s_step_receive_kp, h3s_step_refeed_kp};
use quic::datagram::PathId;
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::tp::TransportParams;

verus! {

/// TLS's entries are no packets.
pub proof fn lemma_no_rx_pkts(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        no_rx(a, b),
    ensures
        got_pkts(b) == got_pkts(a),
    decreases b.len(),
{
    reveal(no_rx);
    reveal(log_ext);
    if b.len() == a.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert(no_rx(a, c)) by {
            assert forall|i: int| a.len() <= i < c.len() implies is_tls(#[trigger] c[i]) by {
                assert(c[i] == b[i]);
            }
        }
        lemma_no_rx_pkts(a, c);
        assert(is_tls(b[b.len() - 1]));
        assert(c.push(b.last()) =~= b);
        lemma_got_push(c, b.last());
    }
}

/// What opens nothing.
proof fn lemma_glue_pkts(o: SpecQuicServer, n: SpecQuicServer)
    requires
        pkts_told(o),
        qs_kp_glue(o, n),
    ensures
        pkts_told(n),
{
    reveal(pkts_told);
    lemma_no_rx_pkts(o.log, n.log);
}

proof fn lemma_same_pkts(o: SpecQuicServer, n: SpecQuicServer)
    requires
        pkts_told(o),
        n.log == o.log,
        n.h3s.conn.rx_log == o.h3s.conn.rx_log,
    ensures
        pkts_told(n),
{
    reveal(pkts_told);
}

proof fn lemma_kept_pkts(a: SpecConn, b: SpecConn)
    requires
        b.v_crypto_kept(a),
    ensures
        b.rx_log == a.rx_log,
{
    lemma_unfold_v_crypto_kept(b, a);
}

proof fn lemma_aead_pkts(o: SpecQuicServer, n: SpecQuicServer, now: u64)
    requires
        pkts_told(o),
        qs_aead_close(o, n, now),
    ensures
        pkts_told(n),
{
    lemma_same_pkts(o, n);
}

/// The states between `receive`'s steps: the record is the log's at each, the TLS steps enter no packet, and the second reading's
/// entries keep those of the first.
pub open spec fn mid_told(old: SpecQuicServer, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer,
    new: SpecQuicServer) -> bool {
    &&& pkts_told(s1) && pkts_told(s2) && pkts_told(s2b) && pkts_told(new)
    &&& got_pkts(s2.log) == got_pkts(s1.log)
    &&& got_pkts(new.log) == got_pkts(s2b.log)
}

/// ... and what they say of its two readings of the datagram.
pub open spec fn mid_read(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, s1: SpecQuicServer, s2: SpecQuicServer,
    s2b: SpecQuicServer) -> bool {
    &&& h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh)
    &&& if !old.v_conn_spec().v_live(quic::payload::PacketKind::OneRtt) && s2.v_conn_spec().v_live(quic::payload::PacketKind::OneRtt) {
        &&& h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh)
        &&& rx_logged(s2, s2b, d)
        &&& crate::api_spec::qs_late::only_app(s2.log, s2b.log)
    } else {
        s2b == s2
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_receive_mid_pkts(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    -> (st: (SpecQuicServer, SpecQuicServer, SpecQuicServer, SpecQuicServer, SpecQuicServer))
    requires
        pkts_told(old),
        receive_step(old, d, path, now, r, new, ev),
    ensures
        receive_mid_kp(old, d, path, now, r, new, ev, st.0, st.1, st.2, st.3, st.4),
        mid_told(old, st.0, st.1, st.2, st.3, st.4, new),
        mid_read(old, d, path, now, r, st.0, st.1, st.2),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    assert(pkts_told(s1)) by {
        reveal(rx_logged);
    }
    lemma_glue_pkts(s1, s2);
    lemma_no_rx_pkts(s1.log, s2.log);
    if !old.v_conn_spec().v_live(quic::payload::PacketKind::OneRtt) && s2.v_conn_spec().v_live(quic::payload::PacketKind::OneRtt) {
        assert(pkts_told(s2b)) by {
            reveal(rx_logged);
        }
        lemma_glue_pkts(s2b, s3);
        lemma_no_rx_pkts(s2b.log, s3.log);
    }
    lemma_aead_pkts(s3, s3c, now);
    lemma_glue_pkts(s3c, new);
    lemma_no_rx_pkts(s3c.log, new.log);
    (s1, s2, s2b, s3, s3c)
}

proof fn lemma_receive_pkts(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        pkts_told(old),
        receive_step(old, d, path, now, r, new, ev),
    ensures
        pkts_told(new),
{
    let _ = lemma_receive_mid_pkts(old, d, path, now, r, new, ev);
}

/// `receive` enters no packet behind a 1-RTT one.
#[verifier::spinoff_prover]
pub proof fn lemma_receive_short(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        pkts_told(old),
        receive_step(old, d, path, now, r, new, ev),
        log_ext(old.log, new.log),
    ensures
        short_at_end(new.log, old.log.len() as int),
{
    hide(receive_mid_kp);
    let (s1, s2, s2b, s3, s3c) = lemma_receive_mid_pkts(old, d, path, now, r, new, ev);
    if !old.v_conn_spec().v_live(quic::payload::PacketKind::OneRtt) && s2.v_conn_spec().v_live(quic::payload::PacketKind::OneRtt) {
        lemma_logged_ext(s2, s2b, d);
    }
    lemma_mid_short(old, d, path, now, r, s1, s2, s2b);
    reveal(log_ext);
    assert(new.log.take(old.log.len() as int) =~= old.log);
    lemma_short_entries(new.log, old.log.len() as int);
}

#[verifier::spinoff_prover]
proof fn lemma_pump_pkts(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, p: (nat, nat, nat))
    requires
        pkts_told(old),
        pump_step(old, now, r, new, ev, p),
    ensures
        pkts_told(new),
{
    reveal(pump_step);
    let (s2, s2b, s3, s3c) = choose|s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c);
    lemma_glue_pkts(old, s2);
    if pump_refeeds(old, s2) {
        assert(pkts_told(s2b)) by {
            reveal(rx_logged);
        }
        lemma_glue_pkts(s2b, s3);
        lemma_aead_pkts(s3, s3c, now);
    } else {
        lemma_same_pkts(s2, s3c);
    }
    lemma_glue_pkts(s3c, new);
}

/// `pump` enters no packet behind a 1-RTT one.
#[verifier::spinoff_prover]
pub proof fn lemma_pump_short(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, p: (nat, nat, nat))
    requires
        pkts_told(old),
        pump_step(old, now, r, new, ev, p),
        log_ext(old.log, new.log),
    ensures
        short_at_end(new.log, old.log.len() as int),
{
    reveal(pump_step);
    let (s2, s2b, s3, s3c) = choose|s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c);
    lemma_glue_pkts(old, s2);
    lemma_no_rx_pkts(old.log, s2.log);
    if pump_refeeds(old, s2) {
        assert(pkts_told(s2b)) by {
            reveal(rx_logged);
        }
        lemma_refeed_short(s2, s2b, old.stash->Some_0.0, old.stash->Some_0.1, now, r.refeed);
        lemma_glue_pkts(s2b, s3);
        lemma_no_rx_pkts(s2b.log, s3.log);
        lemma_aead_pkts(s3, s3c, now);
        lemma_glue_pkts(s3c, new);
        lemma_no_rx_pkts(s3c.log, new.log);
    } else {
        lemma_same_pkts(s2, s3c);
        lemma_glue_pkts(s3c, new);
        lemma_no_rx_pkts(s3c.log, new.log);
        lemma_none_short(got_pkts(old.log));
    }
    reveal(log_ext);
    assert(new.log.take(old.log.len() as int) =~= old.log);
    lemma_short_entries(new.log, old.log.len() as int);
}

/// `accept`.
#[verifier::spinoff_prover]
pub proof fn lemma_accept_pkts(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        pkts_told(q),
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<quic::aead::SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer| #[trigger]
        accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    assert(pkts_told(s1)) by {
        reveal(born_logged);
    }
    lemma_glue_pkts(s1, s2);
    lemma_glue_pkts(s2, q);
}

/// A call that receives nothing processes nothing.
proof fn lemma_app_pkts(old: SpecQuicServer, new: SpecQuicServer)
    requires
        app_call(old, new),
    ensures
        new.h3s.conn.rx_log == old.h3s.conn.rx_log,
{
    let (a, b) = (old.h3s.conn, new.h3s.conn);
    if qs_retire_step(old, new) {
        lemma_issues_retire(old, new);
    } else if exists|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev) {
        reveal(h3s_step_shutdown);
        lemma_kept_pkts(a, b);
    } else if exists|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) {
        reveal(respond_step);
        reveal(h3s_step_send_response);
        lemma_kept_pkts(a, b);
    } else if exists|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
        send_body_step(old, id, data, fin, new, e, x) {
        reveal(send_body_step);
        reveal(h3s_step_send_body);
        lemma_kept_pkts(a, b);
    }
}

proof fn lemma_pumped_pkts(a: SpecConn, m: SpecH3Server, n: SpecH3Server, ev: Seq<AppEvent>)
    requires
        m.conn.rx_log == a.rx_log,
        h3s_step_pump(m, n, Seq::empty(), ev),
    ensures
        n.conn.rx_log == a.rx_log,
{
    reveal(h3s_step_pump);
    lemma_kept_pkts(m.conn, n.conn);
}

/// Every call.
pub proof fn lemma_pkts_step(old: SpecQuicServer, new: SpecQuicServer)
    requires
        pkts_told(old),
        one_call(old, new),
    ensures
        pkts_told(new),
{
    if exists|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(old, d, path, now, r, new, ev) {
        let (d, path, now, r, ev) = choose|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, now, r, new, ev);
        lemma_receive_pkts(old, d, path, now, r, new, ev);
    } else if exists|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, now, r, new, ev, p) {
        let (now, r, ev, p) = choose|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
            pump_step(old, now, r, new, ev, p);
        lemma_pump_pkts(old, now, r, new, ev, p);
    } else if exists|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o) {
        reveal(transmit_step);
        reveal(pkts_told);
    } else {
        lemma_other_pkts(old, new);
        lemma_same_pkts(old, new);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_other_pkts(old: SpecQuicServer, new: SpecQuicServer)
    requires
        ({
            ||| exists|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev)
            ||| exists|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev)
            ||| app_call(old, new)
        }),
    ensures
        new.log == old.log,
        new.h3s.conn.rx_log == old.h3s.conn.rx_log,
{
    if exists|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev) {
        let (now, rand, ev) = choose|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev);
        reveal(timeout_step);
        reveal(h3s_step_on_timeout);
        let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand) && h3s_conn_only(old.h3s, m)
            && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
        lemma_pumped_pkts(old.h3s.conn, m, new.h3s, ev);
    } else if exists|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev) {
        let (d, now, ev) = choose|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev);
        reveal(qs_reset_step);
        let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, d, now) && h3s_conn_only(old.h3s, m)
            && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
        lemma_pumped_pkts(old.h3s.conn, m, new.h3s, ev);
    } else {
        lemma_app_pkts(old, new);
        reveal(respond_step);
        reveal(send_body_step);
    }
}

} // verus!
