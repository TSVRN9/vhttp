//! Flow control of what a connection sent (RFC 9000 §4.1, §4.6), over the log of what it took and what TLS was given: quic's
//! `credit_ok`, which reads the connection's own record of packets and parameters, in the terms of the log.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_acts::got_pkts;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_link::{rx_pkts, taken_same};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_tls::{answers, fold_ok, params_ok, ran_ok, tls_fold};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_view::tp_told;
use crate::api_spec::qs_view::SpecQuicServer;
use crate::glue::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::credit::{credit_by, credit_ok, few_uni, no_data, within_credit};
#[cfg(verus_keep_ghost)]
use quic::api_spec::grants::{on_stream, rfc_high, rfc_max_streams};
use quic::datagram::{SpecOutDatagram, SpecPlain};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::rfc_close::credit_rises;
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::{frames_of, log_frames, pkt_frames, rx_of};
#[cfg(verus_keep_ghost)]
use quic::tp::rfc_transport_params;
use tls::api_spec::SpecTls;
use tls::config::SpecCertChain;
#[cfg(verus_keep_ghost)]
use tls::rfc8446_run::params_in;

verus! {

/// The frames of the packets `ps`, in order.
pub open spec fn plain_frames(ps: Seq<SpecPlain>) -> Seq<SpecFrame>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Seq::empty()
    } else {
        plain_frames(ps.drop_last()) + ps.last().frames
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.1
//# Senders MUST NOT send data in excess of either limit.
/// All the datagrams `out` carry is within the credit of the client: what the transport parameters that TLS read in its ClientHello
/// gave, and the frames of the packets the log took. Without parameters the server can read, they carry no stream's data. And the credit
/// that they give rises from what the server's own parameters `tp` gave.
#[verifier::opaque]
pub open spec fn log_credit(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, out: Seq<SpecOutDatagram>) -> bool {
    (match params_in(tls_fold(cfg, tp, log).1) {
        Some(b) => match rfc_transport_params(b, true) {
            Ok(p) => within_credit(p, plain_frames(got_pkts(log)), log_frames(out)),
            Err(_) => no_data(log_frames(out)),
        },
        None => no_data(log_frames(out)),
    }) && (rfc_transport_params(tp, false) matches Ok(u) ==> credit_rises(u, log_frames(out)))
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2
//# Therefore, the transport parameters sent by both clients
//# and servers MUST allow the peer to create at least three
//# unidirectional streams.
/// The transport parameters in the ClientHello and the frames of the packets the log took allow us fewer streams than HTTP/3 needs.
#[verifier::opaque]
pub open spec fn log_few(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>) -> bool {
    params_in(tls_fold(cfg, tp, log).1) matches Some(b) && rfc_transport_params(b, true) matches Ok(p) && rfc_max_streams(
        plain_frames(got_pkts(log)), false, p.initial_max_streams_uni) < h3::limits::MIN_PEER_UNI_STREAMS
}

/// A connection closed with an application error while its 1-RTT keys were there: its handshake was complete, and TLS is at its end.
pub open spec fn app_done(c: SpecConn, t: SpecTls) -> bool {
    c.v_live(PacketKind::OneRtt) && (c.v_close_spec() matches Some((app, _, _)) && app) ==> t.hs.phase is Complete
}

/// The calls of TLS in the log completed the handshake.
#[verifier::opaque]
pub open spec fn log_done(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>) -> bool {
    tls_fold(cfg, tp, log).0.phase is Complete
}

/// A connection whose client allows too few streams (`few_uni`) has that in its log, and one that an application error closed after the
/// handshake was complete (`app_done`) has that.
pub open spec fn few_told(v: SpecQuicServer) -> bool {
    &&& few_uni(v.h3s.conn) ==> log_few(v.tls.cfg, v.tls.tp, v.log)
    &&& v.h3s.conn.v_live(PacketKind::OneRtt) && (v.h3s.conn.v_close_spec() matches Some((app, _, _)) && app) ==> log_done(
        v.tls.cfg, v.tls.tp, v.log)
}

/// Of a connection as its invariant has it.
#[verifier::spinoff_prover]
pub proof fn lemma_few_told(v: SpecQuicServer)
    requires
        taken_same(v.h3s.conn, v.log),
        ran_ok(v.log, v.tls),
        tp_told(v.h3s.conn, v.tls),
        app_done(v.h3s.conn, v.tls),
    ensures
        few_told(v),
{
    hide(tls_fold);
    reveal(log_done);
    reveal(log_few);
    reveal(taken_same);
    reveal(ran_ok);
    assert(fold_ok(v.log, v.tls) && params_ok(v.log, v.tls));
    lemma_rx_plain(v.h3s.conn.rx_log);
}

/// The log of a connection whose HTTP/3 has not started has no complete handshake.
#[verifier::spinoff_prover]
pub proof fn lemma_on_told(v: SpecQuicServer)
    requires
        super::qs_view::h3_on(v),
        ran_ok(v.log, v.tls),
        v.tls.hs.phase is Complete ==> v.h3s.conn.v_live(PacketKind::OneRtt),
    ensures
        v.h3s.conn.v_phase_spec() is Open && log_done(v.tls.cfg, v.tls.tp, v.log) ==> v.h3s.started,
{
    hide(tls_fold);
    reveal(log_done);
    reveal(super::qs_view::h3_on);
    reveal(ran_ok);
    assert(fold_ok(v.log, v.tls));
}

pub proof fn lemma_rx_plain(l: Seq<RxPkt>)
    ensures
        frames_of(rx_of(l)) == plain_frames(l.map_values(|x: RxPkt| x.p)),
    decreases l.len(),
{
    let m = l.map_values(|x: RxPkt| x.p);
    if l.len() == 0 {
        assert(frames_of(rx_of(l)) =~= plain_frames(m));
    } else {
        let q = l.drop_last();
        assert(m.drop_last() =~= q.map_values(|x: RxPkt| x.p));
        lemma_rx_plain(q);
        assert(frames_of(rx_of(l)) =~= frames_of(rx_of(q)) + l.last().p.frames);
    }
}

/// Of a connection as its invariant has it.
#[verifier::spinoff_prover]
pub proof fn lemma_log_credit(v: SpecQuicServer)
    requires
        credit_ok(v.h3s.conn),
        taken_same(v.h3s.conn, v.log),
        ran_ok(v.log, v.tls),
        tp_told(v.h3s.conn, v.tls),
    ensures
        log_credit(v.tls.cfg, v.tls.tp, v.log, v.h3s.conn.v_out_log()),
{
    hide(tls_fold);
    let c = v.h3s.conn;
    reveal(log_credit);
    reveal(credit_ok);
    reveal(taken_same);
    reveal(ran_ok);
    assert(fold_ok(v.log, v.tls) && params_ok(v.log, v.tls));
    lemma_rx_plain(c.rx_log);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(c);
    let s = log_frames(c.out_log);
    if no_data(s) {
        assert(forall|id: u64| !#[trigger] on_stream(s, id));
    }
}

} // verus!
