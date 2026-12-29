//! Each RESET_STREAM and STOP_SENDING of an open connection has its reason in what HTTP/3 has read (`quic::h3s_whyread`), at every state a
//! transmit passes through: a call may send several datagrams and then close, and it is the state right after a datagram that says why it
//! was sent. Proof only. docs/areas/cl-actok.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_credit::{lemma_rx_plain, plain_frames};
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_gone::timer_told;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_link::{lemma_ran_done, pkts_told};
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::*;
use crate::api_spec::qs_tls::*;
use crate::api_spec::qs_undone::*;
use crate::api_spec::qs_view::*;
use crate::api_spec::tls_broke::*;
use crate::glue::TlsCall;
use crate::plain_early::{kept_on, lemma_kept_on};
use crate::qsg::reads::lemma_reads_transmit;
use crate::qsg::recs::{last_dgram, lemma_polled_last, lemma_recs_transmit};
use crate::rested::*;
use quic::api_spec::conn_rx::*;
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::h3s_rxall::h3s_read;
use quic::h3s_whyread::*;
use quic::payload::PacketKind;
use quic::streams::{chunks_in, fin_in, stop_asked};

verus! {

/// What HTTP/3 of connection `v` was fed is what the packets of its log carried of its streams.
#[verifier::opaque]
pub open spec fn hearing(v: SpecQuicServer) -> bool {
    &&& streams_took_log(v.h3s.conn, v.log)
    &&& pumped(v.h3s)
    &&& v.h3s.conn.v_phase_spec() is Open && !v.h3s.conn.v_live(PacketKind::OneRtt) ==> no_bytes(got_frames(v.log, 0))
}

/// Before HTTP/3 starts no packet carried a stream's bytes: the handshake is not complete.
#[verifier::spinoff_prover]
pub proof fn lemma_hearing(v: SpecQuicServer)
    requires
        acts_ok(v.tls.cfg, v.tls.tp, v.log),
        ran_ok(v.log, v.tls),
        unbroken(v),
        timer_told(v),
        pumped(v.h3s),
        streams_took_log(v.h3s.conn, v.log),
    ensures
        hearing(v),
{
    reveal(hearing);
    let c = v.h3s.conn;
    let fs = got_frames(v.log, 0);
    if c.v_phase_spec() is Open && !c.v_live(PacketKind::OneRtt) {
        assert(!(v.tls.hs.phase is Complete)) by {
            reveal(timer_told);
        }
        lemma_no_data(v);
        assert forall|x: u64| (#[trigger] chunks_in(fs, x)).len() == 0 && !fin_in(fs, x, 0) by {
            lemma_no_chunks(fs, x);
        }
    }
}

/// So its resets and stops have their reasons there.
#[verifier::spinoff_prover]
pub proof fn lemma_heard(v: SpecQuicServer)
    requires
        hearing(v),
        quic::h3_server_api::h3s_held_ok(v.h3s),
    ensures
        resets_heard(v.h3s, got_frames(v.log, 0)),
{
    let fs = got_frames(v.log, 0);
    let c = v.h3s.conn;
    reveal(hearing);
    reveal(streams_took_log);
    let c0 = choose|c0: SpecConn| c0.streams.streams is None && #[trigger] conn_rx_run(c0, c, fs);
    if c.v_phase_spec() is Open && c.streams.streams is Some {
        lemma_run_heard(c0, v.h3s, fs);
    } else {
        lemma_none_heard(v.h3s, fs);
    }
}

proof fn lemma_open_on(m: SpecConn, c: SpecConn, now: u64, dg: Option<quic::datagram::SpecOutDatagram>)
    requires
        quic::api_spec::conn_step::conn_step_poll_transmit(m, c, now, dg),
    ensures
        dg is Some && m.v_phase_spec() is Open ==> c.v_phase_spec() is Open,
        c.v_live(PacketKind::OneRtt) == m.v_live(PacketKind::OneRtt),
{
    lemma_unfold_v_live(c, PacketKind::OneRtt);
    lemma_unfold_v_live(m, PacketKind::OneRtt);
}

/// A datagram sent by a connection that is not open after it is a close alone.
pub proof fn lemma_sent_open(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        p is Some ==> new.h3s.conn.v_phase_spec() is Open || quic::conn::only_close(last_dgram(new)),
{
    hide(quic::api_spec::conn_step::conn_step_poll_transmit);
    let (m, dg) = lemma_recs_transmit(old, now, new, p, out);
    lemma_polled_last(m, new.h3s.conn, now, dg);
    lemma_open_on(m, new.h3s.conn, now, dg);
}

#[verifier::spinoff_prover]
proof fn lemma_live_on(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        new.h3s.conn.v_phase_spec() is Open ==> new.h3s.conn.v_live(PacketKind::OneRtt) == old.h3s.conn.v_live(PacketKind::OneRtt),
{
    hide(quic::api_spec::conn_step::conn_step_poll_transmit);
    reveal(transmit_step);
    reveal(qs_tx_kp);
    reveal(h3s_step_transmit);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, out);
    let dg = choose|dg: Option<quic::datagram::SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg) && (p is Some <==> dg is Some) && (dg matches Some(
        x) ==> p == Some(x.path));
    lemma_open_on(m.h3s.conn, new.h3s.conn, now, dg);
    lemma_polled_last(m.h3s.conn, new.h3s.conn, now, dg);
}

/// One `transmit` that sent a datagram: HTTP/3 has read what it had, and unless all the datagram does is close the connection is open.
#[verifier::spinoff_prover]
pub proof fn lemma_hearing_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
        hearing(old),
    ensures
        hearing(new),
        quic::h3_server_api::h3s_held_ok(new.h3s),
        new.log == old.log,
        new.h3s.h3 == old.h3s.h3,
        new.h3s.refused == old.h3s.refused,
        p is Some ==> new.h3s.conn.v_phase_spec() is Open || quic::conn::only_close(last_dgram(new)),
        new.h3s.conn.v_phase_spec() is Open ==> old.h3s.conn.v_phase_spec() is Open,
{
    hide(quic::api_spec::conn_step::conn_step_poll_transmit);
    reveal(hearing);
    lemma_reads_transmit(old, now, new, p, out);
    assert(pumped(new.h3s)) by {
        lemma_pumped_transmit(old, now, new, p, out);
    }
    let (m, dg) = lemma_recs_transmit(old, now, new, p, out);
    lemma_polled_last(m, new.h3s.conn, now, dg);
    lemma_open_on(m, new.h3s.conn, now, dg);
    lemma_live_on(old, now, new, p, out);
    assert(new.log == old.log && new.h3s.h3 == old.h3s.h3 && new.h3s.refused == old.h3s.refused && new.h3s.started == old.h3s.started && quic::h3_server_api::h3s_held_ok(new.h3s)) by {
        reveal(transmit_step);
        reveal(h3s_step_transmit);
        reveal(qs_tx_kp);
    }
    let fs = got_frames(old.log, 0);
    assert(streams_took_log(new.h3s.conn, new.log)) by {
        reveal(streams_took_log);
        let c0 = choose|c0: SpecConn| c0.streams.streams is None && #[trigger] conn_rx_run(c0, old.h3s.conn, fs);
        lemma_rx_run_trans(c0, old.h3s.conn, new.h3s.conn, fs, Seq::empty());
        assert(fs + Seq::<SpecFrame>::empty() =~= fs);
    }
}

/// The frames of the log are those of its packets.
proof fn lemma_got_plain(log: Seq<TlsCall>)
    ensures
        got_frames(log, 0) == plain_frames(got_pkts(log)),
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_got_plain(log.drop_last());
        if let TlsCall::Got { p, .. } = log.last() {
            let ps = got_pkts(log.drop_last());
            assert(ps.push(p).drop_last() =~= ps);
        } else {
            assert(got_frames(log, 0) =~= got_frames(log.drop_last(), 0));
        }
    } else {
        assert(got_frames(log, 0) =~= plain_frames(got_pkts(log)));
    }
}

/// Every STOP_SENDING of the log is for a request stream.
#[verifier::opaque]
pub open spec fn stops_asked(log: Seq<TlsCall>) -> bool {
    let fs = got_frames(log, 0);
    forall|i: int| 0 <= i < fs.len() ==> ((#[trigger] fs[i]) matches SpecFrame::StopSending { stream_id, .. } ==> stream_id % 4 == 0)
}

/// So of an open connection: for any other stream the client's STOP_SENDING ends it, ours being the control stream alone (RFC 9000 §19.5, RFC
/// 9114 §6.2.1).
#[verifier::spinoff_prover]
pub proof fn lemma_stops_asked(v: SpecQuicServer)
    requires
        v.h3s.conn.v_phase_spec() is Open,
        acts_ok(v.tls.cfg, v.tls.tp, v.log),
        ran_ok(v.log, v.tls),
        unbroken(v),
        pkts_told(v),
        streams_took_log(v.h3s.conn, v.log),
        quic::h3_server_api::h3s_held_ok(v.h3s),
    ensures
        stops_asked(v.log),
{
    let c = v.h3s.conn;
    let fs = got_frames(v.log, 0);
    lemma_got_plain(v.log);
    lemma_rx_plain(c.rx_log);
    assert(fs == quic::rfc_conn::frames_of(quic::rfc_conn::rx_of(c.rx_log))) by {
        reveal(pkts_told);
    }
    reveal(clean);
    quic::rfc_stops::lemma_stops_known(quic::rfc_conn::ends_of(c), c.rx_log, c.out_log);
    reveal(stops_asked);
    assert(!stop_asked(fs, 3)) by {
        if v.h3s.started {
            reveal(streams_took_log);
            let c0 = choose|c0: SpecConn| c0.streams.streams is None && #[trigger] conn_rx_run(c0, c, fs);
            assert(c.streams.events.len() == 0) by {
                reveal(h3_on);
            }
            quic::h3s_fine::lemma_control_wanted(c0, v.h3s, fs);
        } else {
            assert(kept_on(v.log)) by {
                reveal(h3_on);
                lemma_kept_on(v.tls, v.log);
            }
            reveal(kept_on);
            assert forall|i: int| 0 <= i < fs.len() implies !((#[trigger] fs[i]) is StopSending) by {
                assert(!quic::permitted::gives_up(fs[i]));
            }
        }
    }
}

} // verus!
