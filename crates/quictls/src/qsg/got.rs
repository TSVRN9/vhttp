//! What the streams took, by the log (master clause A1): each call moves a connection's streams by the frames of the packets it
//! entered in the log, each once and in order, and no other (`conn_rx_run` of `got_frames`). So over a run what HTTP/3 has read of a
//! stream is what the log's packets carry there (`streams_took_log`, `lemma_log_read`). The frames are named by the log's own new
//! entries, not by a choice of packets beside it (`reads.rs`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_held::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::*;
use crate::api_spec::qs_view::*;
use crate::glue::*;
#[cfg(verus_keep_ghost)]
use super::reads::*;
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_rx::*;
use quic::api_spec::conn_view::SpecConn;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::h3s_held_ok;
#[cfg(verus_keep_ghost)]
use quic::h3s_rxall::h3s_read;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::reassembly::{rfc_contiguous, rfc_prefix, rfc_received};
#[cfg(verus_keep_ghost)]
use quic::streams::{chunks_in, fin_in};
use quic::tp::TransportParams;
use tls::flight::Level;

verus! {

/// A call from `o` to `n`: the streams took the frames of the packets it entered in the log.
#[verifier::opaque]
pub open spec fn took_logged(o: SpecQuicServer, n: SpecQuicServer) -> bool {
    &&& log_ext(o.log, n.log)
    &&& conn_rx_run(o.h3s.conn, n.h3s.conn, got_frames(n.log, o.log.len() as int))
}

/// A step that enters no packet and gives the streams none.
pub proof fn lemma_logged_quiet(o: SpecQuicServer, n: SpecQuicServer)
    requires
        no_rx(o.log, n.log),
        conn_rx_run(o.h3s.conn, n.h3s.conn, Seq::empty()),
    ensures
        took_logged(o, n),
{
    reveal(took_logged);
    lemma_got_frames_tls(o.log, n.log);
    assert(log_ext(o.log, n.log)) by {
        reveal(no_rx);
    }
}

pub proof fn lemma_logged_trans(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer)
    requires
        took_logged(a, b),
        took_logged(b, c),
    ensures
        took_logged(a, c),
{
    reveal(took_logged);
    let n = a.log.len() as int;
    lemma_ext_trans(a.log, b.log, c.log);
    assert(n <= b.log.len()) by {
        reveal(log_ext);
    }
    lemma_got_frames_cat(b.log, c.log, n);
    lemma_rx_run_trans(a.h3s.conn, b.h3s.conn, c.h3s.conn, got_frames(b.log, n), got_frames(c.log, b.log.len() as int));
}

/// A datagram's pass.
pub(super) proof fn lemma_logged_rx(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>)
    requires
        rx_logged(o, n, d),
    ensures
        took_logged(o, n),
{
    reveal(rx_logged);
    reveal(rx_ext);
    reveal(took_logged);
}

/// AEAD_LIMIT_REACHED's check, then `settle`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_logged_settle(s3: SpecQuicServer, s3c: SpecQuicServer, new: SpecQuicServer, now: u64, ev: Seq<AppEvent>)
    requires
        qs_aead_close(s3, s3c, now),
        qs_ensures_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev),
        qs_kp_glue(s3c, new),
    ensures
        took_logged(s3, s3c),
        took_logged(s3, new),
{
    lemma_reads_aead(s3, s3c, now);
    lemma_no_rx_refl(s3.log);
    lemma_logged_quiet(s3, s3c);
    lemma_reads_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
    lemma_logged_quiet(s3c, new);
    lemma_logged_trans(s3, s3c, new);
}

/// `receive`.
#[verifier::spinoff_prover]
pub proof fn lemma_got_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        took_logged(old, new),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_got_mid(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
}

#[verifier::spinoff_prover]
pub proof fn lemma_got_mid(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        took_logged(old, s3c),
        took_logged(old, new),
{
    lemma_logged_rx(old, s1, d);
    lemma_reads_feed(s1.h3s.conn, s2.h3s.conn);
    lemma_logged_quiet(s1, s2);
    lemma_logged_trans(old, s1, s2);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_logged_rx(s2, s2b, d);
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, feed_max(d), ok, w, wb);
        lemma_reads_feed(s2b.h3s.conn, s3.h3s.conn);
        lemma_logged_quiet(s2b, s3);
        lemma_logged_trans(old, s2, s2b);
        lemma_logged_trans(old, s2b, s3);
    }
    lemma_logged_settle(s3, s3c, new, now, ev);
    lemma_logged_trans(old, s3, s3c);
    lemma_logged_trans(old, s3, new);
}

/// The stash's refeed in a pump, or none.
#[verifier::spinoff_prover]
proof fn lemma_got_stash(v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand)
    requires
        pump_refeed(v2, v3, now, r),
    ensures
        took_logged(v2, v3),
{
    reveal(pump_refeed);
    lemma_no_rx_refl(v3.log);
    if v3 == (SpecQuicServer { stash: v3.stash, ..v2 }) {
        lemma_rx_run_refl(v2.h3s.conn);
        lemma_logged_quiet(v2, v3);
    } else {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, d.len(), ok, w, wb);
        lemma_logged_rx(v2, s2b, d);
        lemma_reads_feed(s2b.h3s.conn, s3.h3s.conn);
        lemma_logged_quiet(s2b, s3);
        lemma_reads_aead(s3, v3, now);
        lemma_logged_quiet(s3, v3);
        lemma_logged_trans(v2, s2b, s3);
        lemma_logged_trans(v2, s3, v3);
    }
}

/// `pump_backlog`.
#[verifier::spinoff_prover]
pub proof fn lemma_got_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
    ensures
        took_logged(old, new),
{
    reveal(pump_step);
    if old.v_conn_spec().v_phase_spec() is Open {
        let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer| #[trigger]
            pump_mid(old, now, r, new, ev, v1, v2, v3);
        lemma_got_pump_mid(old, now, r, new, ev, v1, v2, v3);
    } else {
        reveal(conn_rx_run);
        reveal(took_logged);
        reveal(crate::api_spec::qs_heard::log_by);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_got_pump_mid(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, v1: SpecQuicServer,
    v2: SpecQuicServer, v3: SpecQuicServer)
    requires
        pump_mid(old, now, r, new, ev, v1, v2, v3),
    ensures
        took_logged(old, v3),
        took_logged(old, new),
{
    lemma_rx_run_op(old.h3s.conn, v1.h3s.conn, None, None, None);
    lemma_logged_quiet(old, v1);
    if v2 == v1 {
        lemma_rx_run_refl(v1.h3s.conn);
    } else {
        reveal(pump_feed);
        lemma_reads_feed(v1.h3s.conn, v2.h3s.conn);
    }
    lemma_logged_quiet(v1, v2);
    lemma_got_stash(v2, v3, now, r);
    lemma_reads_settle(v3, new, Seq::empty(), ev);
    lemma_logged_quiet(v3, new);
    lemma_logged_trans(old, v1, v2);
    lemma_logged_trans(old, v2, v3);
    lemma_logged_trans(old, v3, new);
}

/// `accept`: from no stream, the frames of the packets that the log begins with.
#[verifier::spinoff_prover]
pub proof fn lemma_got_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        streams_took_log(q.h3s.conn, q.log),
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    assert(streams_took_log(s1.h3s.conn, s1.log)) by {
        reveal(born_logged);
    }
    lemma_reads_feed(s1.h3s.conn, s2.h3s.conn);
    lemma_logged_quiet(s1, s2);
    lemma_reads_settle(s2, q, Seq::empty(), ev);
    lemma_logged_quiet(s2, q);
    lemma_logged_trans(s1, s2, q);
    lemma_took_log_step(s1, q);
}

/// `streams_took_log` across a call.
pub proof fn lemma_took_log_step(o: SpecQuicServer, n: SpecQuicServer)
    requires
        streams_took_log(o.h3s.conn, o.log),
        took_logged(o, n),
    ensures
        streams_took_log(n.h3s.conn, n.log),
{
    reveal(took_logged);
    lemma_streams_took_step(o.h3s.conn, n.h3s.conn, o.log, n.log);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-2.2
//# Endpoints MUST be able to deliver stream data to an application as an
//# ordered byte stream.
/// Of stream `x` of connection `q`, HTTP/3 has read the first `h3s_read` bytes that the STREAM frames `fs` carry there, in order, and
/// an end it read is a FIN's: exactly those of a request stream it is receiving or a stream of the client's, a prefix of them of a
/// request whose head it has.
pub open spec fn stream_read_of(q: SpecQuicServer, fs: Seq<SpecFrame>, x: u64) -> bool {
    let v = q.h3s;
    let m = rfc_received(chunks_in(fs, x));
    let (n, fin) = h3s_read(v, x);
    let b = rfc_prefix(m, n);
    &&& n <= rfc_contiguous(m)
    &&& fin ==> fin_in(fs, x, n)
    &&& v.v_heard(x) == b
    &&& v.conn.streams.streams is Some ==> {
        &&& x % 4 == 0 && v.h3.v_req_receiving(x) ==> v.h3.v_req_hist(x).0 == b
        &&& x % 4 == 0 && v.h3.v_req_known(x) && v.h3.v_req_state(x)->0.head ==> v.h3.v_req_hist(x).0.is_prefix_of(b)
        &&& x % 4 == 2 && v.h3.v_uni_known(x) ==> v.h3.v_uni_hist(x).0 == b
    }
}

/// What HTTP/3 of an open connection has read of each stream is what the packets of its log carry there.
pub proof fn lemma_log_read(q: SpecQuicServer, x: u64)
    requires
        streams_took_log(q.h3s.conn, q.log),
        q.h3s.conn.v_phase_spec() is Open,
        h3s_held_ok(q.h3s),
    ensures
        stream_read_of(q, got_frames(q.log, 0), x),
{
    let fs = got_frames(q.log, 0);
    assert(took_all(q, fs)) by {
        reveal(streams_took_log);
        reveal(took_all);
    }
    lemma_took_read(q, fs, x);
}

} // verus!
