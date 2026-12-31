//! What the connection has sent, over the server's calls (master clause B): `transmit` adds the one datagram it returned to
//! the connection's log (`v_out_log`), and no other call adds any.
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
use quic::api_spec::conn_rx::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_phase_spec, lemma_unfold_v_streams_view};
#[allow(unused_imports)]
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::*;
#[allow(unused_imports)]
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::{accept_datagram_step, pipe_mid};
#[cfg(verus_keep_ghost)]
use quic::conn::taken_frames;
#[allow(unused_imports)]
use quic::datagram::{PathId, SpecOutDatagram, SpecPlain};
#[allow(unused_imports)]
use quic::frame::SpecFrame;
#[allow(unused_imports)]
use quic::h3_server_api::SendError;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::h3s_held_ok;
#[cfg(verus_keep_ghost)]
use quic::h3s_rxall::h3s_read;
#[cfg(verus_keep_ghost)]
use quic::h3s_rxrun::lemma_run_read;
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[allow(unused_imports)]
use quic::route::CidUpdate;
#[cfg(verus_keep_ghost)]
use quic::reassembly::{rfc_contiguous, rfc_prefix, rfc_received};
#[cfg(verus_keep_ghost)]
use quic::streams::{chunks_in, fin_in};
#[allow(unused_imports)]
use quic::tp::TransportParams;
#[allow(unused_imports)]
use tls::flight::Level;

#[cfg(verus_keep_ghost)]
use quic::header::rfc_long_header;
#[allow(unused_imports)]
use quic::header::{LongType, SpecHeader};
#[cfg(verus_keep_ghost)]
use crate::cids::{lemma_accept_by, lemma_accept_moved};
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::pass_cx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::{lemma_pass_moved, lemma_passes_moved};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log;

#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::passes;

verus! {

/// No datagram was sent from `a` to `b`.
pub open spec fn sent_none(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    b.h3s.conn.v_out_log() == a.h3s.conn.v_out_log()
}

proof fn lemma_sent_settle(o: SpecQuicServer, n: SpecQuicServer, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        qs_ensures_settle(o, n, a0, a1),
    ensures
        sent_none(o, n),
{
    reveal(h3s_step_pump);
}

proof fn lemma_sent_aead(o: SpecQuicServer, n: SpecQuicServer, now: u64)
    requires
        qs_aead_close(o, n, now) || qs_poll_close(o, n, now),
    ensures
        sent_none(o, n),
{
}

proof fn lemma_sent_refeed(o: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, n: SpecQuicServer)
    requires
        h3s_step_refeed_kp(o.h3s, o.keys, o.kp, o.failed_lh, qs_nn(o), d, path, now, rand, n.h3s, n.kp, n.failed_lh),
    ensures
        sent_none(o, n),
{
    reveal(h3s_step_refeed_kp);
}

/// The pipeline's steps over a datagram send nothing.
#[verifier::spinoff_prover]
proof fn lemma_sent_pass(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s1: SpecQuicServer)
    requires
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
    ensures
        sent_none(old, s1),
{
    reveal(h3s_step_receive_kp);
    let c0 = old.h3s.conn;
    let x = rx_of_kp(c0, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now);
    let w = pass_cx(c0, old.keys, qs_nn(old), d, path, now, rand);
    let (m, c1) = choose|m: SpecConn, c1: SpecConn| #[trigger] pipe_mid(w, c0, x.0, x.1, x.2, m, c1, s1.h3s.conn, s1.kp, s1.failed_lh);
    lemma_pass_moved(c0, m, path, d.len() as usize, x.0.packets, x.0.error, now, rand, true);
    lemma_passes_moved(c0, w, m, x.0.end, x.1, x.2, c1, s1.kp, s1.failed_lh);
    lemma_unfold_v_out_log(c0);
    lemma_unfold_v_out_log(c1);
    lemma_unfold_v_out_log(s1.h3s.conn);
}

#[verifier::spinoff_prover]
pub proof fn lemma_sent_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        sent_none(old, new),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_sent_pass(old, d, path, now, r.conn, s1);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_sent_refeed(s2, d, path, now, r.refeed, s2b);
    }
    lemma_sent_aead(s3, s3c, now);
    lemma_sent_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
}

/// `transmit` adds the datagram it returned to the log, and nothing if it returned none.
pub proof fn lemma_sent_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        p is None ==> sent_none(old, new),
        p matches Some(q) ==> new.h3s.conn.v_out_log().len() > 0 && new.h3s.conn.v_out_log().last().path == q && new.h3s.conn.v_out_log()
            == old.h3s.conn.v_out_log().push(new.h3s.conn.v_out_log().last()),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, out);
    lemma_sent_aead(i, m, now);
    reveal(qs_tx_kp);
}

pub proof fn lemma_sent_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        sent_none(old, new),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    reveal(h3s_step_pump);
}

proof fn lemma_sent_stash(v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand)
    requires
        pump_refeed(v2, v3, now, r),
    ensures
        sent_none(v2, v3),
{
    reveal(pump_refeed);
    if v3 != (SpecQuicServer { stash: v3.stash, ..v2 }) {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        lemma_sent_refeed(v2, d, p, now, r.refeed, s2b);
        lemma_sent_aead(s3, v3, now);
    }
}

/// A pump's steps send nothing (`pump_step`'s clause).
pub proof fn lemma_pump_sent(v0: SpecQuicServer, va: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer,
    v4: SpecQuicServer, drained: bool, now: u64, r: SpecRand, ev: Seq<AppEvent>)
    requires
        super::pump::drain_post(v0, va, drained),
        super::pump::step_post(va, v1),
        pump_feed(v1, v2, now, r),
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
    ensures
        sent_none(v0, v4),
{
    reveal(super::pump::drain_post);
    reveal(super::pump::step_post);
    reveal(pump_feed);
    lemma_sent_stash(v2, v3, now, r);
    lemma_sent_settle(v3, v4, Seq::empty(), ev);
}

pub proof fn lemma_sent_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
    ensures
        sent_none(old, new),
{
    reveal(pump_step);
}

pub proof fn lemma_sent_reset(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, tail, now, new, ev),
    ensures
        sent_none(old, new),
{
    reveal(qs_reset_step);
    reveal(h3s_step_pump);
}

/// The shell's own calls send nothing (`poll_cid_updates`, `retire`, `send_response`; a stopping server's `goaway`, `end`).
pub proof fn lemma_sent_shell(old: SpecQuicServer, new: SpecQuicServer, out: Seq<CidUpdate>, id: u64, resp: SpecResponse, fin: bool,
    ev: Seq<AppEvent>, rr: Result<(), SendError>, now: u64)
    ensures
        qs_poll_cids_step(old, new, out) ==> sent_none(old, new),
        qs_retire_step(old, new) ==> sent_none(old, new),
        respond_step(old, id, resp, fin, new, ev, rr) ==> sent_none(old, new),
        qs_goaway_step(old, new, ev) ==> sent_none(old, new),
        qs_end_step(old, new, now) ==> sent_none(old, new),
{
    reveal(respond_step);
    reveal(h3s_step_send_response);
    reveal(h3s_step_shutdown);
}

/// Packet `p` begins a connection: a client's Initial for the connection ID its keys are from (RFC 9000 §7.2), which datagram
/// `d` holds at offset `off`; it opens, or is a connection error `code`.
#[verifier::opaque]
pub open spec fn first_packet(d: Seq<u8>, p: SpecPlain, off: nat, code: Option<u64>) -> bool {
    &&& p.kind is Initial && p.dcid.len() >= 8
    &&& rfc_long_header(d) matches Some(SpecHeader::Long { ty: LongType::Initial, dcid, .. }) && dcid == p.dcid
    &&& match quic::protect::rfc_unprotect(d.skip(off as int), quic::pipeline::rx_keys(accept_keys(d), false), seq![None, None, None]) {
        Ok((Some(q), _)) => q == p && code is None,
        Ok((None, _)) => false,
        Err((e, q)) => q == p && code == Some(e),
    }
}

/// The packet a connection begins with: the first of its datagram that opens, at offset `r.1`, or, if none does, the last in error (`r.2`).
pub proof fn lemma_first_packet(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    -> (x: (SpecPlain, nat, Option<u64>))
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        first_packet(d, x.0, x.1, x.2),
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    lemma_first_accepted(d, path, now, r.conn, tp, c)
}

/// `lemma_first_packet` from the connection's own step (split for the rlimit).
/// The connection the datagram made, for its first packet or the header of its first error.
#[verifier::spinoff_prover]
proof fn lemma_first_made(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, c: SpecConn) -> (c0: SpecConn)
    requires
        accept_datagram_step(d, path, now, rand, tp, accept_keys(d), Some(c)),
    ensures
        ({
            let rx = crate::cids::accept_rx(d, accept_keys(d));
            let p = if rx.packets.len() > 0 { rx.packets[0] } else { rx.error->Some_0.1 };
            &&& d.len() <= quic::aead::MAX_UDP_PAYLOAD
            &&& rx.packets.len() > 0 || rx.error is Some
            &&& rfc_long_header(d) matches Some(SpecHeader::Long { ty: LongType::Initial, dcid, .. }) && dcid == p.dcid
            &&& conn_step_accept(p, d.len() as usize, path, now, rand, tp, Some(c0))
        }),
{
    hide(conn_step_accept);
    hide(quic::protect::rfc_open_datagram);
    hide(conn_step_on_datagram);
    hide(passes);
    hide(conn_inv);
    let y = lemma_accept_by(d, path, now, rand, tp, accept_keys(d), c);
    reveal(accept_datagram_step);
    y.c0
}

#[verifier::spinoff_prover]
proof fn lemma_first_accepted(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, c: SpecConn) -> (x: (SpecPlain, nat,
    Option<u64>))
    requires
        accept_datagram_step(d, path, now, rand, tp, accept_keys(d), Some(c)),
    ensures
        first_packet(d, x.0, x.1, x.2),
{
    hide(conn_step_accept);
    hide(quic::protect::rfc_unprotect);
    hide(quic::protect::rfc_open_datagram);
    let c0 = lemma_first_made(d, path, now, rand, tp, c);
    reveal(quic::protect::rfc_open_datagram);
    let ks = quic::pipeline::rx_keys(accept_keys(d), false);
    let lg = seq![None, None, None];
    let rx = quic::protect::open_from(d, 0, ks, lg);
    let p = if rx.0.len() > 0 { rx.0[0] } else { rx.1->Some_0.1 };
    lemma_first_initial(p, d.len() as usize, path, now, rand, tp, c0);
    let off = lemma_first_of(d, 0, ks, lg);
    reveal(first_packet);
    if rx.0.len() > 0 {
        (p, off, None)
    } else {
        (p, off, Some(rx.1->Some_0.0))
    }
}

/// `Connection::accept` takes a client's Initial only.
proof fn lemma_first_initial(p: SpecPlain, n: usize, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, c0: SpecConn)
    requires
        conn_step_accept(p, n, path, now, rand, tp, Some(c0)),
    ensures
        p.kind is Initial,
        p.dcid.len() >= 8,
{
}

/// Where the first packet of `open_from`, or if it opens none its error, begins.
#[verifier::spinoff_prover]
proof fn lemma_first_of(d: Seq<u8>, off: nat, ks: Seq<Option<SpecKeyPair>>, lg: Seq<Option<u64>>) -> (o: nat)
    requires
        ({
            let r = quic::protect::open_from(d, off, ks, lg);
            r.0.len() > 0 || r.1 is Some
        }),
    ensures
        ({
            let r = quic::protect::open_from(d, off, ks, lg);
            let u = quic::protect::rfc_unprotect(d.skip(o as int), ks, lg);
            if r.0.len() > 0 {
                u matches Ok((Some(p), _)) && p == r.0[0]
            } else {
                u == Err::<(Option<SpecPlain>, nat), (u64, SpecPlain)>(r.1->Some_0)
            }
        }),
    decreases d.len() - off,
{
    match quic::protect::rfc_unprotect(d.skip(off as int), ks, lg) {
        Ok((None, n)) => lemma_first_of(d, off + n, ks, lg),
        Ok((Some(q), n)) => {
            if quic::walk_own::first_id(d, q.dcid) {
                assert((seq![q] + quic::protect::open_from(d, off + n, ks, lg).0)[0] == q);
                off
            } else {
                lemma_first_of(d, off + n, ks, lg)
            }
        },
        Err(e) => {
            let n = quic::protect::front_len(d.skip(off as int));
            // an error to the datagram's own connection ID ends the walk; another's is stepped over (RFC 9000 §12.2)
            if n == 0 || off + n > d.len() || quic::walk_own::first_id(d, e.1.dcid) {
                off
            } else {
                lemma_first_of(d, off + n, ks, lg)
            }
        },
    }
}

/// The acceptance's middle states: the connection just made sent nothing, and the settling that ends it sends nothing.
#[verifier::spinoff_prover]
proof fn lemma_accept_mids(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>, k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer)
    requires
        crate::api_spec::qs_step::accept_mid(d, path, now, r, tp, q, ev, k, c, s1, s2),
    ensures
        q.h3s.conn.v_out_log() == Seq::<SpecOutDatagram>::empty(),
{
    let x = lemma_accept_by(d, path, now, r.conn, tp, k, c);
    lemma_accept_moved(d, path, now, r.conn, tp, k, c, x);
    reveal(accept_datagram_step);
    lemma_unfold_v_out_log(x.c0);
    lemma_sent_settle(s2, q, Seq::empty(), ev);
}

proof fn lemma_accept_opened(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>) -> (z: (
    Seq<Option<SpecKeyPair>>, SpecConn, SpecQuicServer, SpecQuicServer))
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        accept_mid_kp(d, path, now, r, tp, q, ev, z.0, z.1, z.2, z.3),
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    (k, c, s1, s2)
}

/// A connection just accepted has sent nothing.
pub proof fn lemma_sent_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        q.h3s.conn.v_out_log() == Seq::<SpecOutDatagram>::empty(),
{
    let z = lemma_accept_opened(d, path, now, r, tp, q, ev);
    assert(crate::api_spec::qs_step::accept_mid(d, path, now, r, tp, q, ev, z.0, z.1, z.2, z.3)) by {
        reveal(accept_mid_kp);
    }
    lemma_accept_mids(d, path, now, r, tp, q, ev, z.0, z.1, z.2, z.3);
}

} // verus!
