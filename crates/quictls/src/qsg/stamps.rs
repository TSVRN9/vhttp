//! When each packet was processed, across the server's calls (master clause B10; RFC 9000 §13.2.5): a call at `now` logs each packet it
//! processes at `now` (`stamped`). So over a run the time an ACK frame's delay counts from is the server's own when the packet came.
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
use quic::api_spec::ld_sent::sent_more;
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

#[cfg(verus_keep_ghost)]
use super::feds::*;
#[cfg(verus_keep_ghost)]
use super::recs::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::{conn_fed, lemma_fed_kept};
#[cfg(verus_keep_ghost)]
use quic::api_spec::stamp::*;

verus! {

/// `stamped`, and the clock no further than `now`.
pub open spec fn stamp_on(a: SpecQuicServer, b: SpecQuicServer, now: u64) -> bool {
    stamped(a.h3s.conn, b.h3s.conn, now) && timed_to(a.h3s.conn, b.h3s.conn, now)
}

/// A call that received nothing.
proof fn lemma_stamp_fed(a: SpecQuicServer, b: SpecQuicServer, now: u64)
    requires
        conn_fed(a.h3s.conn, b.h3s.conn, None, 0),
        timed_to(a.h3s.conn, b.h3s.conn, 0),
    ensures
        stamp_on(a, b, now),
{
    reveal(conn_fed);
    let (x, y) = (a.h3s.conn.rx_log, b.h3s.conn.rx_log);
    if y.len() > x.len() {
        assert(None == Some(y[x.len() as int].path));
    }
    assert(y =~= y.take(x.len() as int));
    lemma_stamp_same(a.h3s.conn, b.h3s.conn, now);
}

proof fn lemma_stamp_then(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer, now: u64)
    requires
        stamp_on(a, b, now),
        stamp_on(b, c, now),
    ensures
        stamp_on(a, c, now),
{
    lemma_stamp_trans(a.h3s.conn, b.h3s.conn, c.h3s.conn, now);
}

proof fn lemma_stamp_refeed(o: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, n: SpecQuicServer)
    requires
        o.h3s.conn.rs is Some,
        h3s_step_refeed_kp(o.h3s, o.keys, o.kp, o.failed_lh, qs_nn(o), d, path, now, rand, n.h3s, n.kp, n.failed_lh),
    ensures
        stamp_on(o, n, now),
{
    lemma_recs_refeed(o, d, path, now, rand, n);
    reveal(h3s_step_refeed_kp);
    let (c0, c1) = (o.h3s.conn, n.h3s.conn);
    let rx = rx_of_kp(c0, seq![None, None, o.keys[2]], o.kp, o.failed_lh, qs_nn(o), d, now).0;
    if c1 == c0 {
        lemma_stamp_same(c0, c1, now);
    } else {
        lemma_stamp_datagram(c0, c1, path, quic::api_spec::pipe_step::again_len(c0, path, d), rx.packets, rx.error, now, rand);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_stamp_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        old.h3s.conn.rs is Some,
        receive_step(old, d, path, now, r, new, ev),
    ensures
        stamp_on(old, new, now),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    let (c0, c1, c2) = (old.h3s.conn, s1.h3s.conn, s2.h3s.conn);
    assert(stamp_on(old, s1, now) && conn_on(c0, c1)) by {
        reveal(h3s_step_receive_kp);
        let x = rx_of_kp(c0, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now);
        let w = quic::api_spec::pipe_step::pass_cx(c0, old.keys, qs_nn(old), d, path, now, r.conn);
        lemma_on_pipe(w, c0, x.0, x.1, x.2, c1, s1.kp, s1.failed_lh);
        lemma_timed_pipe(w, c0, x.0, x.1, x.2, c1, s1.kp, s1.failed_lh);
        lemma_stamp_pipe(w, c0, x.0, x.1, x.2, c1, s1.kp, s1.failed_lh);
    }
    lemma_stamp_fed(s1, s2, now);
    lemma_stamp_then(old, s1, s2, now);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_on_trans(c0, c1, c2);
        lemma_on_some(c0, c2);
        lemma_stamp_refeed(s2, d, path, now, r.refeed, s2b);
        lemma_recs_feed(s2b, s3, now, r, feed_max(d));
        lemma_feds_feed(s2b, s3, Level::OneRtt, true, now, r, feed_max(d));
        lemma_stamp_fed(s2b, s3, now);
        lemma_stamp_then(old, s2, s2b, now);
        lemma_stamp_then(old, s2b, s3, now);
    }
    lemma_stamp_ends(old, s3, s3c, SpecQuicServer { stash: new.stash, ..s3c }, new, now, ev);
}

/// The end of a call: AEAD_LIMIT_REACHED's check, then `settle`.
#[verifier::spinoff_prover]
proof fn lemma_stamp_ends(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer, c2: SpecQuicServer, d: SpecQuicServer, now: u64, ev: Seq<AppEvent>)
    requires
        stamp_on(a, b, now),
        qs_aead_close(b, c, now),
        c2.h3s == c.h3s,
        qs_ensures_settle(c2, d, Seq::empty(), ev),
    ensures
        stamp_on(a, d, now),
{
    lemma_recs_aead(b, c, now);
    lemma_feds_aead(b, c, now);
    lemma_stamp_fed(b, c, now);
    lemma_recs_settle(c2, d, Seq::empty(), ev);
    lemma_feds_settle(c2, d, Seq::empty(), ev);
    lemma_stamp_fed(c2, d, now);
    lemma_stamp_then(a, b, c, now);
    lemma_stamp_then(a, c, d, now);
}

/// `accept`: from the accepted connection, which processed nothing yet.
#[verifier::spinoff_prover]
pub proof fn lemma_stamp_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        forall|k: int| 0 <= k < q.h3s.conn.rx_log.len() ==> (#[trigger] q.h3s.conn.rx_log[k]).now == now,
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    let c0 = lemma_stamp_first(d, path, now, r.conn, tp, k, c);
    let a = SpecQuicServer { h3s: SpecH3Server { conn: c0, ..s2.h3s }, ..s2 };
    let b = SpecQuicServer { h3s: SpecH3Server { conn: c, ..s2.h3s }, ..s2 };
    lemma_stamp_fed(b, s2, now);
    lemma_stamp_then(a, b, s2, now);
    lemma_recs_settle(s2, q, Seq::empty(), ev);
    lemma_feds_settle(s2, q, Seq::empty(), ev);
    lemma_stamp_fed(s2, q, now);
    lemma_stamp_then(a, s2, q, now);
    reveal(stamped);
}

#[verifier::spinoff_prover]
proof fn lemma_stamp_first(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, k: Seq<Option<SpecKeyPair>>, c: SpecConn)
    -> (c0: SpecConn)
    requires
        accept_datagram_step(d, path, now, rand, tp, k, Some(c)),
    ensures
        c0.rx_log.len() == 0,
        c0.v_phase_spec() is Open,
        c0.now <= now,
        stamped(c0, c, now),
        timed_to(c0, c, now),
{
    hide(quic::api_spec::conn_step::conn_step_on_datagram);
    hide(quic::api::conn::conn_inv);
    reveal(accept_datagram_step);
    let f = choose|f: nat| #[trigger] quic::api_spec::pipe_step::accept_counted(d, path, now, rand, tp, k, c, f);
    reveal(quic::api_spec::pipe_step::accept_counted);
    let c0 = choose|c0: SpecConn| #[trigger] quic::api_spec::pipe_step::accept_mid(d, path, now, rand, tp, k, c0, c, f);
    let rx = quic::protect::rfc_open_datagram(d, quic::pipeline::rx_keys(k, false), seq![None, None, None]);
    let (m, kp, nn) = choose|m: SpecConn, kp: Option<quic::api_spec::p4d::SpecKeyPhase>, nn: SpecKeyPair| quic::api_spec::conn_step::conn_step_on_datagram(c0, m, path,
        d.len() as usize, rx.packets, rx.error, now, rand) && quic::api::conn::conn_inv(m) && #[trigger] quic::api_spec::passes::passes(
        quic::api_spec::pipe_step::accept_cx(d, path, now, rand, k, nn), m, rx.end, None, quic::api_spec::p4d_pipe::accept_failed(d, k), c, kp, f);
    let w = quic::api_spec::pipe_step::accept_cx(d, path, now, rand, k, nn);
    lemma_stamp_walk(c0, w, m, path, d.len() as usize, rx.packets, rx.error, now, rand, rx.end, quic::api_spec::p4d_pipe::accept_failed(d, k), c, kp, f);
    c0
}

/// What the first pass and those behind it stamped, from the connection before the datagram.
#[verifier::spinoff_prover]
proof fn lemma_stamp_walk(c0: SpecConn, w: quic::api_spec::passes::PassCx, m: SpecConn, path: PathId, len: usize, ps: Seq<quic::datagram::SpecPlain>,
    e: Option<(u64, quic::datagram::SpecPlain)>, now: u64, rand: Seq<u8>, off: nat, f0: nat, c: SpecConn, kp: Option<quic::api_spec::p4d::SpecKeyPhase>, f: nat)
    requires
        quic::api_spec::conn_step::conn_step_on_datagram(c0, m, path, len, ps, e, now, rand),
        quic::api_spec::passes::passes(w, m, off, None, f0, c, kp, f),
        w.now == now,
    ensures
        stamped(c0, c, now),
        timed_to(c0, c, now),
{
    lemma_timed_datagram(c0, m, path, len, ps, e, now, rand);
    lemma_stamp_datagram(c0, m, path, len, ps, e, now, rand);
    lemma_stamp_passes(c0, w, m, off, None, f0, c, kp, f);
    lemma_timed_passes(c0, w, m, off, None, f0, c, kp, f);
}

/// The stash's refeed in a pump.
#[verifier::spinoff_prover]
proof fn lemma_stamp_stash(v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand)
    requires
        v2.h3s.conn.rs is Some,
        pump_refeed(v2, v3, now, r),
    ensures
        stamp_on(v2, v3, now),
{
    lemma_recs_stash(v2, v3, now, r);
    reveal(pump_refeed);
    if v3 == (SpecQuicServer { stash: v3.stash, ..v2 }) {
        lemma_stamp_same(v2.h3s.conn, v3.h3s.conn, now);
    } else {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        lemma_stamp_refeed(v2, d, p, now, r.refeed, s2b);
        lemma_feds_feed(s2b, s3, Level::OneRtt, true, now, r, d.len());
        lemma_recs_feed(s2b, s3, now, r, d.len());
        lemma_stamp_fed(s2b, s3, now);
        lemma_recs_aead(s3, v3, now);
        lemma_feds_aead(s3, v3, now);
        lemma_stamp_fed(s3, v3, now);
        lemma_stamp_then(v2, s2b, s3, now);
        lemma_stamp_then(v2, s3, v3, now);
    }
}

/// Its CRYPTO feed.
proof fn lemma_pump_feed(v1: SpecQuicServer, v2: SpecQuicServer, now: u64, r: SpecRand)
    requires
        pump_feed(v1, v2, now, r),
    ensures
        conn_fed(v1.h3s.conn, v2.h3s.conn, None, 0),
        conn_on(v1.h3s.conn, v2.h3s.conn),
        timed_to(v1.h3s.conn, v2.h3s.conn, 0),
{
    reveal(pump_feed);
    if v2 == v1 {
        lemma_fed_kept(v1.h3s.conn, v2.h3s.conn, None, 0);
        lemma_on_refl(v1.h3s.conn);
    } else {
        let was = v1.v_conn_spec().v_live(PacketKind::OneRtt);
        let (l, ok, w, wb) = choose|l: Level, ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(v1, v2, l, now, r, was, quic::conn::B_PUMP as nat, ok, w, wb) && pump_level(v1, l);
        lemma_feds_fed(v1, v2, l, was, now, r, quic::conn::B_PUMP as nat, ok, w, wb);
    }
}

/// A pump's steps (`pump_step`'s clause).
#[verifier::spinoff_prover]
pub proof fn lemma_pump_stamps(v0: SpecQuicServer, va: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer,
    v4: SpecQuicServer, drained: bool, now: u64, r: SpecRand, ev: Seq<AppEvent>)
    requires
        v0.h3s.conn.rs is Some,
        v1.h3s.conn.now == quic::api_spec::ld_run::clamped(now, v0.h3s.conn.now),
        super::pump::drain_post(v0, va, drained),
        super::pump::step_post(va, v1),
        pump_feed(v1, v2, now, r),
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
    ensures
        stamp_on(v0, v4, now),
{
    let (c0, c1, c2) = (v0.h3s.conn, v1.h3s.conn, v2.h3s.conn);
    assert(stamp_on(v0, v1, now) && conn_on(c0, c1)) by {
        reveal(super::pump::drain_post);
        reveal(super::pump::step_post);
        lemma_on_backlog(c0, c1);
        lemma_stamp_same(c0, c1, now);
    }
    assert(stamp_on(v1, v2, now) && conn_on(c1, c2)) by {
        lemma_pump_feed(v1, v2, now, r);
        lemma_stamp_fed(v1, v2, now);
    }
    lemma_stamp_then(v0, v1, v2, now);
    lemma_on_trans(c0, c1, c2);
    lemma_on_some(c0, c2);
    lemma_stamp_stash(v2, v3, now, r);
    lemma_recs_settle(v3, v4, Seq::empty(), ev);
    lemma_feds_settle(v3, v4, Seq::empty(), ev);
    lemma_stamp_fed(v3, v4, now);
    lemma_stamp_then(v0, v2, v3, now);
    lemma_stamp_then(v0, v3, v4, now);
}

} // verus!
