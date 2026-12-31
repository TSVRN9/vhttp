//! The path challenges a server sends (RFC 9000 §8.2.1): each is a slice of the random input of the call that started it,
//! no slice twice, and `transmit` puts the latest one started on a path, and no other, in a datagram on that path.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
use h3::message::SpecResponse;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_step::{conn_step_on_datagram, conn_step_on_reset_candidate, conn_step_on_timeout};
use quic::api_spec::conn_paths::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p4d_pipe::{h3s_step_receive_kp, h3s_step_refeed_kp, refeed_kp_step, rx_of_kp};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::pipe_step::{accept_datagram_step, pipe_mid};
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use quic::conn::{chals_from, chals_same, lemma_chals_ext, lemma_chals_kept};
use quic::datagram::{PathId, SpecOutDatagram};
use quic::frame::SpecFrame;
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::path::Paths;
use quic::payload::PacketKind;
use quic::route::CidUpdate;
use quic::tp::TransportParams;
#[allow(unused_imports)]
use tls::flight::Level;
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::{lemma_passes_keep, open_next_kp, pass_at, passes, PassCx};
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::pass_cx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::accept_cx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::accept_failed;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::conn_step_pass;
#[cfg(verus_keep_ghost)]
use quic::conn::lemma_chals_trans;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::SpecKeyPhase;
#[cfg(verus_keep_ghost)]
use crate::cids::{accept_rx, lemma_accept_by};

verus! {

pub open spec fn paths_of(q: SpecQuicServer) -> Paths {
    q.h3s.conn.paths.paths
}

/// The challenges started from `a` to `b` are slices of `r`'s draws for the datagram, then for a stashed one refed.
pub open spec fn started(a: Paths, b: Paths, r: SpecRand) -> bool {
    exists|m: Paths| #[trigger] chals_from(a, m, r.conn, 0, 4) && chals_from(m, b, r.refeed, 0, 4)
}

/// A new connection's: `r`'s draws for the datagram.
pub open spec fn started_new(b: Paths, r: SpecRand) -> bool {
    exists|a: Paths| #[trigger] chals_from(a, b, r.conn, 0, 4) && forall|q: PathId| #[trigger] a.chals(q) == Seq::<(int, Seq<u8>)>::empty()
}

proof fn lemma_none(a: Paths, b: Paths, rand: Seq<u8>)
    requires
        chals_same(a, b),
    ensures
        chals_from(a, b, rand, 0, 4),
{
    lemma_chals_kept(a, b, rand, 0);
    lemma_chals_ext(a, b, a, b, rand, 0, 4);
}

proof fn lemma_same_trans(a: Paths, b: Paths, c: Paths)
    requires
        chals_same(a, b),
        chals_same(b, c),
    ensures
        chals_same(a, c),
{
    assert forall|q: PathId| #[trigger] c.chals(q) == a.chals(q) by {
        assert(b.chals(q) == a.chals(q));
    }
}

/// The passes over the packets behind the first in error take the slices behind the first pass's.
proof fn lemma_passes_chals(o: Paths, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        chals_from(o, m.paths.paths, w.rand, 0, m.paths.chal_used as int),
        m.paths.chal_used <= 4,
    ensures
        chals_from(o, n.paths.paths, w.rand, 0, n.paths.chal_used as int),
        n.paths.chal_used <= 4,
{
    let inv = |x: SpecConn| chals_from(o, x.paths.paths, w.rand, 0, x.paths.chal_used as int) && x.paths.chal_used <= 4;
    assert forall|a: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, b: SpecConn| inv(a) && #[trigger] pass_at(w, a, z, k, g, b) implies inv(b) by {
        let r = open_next_kp(w, z, k, g);
        assert(conn_step_pass(a, b, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false));
        lemma_chals_trans(o, a.paths.paths, b.paths.paths, w.rand, 0, a.paths.chal_used as int, b.paths.chal_used as int);
    }
    lemma_passes_keep(w, m, off, kp, f, n, kp1, f1, inv);
}

/// The pipeline's pass over a datagram.
proof fn lemma_receive_pass(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s1: SpecQuicServer)
    requires
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
    ensures
        chals_from(paths_of(old), paths_of(s1), rand, 0, 4),
{
    reveal(h3s_step_receive_kp);
    let c0 = old.h3s.conn;
    let x = rx_of_kp(c0, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now);
    let w = pass_cx(c0, old.keys, qs_nn(old), d, path, now, rand);
    let (m, c1) = choose|m: SpecConn, c1: SpecConn| #[trigger] pipe_mid(w, c0, x.0, x.1, x.2, m, c1, s1.h3s.conn, s1.kp, s1.failed_lh);
    lemma_passes_chals(paths_of(old), w, m, x.0.end, x.1, x.2, c1, s1.kp, s1.failed_lh);
    lemma_chals_ext(paths_of(old), c1.paths.paths, paths_of(old), paths_of(s1), rand, c1.paths.chal_used as int, 4);
}

/// The refeed of a stashed one.
proof fn lemma_refeed_pass(s2: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s2b: SpecQuicServer)
    requires
        h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, rand, s2b.h3s, s2b.kp, s2b.failed_lh),
    ensures
        chals_from(paths_of(s2), paths_of(s2b), rand, 0, 4),
{
    reveal(h3s_step_refeed_kp);
    if s2b.h3s.conn == s2.h3s.conn {
        lemma_none(paths_of(s2), paths_of(s2b), rand);
    } else {
        lemma_chals_ext(paths_of(s2), paths_of(s2b), paths_of(s2), paths_of(s2b), rand, s2b.h3s.conn.paths.chal_used as int, 4);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_started_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        started(paths_of(old), paths_of(new), r),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_receive_pass(old, d, path, now, r.conn, s1);
    assert(v_fed_kept(s2.h3s.conn, s1.h3s.conn));
    let (o, p1, p2, p2b) = (paths_of(old), paths_of(s1), paths_of(s2), paths_of(s2b));
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_refeed_pass(s2, d, path, now, r.refeed, s2b);
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true,
            feed_max(d), ok, w, wb);
        assert(v_fed_kept(s3.h3s.conn, s2b.h3s.conn));
    } else {
        lemma_none(p2, p2b, r.refeed);
    }
    crate::qsg::kp::lemma_aead_close_kept(s3, s3c, now);
    crate::qsg::paths::lemma_settle_paths(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
    lemma_same_trans(p2b, paths_of(s3), paths_of(s3c));
    lemma_same_trans(p2b, paths_of(s3c), paths_of(new));
    lemma_chals_ext(o, p1, o, p2, r.conn, 4, 4);
    lemma_chals_ext(p2, p2b, p2, paths_of(new), r.refeed, 4, 4);
}

#[verifier::spinoff_prover]
pub proof fn lemma_started_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
    ensures
        started(paths_of(old), paths_of(new), r),
{
    reveal(pump_step);
    let (v2, v3) = choose|v2: SpecQuicServer, v3: SpecQuicServer| #[trigger] pump_chals(old, now, r, new, v2, v3);
    reveal(pump_refeed);
    let (o, p2, p3, n) = (paths_of(old), paths_of(v2), paths_of(v3), paths_of(new));
    lemma_none(o, p2, r.conn);
    if v3 == (SpecQuicServer { stash: v3.stash, ..v2 }) {
        lemma_same_trans(p2, p3, n);
        lemma_none(p2, n, r.refeed);
    } else {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        lemma_refeed_pass(v2, d, p, now, r.refeed, s2b);
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, d.len(), ok, w, wb);
        assert(v_fed_kept(s3.h3s.conn, s2b.h3s.conn));
        crate::qsg::kp::lemma_aead_close_kept(s3, v3, now);
        lemma_same_trans(paths_of(s2b), paths_of(s3), p3);
        lemma_same_trans(paths_of(s2b), p3, n);
        lemma_chals_ext(p2, paths_of(s2b), p2, n, r.refeed, 4, 4);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_started_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        started_new(paths_of(q), r),
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<quic::aead::SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    let x = lemma_accept_by(d, path, now, r.conn, tp, k, c);
    let c0 = x.c0;
    reveal(accept_datagram_step);
    assert(v_fed_kept(s2.h3s.conn, s1.h3s.conn));
    crate::qsg::paths::lemma_settle_paths(s2, q, Seq::empty(), ev);
    lemma_same_trans(paths_of(s1), paths_of(s2), paths_of(q));
    let a = c0.paths.paths;
    let w = accept_cx(d, path, now, r.conn, k, x.nn);
    lemma_passes_chals(a, w, x.m, accept_rx(d, k).end, None, accept_failed(d, k), c, x.kp, x.f);
    lemma_chals_ext(a, c.paths.paths, a, paths_of(q), r.conn, c.paths.chal_used as int, 4);
}

/// A timer starts at most one, from the first slice of its draw: the second validation of a path it fell back to (RFC 9000 §8.2.1).
#[verifier::spinoff_prover]
pub proof fn lemma_started_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        chals_from(paths_of(old), paths_of(new), rand, 0, 1),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    reveal(h3s_step_pump);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    let (a, mp, b) = (paths_of(old), m.conn.paths.paths, paths_of(new));
    assert(conn_timer_chals(old.h3s.conn, m.conn, rand));
    assert(chals_same(mp, b));
    lemma_chals_ext(a, mp, a, b, rand, 1, 1);
}

/// The other calls start none.
#[verifier::spinoff_prover]
pub proof fn lemma_started_never(old: SpecQuicServer, new: SpecQuicServer)
    ensures
        forall|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o) ==> chals_same(paths_of(old), paths_of(new)),
        forall|t: Seq<u8>, now: u64, e: Seq<AppEvent>| #[trigger] qs_reset_step(old, t, now, new, e) ==> chals_same(paths_of(old), paths_of(new)),
        forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) ==> chals_same(paths_of(old), paths_of(new)),
        qs_retire_step(old, new) ==> chals_same(paths_of(old), paths_of(new)),
        forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x) ==> chals_same(paths_of(old), paths_of(new)),
        forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) ==> chals_same(paths_of(old), paths_of(new)),
        forall|t: u64| #[trigger] qs_end_step(old, new, t) ==> chals_same(paths_of(old), paths_of(new)),
{
    let (a, b) = (paths_of(old), paths_of(new));
    assert forall|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o) implies chals_same(a, b) by {
        reveal(transmit_step);
        reveal(qs_tx_kp);
        reveal(h3s_step_transmit);
        let i = qs_updated(old, now, p is Some);
        let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
        crate::qsg::kp::lemma_aead_close_kept(i, m, now);
        lemma_same_trans(a, paths_of(m), b);
    }
    assert forall|t: Seq<u8>, now: u64, e: Seq<AppEvent>| #[trigger] qs_reset_step(old, t, now, new, e) implies chals_same(a, b) by {
        reveal(qs_reset_step);
        reveal(h3s_step_pump);
        let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, t, now)
            && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), e);
    }
    assert forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) implies chals_same(a, b) by {
        reveal(respond_step);
        reveal(h3s_step_send_response);
    }
}

/// A datagram's PATH_CHALLENGE frames carry the latest challenge started on its path.
#[verifier::spinoff_prover]
pub proof fn lemma_chals_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: PathId, out: Seq<u8>)
    requires
        transmit_step(old, now, new, Some(p), out),
    ensures
        ({
            let ps = new.h3s.conn.v_out_log().last().packets;
            forall|i: int, j: int|
                0 <= i < ps.len() && 0 <= j < ps[i].frames.len() ==> (#[trigger] ps[i].frames[j] matches SpecFrame::PathChallenge(y) ==> paths_of(
                    old).chals(p).len() > 0 && paths_of(old).chals(p).last().1 == y)
        }),
{
    reveal(transmit_step);
    reveal(qs_tx_kp);
    reveal(h3s_step_transmit);
    let i = qs_updated(old, now, true);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, Some(p), out);
    crate::qsg::kp::lemma_aead_close_kept(i, m, now);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg) && dg is Some
        && (dg matches Some(x) ==> Some(p) == Some(x.path));
    let d = dg->0;
    assert(new.h3s.conn.v_out_log().last() == d);
    assert(paths_of(m).chals(p) == paths_of(old).chals(p));
}

} // verus!
