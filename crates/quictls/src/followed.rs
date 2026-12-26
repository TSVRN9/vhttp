//! A connection follows its client (RFC 9000 §9.3), over the server's calls: `quic::api_spec::followed::rx_followed` from before a call to
//! after it. Only the pipeline's passes over a datagram process packets; TLS's steps, HTTP/3's pump and a close move no path.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::*;
use crate::api_spec::qs_view::*;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::*;
use quic::api_spec::followed::*;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::api_spec::p4d_pipe::*;
use quic::api_spec::pipe_step::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::refusals::{rec_tied, recs_plain};
use quic::cid::LOCAL_CID_LEN;
use quic::datagram::{PathId, SpecPlain};
use quic::h3s_event::AppEvent;
use quic::header::rfc_header;
use quic::payload::PacketKind;
use quic::protect::*;
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::marked_pkts;
use tls::flight::Level;

verus! {

/// What a pass over a datagram says of the packets it processed: the connection followed the last, and each came under keys it had.
pub open spec fn passed(o: SpecConn, n: SpecConn, path: PathId) -> bool {
    &&& rx_followed(o, n, path)
    &&& o.rx_log.len() <= n.rx_log.len()
    &&& n.rx_log.len() == o.rx_log.len() ==> n.rx_log == o.rx_log
    &&& n.rx_log.len() > o.rx_log.len() ==> o.v_live(n.rx_log.last().p.kind)
}

/// A step that processes no packet and moves no path.
pub open spec fn stood(o: SpecConn, n: SpecConn) -> bool {
    &&& n.v_phase_spec() is Open ==> o.v_phase_spec() is Open
    &&& n.rx_log == o.rx_log
    &&& n.paths.paths == o.paths.paths
}

proof fn lemma_marked_live(o: SpecConn, path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        forall|i: int| 0 <= i < took.len() && #[trigger] took[i] ==> o.v_live(ps[i].kind),
    ensures
        ({
            let a = marked_pkts(path, now, sent, ps, took);
            a.len() > 0 ==> o.v_live(a.last().p.kind)
        }),
    decreases took.len(),
{
    if took.len() > 0 {
        let t = took.drop_last();
        assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] implies o.v_live(ps[i].kind) by {
            assert(took[i]);
        }
        lemma_marked_live(o, path, now, sent, ps, t);
        assert(took.last() == took[took.len() - 1]);
    }
}

/// `on_datagram`.
#[verifier::spinoff_prover]
proof fn lemma_passed_dgram(o: SpecConn, n: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>)
    requires
        conn_step_on_datagram(o, n, path, len, ps, e, now, rand),
        n.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        o.v_phase_spec() is Open ==> rec_tied(o) && recs_plain(o),
    ensures
        passed(o, n, path),
{
    hide(conn_step_on_datagram);
    let took = crate::qsg::logrx::lemma_rx_took(o, n, path, len, ps, e, now, rand);
    let (t, sent) = (quic::rfc_conn::rx_time(o, now), o.out_log.len());
    lemma_dgram_followed(o, n, path, len, t, sent, ps, e, took);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_dgram_in(n, o, ps, took, e);
    lemma_marked_live(o, path, t, sent, ps, took);
    let a = marked_pkts(path, t, sent, ps, took);
    if a.len() == 0 {
        assert(o.rx_log + a =~= o.rx_log);
    } else {
        assert((o.rx_log + a).last() == a.last());
    }
}

/// The pipeline's pass over a datagram.
#[verifier::spinoff_prover]
proof fn lemma_passed_receive(o: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, n: SpecQuicServer)
    requires
        h3s_step_receive_kp(o.h3s, o.keys, o.kp, o.failed_lh, qs_nn(o), d, path, now, rand, n.h3s, n.kp, n.failed_lh),
        rx_logged(o, n, d),
    ensures
        passed(o.h3s.conn, n.h3s.conn, path),
{
    hide(conn_step_on_datagram);
    reveal(h3s_step_receive_kp);
    reveal(recs_told);
    reveal(rx_logged);
    let rx = rx_of_kp(o.h3s.conn, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now).0;
    let c = choose|c: SpecConn| #[trigger] pipe_mid(o.h3s.conn, rx, d, path, now, rand, c, n.h3s.conn);
    lemma_opens_only(o.h3s.conn, c, path, d.len() as usize, rx.packets, rx.error, now, rand);
    lemma_passed_dgram(o.h3s.conn, c, path, d.len() as usize, rx.packets, rx.error, now, rand);
    if !(n.h3s.conn.v_phase_spec() is Open) {
        reveal(rx_followed);
    } else {
        lemma_followed_quiet(o.h3s.conn, c, n.h3s.conn, path);
    }
}

/// A connection that a datagram leaves open was open.
proof fn lemma_opens_only(o: SpecConn, n: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>)
    requires
        conn_step_on_datagram(o, n, path, len, ps, e, now, rand),
    ensures
        n.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
{
}

/// The refeed of a stashed one.
#[verifier::spinoff_prover]
proof fn lemma_passed_refeed(o: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, n: SpecQuicServer)
    requires
        h3s_step_refeed_kp(o.h3s, o.keys, o.kp, o.failed_lh, qs_nn(o), d, path, now, rand, n.h3s, n.kp, n.failed_lh),
        rx_logged(o, n, d),
    ensures
        passed(o.h3s.conn, n.h3s.conn, path),
{
    reveal(h3s_step_refeed_kp);
    reveal(recs_told);
    reveal(rx_logged);
    let (c, c2) = (o.h3s.conn, n.h3s.conn);
    if c2 == c {
        reveal(rx_followed);
    } else {
        let rx = rx_of_kp(c, seq![None, None, o.keys[2]], o.kp, o.failed_lh, qs_nn(o), d, now).0;
        lemma_passed_dgram(c, c2, path, 0, rx.packets, rx.error, now, rand);
    }
}

/// AEAD_LIMIT_REACHED's check.
proof fn lemma_stood_aead(o: SpecQuicServer, n: SpecQuicServer, now: u64)
    requires
        qs_aead_close(o, n, now),
    ensures
        stood(o.h3s.conn, n.h3s.conn),
{
    crate::qsg::kp::lemma_aead_close_kept(o, n, now);
}

/// `settle`.
proof fn lemma_stood_settle(o: SpecQuicServer, n: SpecQuicServer, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        qs_ensures_settle(o, n, a0, a1),
    ensures
        stood(o.h3s.conn, n.h3s.conn),
{
    reveal(h3s_step_pump);
    let m = choose|m: SpecH3Server| #[trigger] h3s_step_pump(o.h3s, m, a0, a1) && quic::h3_server_api::h3s_start_ok(o.h3s, m) && (n.h3s == m
        || !(m.conn.v_phase_spec() is Open) && quic::api::conn::conn_step_crypto_drop(m.conn, n.h3s.conn) && h3s_conn_only(m, n.h3s));
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_keeps_later(m.conn, o.h3s.conn);
}

/// `receive`: the connection followed the last packet it processed, if that was the newest 1-RTT one.
#[verifier::spinoff_prover]
pub proof fn lemma_followed_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        rx_followed(old.h3s.conn, new.h3s.conn, path),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    let (a, b, c) = (old.h3s.conn, s1.h3s.conn, s2.h3s.conn);
    lemma_passed_receive(old, d, path, now, r.conn, s1);
    assert(v_fed_kept(c, b));
    lemma_followed_quiet(a, b, c, path);
    if !a.v_live(PacketKind::OneRtt) && c.v_live(PacketKind::OneRtt) {
        lemma_passed_refeed(s2, d, path, now, r.refeed, s2b);
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true,
            feed_max(d), ok, w, wb);
        assert(v_fed_kept(s3.h3s.conn, s2b.h3s.conn));
        lemma_followed_next(a, c, s2b.h3s.conn, path);
        lemma_followed_quiet(a, s2b.h3s.conn, s3.h3s.conn, path);
    }
    lemma_stood_aead(s3, s3c, now);
    lemma_followed_quiet(a, s3.h3s.conn, s3c.h3s.conn, path);
    lemma_stood_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
    lemma_followed_quiet(a, s3c.h3s.conn, new.h3s.conn, path);
}

/// The stash's refeed in a pump, or none.
#[verifier::spinoff_prover]
proof fn lemma_passed_stash(o: SpecQuicServer, n: SpecQuicServer, now: u64, r: SpecRand, path: PathId)
    requires
        pump_refeed(o, n, now, r),
        stash_path(o) matches Some(p) ==> p == path,
    ensures
        rx_followed(o.h3s.conn, n.h3s.conn, path),
        o.h3s.conn.rx_log.len() <= n.h3s.conn.rx_log.len(),
        n.h3s.conn.rx_log.len() == o.h3s.conn.rx_log.len() ==> n.h3s.conn.rx_log == o.h3s.conn.rx_log,
{
    reveal(pump_refeed);
    if n == (SpecQuicServer { stash: n.stash, ..o }) {
        reveal(rx_followed);
    } else {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(o, s3, now, r, d, p, s2b) && qs_aead_close(s3, n, now);
        lemma_passed_refeed(o, d, p, now, r.refeed, s2b);
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, d.len(), ok, w, wb);
        assert(v_fed_kept(s3.h3s.conn, s2b.h3s.conn));
        lemma_followed_quiet(o.h3s.conn, s2b.h3s.conn, s3.h3s.conn, path);
        lemma_stood_aead(s3, n, now);
        lemma_followed_quiet(o.h3s.conn, s3.h3s.conn, n.h3s.conn, path);
    }
}

/// `pump_mid`'s steps before the refeed.
#[verifier::spinoff_prover]
proof fn lemma_stood_early(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, v1: SpecQuicServer, v2: SpecQuicServer,
    v3: SpecQuicServer)
    requires
        pump_mid(old, now, r, new, ev, v1, v2, v3),
    ensures
        stood(old.h3s.conn, v2.h3s.conn),
{
    hide(qs_ensures_settle);
    if v2 != v1 {
        reveal(pump_feed);
    }
}

/// `pump_backlog`'s steps on an open connection.
#[verifier::spinoff_prover]
proof fn lemma_followed_mid(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, v1: SpecQuicServer, v2: SpecQuicServer,
    v3: SpecQuicServer, path: PathId)
    requires
        pump_mid(old, now, r, new, ev, v1, v2, v3),
        stash_path(old) matches Some(p) ==> p == path,
    ensures
        rx_followed(old.h3s.conn, new.h3s.conn, path),
{
    hide(qs_ensures_settle);
    hide(conn_step_backlog_step);
    hide(qs_kp_glue);
    let (a, b) = (old.h3s.conn, v2.h3s.conn);
    lemma_stood_early(old, now, r, new, ev, v1, v2, v3);
    lemma_passed_stash(v2, v3, now, r, path);
    lemma_followed_next(a, b, v3.h3s.conn, path);
    lemma_stood_settle(v3, new, Seq::empty(), ev);
    lemma_followed_quiet(a, v3.h3s.conn, new.h3s.conn, path);
}

/// `pump_backlog`: only the stash's refeed processes packets.
#[verifier::spinoff_prover]
pub proof fn lemma_followed_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat), path: PathId)
    requires
        pump_step(old, now, r, new, ev, prog),
        stash_path(old) matches Some(p) ==> p == path,
    ensures
        rx_followed(old.h3s.conn, new.h3s.conn, path),
{
    hide(pump_mid);
    reveal(pump_step);
    if new.v_conn_spec().v_phase_spec() is Open {
        let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer| #[trigger]
            pump_mid(old, now, r, new, ev, v1, v2, v3);
        lemma_followed_mid(old, now, r, new, ev, v1, v2, v3, path);
    } else {
        reveal(rx_followed);
    }
}

} // verus!
