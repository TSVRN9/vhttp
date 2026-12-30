//! A connection follows its client (RFC 9000 §9.3), over the server's calls: `quic::api_spec::followed::rx_followed` from before a call to
//! after it. Only the pipeline's passes over a datagram process packets; TLS's steps, HTTP/3's pump and a close move no path.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::*;
use crate::api_spec::qs_view::*;
use quic::api_spec::conn_paths::ids_stand;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::*;
use quic::api_spec::followed::*;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::api_spec::p4d_pipe::*;
use quic::api_spec::pipe_step::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::{first_ok, lemma_first_pass, lemma_open_next, open_next_kp, pass_at, pass_due, passes, PassCx};
#[cfg(verus_keep_ghost)]
use quic::protect::SpecRx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::opened::packet_at;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::SpecKeyPhase;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::refusals::{rec_tied, recs_plain};
#[cfg(verus_keep_ghost)]
use quic::api_spec::walk_gen::{lemma_walk_ends, short_ends};
use quic::cid::LOCAL_CID_LEN;
use quic::datagram::{PathId, SpecPlain};
use quic::h3s_event::AppEvent;
use quic::header::rfc_header;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::pipeline::rx_keys;
use quic::protect::*;
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::marked_pkts;
use tls::flight::Level;

verus! {

/// Of the packets that `n` processed since `o`, only the last may be a 1-RTT packet.
#[verifier::opaque]
pub open spec fn rx_ends(o: SpecConn, n: SpecConn) -> bool {
    &&& o.rx_log.len() <= n.rx_log.len()
    &&& forall|i: int| o.rx_log.len() <= i < n.rx_log.len() - 1 ==> !((#[trigger] n.rx_log[i]).p.kind is OneRtt)
}

/// What a pass over a datagram says of the packets it processed: the connection followed the last, which alone may be a 1-RTT packet, and
/// each came under keys it had.
#[verifier::opaque]
pub open spec fn passed(o: SpecConn, n: SpecConn, path: PathId) -> bool {
    &&& rx_followed(o, n, path)
    &&& rx_ends(o, n)
    &&& o.rx_log.is_prefix_of(n.rx_log)
    &&& forall|i: int| o.rx_log.len() <= i < n.rx_log.len() ==> o.v_live((#[trigger] n.rx_log[i]).p.kind)
}

/// A step that processes no packet and moves no path.
pub open spec fn stood(o: SpecConn, n: SpecConn) -> bool {
    &&& n.v_phase_spec() is Open ==> o.v_phase_spec() is Open
    &&& n.rx_log == o.rx_log
    &&& n.paths.paths == o.paths.paths
    &&& ids_stand(n.cids.peer_cids, o.cids.peer_cids) && n.hs.hs_path == o.hs.hs_path
}

/// What a call says of the packets it processed on `path`.
pub open spec fn came_along(o: SpecConn, n: SpecConn, path: PathId) -> bool {
    rx_followed(o, n, path) && rx_ends(o, n)
}

proof fn lemma_told_quiet(a: SpecConn, b: SpecConn, c: SpecConn, path: PathId)
    requires
        came_along(a, b, path),
        stood(b, c),
    ensures
        came_along(a, c, path),
        passed(a, b, path) ==> passed(a, c, path),
{
    reveal(rx_ends);
    reveal(passed);
    lemma_followed_quiet(a, b, c, path);
}

/// None processed.
proof fn lemma_told_none(a: SpecConn, b: SpecConn, path: PathId)
    requires
        stood(a, b),
    ensures
        came_along(a, b, path),
        passed(a, b, path),
{
    reveal(rx_ends);
    reveal(passed);
    reveal(rx_followed);
}

/// A pass after one that had no 1-RTT keys.
proof fn lemma_told_next(a: SpecConn, b: SpecConn, c: SpecConn, path: PathId)
    requires
        passed(a, b, path),
        !a.v_live(PacketKind::OneRtt),
        passed(b, c, path),
        c.v_phase_spec() is Open ==> b.v_phase_spec() is Open,
    ensures
        came_along(a, c, path),
{
    reveal(rx_ends);
    reveal(passed);
    let (x, y) = (b.rx_log, c.rx_log);
    assert forall|i: int| 0 <= i < x.len() implies #[trigger] y[i] == x[i] by {
        assert(y.take(x.len() as int)[i] == y[i]);
    }
    if y.len() == x.len() {
        assert(y =~= x);
    }
    lemma_followed_next(a, b, c, path);
}

proof fn lemma_passed_told(a: SpecConn, b: SpecConn, path: PathId)
    requires
        passed(a, b, path),
    ensures
        came_along(a, b, path),
{
    reveal(passed);
}

/// A datagram the keys `ks` open.
proof fn lemma_rx_ends_at(c: SpecConn, ks: Seq<Option<quic::aead::SpecKeyPair>>, kp: Option<quic::api_spec::p4d::SpecKeyPhase>, f: nat, nn: quic::aead::SpecKeyPair,
    d: Seq<u8>, now: u64)
    ensures
        short_ends(rx_of_kp(c, ks, kp, f, nn, d, now).0.packets),
{
    lemma_walk_ends(d, rx_keys(ks, opens_1rtt(c)), kp, f, largest3(c), nn, now, c.v_pto_spec());
}

/// `lemma_rx_ends_at`, of a walk held by name.
proof fn lemma_rx_ends_walk(c: SpecConn, ks: Seq<Option<quic::aead::SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, nn: quic::aead::SpecKeyPair,
    d: Seq<u8>, now: u64, rx: SpecRx, kp0: Option<SpecKeyPhase>, f0: nat)
    requires
        crate::closing::walk_is(c, ks, kp, f, nn, d, now, rx, kp0, f0),
    ensures
        short_ends(rx.packets),
{
    reveal(crate::closing::walk_is);
    lemma_rx_ends_at(c, ks, kp, f, nn, d, now);
}

/// The packets marked are of `ps`, in order: each came under keys the connection had, and only the last may be a 1-RTT one.
proof fn lemma_marked_live(o: SpecConn, path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        forall|i: int| 0 <= i < took.len() && #[trigger] took[i] ==> o.v_live(ps[i].kind),
        took.len() <= ps.len(),
        short_ends(ps),
    ensures
        ({
            let a = marked_pkts(path, now, sent, ps, took);
            &&& forall|i: int| 0 <= i < a.len() ==> o.v_live((#[trigger] a[i]).p.kind)
            &&& forall|i: int| 0 <= i < a.len() - 1 ==> !((#[trigger] a[i]).p.kind is OneRtt)
            &&& took.len() < ps.len() ==> forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]).p.kind is OneRtt)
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

/// None of them a 1-RTT one.
spec fn no_short(o: SpecConn, n: SpecConn) -> bool {
    forall|i: int| o.rx_log.len() <= i < n.rx_log.len() ==> !((#[trigger] n.rx_log[i]).p.kind is OneRtt)
}

/// Every space in use at `n` was at `o`.
spec fn live_less(o: SpecConn, n: SpecConn) -> bool {
    forall|k: PacketKind| #[trigger] n.v_live(k) ==> o.v_live(k)
}

/// The marks of packets none of which is a 1-RTT one.
proof fn lemma_marked_long(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        took.len() <= ps.len(),
        forall|i: int| 0 <= i < ps.len() ==> !((#[trigger] ps[i]).kind is OneRtt),
    ensures
        forall|i: int| 0 <= i < marked_pkts(path, now, sent, ps, took).len() ==> !((#[trigger] marked_pkts(path, now, sent, ps, took)[i]).p.kind is OneRtt),
    decreases took.len(),
{
    if took.len() > 0 {
        lemma_marked_long(path, now, sent, ps, took.drop_last());
    }
}

/// One pass over a datagram: `on_datagram`'s, or one behind it (RFC 9000 §12.2).
#[verifier::spinoff_prover]
proof fn lemma_passed_dgram(o: SpecConn, n: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>,
    first: bool)
    requires
        conn_step_pass(o, n, path, len, ps, e, now, rand, first),
        n.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        o.v_phase_spec() is Open ==> rec_tied(o) && recs_plain(o),
        short_ends(ps),
    ensures
        passed(o, n, path),
        live_less(o, n),
        (forall|i: int| 0 <= i < ps.len() ==> !((#[trigger] ps[i]).kind is OneRtt)) ==> no_short(o, n),
{
    let took = choose|took: Seq<bool>| took.len() == ps.len() && #[trigger] n.v_dgram_in(o, ps, took, e) && (n.v_phase_spec() is Open
        ==> n.v_dgram_took(o, path, ps, took)) && quic::rfc_conn::conn_took_logged(o, n, path, len, now, ps, e, took);
    reveal(quic::rfc_conn::conn_took_logged);
    let (t, sent) = (quic::rfc_conn::rx_time(o, now), o.out_log.len());
    lemma_dgram_followed(o, n, path, len, t, sent, ps, e, took);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_dgram_in(n, o, ps, took, e);
    lemma_marked_live(o, path, t, sent, ps, took);
    let a = marked_pkts(path, t, sent, ps, took);
    let m = o.rx_log.len() as int;
    assert((o.rx_log + a).take(m) =~= o.rx_log);
    reveal(rx_ends);
    reveal(passed);
    assert forall|i: int| m <= i < n.rx_log.len() implies o.v_live((#[trigger] n.rx_log[i]).p.kind) && (i < n.rx_log.len() - 1 ==> !(n.rx_log[i].p.kind is OneRtt)) by {
        assert(n.rx_log[i] == a[i - m]);
    }
    assert(live_less(o, n)) by {
        assert forall|k: PacketKind| #[trigger] n.v_live(k) implies o.v_live(k) by {
            quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(o, k);
            quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(n, k);
        }
    }
    if forall|i: int| 0 <= i < ps.len() ==> !((#[trigger] ps[i]).kind is OneRtt) {
        lemma_marked_long(path, t, sent, ps, took);
        assert(no_short(o, n)) by {
            assert forall|i: int| o.rx_log.len() <= i < n.rx_log.len() implies !((#[trigger] n.rx_log[i]).p.kind is OneRtt) by {
                assert(n.rx_log[i] == a[i - m]);
            }
        }
    }
}

/// Two passes, the first of which processed no 1-RTT packet.
proof fn lemma_passed_on(o: SpecConn, x: SpecConn, y: SpecConn, path: PathId)
    requires
        passed(o, x, path),
        passed(x, y, path),
        no_short(o, x),
        live_less(o, x),
        y.v_phase_spec() is Open ==> x.v_phase_spec() is Open,
    ensures
        passed(o, y, path),
{
    reveal(rx_ends);
    reveal(passed);
    let (a, b, c) = (o.rx_log, x.rx_log, y.rx_log);
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] c[i] == b[i] by {
        assert(c.take(b.len() as int)[i] == c[i]);
    }
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] c[i] == a[i] by {
        assert(b.take(a.len() as int)[i] == b[i]);
        assert(c[i] == b[i]);
    }
    assert(c.take(a.len() as int) =~= a);
    if c.len() == b.len() {
        assert(c =~= b);
    }
    lemma_followed_next(o, x, y, path);
}

/// The passes behind the first (RFC 9000 §12.2): a 1-RTT packet is the datagram's last, so the connection followed it.
#[verifier::spinoff_prover]
proof fn lemma_passed_passes(o: SpecConn, w: PassCx, x: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>,
    f1: nat)
    requires
        passes(w, x, off, kp, f, n, kp1, f1),
        w.keys.len() == 3,
        w.largest.len() == 3,
        pass_due(w, x, off, kp, f) ==> w.d.len() <= quic::aead::MAX_UDP_PAYLOAD && packet_at(w.d, off) && no_short(o, x),
        passed(o, x, w.path),
        x.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        live_less(o, x),
        conn_inv(x),
    ensures
        passed(o, n, w.path),
    decreases w.d.len() - off,
{
    hide(rfc_unprotect_kp);
    hide(conn_step_pass);
    hide(conn_inv);
    if pass_due(w, x, off, kp, f) {
        lemma_open_next(w, off, kp, f);
        let r = open_next_kp(w, off, kp, f);
        if r.0.len() == 0 && r.1 is None {
            lemma_passed_passes(o, w, x, r.4, r.2, r.3, n, kp1, f1);
        } else {
            let y = choose|y: SpecConn| #[trigger] pass_at(w, x, off, kp, f, y) && passes(w, y, r.4, r.2, r.3, n, kp1, f1);
            assert(rec_tied(x) && recs_plain(x)) by {
                reveal(conn_inv);
            }
            assert(short_ends(r.0));
            assert(y.v_phase_spec() is Open ==> x.v_phase_spec() is Open);
            lemma_passed_dgram(x, y, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
            lemma_passed_on(o, x, y, w.path);
            assert(live_less(o, y));
            if pass_due(w, y, r.4, r.2, r.3) {
                assert forall|i: int| 0 <= i < r.0.len() implies !((#[trigger] r.0[i]).kind is OneRtt) by {
                    if r.0[i].kind is OneRtt {
                        assert(quic::conn::has_short(r.0));
                    }
                }
                assert(no_short(o, y)) by {
                    reveal(passed);
                    assert forall|i: int| o.rx_log.len() <= i < y.rx_log.len() implies !((#[trigger] y.rx_log[i]).p.kind is OneRtt) by {
                        if i < x.rx_log.len() {
                            assert(y.rx_log.take(x.rx_log.len() as int)[i] == y.rx_log[i]);
                        }
                    }
                }
            }
            lemma_passed_passes(o, w, y, r.4, r.2, r.3, n, kp1, f1);
        }
    }
}

/// What the log's step says of an open connection's records.
proof fn lemma_logged_tied(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>)
    requires
        rx_logged(o, n, d),
    ensures
        o.h3s.conn.v_phase_spec() is Open ==> rec_tied(o.h3s.conn) && recs_plain(o.h3s.conn),
{
    reveal(recs_told);
    reveal(rx_logged);
}

/// The pipeline's passes over a datagram.
proof fn lemma_passed_receive(o: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, n: SpecQuicServer)
    requires
        h3s_step_receive_kp(o.h3s, o.keys, o.kp, o.failed_lh, qs_nn(o), d, path, now, rand, n.h3s, n.kp, n.failed_lh),
        rx_logged(o, n, d),
    ensures
        passed(o.h3s.conn, n.h3s.conn, path),
        came_along(o.h3s.conn, n.h3s.conn, path),
{
    lemma_logged_tied(o, n, d);
    assert(o.keys.len() == 3) by {
        reveal(rx_logged);
        reveal(crate::api_spec::qs_taken::recs_told);
    }
    lemma_passed_walked(o.h3s, o.keys, o.kp, o.failed_lh, qs_nn(o), d, path, now, rand, n.h3s, n.kp, n.failed_lh);
}

/// `lemma_passed_receive`, of what it takes of the server.
#[verifier::spinoff_prover]
proof fn lemma_passed_walked(o: SpecH3Server, keys: Seq<Option<quic::aead::SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat,
    nn: quic::aead::SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, n: SpecH3Server, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        h3s_step_receive_kp(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1),
        keys.len() == 3,
        o.conn.v_phase_spec() is Open ==> rec_tied(o.conn) && recs_plain(o.conn),
    ensures
        passed(o.conn, n.conn, path),
        came_along(o.conn, n.conn, path),
{
    let c0 = o.conn;
    let w = pass_cx(c0, keys, nn, d, path, now, rand);
    let (rx, kp0, f0, m, c) = crate::closing::lemma_pipe_walk(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1);
    crate::closing::lemma_rx_first(c0, keys, kp, f, nn, d, path, now, rand, rx, kp0, f0);
    lemma_rx_ends_walk(c0, keys, kp, f, nn, d, now, rx, kp0, f0);
    lemma_passed_pipe(w, c0, rx, kp0, f0, m, c, n.conn, kp1, f1);
    lemma_passed_told(c0, c, path);
    lemma_told_quiet(c0, c, n.conn, path);
}

/// `pipe_mid`'s passes, `on_datagram`'s and those behind it.
#[verifier::spinoff_prover]
proof fn lemma_passed_pipe(w: PassCx, c0: SpecConn, rx: SpecRx, kp: Option<SpecKeyPhase>, f: nat, m: SpecConn, c: SpecConn, c2: SpecConn,
    kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        pipe_mid(w, c0, rx, kp, f, m, c, c2, kp1, f1),
        first_ok(w.d, rx),
        w.keys.len() == 3,
        w.largest.len() == 3,
        c0.v_phase_spec() is Open ==> rec_tied(c0) && recs_plain(c0),
        short_ends(rx.packets),
    ensures
        passed(c0, c, w.path),
{
    let len = w.d.len() as usize;
    lemma_opens_only(c0, m, w.path, len, rx.packets, rx.error, w.now, w.rand);
    lemma_passed_dgram(c0, m, w.path, len, rx.packets, rx.error, w.now, w.rand, true);
    if pass_due(w, m, rx.end, kp, f) {
        assert forall|i: int| 0 <= i < rx.packets.len() implies !((#[trigger] rx.packets[i]).kind is OneRtt) by {
            if rx.packets[i].kind is OneRtt {
                assert(quic::conn::has_short(rx.packets));
            }
        }
    }
    lemma_passed_passes(c0, w, m, rx.end, kp, f, c, kp1, f1);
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
        came_along(o.h3s.conn, n.h3s.conn, path),
        n.h3s.conn.v_phase_spec() is Open ==> o.h3s.conn.v_phase_spec() is Open,
{
    hide(conn_step_pass);
    hide(rx_of_kp);
    reveal(h3s_step_refeed_kp);
    lemma_logged_tied(o, n, d);
    let (c, c2) = (o.h3s.conn, n.h3s.conn);
    if c2 == c {
        lemma_told_none(c, c2, path);
    } else {
        let ks = seq![None, None, o.keys[2]];
        lemma_rx_ends_at(c, ks, o.kp, o.failed_lh, qs_nn(o), d, now);
        let rx = rx_of_kp(c, ks, o.kp, o.failed_lh, qs_nn(o), d, now).0;
        lemma_opens_only(c, c2, path, quic::api_spec::pipe_step::again_len(c, path, d), rx.packets, rx.error, now, rand);
        lemma_passed_dgram(c, c2, path, quic::api_spec::pipe_step::again_len(c, path, d), rx.packets, rx.error, now, rand, true);
        lemma_passed_told(c, c2, path);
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

/// The CRYPTO feed after a refeed.
proof fn lemma_stood_feed(s2b: SpecQuicServer, s3: SpecQuicServer, now: u64, r: SpecRand, m: nat)
    requires
        exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, m, ok, w, wb),
    ensures
        stood(s2b.h3s.conn, s3.h3s.conn),
{
    assert(v_fed_kept(s3.h3s.conn, s2b.h3s.conn));
}

/// `receive_mid_kp`'s passes over the datagram, and TLS's steps.
proof fn lemma_told_passes(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        came_along(old.h3s.conn, s3.h3s.conn, path),
{
    let (a, b, c) = (old.h3s.conn, s1.h3s.conn, s2.h3s.conn);
    lemma_passed_receive(old, d, path, now, r.conn, s1);
    assert(v_fed_kept(c, b));
    lemma_told_quiet(a, b, c, path);
    if !a.v_live(PacketKind::OneRtt) && c.v_live(PacketKind::OneRtt) {
        lemma_passed_refeed(s2, d, path, now, r.refeed, s2b);
        lemma_told_next(a, c, s2b.h3s.conn, path);
        lemma_stood_feed(s2b, s3, now, r, feed_max(d));
        lemma_told_quiet(a, s2b.h3s.conn, s3.h3s.conn, path);
    }
}

/// `receive`: the connection followed the last packet it processed, if that was the newest 1-RTT one; no other was a 1-RTT one.
#[verifier::spinoff_prover]
pub proof fn lemma_followed_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        came_along(old.h3s.conn, new.h3s.conn, path),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    let a = old.h3s.conn;
    lemma_told_passes(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_stood_aead(s3, s3c, now);
    lemma_told_quiet(a, s3.h3s.conn, s3c.h3s.conn, path);
    lemma_stood_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
    lemma_told_quiet(a, s3c.h3s.conn, new.h3s.conn, path);
}

/// The stash's refeed in a pump, or none.
#[verifier::spinoff_prover]
proof fn lemma_told_stash(o: SpecQuicServer, n: SpecQuicServer, now: u64, r: SpecRand, path: PathId)
    requires
        pump_refeed(o, n, now, r),
        stash_path(o) matches Some(p) ==> p == path,
    ensures
        came_along(o.h3s.conn, n.h3s.conn, path),
{
    reveal(pump_refeed);
    let c = o.h3s.conn;
    if n == (SpecQuicServer { stash: n.stash, ..o }) {
        lemma_told_none(c, n.h3s.conn, path);
    } else {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(o, s3, now, r, d, p, s2b) && qs_aead_close(s3, n, now);
        lemma_passed_refeed(o, d, p, now, r.refeed, s2b);
        lemma_stood_feed(s2b, s3, now, r, d.len());
        lemma_told_quiet(c, s2b.h3s.conn, s3.h3s.conn, path);
        lemma_stood_aead(s3, n, now);
        lemma_told_quiet(c, s3.h3s.conn, n.h3s.conn, path);
    }
}

/// The same from a state before it.
proof fn lemma_told_after(a: SpecConn, b: SpecConn, c: SpecConn, path: PathId)
    requires
        stood(a, b),
        came_along(b, c, path),
    ensures
        came_along(a, c, path),
{
    reveal(rx_ends);
    reveal(rx_followed);
}

/// `pump_mid`'s steps before the refeed.
proof fn lemma_stood_early(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, v1: SpecQuicServer, v2: SpecQuicServer,
    v3: SpecQuicServer)
    requires
        pump_mid(old, now, r, new, ev, v1, v2, v3),
    ensures
        stood(old.h3s.conn, v2.h3s.conn),
{
    hide(qs_ensures_settle);
    // `backlog_step` keeps whether the client uses a zero-length CID, said of the view's accessor.
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_ids(old.h3s.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_ids(v1.h3s.conn);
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
        new.h3s.conn.v_phase_spec() is Open ==> came_along(old.h3s.conn, new.h3s.conn, path),
{
    hide(qs_ensures_settle);
    hide(conn_step_backlog_step);
    hide(qs_kp_glue);
    hide(pump_mid);
    hide(crate::api_spec::qs_ensures::open_told);
    let (a, b) = (old.h3s.conn, v2.h3s.conn);
    lemma_stood_early(old, now, r, new, ev, v1, v2, v3);
    lemma_mid_parts(old, now, r, new, ev, v1, v2, v3);
    lemma_followed_end(a, v2, v3, new, now, r, ev, path);
}

/// The refeed and the settle of those steps.
#[verifier::spinoff_prover]
proof fn lemma_mid_parts(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, v1: SpecQuicServer, v2: SpecQuicServer,
    v3: SpecQuicServer)
    requires
        pump_mid(old, now, r, new, ev, v1, v2, v3),
    ensures
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, new, Seq::empty(), ev),
        stash_path(v2) == stash_path(old),
{
    hide(qs_ensures_settle);
    hide(qs_kp_glue);
    hide(conn_step_backlog_step);
}

/// ... from where the steps before the refeed left it.
#[verifier::spinoff_prover]
proof fn lemma_followed_end(a: SpecConn, v2: SpecQuicServer, v3: SpecQuicServer, new: SpecQuicServer, now: u64, r: SpecRand, ev: Seq<AppEvent>,
    path: PathId)
    requires
        stood(a, v2.h3s.conn),
        pump_refeed(v2, v3, now, r),
        stash_path(v2) matches Some(p) ==> p == path,
        qs_ensures_settle(v3, new, Seq::empty(), ev),
    ensures
        came_along(a, new.h3s.conn, path),
{
    hide(qs_ensures_settle);
    let b = v2.h3s.conn;
    lemma_told_stash(v2, v3, now, r, path);
    lemma_told_after(a, b, v3.h3s.conn, path);
    lemma_stood_settle(v3, new, Seq::empty(), ev);
    lemma_told_quiet(a, v3.h3s.conn, new.h3s.conn, path);
}

/// `pump_backlog`: only the stash's refeed processes packets.
pub proof fn lemma_followed_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat), path: PathId)
    requires
        pump_step(old, now, r, new, ev, prog),
        stash_path(old) matches Some(p) ==> p == path,
    ensures
        new.h3s.conn.v_phase_spec() is Open ==> came_along(old.h3s.conn, new.h3s.conn, path),
{
    hide(pump_mid);
    reveal(pump_step);
    if new.v_conn_spec().v_phase_spec() is Open {
        let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer| #[trigger]
            pump_mid(old, now, r, new, ev, v1, v2, v3);
        lemma_followed_mid(old, now, r, new, ev, v1, v2, v3, path);
    }
}

} // verus!
