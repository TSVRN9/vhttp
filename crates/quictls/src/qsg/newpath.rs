//! RFC 9000 §9 (master clause B): an address the connection takes up is one a packet came from. A path is new to the connection only by a
//! datagram of which a packet was processed, or refused with the close (`path_held`), and either is entered in the log.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::api_spec::qs_ensures::*;
#[allow(unused_imports)]
use crate::api_spec::qs_kp::*;
#[allow(unused_imports)]
use crate::api_spec::qs_step::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_taken::*;
#[allow(unused_imports)]
use crate::api_spec::qs_view::*;
#[allow(unused_imports)]
use quic::api_spec::conn_step::*;
#[allow(unused_imports)]
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_by::path_held;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::pipe_mid;
#[allow(unused_imports)]
use quic::datagram::{PathId, SpecPlain};
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::protect::SpecRx;
#[allow(unused_imports)]
use tls::flight::Level;

#[cfg(verus_keep_ghost)]
use super::feds::*;
#[cfg(verus_keep_ghost)]
use super::got::*;
#[cfg(verus_keep_ghost)]
use super::reads::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_held::{lemma_ext_trans, log_ext};
#[allow(unused_imports)]
use crate::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use crate::closing::lemma_after_pipe;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::lemma_fed_trans;
#[cfg(verus_keep_ghost)]
use quic::conn::conn_close_kept;

verus! {

/// The connection takes no more packets and says no more: draining, or over.
pub open spec fn silent(c: SpecConn) -> bool {
    !(c.v_phase_spec() is Open) && !(c.v_phase_spec() is Closing)
}

pub open spec fn path_new(a: SpecConn, b: SpecConn, path: PathId) -> bool {
    b.paths.paths.ever(path) && !a.paths.paths.ever(path)
}

/// The log `b` goes on from `a`, with a packet taken or refused.
pub open spec fn rx_more(a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    exists|i: int| a.len() <= i < b.len() && ((#[trigger] b[i]) is Got || b[i] is Bad)
}

proof fn lemma_more_on(a: Seq<TlsCall>, b: Seq<TlsCall>, c: Seq<TlsCall>, d: Seq<TlsCall>)
    requires
        rx_more(b, c),
        a.len() <= b.len(),
        log_ext(c, d),
    ensures
        rx_more(a, d),
{
    reveal(log_ext);
    let i = choose|i: int| b.len() <= i < c.len() && ((#[trigger] c[i]) is Got || c[i] is Bad);
    assert(d.take(c.len() as int)[i] == d[i]);
    assert(d[i] is Got || d[i] is Bad);
}

/// If `path` is new, the log has a packet more; or the connection is silent.
pub open spec fn new_logged(a: SpecQuicServer, b: SpecQuicServer, path: PathId) -> bool {
    path_new(a.h3s.conn, b.h3s.conn, path) ==> rx_more(a.log, b.log) || silent(b.h3s.conn)
}

/// The connection's own step on a datagram.
proof fn lemma_new_datagram(a: SpecConn, b: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>)
    requires
        conn_step_on_datagram(a, b, path, len, packets, error, now, rand),
    ensures
        path_held(a.paths.paths, b.paths.paths, path, b.rx_log.len() > a.rx_log.len(), a.v_phase_spec() is Open && b.v_phase_spec() is Closing),
{
    let took = choose|took: Seq<bool>| took.len() == packets.len() && #[trigger] b.v_dgram_in(a, packets, took, error)
        && quic::rfc_conn::conn_took_logged(a, b, path, len, now, packets, error, took);
    quic::rfc_conn::lemma_took_held(a, b, path, len, now, packets, error, took);
}

/// ... and the log of the packets it processed, or closed for.
proof fn lemma_new_rx(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId)
    requires
        rx_logged(o, n, d),
        path_held(
            o.h3s.conn.paths.paths,
            n.h3s.conn.paths.paths,
            path,
            n.h3s.conn.rx_log.len() > o.h3s.conn.rx_log.len(),
            o.h3s.conn.v_phase_spec() is Open && (n.h3s.conn.v_phase_spec() is Closing || silent(n.h3s.conn)),
        ),
    ensures
        new_logged(o, n, path),
{
    reveal(rx_logged);
    reveal(rx_ext);
    reveal(recs_told);
    reveal(log_ext);
    if n.log.len() > o.log.len() {
        assert(rx_from(n.log[o.log.len() as int], d));
    } else {
        assert(n.log =~= o.log);
        assert(crate::api_spec::qs_link::rx_pkts(n.h3s.conn).len() == crate::api_spec::qs_link::rx_pkts(o.h3s.conn).len());
    }
}

/// A step that takes no datagram and never comes back from silence.
proof fn lemma_new_then(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer, path: PathId)
    requires
        new_logged(a, b, path),
        feds_on(b, c, None, 0),
        conn_close_kept(b.h3s.conn, c.h3s.conn),
        log_ext(b.log, c.log),
    ensures
        new_logged(a, c, path),
{
    reveal(quic::api_spec::conn_fed::conn_fed);
    if rx_more(a.log, b.log) {
        lemma_more_on(a.log, a.log, b.log, c.log);
    }
}

proof fn lemma_new_twice(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer, path: PathId)
    requires
        new_logged(a, b, path),
        new_logged(b, c, path),
        conn_close_kept(b.h3s.conn, c.h3s.conn),
        a.log.len() <= b.log.len(),
        log_ext(b.log, c.log),
    ensures
        new_logged(a, c, path),
{
    if rx_more(a.log, b.log) {
        lemma_more_on(a.log, a.log, b.log, c.log);
    }
    if rx_more(b.log, c.log) {
        let i = choose|i: int| b.log.len() <= i < c.log.len() && ((#[trigger] c.log[i]) is Got || c.log[i] is Bad);
        assert(a.log.len() <= i && (c.log[i] is Got || c.log[i] is Bad));
    }
}

/// The pipeline on a datagram.
#[verifier::spinoff_prover]
proof fn lemma_new_pipe(o: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, n: SpecQuicServer)
    requires
        h3s_step_receive_kp(o.h3s, o.keys, o.kp, o.failed_lh, qs_nn(o), d, path, now, rand, n.h3s, n.kp, n.failed_lh),
        rx_logged(o, n, d),
    ensures
        new_logged(o, n, path),
{
    reveal(h3s_step_receive_kp);
    let (a, c) = (o.h3s.conn, n.h3s.conn);
    let rx = rx_of_kp(a, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now).0;
    let b = choose|b: SpecConn| #[trigger] pipe_mid(a, rx, d, path, now, rand, b, c);
    lemma_new_datagram(a, b, path, d.len() as usize, rx.packets, rx.error, now, rand);
    lemma_new_rx(o, n, d, path);
}

/// The datagram read again, under the 1-RTT keys.
#[verifier::spinoff_prover]
proof fn lemma_new_refeed(o: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, n: SpecQuicServer)
    requires
        h3s_step_refeed_kp(o.h3s, o.keys, o.kp, o.failed_lh, qs_nn(o), d, path, now, rand, n.h3s, n.kp, n.failed_lh),
        rx_logged(o, n, d),
    ensures
        new_logged(o, n, path),
{
    reveal(h3s_step_refeed_kp);
    let (c0, c1) = (o.h3s.conn, n.h3s.conn);
    let rx = rx_of_kp(c0, seq![None, None, o.keys[2]], o.kp, o.failed_lh, qs_nn(o), d, now).0;
    if c1 != c0 {
        lemma_new_datagram(c0, c1, path, 0, rx.packets, rx.error, now, rand);
        lemma_new_rx(o, n, d, path);
    }
}

/// `receive`: a path is new only with an entry more in the log, a packet of `d` taken or refused; or the connection is silent.
#[verifier::spinoff_prover]
pub proof fn lemma_new_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        old.h3s.conn.rs is Some,
        receive_step(old, d, path, now, r, new, ev),
    ensures
        new_logged(old, new, path),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_new_mid(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
}

#[verifier::spinoff_prover]
proof fn lemma_new_mid(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        new_logged(old, new, path),
{
    lemma_after_pipe(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_new_pipe(old, d, path, now, r.conn, s1);
    lemma_got_mid(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    let s4 = SpecQuicServer { stash: new.stash, ..s3c };
    lemma_logged_rx(old, s1, d);
    lemma_reads_feed(s1.h3s.conn, s2.h3s.conn);
    lemma_logged_quiet(s1, s2);
    lemma_logged_len(old, s1);
    lemma_logged_len(s1, s2);
    lemma_logged_settle(s3, s3c, new, now, ev);
    lemma_logged_len(s3, s3c);
    lemma_logged_len(s3, new);
    lemma_feds_aead(s3, s3c, now);
    lemma_feds_settle(s4, new, Seq::empty(), ev);
    lemma_fed_trans(s3.h3s.conn, s3c.h3s.conn, new.h3s.conn, None, 0, 0);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_logged_rx(s2, s2b, d);
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, feed_max(d), ok, w, wb);
        lemma_reads_feed(s2b.h3s.conn, s3.h3s.conn);
        lemma_logged_quiet(s2b, s3);
        lemma_logged_len(s2, s2b);
        lemma_logged_len(s2b, s3);
        lemma_new_refeed(s2, d, path, now, r.refeed, s2b);
        lemma_feds_feed(s2b, s3, Level::OneRtt, true, now, r, feed_max(d));
        lemma_fed_trans(s2b.h3s.conn, s3.h3s.conn, new.h3s.conn, None, 0, 0);
        assert(conn_close_kept(s2b.h3s.conn, new.h3s.conn));
        lemma_ext_trans(s2b.log, s3.log, new.log);
        lemma_ext_trans(s2.log, s2b.log, new.log);
        lemma_new_then(s2, s2b, new, path);
        assert(new_logged(s2, new, path));
    } else {
        lemma_new_then(s2, s2, new, path);
    }
    assert(conn_close_kept(s1.h3s.conn, s2.h3s.conn));
    lemma_new_then(old, s1, s2, path);
    lemma_new_twice(old, s2, new, path);
}

proof fn lemma_logged_len(o: SpecQuicServer, n: SpecQuicServer)
    requires
        took_logged(o, n),
    ensures
        o.log.len() <= n.log.len(),
        log_ext(o.log, n.log),
{
    reveal(took_logged);
    reveal(log_ext);
}

/// The datagram kept came on a path the connection has.
#[verifier::spinoff_prover]
pub proof fn lemma_stash_held(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        new.stash matches Some((x, p)) ==> x == d && p == path && new.h3s.conn.paths.paths.has(p),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    if new.stash is Some {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(s3c.h3s.conn, path);
        lemma_feds_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
        reveal(quic::api_spec::conn_fed::conn_fed);
    }
}

} // verus!
