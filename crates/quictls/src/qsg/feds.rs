//! RFC 9000 §8.1 across the server's calls (master clause B6): each call but `transmit` adds to what a path received at most the bytes
//! of its own datagram, on that datagram's path, and validates a path only by a packet it logged (`conn_fed`); `transmit` is that with
//! nothing received, then one poll of the connection (`conn_polled`). So over a run the limit is one on the run's datagrams.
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
use quic::api_spec::conn_fed::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::conn_paths;
#[cfg(verus_keep_ghost)]
use quic::amp::recv_sum;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::*;
#[allow(unused_imports)]
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::*;
#[allow(unused_imports)]
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::{accept_datagram_step, again_len, lemma_again_len};
#[cfg(verus_keep_ghost)]
use quic::conn::conn_accept_ld;
#[allow(unused_imports)]
use quic::datagram::{out_datagram_len, PathId, SpecOutDatagram};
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
use crate::cids::{accept_rx, lemma_accept_by};
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::accept_cx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::accept_failed;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::pass_cx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::SpecKeyPhase;
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::{lemma_passes_keep, open_next_kp, pass_at, passes, PassCx};

verus! {

/// `conn_fed` between the connections of two servers.
pub open spec fn feds_on(a: SpecQuicServer, b: SpecQuicServer, path: Option<PathId>, n: nat) -> bool {
    conn_fed(a.h3s.conn, b.h3s.conn, path, n)
}

/// `settle`: h3's pump, then at most `crypto_drop` on a connection not open.
pub(super) proof fn lemma_feds_settle(o: SpecQuicServer, n: SpecQuicServer, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        qs_ensures_settle(o, n, a0, a1),
    ensures
        feds_on(o, n, None, 0),
{
    reveal(h3s_step_pump);
    reveal(quic::conn::conn_rec_kept);
    let m = choose|m: SpecH3Server| #[trigger] h3s_step_pump(o.h3s, m, a0, a1) && quic::h3_server_api::h3s_start_ok(o.h3s, m)
        && (n.h3s == m || !(m.conn.v_phase_spec() is Open) && conn_step_crypto_drop(m.conn, n.h3s.conn) && h3s_conn_only(m, n.h3s));
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_crypto_kept(m.conn, o.h3s.conn);
    lemma_fed_kept(o.h3s.conn, m.conn, None, 0);
    if n.h3s != m {
        lemma_fed_kept(m.conn, n.h3s.conn, None, 0);
        lemma_fed_trans(o.h3s.conn, m.conn, n.h3s.conn, None, 0, 0);
    }
}

/// AEAD_LIMIT_REACHED's check: nothing, or a close.
pub(super) proof fn lemma_feds_aead(o: SpecQuicServer, n: SpecQuicServer, now: u64)
    requires
        qs_aead_close(o, n, now),
    ensures
        feds_on(o, n, None, 0),
        n.h3s.conn.paths.paths == o.h3s.conn.paths.paths,
{
    reveal(quic::conn::conn_rec_kept);
    lemma_fed_kept(o.h3s.conn, n.h3s.conn, None, 0);
}

/// A datagram read again counts its bytes only on a path not held yet, where the first reading counted none.
proof fn lemma_feds_refeed(o: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, n: SpecQuicServer)
    requires
        o.h3s.conn.rs is Some,
        h3s_step_refeed_kp(o.h3s, o.keys, o.kp, o.failed_lh, qs_nn(o), d, path, now, rand, n.h3s, n.kp, n.failed_lh),
    ensures
        feds_on(o, n, Some(path), again_len(o.h3s.conn, path, d) as nat),
{
    reveal(h3s_step_refeed_kp);
    let (c0, c1) = (o.h3s.conn, n.h3s.conn);
    let rx = rx_of_kp(c0, seq![None, None, o.keys[2]], o.kp, o.failed_lh, qs_nn(o), d, now).0;
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(c0, path);
    lemma_again_len(c0, path, d);
    if c1 == c0 {
        lemma_fed_kept(c0, c1, Some(path), again_len(c0, path, d) as nat);
    } else {
        lemma_fed_datagram(c0, c1, path, again_len(c0, path, d), rx.packets, rx.error, now, rand);
    }
}

/// TLS's feed.
pub(super) proof fn lemma_feds_feed(o: SpecQuicServer, n: SpecQuicServer, l: Level, was: bool, now: u64, r: SpecRand, max: nat)
    requires
        exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(o, n, l, now, r, was, max, ok, w, wb),
    ensures
        feds_on(o, n, None, 0),
{
    let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
        qs_ensures_feed(o, n, l, now, r, was, max, ok, w, wb);
    lemma_feds_fed(o, n, l, was, now, r, max, ok, w, wb);
}

pub(super) proof fn lemma_feds_fed(o: SpecQuicServer, n: SpecQuicServer, l: Level, was: bool, now: u64, r: SpecRand, max: nat, ok: bool,
    w: SpecQuicServer, wb: Seq<u8>)
    requires
        qs_ensures_feed(o, n, l, now, r, was, max, ok, w, wb),
    ensures
        feds_on(o, n, None, 0),
{
}

/// A call with no path after one that counted.
pub proof fn lemma_feds_quiet(a: SpecConn, b: SpecConn, c: SpecConn, path: Option<PathId>, n: nat)
    requires
        conn_fed(a, b, path, n),
        conn_fed(b, c, None, 0),
    ensures
        conn_fed(a, c, path, n),
{
    lemma_feds_then(a, b, c, path, n);
}

/// Two readings of a datagram, the second counting it if the first left its path unheld; or then a call with no path.
pub proof fn lemma_feds_then(a: SpecConn, b: SpecConn, c: SpecConn, path: Option<PathId>, n: nat)
    requires
        conn_fed(a, b, path, n),
        conn_fed(b, c, None, 0) || n == 0 && conn_fed(b, c, path, 0) || (path matches Some(p) && conn_fed(b, c, path, if b.paths.paths.has(p) {
            0
        } else {
            n
        })),
    ensures
        conn_fed(a, c, path, n),
{
    if conn_fed(b, c, None, 0) {
        lemma_fed_any(b, c, path);
        assert(path matches Some(p) ==> c.paths.paths.has(p) ==> b.paths.paths.has(p)) by {
            reveal(conn_fed);
        }
        lemma_fed_trans(a, b, c, path, n, 0);
    } else if n == 0 && conn_fed(b, c, path, 0) || b.paths.paths.has(path->0) {
        lemma_fed_trans(a, b, c, path, n, 0);
    } else {
        lemma_fed_unheld(a, b, path->0, n);
        lemma_fed_trans(a, b, c, path, 0, n);
    }
}

/// The second reading in a `receive`, once TLS has given the 1-RTT keys, and TLS on what it brought.
#[verifier::spinoff_prover]
proof fn lemma_feds_again(c0: SpecConn, s2: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, s2b: SpecQuicServer, s3: SpecQuicServer)
    requires
        c0.rs is Some,
        d.len() <= usize::MAX,
        conn_fed(c0, s2.h3s.conn, Some(path), d.len()),
        h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh),
        exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, feed_max(d), ok, w, wb),
    ensures
        conn_fed(c0, s3.h3s.conn, Some(path), d.len()),
{
    let (c2, p) = (s2.h3s.conn, Some(path));
    lemma_fed_some(c0, c2, p, d.len());
    lemma_feds_refeed(s2, d, path, now, r.refeed, s2b);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(c2, path);
    lemma_again_len(c2, path, d);
    lemma_feds_feed(s2b, s3, Level::OneRtt, true, now, r, feed_max(d));
    lemma_feds_then(c0, c2, s2b.h3s.conn, p, d.len());
    lemma_feds_then(c0, s2b.h3s.conn, s3.h3s.conn, p, d.len());
}

/// The end of a `receive`: AEAD_LIMIT_REACHED's check, and `settle`.
#[verifier::spinoff_prover]
proof fn lemma_feds_ended(c0: SpecConn, s3: SpecQuicServer, s3c: SpecQuicServer, m: SpecQuicServer, new: SpecQuicServer, now: u64, ev: Seq<AppEvent>,
    p: Option<PathId>, n: nat)
    requires
        conn_fed(c0, s3.h3s.conn, p, n),
        qs_aead_close(s3, s3c, now),
        m.h3s == s3c.h3s,
        qs_ensures_settle(m, new, Seq::empty(), ev),
    ensures
        conn_fed(c0, new.h3s.conn, p, n),
{
    lemma_feds_aead(s3, s3c, now);
    lemma_feds_settle(m, new, Seq::empty(), ev);
    lemma_feds_quiet(c0, s3.h3s.conn, s3c.h3s.conn, p, n);
    lemma_feds_quiet(c0, s3c.h3s.conn, new.h3s.conn, p, n);
}

#[verifier::spinoff_prover]
pub proof fn lemma_feds_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        old.h3s.conn.rs is Some,
        receive_step(old, d, path, now, r, new, ev),
    ensures
        feds_on(old, new, Some(path), d.len()),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    let (c0, c1, c2) = (old.h3s.conn, s1.h3s.conn, s2.h3s.conn);
    let p = Some(path);
    assert(conn_fed(c0, c1, p, d.len()) && d.len() <= usize::MAX) by {
        reveal(h3s_step_receive_kp);
        let x = rx_of_kp(c0, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now);
        let w = pass_cx(c0, old.keys, qs_nn(old), d, path, now, r.conn);
        lemma_fed_pipe(w, c0, x.0, x.1, x.2, c1, s1.kp, s1.failed_lh);
    }
    lemma_feds_quiet(c0, c1, c2, p, d.len());
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_feds_again(c0, s2, d, path, now, r, s2b, s3);
    }
    lemma_feds_ended(c0, s3, s3c, SpecQuicServer { stash: new.stash, ..s3c }, new, now, ev, p, d.len());
}

/// The first pass of `receive` counts the datagram.
#[verifier::spinoff_prover]
proof fn lemma_pass_counts(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s1: SpecQuicServer)
    requires
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
        old.h3s.conn.rs is Some,
        old.v_conn_spec().v_has_path(path),
        !(old.v_conn_spec().v_phase_spec() is Draining),
        !(old.v_conn_spec().v_phase_spec() is Closed),
    ensures
        s1.h3s.conn.rs is Some,
        recv_sum(tr(old.h3s.conn.paths.paths, path)) + d.len() <= recv_sum(tr(s1.h3s.conn.paths.paths, path)),
{
    let (c0, c1) = (old.h3s.conn, s1.h3s.conn);
    reveal(quic::api_spec::p4d_pipe::h3s_step_receive_kp);
    let x = rx_of_kp(c0, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now);
    let w = pass_cx(c0, old.keys, qs_nn(old), d, path, now, rand);
    lemma_counted_pipe(w, c0, x.0, x.1, x.2, c1, s1.kp, s1.failed_lh);
    lemma_fed_pipe(w, c0, x.0, x.1, x.2, c1, s1.kp, s1.failed_lh);
    lemma_fed_some(c0, c1, Some(path), d.len());
}

/// Nothing after it takes any of it back.
#[verifier::spinoff_prover]
proof fn lemma_after_pass_grew(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        s1.h3s.conn.rs is Some,
    ensures
        recv_sum(tr(s1.h3s.conn.paths.paths, path)) <= recv_sum(tr(new.h3s.conn.paths.paths, path)),
{
    // step by step: what a path counts never shrinks
    let (c1, c2) = (s1.h3s.conn, s2.h3s.conn);
    let p = Some(path);
    lemma_fed_counts(c1, c2, None, 0, path);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_fed_some(c1, c2, None, 0);
        lemma_feds_refeed(s2, d, path, now, r.refeed, s2b);
        lemma_fed_counts(c2, s2b.h3s.conn, p, again_len(c2, path, d) as nat, path);
        lemma_feds_feed(s2b, s3, Level::OneRtt, true, now, r, feed_max(d));
        lemma_fed_counts(s2b.h3s.conn, s3.h3s.conn, None, 0, path);
    }
    lemma_feds_aead(s3, s3c, now);
    lemma_feds_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
    lemma_fed_counts(s3.h3s.conn, s3c.h3s.conn, None, 0, path);
    lemma_fed_counts(s3c.h3s.conn, new.h3s.conn, None, 0, path);
}

/// RFC 9000 §8.1: `receive` counts the whole datagram on its path, if the connection has the path and is neither draining nor closed, even
/// when no packet of it opens. The other side of `lemma_feds_receive`.
#[verifier::spinoff_prover]
pub proof fn lemma_receive_counts(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        old.h3s.conn.rs is Some,
        receive_step(old, d, path, now, r, new, ev),
        old.v_conn_spec().v_has_path(path),
        !(old.v_conn_spec().v_phase_spec() is Draining),
        !(old.v_conn_spec().v_phase_spec() is Closed),
    ensures
        recv_sum(tr(old.h3s.conn.paths.paths, path)) + d.len() <= recv_sum(tr(new.h3s.conn.paths.paths, path)),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    assert(h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh));
    lemma_pass_counts(old, d, path, now, r.conn, s1);
    lemma_after_pass_grew(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
}

/// `transmit`: to some `m` with nothing received, then one poll of the connection, for the datagram logged.
pub open spec fn feds_polled(old: SpecQuicServer, m: SpecConn, new: SpecQuicServer, dg: Option<SpecOutDatagram>) -> bool {
    conn_fed(old.h3s.conn, m, None, 0) && conn_polled(m, new.h3s.conn, dg, new.h3s.conn.now)
}

pub proof fn lemma_feds_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>) -> (r: (SpecConn,
    Option<SpecOutDatagram>))
    requires
        transmit_step(old, now, new, p, out),
    ensures
        feds_polled(old, r.0, new, r.1),
        r.0.paths.paths == old.h3s.conn.paths.paths,
        trs_lawful(new.h3s.conn),
        p is Some <==> r.1 is Some,
        r.1 matches Some(x) ==> p == Some(x.path) && x == new.h3s.conn.v_out_log().last() && out.len() == out_datagram_len(x),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, out);
    lemma_feds_aead(i, m, now);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    lemma_fed_poll(m.h3s.conn, new.h3s.conn, now, dg);
    assert(p is Some ==> out.len() == quic::datagram::packets_len(new.h3s.conn.v_out_log().last().packets)) by {
        reveal(crate::api_spec::qs_sealed::tx_sealed);
    }
    (m.h3s.conn, dg)
}

/// A datagram sent on a connection still open leaves what the next one's challenge is waited by (RFC 9000 §8.2.4).
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_wait(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: PathId, out: Seq<u8>)
    requires
        transmit_step(old, now, new, Some(p), out),
        new.h3s.conn.v_phase_spec() is Open,
    ensures
        quic::api_spec::conn_paths::conn_chal_kept(old.h3s.conn, new.h3s.conn),
        old.h3s.conn.v_phase_spec() is Open,
        // Each challenge it sent is to be waited for three times that.
        quic::api_spec::path_heard::asked_pto(old.h3s.conn.paths.paths, new.h3s.conn.paths.paths, p, quic::api_spec::conn_paths::conn_chal_pto(old.h3s.conn, p)),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, true);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, Some(p), out);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg) && dg is Some && (dg matches Some(x) ==> p == x.path);
    reveal(h3s_step_transmit);
    lemma_fed_poll(m.h3s.conn, new.h3s.conn, now, dg);
    assert(m.h3s.conn.v_phase_spec() is Open);
    // No close was due: it would have left the connection closing.
    assert(m == i) by {
        if qs_close_due(i, now) && i.h3s.conn.v_phase_spec() is Open {
            assert(quic::api_spec::p9c::closed_with(i.h3s.conn, m.h3s.conn, false, quic::codes::AEAD_LIMIT_REACHED));
        }
    }
    assert(i.h3s == old.h3s);
    assert(quic::api_spec::conn_paths::conn_paths_sent(m.h3s.conn, new.h3s.conn, dg)) by {
        reveal(conn_step_poll_transmit);
    }
}

pub proof fn lemma_feds_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        feds_on(old, new, None, 0),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand) && h3s_conn_only(old.h3s, m)
        && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    lemma_fed_timeout(old.h3s.conn, m.conn, now, rand);
    lemma_feds_pump_h3(m, new.h3s, ev);
    lemma_fed_trans(old.h3s.conn, m.conn, new.h3s.conn, None, 0, 0);
}

/// h3's pump.
proof fn lemma_feds_pump_h3(m: SpecH3Server, n: SpecH3Server, ev: Seq<AppEvent>)
    requires
        h3s_step_pump(m, n, Seq::empty(), ev),
    ensures
        conn_fed(m.conn, n.conn, None, 0),
{
    reveal(h3s_step_pump);
    reveal(quic::conn::conn_rec_kept);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_crypto_kept(n.conn, m.conn);
    lemma_fed_kept(m.conn, n.conn, None, 0);
}

/// The stash's refeed in a pump.
#[verifier::spinoff_prover]
proof fn lemma_feds_stash(v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand)
    requires
        v2.h3s.conn.rs is Some,
        pump_refeed(v2, v3, now, r),
        stash_path(v2) matches Some(p) ==> v2.h3s.conn.paths.paths.has(p),
    ensures
        feds_on(v2, v3, stash_path(v2), 0),
{
    reveal(pump_refeed);
    let p0 = stash_path(v2);
    if v3 == (SpecQuicServer { stash: v3.stash, ..v2 }) {
        lemma_fed_kept(v2.h3s.conn, v3.h3s.conn, p0, 0);
    } else {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(v2.h3s.conn, p);
        lemma_again_len(v2.h3s.conn, p, d);
        lemma_feds_refeed(v2, d, p, now, r.refeed, s2b);
        lemma_feds_feed(s2b, s3, Level::OneRtt, true, now, r, d.len());
        lemma_feds_aead(s3, v3, now);
        lemma_feds_then(v2.h3s.conn, s2b.h3s.conn, s3.h3s.conn, p0, 0);
        lemma_feds_then(v2.h3s.conn, s3.h3s.conn, v3.h3s.conn, p0, 0);
    }
}

/// A pump's steps (`pump_step`'s clause).
#[verifier::spinoff_prover]
pub proof fn lemma_pump_feds(v0: SpecQuicServer, va: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer,
    v4: SpecQuicServer, drained: bool, now: u64, r: SpecRand, ev: Seq<AppEvent>)
    requires
        v0.h3s.conn.rs is Some,
        super::pump::drain_post(v0, va, drained),
        super::pump::step_post(va, v1),
        pump_feed(v1, v2, now, r),
        v2.stash == v0.stash,
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
        stash_on_path(v0),
    ensures
        feds_on(v0, v4, stash_path(v0), 0),
{
    let (c0, c1, c2) = (v0.h3s.conn, v1.h3s.conn, v2.h3s.conn);
    let p = stash_path(v0);
    assert(conn_fed(c0, c1, None, 0)) by {
        reveal(super::pump::drain_post);
        reveal(super::pump::step_post);
        lemma_fed_backlog(c0, c1);
    }
    assert(conn_fed(c1, c2, None, 0)) by {
        reveal(pump_feed);
        if v2 == v1 {
            lemma_fed_kept(c1, c2, None, 0);
        } else {
            let (l, ok, w, wb) = choose|l: Level, ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
                qs_ensures_feed(v1, v2, l, now, r, v1.v_conn_spec().v_live(PacketKind::OneRtt), quic::conn::B_PUMP as nat, ok, w, wb)
                    && pump_level(v1, l);
            lemma_feds_fed(v1, v2, l, v1.v_conn_spec().v_live(PacketKind::OneRtt), now, r, quic::conn::B_PUMP as nat, ok, w, wb);
        }
    }
    lemma_fed_any(c0, c1, p);
    lemma_feds_then(c0, c1, c2, p, 0);
    lemma_fed_some(c0, c2, p, 0);
    assert(p matches Some(x) ==> c2.paths.paths.has(x)) by {
        if let Some(x) = p {
            assert(qs_paths(v0).contains(x));
            assert(c0.paths.paths.has(x));
        }
        reveal(conn_fed);
    }
    lemma_feds_stash(v2, v3, now, r);
    lemma_feds_settle(v3, v4, Seq::empty(), ev);
    lemma_feds_then(c0, c2, v3.h3s.conn, p, 0);
    lemma_feds_then(c0, v3.h3s.conn, v4.h3s.conn, p, 0);
}

pub proof fn lemma_feds_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
        stash_on_path(old),
    ensures
        feds_on(old, new, stash_path(old), 0),
{
    reveal(pump_step);
}

/// The datagram a receive keeps is its own, with its path, that the connection has, or the one there was; a pump keeps none but that.
pub proof fn lemma_stash_path(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        new.stash is None || new.stash == old.stash || new.stash == Some((d, path)) && conn_paths(new.v_conn_spec()).contains(path),
{
    reveal(receive_step);
    if new.stash is Some && new.stash != old.stash {
        let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
            s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        super::paths::lemma_kept_on_path(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    }
}

pub proof fn lemma_feds_reset(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, tail, now, new, ev),
    ensures
        feds_on(old, new, None, 0),
        new.h3s.conn.paths.paths == old.h3s.conn.paths.paths,
{
    reveal(qs_reset_step);
    reveal(h3s_step_pump);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    assert(conn_fed(old.h3s.conn, m.conn, None, 0)) by {
        reveal(quic::conn::conn_rec_kept);
        lemma_fed_kept(old.h3s.conn, m.conn, None, 0);
    }
    lemma_feds_pump_h3(m, new.h3s, ev);
    lemma_fed_trans(old.h3s.conn, m.conn, new.h3s.conn, None, 0, 0);
}

/// The shell's own calls (`poll_cid_updates`, `retire`, `send_response`, `send_body`; a stopping server's `goaway`, `end`).
pub proof fn lemma_feds_shell(old: SpecQuicServer, new: SpecQuicServer, out: Seq<CidUpdate>, id: u64, resp: SpecResponse, data: Seq<u8>,
    fin: bool, ev: Seq<AppEvent>, rr: Result<(), SendError>, rb: Result<usize, SendError>, now: u64)
    requires
        qs_poll_cids_step(old, new, out) || qs_retire_step(old, new) || respond_step(old, id, resp, fin, new, ev, rr) || send_body_step(
            old,
            id,
            data,
            fin,
            new,
            ev,
            rb,
        ) || qs_goaway_step(old, new, ev) || qs_end_step(old, new, now) || crate::api::qs_count_step(old, new),
    ensures
        feds_on(old, new, None, 0),
        new.h3s.conn.paths.paths == old.h3s.conn.paths.paths,
{
    reveal(respond_step);
    reveal(send_body_step);
    reveal(h3s_step_send_response);
    reveal(h3s_step_send_body);
    reveal(h3s_step_shutdown);
    if qs_poll_cids_step(old, new, out) || qs_end_step(old, new, now) {
        reveal(quic::conn::conn_rec_kept);
        assert(quic::conn::conn_why_kept(old.h3s.conn, new.h3s.conn)) by {
            crate::closing::lemma_close_kept(old, new);
        }
        lemma_fed_kept(old.h3s.conn, new.h3s.conn, None, 0);
    }
    if crate::api::qs_count_step(old, new) {
        quic::api_spec::conn_fed::lemma_fed_counted(old.h3s.conn, new.h3s.conn);
    }
}

/// Nothing processed yet, and no path used but `path`, which has no history and nothing to answer; the handshake is on it.
pub open spec fn fed_none(c: SpecConn, path: PathId) -> bool {
    &&& c.rs is Some
    &&& c.hs.hs_path == path
    &&& forall|i: PathId| #[trigger] quic::conn::owed_ch(c, i) == 0
    &&& forall|i: PathId, d: [u8; 8]| !#[trigger] quic::api_spec::echoes::asked_out(c, i, d)
    &&& c.rx_log.len() == 0
    &&& forall|i: PathId| #[trigger] c.paths.paths.ever(i) ==> i == path
    &&& forall|i: PathId| (#[trigger] quic::api_spec::path_heard::tr(c.paths.paths, i)).len() == 0
}

/// `accept`: the histories go on from those of a connection that did nothing yet.
pub proof fn lemma_feds_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    -> (c0: SpecConn)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        fed_none(c0, path),
        conn_fed(c0, q.h3s.conn, Some(path), d.len()),
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    let c0 = lemma_feds_first(d, path, now, r.conn, tp, k, c);
    let p = Some(path);
    lemma_feds_settle(s2, q, Seq::empty(), ev);
    lemma_feds_then(c0, c, s2.h3s.conn, p, d.len());
    lemma_feds_then(c0, s2.h3s.conn, q.h3s.conn, p, d.len());
    c0
}

/// RFC 9000 §8.1: `accept` counts the whole datagram that began the connection.
pub proof fn lemma_accept_counts(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        d.len() <= recv_sum(tr(q.h3s.conn.paths.paths, path)),
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    let p = Some(path);
    let c0 = lemma_feds_first(d, path, now, r.conn, tp, k, c);
    lemma_first_counts(d, path, now, r.conn, tp, k, c);
    lemma_fed_some(c0, c, p, d.len());
    lemma_fed_kept(c, c, p, 0);
    lemma_feds_settle(s2, q, Seq::empty(), ev);
    lemma_feds_then(c, c, s2.h3s.conn, p, 0);
    lemma_feds_then(c, s2.h3s.conn, q.h3s.conn, p, 0);
    lemma_fed_counts(c, q.h3s.conn, p, 0, path);
}

/// The passes over the packets behind the first in error take none of the count back.
proof fn lemma_passes_count(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        m.rs is Some,
    ensures
        recv_sum(tr(m.paths.paths, w.path)) <= recv_sum(tr(n.paths.paths, w.path)),
{
    let inv = |x: SpecConn| x.rs is Some && recv_sum(tr(m.paths.paths, w.path)) <= recv_sum(tr(x.paths.paths, w.path));
    assert forall|a: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, b: SpecConn| inv(a) && #[trigger] pass_at(w, a, z, k, g, b) implies inv(b) by {
        let r = open_next_kp(w, z, k, g);
        let len = w.d.len() as usize;
        lemma_fed_pass(a, b, w.path, len, r.0, r.1, w.now, w.rand, false);
        let got = if !a.paths.paths.ever(w.path) { len as nat } else { 0 };
        lemma_fed_some(a, b, Some(w.path), got);
        lemma_fed_counts(a, b, Some(w.path), got, w.path);
    }
    lemma_passes_keep(w, m, off, kp, f, n, kp1, f1, inv);
}

proof fn lemma_first_counts(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, k: Seq<Option<SpecKeyPair>>, c: SpecConn)
    requires
        accept_datagram_step(d, path, now, rand, tp, k, Some(c)),
    ensures
        d.len() <= recv_sum(tr(c.paths.paths, path)),
{
    let x = lemma_accept_by(d, path, now, rand, tp, k, c);
    reveal(accept_datagram_step);
    let (c0, m) = (x.c0, x.m);
    let rx = accept_rx(d, k);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(c0, path);
    lemma_counted_datagram(c0, m, path, d.len() as usize, rx.packets, rx.error, now, rand);
    lemma_fed_datagram(c0, m, path, d.len() as usize, rx.packets, rx.error, now, rand);
    lemma_fed_some(c0, m, Some(path), d.len());
    lemma_passes_count(accept_cx(d, path, now, rand, k, x.nn), m, rx.end, None, accept_failed(d, k), c, x.kp, x.f);
}

proof fn lemma_feds_first(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, tp: TransportParams, k: Seq<Option<SpecKeyPair>>, c: SpecConn)
    -> (c0: SpecConn)
    requires
        accept_datagram_step(d, path, now, rand, tp, k, Some(c)),
    ensures
        fed_none(c0, path),
        conn_fed(c0, c, Some(path), d.len()),
{
    let x = lemma_accept_by(d, path, now, rand, tp, k, c);
    reveal(accept_datagram_step);
    let c0 = x.c0;
    let rx = accept_rx(d, k);
    assert(conn_accept_ld(Some(c0), path, now));
    assert forall|i: PathId| #[trigger] quic::conn::owed_ch(c0, i) == 0 by {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(c0, i);
    }
    assert forall|i: PathId, y: [u8; 8]| !#[trigger] quic::api_spec::echoes::asked_out(c0, i, y) by {
        assert(c0.paths.paths.has(i) == (i == path));
    }
    lemma_fed_datagram(c0, x.m, path, d.len() as usize, rx.packets, rx.error, now, rand);
    lemma_fed_passes(c0, accept_cx(d, path, now, rand, k, x.nn), x.m, rx.end, None, accept_failed(d, k), c, x.kp, x.f);
    c0
}

/// The packets processed are the log's.
pub open spec fn rx_told(q: SpecQuicServer) -> bool {
    crate::api_spec::qs_link::rx_pkts(q.h3s.conn) == crate::api_spec::qs_acts::got_pkts(q.log)
}

/// After every call that opens packets, those the connection processed are those of its log.
pub proof fn lemma_told_steps(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    prog: (nat, nat, nat), tp: TransportParams, out: Seq<u8>)
    ensures
        receive_step(old, d, path, now, r, new, ev) ==> rx_told(new),
        pump_step(old, now, r, new, ev, prog) ==> rx_told(new),
        accepted_ok(d, path, now, r, tp, Some(new), ev) ==> rx_told(new),
        transmit_step(old, now, new, Some(path), out) ==> rx_told(new),
        transmit_step(old, now, new, None, out) ==> rx_told(new),
{
    reveal(receive_step);
    reveal(pump_step);
    reveal(accepted_ok);
    reveal(transmit_step);
}

} // verus!
