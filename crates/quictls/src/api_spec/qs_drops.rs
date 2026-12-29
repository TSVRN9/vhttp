//! Why a packet that opened was dropped (master clause E4): each packet of a datagram that opens under the keys the connection holds is, after
//! `receive`, in its log as the next packet processed, or there is a reason of RFC 9000 or RFC 9001 for the drop, read off the connection
//! as the datagram found it and its two logs (`dropped_for`). A packet that opens and is in error closes the connection, or was dropped for
//! one of the same reasons; the packets behind it are opened all the same (`whole_by`), and it is judged after them. The datagram's second pass, once TLS completes on it, is not said here.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_acts::*;
#[cfg(verus_keep_ghost)]
use super::qs_step::feed_max;
#[cfg(verus_keep_ghost)]
use super::qs_ensures::qs_ensures_feed;
use super::qs_held::*;
#[cfg(verus_keep_ghost)]
use super::qs_heard::*;
#[cfg(verus_keep_ghost)]
use super::qs_kp::*;
#[cfg(verus_keep_ghost)]
use super::qs_late::{app_only, lemma_app_refl, lemma_app_tls, lemma_app_trans, only_app};
#[cfg(verus_keep_ghost)]
use super::qs_link::rx_pkts;
#[cfg(verus_keep_ghost)]
use super::qs_met::walk_offs;
#[cfg(verus_keep_ghost)]
use super::qs_step::receive_step;
use super::qs_taken::*;
use super::qs_view::*;
use crate::glue::*;
#[cfg(verus_keep_ghost)]
use crate::qsg::reads::*;
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_rx::{conn_rx_run, lemma_rx_run_quiet, lemma_rx_run_refl};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::{conn_step_on_datagram, conn_step_on_reset_candidate};
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::opened::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::{largest3, pipe_mid};
#[cfg(verus_keep_ghost)]
use quic::api_spec::refusals::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes::{lemma_first_pass, PassCx};
#[cfg(verus_keep_ghost)]
use quic::api_spec::passes_flat::{all_over, heads, lemma_all_same, lemma_pipe_told, in_turns, pipe_told, pipe_marks};
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::pass_cx;
#[cfg(verus_keep_ghost)]
use quic::api_spec::walk_order::lemma_walk_placed;
#[cfg(verus_keep_ghost)]
use quic::api_spec::opened::packet_after;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::pipe_receive_rx;
use quic::datagram::{PathId, SpecPlain};
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::pipeline::rx_keys;
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::{marked_pkts, rx_time};
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use tls::flight::Level;

verus! {

/// The packets of the datagram `d` that open under the keys `o` holds, in order.
pub open spec fn opened_by(o: SpecQuicServer, d: Seq<u8>, now: u64) -> Seq<SpecPlain> {
    rx_of_kp(o.h3s.conn, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now).0.packets
}

/// The packet in error that the walk over `d` kept, the last of them.
pub open spec fn error_by(o: SpecQuicServer, d: Seq<u8>, now: u64) -> Option<(u64, SpecPlain)> {
    rx_of_kp(o.h3s.conn, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now).0.error
}

/// `opened_by` leaves out no packet of `d` that opens under the keys `o` holds, but those in error themselves, or past the integrity
/// limit (RFC 9001 §6.6).
#[verifier::opaque]
pub open spec fn whole_by(o: SpecQuicServer, d: Seq<u8>, now: u64) -> bool {
    let (c, r) = (o.h3s.conn, rx_of_kp(o.h3s.conn, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now));
    d.len() <= quic::aead::MAX_UDP_PAYLOAD ==> walk_whole(d, rx_keys(o.keys, quic::api_spec::pipe_step::opens_1rtt(c)), o.kp, largest3(c), opened_by(o, d, now), error_by(o, d, now),
        rx_over(r.1, r.2))
}

/// The packets of `ps` that `took` marks, in order.
pub open spec fn marked(ps: Seq<SpecPlain>, took: Seq<bool>) -> Seq<SpecPlain>
    decreases took.len(),
{
    if took.len() == 0 {
        Seq::empty()
    } else if took.last() {
        marked(ps, took.drop_last()).push(ps[took.len() - 1])
    } else {
        marked(ps, took.drop_last())
    }
}

/// What every pass of `o` over the datagram `d` at `now` reads.
pub open spec fn cx_of(o: SpecQuicServer, d: Seq<u8>, now: u64) -> PassCx {
    pass_cx(o.h3s.conn, o.keys, qs_nn(o), d, 0, now, Seq::empty())
}

/// All that the datagram `d` lists for `o`, in order: each packet that opens, and each header in error, marked (RFC 9000 §12.2).
pub open spec fn listed_by(o: SpecQuicServer, d: Seq<u8>, now: u64) -> Seq<(SpecPlain, bool)> {
    let r = rx_of_kp(o.h3s.conn, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now);
    in_turns(cx_of(o, d, now), r.0, r.1, r.2)
}

/// Past the integrity limit something of `d` was left unopened (RFC 9001 §6.6).
pub open spec fn over_by(o: SpecQuicServer, d: Seq<u8>, now: u64) -> bool {
    let r = rx_of_kp(o.h3s.conn, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now);
    rx_over(r.1, r.2) || all_over(cx_of(o, d, now), r.0.end, r.1, r.2)
}

/// The connection `n` has judged the list of `d` for `o` as far as `took` goes: each packet not processed was dropped for a reason, or is in
/// error and the connection ended; and an open connection, within the integrity limit, judged all of it.
pub open spec fn judged_by(o: SpecQuicServer, n: SpecConn, d: Seq<u8>, path: PathId, now: u64, took: Seq<bool>) -> bool {
    let (c, all) = (o.h3s.conn, listed_by(o, d, now));
    let ps = heads(all).take(took.len() as int);
    &&& took.len() <= all.len()
    &&& forall|i: int| 0 <= i < took.len() && (n.v_phase_spec() is Open || !all[i].1) && !#[trigger] took[i] ==> dropped_for(c, n, path, d.len() as usize,
        rx_time(c, now), ps, took, i)
    &&& forall|i: int| 0 <= i < took.len() && all[i].1 ==> !#[trigger] took[i]
    &&& n.v_phase_spec() is Open && !over_by(o, d, now) ==> took.len() == all.len()
}

/// The open connection `o` received the datagram `d` on `path` at `now` and is then `n`: of the packets the datagram lists, those marked `took`
/// are the next in `n`'s log, and each other one was dropped for a reason (`judged_by`).
pub open spec fn drops_by(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, took: Seq<bool>) -> bool {
    &&& (got_pkts(o.log) + marked(heads(listed_by(o, d, now)).take(took.len() as int), took)).is_prefix_of(got_pkts(n.log))
    // what the log gained after the packets marked are 1-RTT packets
    &&& app_after(o.log, n.log, marked(heads(listed_by(o, d, now)).take(took.len() as int), took))
    // while the handshake's keys are there, each entry names the place where the walk found its packet
    &&& places_by(o, n, d, now, took)
    &&& judged_by(o, n.h3s.conn, d, path, now, took)
    &&& whole_by(o, d, now)
}

/// The packets taken in `n` after those of `o` and `xs` are 1-RTT packets.
pub open spec fn app_after(o: Seq<TlsCall>, n: Seq<TlsCall>, xs: Seq<SpecPlain>) -> bool {
    forall|g: int| got_pkts(o).len() + xs.len() <= g < got_pkts(n).len() ==> (#[trigger] got_pkts(n)[g]).kind is OneRtt
}

proof fn lemma_app_after(o: Seq<TlsCall>, m: Seq<TlsCall>, n: Seq<TlsCall>, xs: Seq<SpecPlain>)
    requires
        got_pkts(m) == got_pkts(o) + xs,
        log_ext(m, n),
        only_app(m, n),
    ensures
        app_after(o, n, xs),
    decreases n.len(),
{
    reveal(log_ext);
    reveal(only_app);
    if n.len() == m.len() {
        assert(n =~= m);
    } else {
        let k = n.drop_last();
        assert(log_ext(m, k) && only_app(m, k));
        lemma_app_after(o, m, k, xs);
        assert(app_only(n[n.len() - 1]));
        lemma_pkts_ext(m, k);
        assert forall|g: int| got_pkts(o).len() + xs.len() <= g < got_pkts(n).len() implies (#[trigger] got_pkts(n)[g]).kind is OneRtt by {
            if g < got_pkts(k).len() {
                assert(got_pkts(n)[g] == got_pkts(k)[g]);
            }
        }
    }
}

/// The log `n` is `o`, the packets at `places`, which `m` has all of, and then 1-RTT packets alone.
pub open spec fn placed_by(o: Seq<TlsCall>, m: Seq<TlsCall>, n: Seq<TlsCall>, places: Seq<nat>) -> bool {
    &&& got_places(m) == got_places(o) + places
    &&& log_ext(m, n)
    &&& only_app(m, n)
}

/// The log goes on from `o` to `n` by entries that name the places of the marked packets and then 1-RTT packets alone, unless `o` has only 1-RTT keys left.
///
/// The second pass, which TLS completes on the datagram, has only those, and its packet is the last of its datagram.
#[verifier::opaque]
pub open spec fn places_by(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, now: u64, took: Seq<bool>) -> bool {
    d.len() <= quic::aead::MAX_UDP_PAYLOAD && (o.keys[0] is Some || o.keys[1] is Some) ==> exists|m: Seq<TlsCall>| #[trigger] placed_by(o.log, m, n.log,
        marked_off(walk_offs(o, d, now), took))
}

/// The pipeline's pass of `receive` over an open connection: the log went on by the packets it took, each at the walk's place.
#[verifier::opaque]
pub open spec fn rx_placed(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>) -> bool {
    o.h3s.conn.v_phase_spec() is Open && d.len() <= quic::aead::MAX_UDP_PAYLOAD ==> exists|m: SpecConn, c1: SpecConn, kp1: Option<quic::api_spec::p4d::SpecKeyPhase>,
        f1: nat| #[trigger] placed_mid(o, n, d, path, now, rand, m, c1, kp1, f1)
}

/// The states between the passes, and the places of what they took (`pipe_marks`).
pub open spec fn placed_mid(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, m: SpecConn, c1: SpecConn,
    kp1: Option<quic::api_spec::p4d::SpecKeyPhase>, f1: nat) -> bool {
    let r = rx_of_kp(o.h3s.conn, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now);
    let w = pass_cx(o.h3s.conn, o.keys, qs_nn(o), d, path, now, rand);
    &&& pipe_mid(w, o.h3s.conn, r.0, r.1, r.2, m, c1, n.h3s.conn, kp1, f1)
    &&& got_places(n.log) == got_places(o.log) + marked_off(walk_offs(o, d, now), pipe_marks(w, o.h3s.conn, m, c1, r.0, r.1, r.2, kp1, f1))
}

/// The packet in error `e`, judged after `ps`, left the connection open for a reason to drop it.
pub open spec fn error_dropped(c: SpecConn, n: SpecConn, path: PathId, len: usize, t: u64, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, took: Seq<bool>) -> bool {
    n.v_phase_spec() is Open ==> (e matches Some((_, h)) ==> dropped_for(c, n, path, len, t, ps.push(h), took.push(false), ps.len() as int))
}

#[verifier::opaque]
pub open spec fn drops_told(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64) -> bool {
    o.h3s.conn.v_phase_spec() is Open ==> exists|took: Seq<bool>| #[trigger] drops_by(o, n, d, path, now, took)
}

/// One pass of `on_datagram`, by the connection's own list of packets.
pub open spec fn dropped_all(c: SpecConn, n: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, took: Seq<bool>) -> bool {
    &&& took.len() == ps.len()
    &&& n.rx_log == c.rx_log + marked_pkts(path, rx_time(c, now), c.out_log.len(), ps, took)
    &&& forall|i: int| 0 <= i < ps.len() && !#[trigger] took[i] ==> dropped_for(c, n, path, len, rx_time(c, now), ps, took, i)
    &&& error_dropped(c, n, path, len, rx_time(c, now), ps, e, took)
}

/// `on_datagram` on what the walk opened.
pub proof fn lemma_dgram_drops(c: SpecConn, n: SpecConn, ks: Seq<Option<SpecKeyPair>>, kp: Option<quic::api_spec::p4d::SpecKeyPhase>, d: Seq<u8>, path: PathId,
    len: usize, now: u64, rand: Seq<u8>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>) -> (took: Seq<bool>)
    requires
        rec_tied(c) && recs_plain(c),
        c.v_phase_spec() is Open,
        walk_ok(d, ks, kp, largest3(c), ps, e),
        conn_step_on_datagram(c, n, path, len, ps, e, now, rand),
    ensures
        dropped_all(c, n, path, len, now, ps, e, took),
{
    let took = crate::qsg::logrx::lemma_rx_took(c, n, path, len, ps, e, now, rand);
    lemma_dgram_drops_of(c, n, ks, kp, d, path, len, now, rand, ps, e, took);
    took
}

/// The same of the `took` that the step is known to have marked.
pub proof fn lemma_dgram_drops_of(c: SpecConn, n: SpecConn, ks: Seq<Option<SpecKeyPair>>, kp: Option<quic::api_spec::p4d::SpecKeyPhase>, d: Seq<u8>, path: PathId,
    len: usize, now: u64, rand: Seq<u8>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        rec_tied(c) && recs_plain(c),
        c.v_phase_spec() is Open,
        walk_ok(d, ks, kp, largest3(c), ps, e),
        conn_step_on_datagram(c, n, path, len, ps, e, now, rand),
        quic::rfc_conn::conn_took_logged(c, n, path, len, now, ps, e, took),
    ensures
        dropped_all(c, n, path, len, now, ps, e, took),
{
    lemma_walk_wf(d, ks, kp, largest3(c), ps, e);
    assert(took.len() == ps.len()) by {
        reveal(quic::rfc_conn::conn_took_logged);
        reveal(quic::conn::conn_marked);
    }
    assert(n.rx_log == c.rx_log + marked_pkts(path, rx_time(c, now), c.out_log.len(), ps, took)) by {
        reveal(quic::rfc_conn::conn_took_logged);
    }
    assert(quic::conn::conn_marked(c, n, path, len, ps, e, took)) by {
        reveal(quic::rfc_conn::conn_took_logged);
    }
    assert forall|i: int| 0 <= i < ps.len() && !#[trigger] took[i] implies dropped_for(c, n, path, len, rx_time(c, now), ps, took, i) by {
        lemma_dropped_why(c, n, path, len, rx_time(c, now), ps, e, took, i);
    }
    if let Some((code, h)) = e {
        if n.v_phase_spec() is Open {
            lemma_error_why(c, n, path, len, rx_time(c, now), ps, code, h, took);
        }
    }
}

/// The states between the pipeline's passes (split from `lemma_pass_drops` for the rlimit).
pub proof fn lemma_pass_mid(o: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s1: SpecQuicServer) -> (r: (SpecConn, SpecConn, Option<
    quic::api_spec::p4d::SpecKeyPhase>, nat))
    requires
        h3s_step_receive_kp(o.h3s, o.keys, o.kp, o.failed_lh, qs_nn(o), d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
    ensures
        ({
            let rx = rx_of_kp(o.h3s.conn, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now);
            let w = pass_cx(o.h3s.conn, o.keys, qs_nn(o), d, path, now, rand);
            pipe_mid(w, o.h3s.conn, rx.0, rx.1, rx.2, r.0, r.1, s1.h3s.conn, r.2, r.3)
        }),
{
    reveal(h3s_step_receive_kp);
    let rx = rx_of_kp(o.h3s.conn, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now);
    let w = pass_cx(o.h3s.conn, o.keys, qs_nn(o), d, path, now, rand);
    let (kp1, f1) = choose|kp1: Option<quic::api_spec::p4d::SpecKeyPhase>, f1: nat| #[trigger] pipe_receive_rx(w, o.h3s.conn, rx.0, rx.1, rx.2, s1.h3s.conn, kp1, f1);
    let (m, c1) = choose|m: SpecConn, c1: SpecConn| #[trigger] pipe_mid(w, o.h3s.conn, rx.0, rx.1, rx.2, m, c1, s1.h3s.conn, kp1, f1);
    (m, c1, kp1, f1)
}

/// The walk over the datagram, of the packets `opened_by` names (split from `lemma_pass_drops` for the rlimit).
pub proof fn lemma_walk_by(o: SpecQuicServer, d: Seq<u8>, now: u64)
    requires
        o.keys.len() == 3,
    ensures
        walk_ok(d, rx_keys(o.keys, quic::api_spec::pipe_step::opens_1rtt(o.h3s.conn)), o.kp, largest3(o.h3s.conn), opened_by(o, d, now), error_by(o, d, now)),
{
    let c = o.h3s.conn;
    lemma_walk_opened(d, rx_keys(o.keys, quic::api_spec::pipe_step::opens_1rtt(c)), o.kp, o.failed_lh, largest3(c), qs_nn(o), now, c.v_pto_spec());
}

/// The reset tail, if there is one, processes no packet and reopens nothing.
pub proof fn lemma_tail_quiet(c1: SpecConn, c2: SpecConn, t: Seq<u8>, now: u64)
    requires
        conn_step_on_reset_candidate(c1, c2, t, now),
    ensures
        c2.rx_log == c1.rx_log,
        c2.v_phase_spec() is Open ==> c1.v_phase_spec() is Open,
{
}

/// What follows the passes in the pipeline, the reset tail, processes no packet.
proof fn lemma_mid_quiet(w: quic::api_spec::passes::PassCx, c0: SpecConn, rx: quic::protect::SpecRx, kp: Option<quic::api_spec::p4d::SpecKeyPhase>, f: nat, m: SpecConn, c1: SpecConn,
    c2: SpecConn, kp1: Option<quic::api_spec::p4d::SpecKeyPhase>, f1: nat)
    requires
        pipe_mid(w, c0, rx, kp, f, m, c1, c2, kp1, f1),
    ensures
        c2.rx_log == c1.rx_log,
        c2.v_phase_spec() is Open ==> c1.v_phase_spec() is Open,
{
    if let Some(t) = rx.reset_tail {
        lemma_tail_quiet(c1, c2, t, w.now);
    }
}

/// Where the first walk over `d` ended, a packet begins, behind the start.
pub proof fn lemma_walk_end(o: SpecQuicServer, d: Seq<u8>, now: u64)
    requires
        o.keys.len() == 3,
    ensures
        ({
            let r = rx_of_kp(o.h3s.conn, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now);
            let w = cx_of(o, d, now);
            &&& quic::api_spec::passes::first_ok(d, r.0)
            &&& w.keys.len() == 3 && w.largest.len() == 3
            &&& r.0.end < d.len() ==> d.len() <= quic::aead::MAX_UDP_PAYLOAD && 0 < r.0.end && packet_at(d, r.0.end) && r.1 == o.kp
        }),
{
    hide(rfc_open_datagram_kp);
    let c = o.h3s.conn;
    let w = cx_of(o, d, now);
    lemma_first_pass(w, o.kp, o.failed_lh);
    let r = rx_of_kp(c, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now);
    if r.0.end < d.len() {
        let q = lemma_walk_placed(d, w.keys, o.kp, o.failed_lh, w.largest, w.nn, w.now, w.pto);
        assert(r.0.error is Some);
        assert(r.0.end == packet_after(d, q.1));
        // `packet_after` is behind `q.1` or the datagram's end
        assert(0 < r.0.end);
    }
}

/// The connection `n` logged the marked packets of the listed datagram.
#[verifier::opaque]
spec fn marked_log(o: SpecQuicServer, n: SpecConn, d: Seq<u8>, path: PathId, now: u64, took: Seq<bool>) -> bool {
    n.rx_log == o.h3s.conn.rx_log + marked_pkts(path, rx_time(o.h3s.conn, now), o.h3s.conn.out_log.len(), heads(listed_by(o, d, now)).take(
        took.len() as int), took)
}

/// What `rx_logged` says of the server the datagram came to.
proof fn lemma_logged_facts(o: SpecQuicServer, s1: SpecQuicServer, d: Seq<u8>)
    requires
        o.h3s.conn.v_phase_spec() is Open,
        rx_logged(o, s1, d),
    ensures
        o.keys.len() == 3 && rec_tied(o.h3s.conn) && recs_plain(o.h3s.conn),
{
    reveal(rx_logged);
    reveal(recs_told);
}

/// The pipeline: the datagram, then a reset tail, which processes no packet.
#[verifier::spinoff_prover]
pub proof fn lemma_pass_drops(o: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s1: SpecQuicServer) -> (took: Seq<bool>)
    requires
        o.h3s.conn.v_phase_spec() is Open,
        rx_logged(o, s1, d),
        h3s_step_receive_kp(o.h3s, o.keys, o.kp, o.failed_lh, qs_nn(o), d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
        rx_placed(o, s1, d, path, now, rand),
    ensures
        judged_by(o, s1.h3s.conn, d, path, now, took),
        s1.h3s.conn.rx_log == o.h3s.conn.rx_log + marked_pkts(path, rx_time(o.h3s.conn, now), o.h3s.conn.out_log.len(), heads(listed_by(o, d, now)).take(
            took.len() as int), took),
        o.keys.len() == 3,
        places_by(o, s1, d, now, took),
{
    lemma_logged_facts(o, s1, d);
    let took = lemma_pass_body(o, d, path, now, rand, s1);
    reveal(marked_log);
    took
}

/// The same, of what `rx_logged` says of the server.
#[verifier::spinoff_prover]
proof fn lemma_pass_body(o: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s1: SpecQuicServer) -> (took: Seq<bool>)
    requires
        o.h3s.conn.v_phase_spec() is Open,
        o.keys.len() == 3 && rec_tied(o.h3s.conn) && recs_plain(o.h3s.conn),
        h3s_step_receive_kp(o.h3s, o.keys, o.kp, o.failed_lh, qs_nn(o), d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
        rx_placed(o, s1, d, path, now, rand),
    ensures
        judged_by(o, s1.h3s.conn, d, path, now, took),
        marked_log(o, s1.h3s.conn, d, path, now, took),
        o.keys.len() == 3,
        places_by(o, s1, d, now, took),
{
    let (c0, c2) = (o.h3s.conn, s1.h3s.conn);
    let r = rx_of_kp(c0, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now);
    let w = pass_cx(c0, o.keys, qs_nn(o), d, path, now, rand);
    let (m, c1, kp1, f1) = if d.len() <= quic::aead::MAX_UDP_PAYLOAD {
        reveal(rx_placed);
        choose|m: SpecConn, c1: SpecConn, kp1: Option<quic::api_spec::p4d::SpecKeyPhase>, f1: nat| #[trigger] placed_mid(o, s1, d, path, now, rand, m, c1, kp1, f1)
    } else {
        lemma_pass_mid(o, d, path, now, rand, s1)
    };
    lemma_walk_by(o, d, now);
    lemma_walk_end(o, d, now);
    let took = lemma_told(o, d, path, now, rand, m, c1, c2, kp1, f1);
    assert(places_by(o, s1, d, now, took)) by {
        reveal(places_by);
        if d.len() <= quic::aead::MAX_UDP_PAYLOAD {
            lemma_app_refl(s1.log);
            assert(log_ext(s1.log, s1.log)) by {
                reveal(log_ext);
            }
            assert(placed_by(o.log, s1.log, s1.log, marked_off(walk_offs(o, d, now), took)));
        }
    }
    took
}

/// What the passes of `receive` did with the listed datagram, judged.
#[verifier::spinoff_prover]
proof fn lemma_told(o: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, m: SpecConn, c1: SpecConn, c2: SpecConn, kp1: Option<quic::api_spec::p4d::SpecKeyPhase>,
    f1: nat) -> (took: Seq<bool>)
    requires
        o.h3s.conn.v_phase_spec() is Open,
        o.keys.len() == 3 && rec_tied(o.h3s.conn) && recs_plain(o.h3s.conn),
        walk_ok(d, rx_keys(o.keys, quic::api_spec::pipe_step::opens_1rtt(o.h3s.conn)), o.kp, largest3(o.h3s.conn), opened_by(o, d, now), error_by(o, d, now)),
        ({
            let r = rx_of_kp(o.h3s.conn, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now);
            let w = cx_of(o, d, now);
            &&& quic::api_spec::passes::first_ok(d, r.0)
            &&& w.keys.len() == 3 && w.largest.len() == 3
            &&& r.0.end < d.len() ==> d.len() <= quic::aead::MAX_UDP_PAYLOAD && 0 < r.0.end && packet_at(d, r.0.end) && r.1 == o.kp
        }),
        ({
            let r = rx_of_kp(o.h3s.conn, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now);
            let w = pass_cx(o.h3s.conn, o.keys, qs_nn(o), d, path, now, rand);
            pipe_mid(w, o.h3s.conn, r.0, r.1, r.2, m, c1, c2, kp1, f1)
        }),
    ensures
        judged_by(o, c2, d, path, now, took),
        marked_log(o, c2, d, path, now, took),
        ({
            let r = rx_of_kp(o.h3s.conn, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now);
            took == pipe_marks(pass_cx(o.h3s.conn, o.keys, qs_nn(o), d, path, now, rand), o.h3s.conn, m, c1, r.0, r.1, r.2, kp1, f1)
        }),
{
    hide(rfc_open_datagram_kp);
    hide(conn_step_on_datagram);
    let c0 = o.h3s.conn;
    let r = rx_of_kp(c0, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now);
    let w = pass_cx(c0, o.keys, qs_nn(o), d, path, now, rand);
    let took = lemma_pipe_told(w, c0, m, c1, r.0, o.kp, r.1, r.2, kp1, f1);
    let cx = cx_of(o, d, now);
    lemma_all_same(w, cx, r.0.end, r.1, r.2);
    assert(in_turns(w, r.0, r.1, r.2) == listed_by(o, d, now));
    lemma_mid_quiet(w, c0, r.0, r.1, r.2, m, c1, c2, kp1, f1);
    lemma_judged_later(o, c1, c2, d, path, now, took);
    assert(marked_log(o, c2, d, path, now, took)) by {
        reveal(marked_log);
    }
    took
}

/// A reason stays one while no connection that has ended opens again.
pub proof fn lemma_judged_later(o: SpecQuicServer, m: SpecConn, n: SpecConn, d: Seq<u8>, path: PathId, now: u64, took: Seq<bool>)
    requires
        n.v_phase_spec() is Open ==> m.v_phase_spec() is Open,
        judged_by(o, m, d, path, now, took),
    ensures
        judged_by(o, n, d, path, now, took),
{
    let (c, all) = (o.h3s.conn, listed_by(o, d, now));
    let ps = heads(all).take(took.len() as int);
    let (len, t) = (d.len() as usize, rx_time(c, now));
    assert forall|i: int| 0 <= i < took.len() && (n.v_phase_spec() is Open || !all[i].1) && !#[trigger] took[i] implies dropped_for(c, n, path, len, t, ps, took, i) by {
        if !all[i].1 || n.v_phase_spec() is Open {
            assert(dropped_for(c, m, path, len, t, ps, took, i));
            reveal(dropped_for);
        }
    }
}

/// A pass that processed no packet and logged none satisfies `rx_placed`.
pub proof fn lemma_placed_none(o: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s1: SpecQuicServer)
    requires
        h3s_step_receive_kp(o.h3s, o.keys, o.kp, o.failed_lh, qs_nn(o), d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
        o.h3s.conn.v_phase_spec() is Open ==> rec_tied(o.h3s.conn) && recs_plain(o.h3s.conn),
        o.keys.len() == 3,
        s1.h3s.conn.rx_log == o.h3s.conn.rx_log,
        s1.log == o.log,
    ensures
        rx_placed(o, s1, d, path, now, rand),
        super::qs_ran::conn_moved(o.h3s.conn, s1.h3s.conn, o.log, s1.log, path),
{
<<<<<<< HEAD
=======
    let (c0, c2) = (o.h3s.conn, s1.h3s.conn);
    let rx = rx_of_kp(c0, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now).0;
    let c1 = lemma_pass_mid(o, d, path, now, rand, s1);
    lemma_tail_quiet(c0, rx, d, path, now, rand, c1, c2);
    let took = crate::qsg::logrx::lemma_rx_took(c0, c1, path, d.len() as usize, rx.packets, rx.error, now, rand);
    quic::rfc_conn::lemma_marked_some(path, quic::rfc_conn::rx_time(c0, now), c0.out_log.len(), rx.packets, took);
    assert(c1.rx_log.len() == c0.rx_log.len() + quic::rfc_conn::marked_pkts(path, quic::rfc_conn::rx_time(c0, now), c0.out_log.len(), rx.packets, took).len());
    assert(!took.contains(true));
    lemma_none_marked(walk_offs(o, d, now), took);
    if c2.v_phase_spec() is Open {
        assert(c1.v_phase_spec() is Open);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_dgram_took(c1, c0, path, rx.packets, took);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_now_spec(c1);
        super::qs_ran::lemma_moved_dropped(c0.ld, c1.ld, c0.paths.paths, c1.paths.paths, o.log, c0.hs.hs_path, path, rx.packets, took, c1.now, c1.v_peer_ack_tp_spec());
    }
    assert(got_places(s1.log) =~= got_places(o.log) + marked_off(walk_offs(o, d, now), took));
    assert(placed_told(c0, c1, path, d.len() as usize, now, rx.packets, rx.error, walk_offs(o, d, now), o.log, s1.log)) by {
        reveal(placed_told);
    }
>>>>>>> 5f42ba0f0
    reveal(rx_placed);
    let c0 = o.h3s.conn;
    if c0.v_phase_spec() is Open && d.len() <= quic::aead::MAX_UDP_PAYLOAD {
        let (m, c1, kp1, f1) = lemma_pass_mid(o, d, path, now, rand, s1);
        lemma_walk_by(o, d, now);
        lemma_walk_end(o, d, now);
        let took = lemma_told(o, d, path, now, rand, m, c1, s1.h3s.conn, kp1, f1);
        let ps = heads(listed_by(o, d, now)).take(took.len() as int);
        let t = quic::rfc_conn::rx_time(c0, now);
        assert(!took.contains(true)) by {
            quic::rfc_conn::lemma_marked_some(path, t, c0.out_log.len(), ps, took);
            reveal(marked_log);
            assert(s1.h3s.conn.rx_log.len() == c0.rx_log.len() + marked_pkts(path, t, c0.out_log.len(), ps, took).len());
        }
        lemma_none_marked(walk_offs(o, d, now), took);
        assert(got_places(s1.log) =~= got_places(o.log) + marked_off(walk_offs(o, d, now), took));
        assert(placed_mid(o, s1, d, path, now, rand, m, c1, kp1, f1));
    }
}

proof fn lemma_none_marked(offs: Seq<nat>, took: Seq<bool>)
    requires
        !took.contains(true),
    ensures
        marked_off(offs, took) == Seq::<nat>::empty(),
    decreases took.len(),
{
    if took.len() > 0 {
        assert(took[took.len() - 1] != true);
        assert(!took.drop_last().contains(true)) by {
            if took.drop_last().contains(true) {
                let i = choose|i: int| 0 <= i < took.drop_last().len() && took.drop_last()[i] == true;
                assert(took[i] == true);
            }
        }
        lemma_none_marked(offs, took.drop_last());
    }
}

/// The second pass and its feed, if there is one, only add to the log.
#[verifier::spinoff_prover]
proof fn lemma_after_log(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        log_ext(s1.log, new.log),
{
    lemma_by_refl(s2.log, Some(d), r.tls);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        assert(rx_ext(s2.log, s2b.log, d)) by {
            reveal(rx_logged);
        }
        lemma_rx_by(s2.log, s2b.log, d, r.tls);
        lemma_by_trans(s2.log, s2b.log, s3.log, Some(d), r.tls);
    }
    lemma_by_trans(s1.log, s2.log, s3.log, Some(d), r.tls);
    lemma_log_of(s1.log, s3.log, Some(d), r.tls);
}

/// After the first pass the log takes 1-RTT packets alone.
proof fn lemma_after_app(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        only_app(s1.log, new.log),
{
    lemma_app_refl(s1.log);
    lemma_app_tls(s1.log, s1.log, s2.log, r.tls);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_log_of(s1.log, s2.log, None, r.tls);
        assert(log_ext(s2.log, s2b.log)) by {
            reveal(rx_logged);
            reveal(rx_ext);
        }
        lemma_app_trans(s1.log, s2.log, s2b.log);
        lemma_log_of(s2b.log, s3.log, None, r.tls);
        lemma_app_tls(s1.log, s2b.log, s3.log, r.tls);
    }
    assert(new.log == s3.log);
}

pub proof fn lemma_log_of(a: Seq<TlsCall>, b: Seq<TlsCall>, d: Option<Seq<u8>>, rt: Seq<u8>)
    requires
        log_by(a, b, d, rt),
    ensures
        log_ext(a, b),
{
    reveal(log_by);
}

pub proof fn lemma_open_before(a: SpecConn, b: SpecConn, fs: Seq<quic::frame::SpecFrame>)
    requires
        conn_rx_run(a, b, fs),
    ensures
        b.v_phase_spec() is Open ==> a.v_phase_spec() is Open,
{
    reveal(conn_rx_run);
}

/// What follows the pass in `receive` reopens no connection.
#[verifier::spinoff_prover]
proof fn lemma_after_phase(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        new.h3s.conn.v_phase_spec() is Open ==> s1.h3s.conn.v_phase_spec() is Open,
{
    lemma_reads_feed(s1.h3s.conn, s2.h3s.conn);
    lemma_open_before(s1.h3s.conn, s2.h3s.conn, Seq::empty());
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        let t1 = lemma_reads_refeed(s2, d, path, now, r.refeed, s2b);
        lemma_open_before(s2.h3s.conn, s2b.h3s.conn, t1.frames());
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, feed_max(d), ok, w, wb);
        lemma_reads_feed(s2b.h3s.conn, s3.h3s.conn);
        lemma_open_before(s2b.h3s.conn, s3.h3s.conn, Seq::empty());
    }
    lemma_reads_aead(s3, s3c, now);
    lemma_open_before(s3.h3s.conn, s3c.h3s.conn, Seq::empty());
    lemma_reads_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
    lemma_open_before(s3c.h3s.conn, new.h3s.conn, Seq::empty());
}

pub proof fn lemma_places_ext(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        log_ext(a, b),
    ensures
        got_places(a).is_prefix_of(got_places(b)),
    decreases b.len(),
{
    reveal(log_ext);
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        lemma_places_ext(a, b.drop_last());
    }
}

pub(super) proof fn lemma_pkts_ext(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        log_ext(a, b),
    ensures
        got_pkts(a).is_prefix_of(got_pkts(b)),
    decreases b.len(),
{
    reveal(log_ext);
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        lemma_pkts_ext(a, b.drop_last());
    }
}

pub proof fn lemma_marked(path: PathId, t: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    ensures
        marked_pkts(path, t, sent, ps, took).map_values(|x: RxPkt| x.p) =~= marked(ps, took),
    decreases took.len(),
{
    if took.len() > 0 {
        lemma_marked(path, t, sent, ps, took.drop_last());
    }
}

pub proof fn lemma_whole_by(o: SpecQuicServer, d: Seq<u8>, now: u64)
    requires
        o.keys.len() == 3,
    ensures
        whole_by(o, d, now),
{
    reveal(whole_by);
    let c = o.h3s.conn;
    if d.len() <= quic::aead::MAX_UDP_PAYLOAD {
        lemma_walk_whole(d, rx_keys(o.keys, quic::api_spec::pipe_step::opens_1rtt(c)), o.kp, o.failed_lh, largest3(c), qs_nn(o), now, c.v_pto_spec());
    }
}

/// The pipeline from `o` to `m`, seen from `n`, later: the log only grew, and nothing reopened.
#[verifier::spinoff_prover]
pub proof fn lemma_drops_seen(o: SpecQuicServer, m: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, took: Seq<bool>)
    requires
        rx_logged(o, m, d),
        judged_by(o, m.h3s.conn, d, path, now, took),
        m.h3s.conn.rx_log == o.h3s.conn.rx_log + marked_pkts(path, rx_time(o.h3s.conn, now), o.h3s.conn.out_log.len(), heads(listed_by(o, d, now)).take(
            took.len() as int), took),
        o.keys.len() == 3,
        log_ext(m.log, n.log),
        only_app(m.log, n.log),
        n.h3s.conn.v_phase_spec() is Open ==> m.h3s.conn.v_phase_spec() is Open,
        places_by(o, m, d, now, took),
    ensures
        drops_by(o, n, d, path, now, took),
{
    hide(judged_by);
    let c = o.h3s.conn;
    let ps = heads(listed_by(o, d, now)).take(took.len() as int);
    lemma_judged_later(o, m.h3s.conn, n.h3s.conn, d, path, now, took);
    lemma_whole_by(o, d, now);
    lemma_pkts_ext(m.log, n.log);
    lemma_places_ext(m.log, n.log);
    assert(places_by(o, n, d, now, took)) by {
        reveal(places_by);
        if d.len() <= quic::aead::MAX_UDP_PAYLOAD && (o.keys[0] is Some || o.keys[1] is Some) {
            let places = marked_off(walk_offs(o, d, now), took);
            let x = choose|x: Seq<TlsCall>| #[trigger] placed_by(o.log, x, m.log, places);
            lemma_ext_trans(x, m.log, n.log);
            lemma_app_trans(x, m.log, n.log);
            assert(placed_by(o.log, x, n.log, places));
        }
    }
    lemma_got_marked(o, m, d, path, rx_time(c, now), ps, took);
    lemma_pkts_ext(m.log, n.log);
    lemma_app_after(o.log, m.log, n.log, marked(ps, took));
}

/// The log of `m` has the packets marked behind those of `o`.
#[verifier::spinoff_prover]
proof fn lemma_got_marked(o: SpecQuicServer, m: SpecQuicServer, d: Seq<u8>, path: PathId, t: u64, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        rx_logged(o, m, d),
        m.h3s.conn.rx_log == o.h3s.conn.rx_log + marked_pkts(path, t, o.h3s.conn.out_log.len(), ps, took),
    ensures
        got_pkts(m.log) =~= got_pkts(o.log) + marked(ps, took),
{
    let c = o.h3s.conn;
    lemma_marked(path, t, c.out_log.len(), ps, took);
    assert(rx_pkts(m.h3s.conn) =~= rx_pkts(c) + marked(ps, took));
    reveal(rx_logged);
    reveal(recs_told);
}

/// `receive`: each packet of the datagram that opens is taken, or dropped with its reason.
#[verifier::spinoff_prover]
pub proof fn lemma_receive_drops(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        drops_told(old, new, d, path, now),
{
    if old.h3s.conn.v_phase_spec() is Open {
        assert(exists|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
            #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c)) by {
            reveal(receive_step);
        }
        let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
            s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        lemma_after_log(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        lemma_after_app(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        lemma_after_phase(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        lemma_mid_drops(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    } else {
        reveal(drops_told);
    }
}

proof fn lemma_mid_drops(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        old.h3s.conn.v_phase_spec() is Open,
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        log_ext(s1.log, new.log),
        only_app(s1.log, new.log),
        new.h3s.conn.v_phase_spec() is Open ==> s1.h3s.conn.v_phase_spec() is Open,
    ensures
        drops_told(old, new, d, path, now),
{
    let took = lemma_pass_drops(old, d, path, now, r.conn, s1);
    lemma_drops_seen(old, s1, new, d, path, now, took);
    lemma_drops_are(old, new, d, path, now, took);
}

pub proof fn lemma_drops_are(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, took: Seq<bool>)
    requires
        drops_by(o, n, d, path, now, took),
    ensures
        drops_told(o, n, d, path, now),
{
    reveal(drops_told);
}

proof fn lemma_no_pns(l: Seq<RxPkt>, k: PacketKind)
    requires
        forall|j: int| 0 <= j < l.len() ==> (#[trigger] l[j]).p.kind != k,
    ensures
        got_pns(l, k) == Set::<u64>::empty(),
    decreases l.len(),
{
    if l.len() > 0 {
        let m = l.drop_last();
        assert forall|j: int| 0 <= j < m.len() implies (#[trigger] m[j]).p.kind != k by {
            assert(m[j] == l[j]);
        }
        lemma_no_pns(m, k);
        assert(l[l.len() - 1].p.kind != k);
    }
}

/// No number is refused in a space none of whose packets was processed.
proof fn lemma_none_refused(l: Seq<RxPkt>, log: Seq<quic::datagram::SpecOutDatagram>, k: PacketKind, n: u64)
    requires
        forall|j: int| 0 <= j < l.len() ==> (#[trigger] l[j]).p.kind != k,
    ensures
        !refused_for(l, log, k, n),
{
    reveal(refused_for);
    assert forall|i: int, m: u64| #[trigger] rose_at(l, k, i, m) implies false by {
        assert forall|j: int| 0 <= j < i implies (#[trigger] l.take(i)[j]).p.kind != k by {
            assert(l.take(i)[j] == l[j]);
        }
        lemma_no_pns(l.take(i), k);
        let lows = choose|lows: Seq<u64>| #[trigger] quic::ack_runs::runs_of(got_pns(l.take(i), k), lows) && m <= lows[0];
        assert(got_pns(l.take(i), k).contains(lows[0]));
    }
    assert forall|lows: Seq<u64>, u: u64| #[trigger] awaits_ack(l, log, k, lows, u) implies false by {
        lemma_no_pns(l, k);
        assert(got_pns(l, k).contains(lows[0]));
    }
}

/// A `receive` of whose datagram a packet opens, to the connection ID of its first, and which says that none did and gives no error, within the integrity limit: refused.
pub proof fn lemma_left_out_rejects(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, took: Seq<bool>, off: nat, k: PacketKind)
    requires
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        opens_at(d, off, rx_keys(o.keys, quic::api_spec::pipe_step::opens_1rtt(o.h3s.conn)), o.kp, largest3(o.h3s.conn), k),
        !passed_by(d, off),
        opened_by(o, d, now).len() == 0,
        error_by(o, d, now) is None,
        ({
            let r = rx_of_kp(o.h3s.conn, o.keys, o.kp, o.failed_lh, qs_nn(o), d, now);
            !rx_over(r.1, r.2)
        }),
    ensures
        !drops_by(o, n, d, path, now, took),
{
    reveal(whole_by);
    reveal(walk_whole);
}

/// The first 1-RTT packet that a complete connection opens, to an ID of its own in use, from an address it has room for and with no
/// challenge too many, begins its datagram: a `receive` that drops it is refused, whatever reason is made up for it.
#[verifier::spinoff_prover]
pub proof fn lemma_first_dropped_rejects(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, took: Seq<bool>)
    requires
        heads(listed_by(o, d, now)).len() > 0,
        took.len() > 0 && !took[0],
        took.len() <= listed_by(o, d, now).len(),
        n.h3s.conn.v_phase_spec() is Open || !listed_by(o, d, now)[0].1,
        heads(listed_by(o, d, now))[0].kind is OneRtt,
        o.h3s.conn.live.complete,
        quic::cid::local_has_cid(o.h3s.conn.cids.local_cids.active_spec(), heads(listed_by(o, d, now))[0].dcid),
        !quic::conn::no_room(o.h3s.conn, path),
        quic::conn::owed_ch(o.h3s.conn, path) + v_count_ch(heads(listed_by(o, d, now))[0].frames) <= quic::path::MAX_RESPONSES,
        forall|j: int| 0 <= j < o.h3s.conn.rx_log.len() ==> !((#[trigger] o.h3s.conn.rx_log[j]).p.kind is OneRtt),
    ensures
        !drops_by(o, n, d, path, now, took),
{
    hide(listed_by);
    hide(app_after);
    let (c, ps) = (o.h3s.conn, heads(listed_by(o, d, now)).take(took.len() as int));
    let l = c.rx_log + marked_pkts(path, rx_time(c, now), c.out_log.len(), ps, took.take(0));
    assert(l =~= c.rx_log);
    lemma_none_refused(l, c.out_log, PacketKind::OneRtt, ps[0].pn);
    assert(!dropped_for(c, n.h3s.conn, path, d.len() as usize, rx_time(c, now), ps, took, 0)) by {
        reveal(dropped_for);
    }
}

} // verus!
