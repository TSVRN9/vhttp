//! A datagram of which the connection processes no packet, whether or not one of them is in error: it drains the open connection exactly when it
//! ends in a token that the connection looks for on its path (RFC 9000 §10.3.1). A packet in error may have closed the connection first; the token drains it
//! all the same, and nothing more is sent. `resets.rs` has it of a datagram with no error.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
use crate::resets::*;
use quic::api::conn::conn_inv;
use quic::api_spec::conn_step::{conn_reset_at, conn_step_on_reset_candidate, conn_step_pass};
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_out_log, lemma_unfold_v_reset_matches, lemma_unfold_v_reset_matches_on};
use quic::api_spec::p4d_pipe::*;
use quic::api_spec::pipe_step::pass_cx;
use quic::api_spec::passes::{lemma_passes_keep, open_next_kp, pass_at, passes, PassCx};
use quic::api_spec::p4d::SpecKeyPhase;
use quic::datagram::{PathId, SpecPlain};
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::conn::{conn_counted, conn_marked, marks_from};
use quic::rfc_resets::reset_told;

verus! {

/// What a pass keeps of an open connection when it logs no packet: it is open or closing, and looks for the tokens it looked for.
#[verifier::spinoff_prover]
proof fn lemma_idle_pass(a: SpecConn, c: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64,
    rand: Seq<u8>, first: bool)
    requires
        conn_step_pass(a, c, path, len, ps, e, now, rand, first),
        a.v_phase_spec() is Open,
    ensures
        c.out_log == a.out_log,
        a.rx_log.len() <= c.rx_log.len(),
        c.rx_log.len() == a.rx_log.len() ==> c.rx_log == a.rx_log && (c.v_phase_spec() is Open || c.v_phase_spec() is Closing)
            && c.cids.peer_cids == a.cids.peer_cids,
{
    lemma_unfold_v_out_log(a);
    lemma_unfold_v_out_log(c);
    let took = choose|took: Seq<bool>| took.len() == ps.len() && #[trigger] c.v_dgram_in(a, ps, took, e) && (c.v_phase_spec() is Open
        ==> c.v_dgram_took(a, path, ps, took)) && quic::rfc_conn::conn_took_logged(a, c, path, len, now, ps, e, took);
    let got = quic::rfc_conn::marked_pkts(path, quic::rfc_conn::rx_time(a, now), a.out_log.len(), ps, took);
    quic::rfc_conn::lemma_marked_some(path, quic::rfc_conn::rx_time(a, now), a.out_log.len(), ps, took);
    assert(c.rx_log == a.rx_log + got && conn_marked(a, c, path, len, ps, e, took)) by {
        reveal(quic::rfc_conn::conn_took_logged);
    }
    if c.rx_log.len() == a.rx_log.len() {
        if ps.len() == 0 {
            assert(took.len() == 0 && !took.contains(true));
        }
        assert(got.len() == 0);
        assert(c.rx_log =~= a.rx_log);
        assert forall|i: int| 0 <= i < took.len() implies !#[trigger] took[i] by {
            if took[i] {
                assert(took.contains(true));
            }
        }
        if ps.len() == 0 {
            reveal(quic::conn::conn_frames_judged);
            assert(quic::conn::rxq_of(c).peer_cids == c.cids.peer_cids);
        } else {
            lemma_idle_marked(a, c, path, len, ps, e, took);
        }
    }
}

/// The same where the pass had packets and none is marked.
#[verifier::spinoff_prover]
proof fn lemma_idle_marked(a: SpecConn, c: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        conn_marked(a, c, path, len, ps, e, took),
        a.v_phase_spec() is Open,
        ps.len() > 0,
        forall|i: int| 0 <= i < took.len() ==> !#[trigger] took[i],
    ensures
        c.v_phase_spec() is Open || c.v_phase_spec() is Closing,
        c.cids.peer_cids == a.cids.peer_cids,
{
    reveal(conn_marked);
    let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| conn_counted(a, path, len, v0) && #[trigger] marks_from(v0, path, len, ps, n, v, c,
        e, took);
    assert forall|i: int| 0 <= i < took.take(n).len() implies !#[trigger] took.take(n)[i] by {
        assert(!took[i]);
    }
    lemma_marks_none(v0, path, len, ps[0].dcid, ps.take(n), took.take(n), v);
    assert(quic::conn::rxq_of(v0).peer_cids == a.cids.peer_cids);
    if n < ps.len() {
        assert(!took[n]);
        assert(c.v_phase_spec() is Open);
        reveal(quic::conn::packet_stops);
        assert(quic::conn::rxq_of(c).peer_cids == quic::conn::rxq_of(v).peer_cids);
    } else if c.v_phase_spec() is Open {
        assert(quic::conn::rxq_of(c).peer_cids == quic::conn::rxq_of(v).peer_cids);
    }
}

/// What the walk has of `a` after any number of passes.
spec fn idle(a: SpecConn, x: SpecConn) -> bool {
    &&& a.rx_log.len() <= x.rx_log.len()
    &&& x.rx_log.len() == a.rx_log.len() ==> x.rx_log == a.rx_log && x.out_log == a.out_log && (x.v_phase_spec() is Open
        || x.v_phase_spec() is Closing) && x.cids.peer_cids == a.cids.peer_cids
}

proof fn lemma_idle_passes(a: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn,
    kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        idle(a, m),
    ensures
        idle(a, n),
{
    let inv = |x: SpecConn| idle(a, x);
    assert forall|x: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, y: SpecConn| inv(x) && #[trigger] pass_at(w, x, z, k, g, y) implies inv(y) by {
        let r = open_next_kp(w, z, k, g);
        lemma_idle_pass(x, y, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
    }
    lemma_passes_keep(w, m, off, kp, f, n, kp1, f1, inv);
}

/// The pipeline's pass, the tail's token and all.
#[verifier::spinoff_prover]
proof fn lemma_idle_pipe(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s1: SpecQuicServer)
    requires
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, rand, s1.h3s, s1.kp, s1.failed_lh),
        conn_inv(old.h3s.conn),
        old.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let rx = rx_of_kp(old.h3s.conn, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now).0;
            let (a, b) = (old.h3s.conn, s1.h3s.conn);
            &&& a.rx_log.len() <= b.rx_log.len()
            &&& b.rx_log.len() == a.rx_log.len() ==> match rx.reset_tail {
                Some(t) if a.v_reset_matches_on(t, path) => b.v_phase_spec() is Draining && b.rx_log == a.rx_log && reset_told(b, t),
                _ => b.v_phase_spec() is Open || b.v_phase_spec() is Closing,
            }
        }),
{
    let (a, b) = (old.h3s.conn, s1.h3s.conn);
    let x = rx_of_kp(a, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now);
    let rx = x.0;
    let w = pass_cx(a, old.keys, qs_nn(old), d, path, now, rand);
    let (m, c1) = crate::closing::lemma_pipe_states(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, rand, s1.h3s, s1.kp,
        s1.failed_lh);
    lemma_idle_pass(a, m, path, d.len() as usize, rx.packets, rx.error, now, rand, true);
    lemma_idle_passes(a, w, m, rx.end, x.1, x.2, c1, s1.kp, s1.failed_lh);
    if let Some(t) = rx.reset_tail {
        lemma_drained_tail(c1, b, t, now);
        assert(b.rx_log == c1.rx_log && b.out_log == c1.out_log);
        if c1.rx_log.len() == a.rx_log.len() {
            lemma_unfold_v_reset_matches_on(a, t, path);
            lemma_unfold_v_reset_matches_on(c1, t, path);
            if a.v_reset_matches_on(t, path) {
                lemma_unfold_v_reset_matches(a, t);
                quic::cid::lemma_match_on_any(a.cids.peer_cids.entries(), t, path);
                quic::rfc_resets::lemma_reset_told(a, t);
                assert(reset_told(b, t));
            }
        }
    }
}

/// `receive`: with no packet of the datagram processed, the connection drains iff the datagram ends in a token it looks for on its path, and
/// then its logs say so (`reset_told`).
#[verifier::spinoff_prover]
pub proof fn lemma_receive_idle(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        conn_inv(old.h3s.conn),
        old.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let rx = rx_of_kp(old.h3s.conn, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now).0;
            let (a, b) = (old.h3s.conn, new.h3s.conn);
            &&& a.rx_log.len() <= b.rx_log.len()
            // the tail is the datagram's last 16 bytes
            &&& rx.reset_tail matches Some(t) ==> d.len() >= 21 && t == d.subrange(d.len() - 16, d.len() as int)
            &&& b.rx_log.len() == a.rx_log.len() ==> match rx.reset_tail {
                Some(t) if a.v_reset_matches_on(t, path) => b.v_phase_spec() is Draining && b.rx_log == a.rx_log && reset_told(b, t),
                _ => !(b.v_phase_spec() is Draining),
            }
        }),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_idle_pipe(old, d, path, now, r.conn, s1);
    lemma_receive_rest(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
}

} // verus!
