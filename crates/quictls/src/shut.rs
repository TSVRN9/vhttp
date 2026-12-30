//! RFC 9000 §10.2 over a connection's calls: its closing or draining period has its end fixed when it begins, later than the call that began
//! it, and a CONNECTION_CLOSE that a closing connection counts as sent is in the log of what it sent (`shut_kept`, of every call by
//! `lemma_shut`). So when that end has passed the close is known to have gone out, or to have been held back.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
use crate::cids::*;
use crate::why_known::{app_call, one_call};
use h3::message::SpecResponse;
use quic::aead::SpecKeyPair;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_vocab::unfold::{
    lemma_unfold_v_closes, lemma_unfold_v_now_spec, lemma_unfold_v_out_log, lemma_unfold_v_phase_spec, lemma_unfold_v_timed_out,
};
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::v_transmit_ok;
use quic::api_spec::p9c::{close_carries, close_frame_spec, close_tx_ok};
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::api_spec::ld_run::clamped;
use quic::api_spec::p4d::SpecKeyPhase;
use quic::api_spec::p4d_pipe::*;
use quic::api_spec::pipe_step::pass_cx;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use quic::api_spec::passes::{lemma_passes_keep, open_next_kp, pass_at, passes, PassCx};
use quic::conn::{conn_cids_by, conn_tail_ended, conn_shut_now, lemma_cids_by_trans, log_grown};
use quic::datagram::{PathId, SpecOutDatagram, SpecPlain};
use quic::frame::SpecFrame;
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::lifecycle::{sent_restarted, shut_now, shut_went, Phase};
use quic::payload::PacketKind;
use quic::route::CidUpdate;

verus! {

/// The datagram begins with a CONNECTION_CLOSE.
pub open spec fn closes_it(d: SpecOutDatagram) -> bool {
    d.packets.len() > 0 && d.packets[0].frames.len() > 0 && d.packets[0].frames[0] is ConnectionClose
}

/// An open connection has sent no close, and a closing one that counts a close as sent has it in its log.
pub open spec fn close_logged(c: SpecConn) -> bool {
    &&& c.v_phase_spec() is Open ==> c.v_closes() == 0
    &&& c.v_phase_spec() is Closing && c.v_closes() > 0 ==> exists|n: int| 0 <= n < c.v_out_log().len() && closes_it(#[trigger] c.v_out_log()[n])
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2
//# The closing and draining connection states exist to ensure that
//# connections close cleanly and that delayed or reordered packets are
//# properly discarded.
/// The step from `a` to `b`, a call at `now`: the clock and the phase go on, a closing or draining period keeps the end it was given, one
/// that began here ends later than `now` (an end past the clock's range stands at `u64::MAX`), and a close counted as sent is in the log.
#[verifier::opaque]
pub open spec fn conn_shut(a: SpecConn, b: SpecConn, now: u64) -> bool {
    &&& shut_went(a.v_phase_spec(), a.lc.lc.deadline_spec(), a.now, a.v_pto_spec(), a.v_closes(), a.lc.lc.choice_spec(), b.v_phase_spec(),
        b.lc.lc.deadline_spec(), b.now, b.v_pto_spec(), b.v_closes(), b.lc.lc.choice_spec())
    &&& a.v_phase_spec() is Open ==> shut_now(a.v_phase_spec(), a.lc.lc.deadline_spec(), b.v_phase_spec(), b.lc.lc.deadline_spec(), clamped(now, a.now), b.v_pto_spec())
    // The clock is never ahead of the calls' times.
    &&& !(b.v_phase_spec() is Closed) ==> b.now <= clamped(now, a.now)
    &&& close_logged(a) ==> close_logged(b)
}

/// A close in the log stays there.
proof fn lemma_logged_grown(a: SpecConn, c: SpecConn)
    requires
        log_grown(a.v_out_log(), c.v_out_log()),
    ensures
        (exists|n: int| 0 <= n < a.v_out_log().len() && closes_it(#[trigger] a.v_out_log()[n])) ==> exists|n: int|
            0 <= n < c.v_out_log().len() && closes_it(#[trigger] c.v_out_log()[n]),
{
    if exists|n: int| 0 <= n < a.v_out_log().len() && closes_it(#[trigger] a.v_out_log()[n]) {
        let n = choose|n: int| 0 <= n < a.v_out_log().len() && closes_it(#[trigger] a.v_out_log()[n]);
        assert(closes_it(c.v_out_log()[n]));
    }
}

/// No call: nothing moved.
pub proof fn lemma_shut_same(a: SpecConn, b: SpecConn, now: u64)
    requires
        b.lc.lc == a.lc.lc,
        b.now == a.now,
        b.v_out_log() == a.v_out_log(),
        a.v_phase_spec() is Closing || a.v_phase_spec() is Draining ==> b.v_pto_spec() <= a.v_pto_spec(),
    ensures
        conn_shut(a, b, now),
{
    reveal(conn_shut);
    lemma_unfold_v_phase_spec(a);
    lemma_unfold_v_phase_spec(b);
    lemma_unfold_v_closes(a);
    lemma_unfold_v_closes(b);
}

/// The call's first step, to `b`, brought the clock to `now`; what it did after that sends nothing.
proof fn lemma_shut_then(a: SpecConn, b: SpecConn, c: SpecConn, now: u64)
    requires
        conn_tail_ended(a, b),
        conn_shut_now(a, b),
        b.now == clamped(now, a.now),
        c.now == b.now,
        conn_tail_ended(b, c),
        log_grown(a.v_out_log(), c.v_out_log()),
    ensures
        conn_shut(a, c, now),
{
    lemma_logged_grown(a, c);
    reveal(conn_shut);
}

/// A step that leaves the closing state as it is, first.
proof fn lemma_shut_calm(a: SpecConn, b: SpecConn, c: SpecConn, now: u64)
    requires
        a.v_phase_spec() is Open,
        b.lc.lc == a.lc.lc,
        b.now == clamped(now, a.now),
        c.now == b.now,
        conn_tail_ended(b, c),
        log_grown(a.v_out_log(), c.v_out_log()),
    ensures
        conn_shut(a, c, now),
{
    lemma_logged_grown(a, c);
    reveal(conn_shut);
    lemma_unfold_v_phase_spec(a);
    lemma_unfold_v_phase_spec(b);
    lemma_unfold_v_closes(a);
    lemma_unfold_v_closes(b);
}

/// The pipeline's part of `receive`: the datagram's step, then the reset tail's.
#[verifier::spinoff_prover]
pub proof fn lemma_shut_pipe(o: SpecH3Server, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, nn: SpecKeyPair, d: Seq<u8>,
    path: PathId, now: u64, rand: Seq<u8>, n: SpecH3Server, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        h3s_step_receive_kp(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1),
    ensures
        conn_tail_ended(o.conn, n.conn),
        conn_shut_now(o.conn, n.conn),
        n.conn.now == clamped(now, o.conn.now),
        log_grown(o.conn.v_out_log(), n.conn.v_out_log()),
{
    lemma_pipe_cids(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1);
    let x = rx_of_kp(o.conn, keys, kp, f, nn, d, now);
    let rx = x.0;
    let w = pass_cx(o.conn, keys, nn, d, path, now, rand);
    let (m, c1) = crate::closing::lemma_pipe_states(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1);
    lemma_shut_heard(o.conn, m, path, d.len() as usize, rx.packets, rx.error, now, rand);
    lemma_shut_passes(o.conn, w, m, rx.end, x.1, x.2, c1, kp1, f1);
    if let Some(t) = rx.reset_tail {
        lemma_shut_tail(c1, n.conn, t, now);
    }
}

/// The passes behind the first (RFC 9000 §12.2) keep what it left of the clock, of a period that began and of the datagrams sent.
pub proof fn lemma_shut_passes(o: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn,
    kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        conn_shut_now(o, m),
        m.now == clamped(w.now, o.now),
        m.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        m.v_out_log() == o.v_out_log(),
    ensures
        conn_shut_now(o, n),
        n.now == clamped(w.now, o.now),
        n.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        n.v_out_log() == o.v_out_log(),
{
    let inv = |x: SpecConn| conn_shut_now(o, x) && x.now == clamped(w.now, o.now) && (x.v_phase_spec() is Open ==> o.v_phase_spec() is Open)
        && x.v_out_log() == o.v_out_log();
    assert forall|a: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, b: SpecConn| inv(a) && #[trigger] pass_at(w, a, z, k, g, b) implies inv(b) by {
        lemma_unfold_v_now_spec(a);
        lemma_unfold_v_now_spec(b);
        assert(a.v_phase_spec() is Open);
        assert(conn_shut_now(a, b));
    }
    lemma_passes_keep(w, m, off, kp, f, n, kp1, f1, inv);
}

pub(crate) proof fn lemma_shut_heard(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>,
    e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>)
    requires
        conn_step_on_datagram(a, b, path, len, ps, e, now, rand),
    ensures
        conn_shut_now(a, b),
        b.now == clamped(now, a.now),
{
    lemma_unfold_v_now_spec(a);
    lemma_unfold_v_now_spec(b);
}

/// The first pass over a datagram that came at the connection's clock.
pub proof fn lemma_shut_first(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64,
    rand: Seq<u8>)
    requires
        conn_step_on_datagram(a, b, path, len, ps, e, now, rand),
    ensures
        conn_shut_now(a, b),
        b.now == clamped(now, a.now),
        b.v_phase_spec() is Open ==> a.v_phase_spec() is Open,
        b.v_out_log() == a.v_out_log(),
{
    lemma_shut_heard(a, b, path, len, ps, e, now, rand);
}

proof fn lemma_shut_tail(a: SpecConn, b: SpecConn, t: Seq<u8>, now: u64)
    requires
        conn_step_on_reset_candidate(a, b, t, now),
    ensures
        conn_tail_ended(a, b),
        conn_shut_now(a, b),
        b.now == clamped(now, a.now),
        b.v_out_log() == a.v_out_log(),
{
    lemma_unfold_v_now_spec(a);
    lemma_unfold_v_now_spec(b);
}

/// The refeed's clock: at the call's time, or as it was.
pub proof fn lemma_refeed_clock(o: SpecH3Server, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, nn: SpecKeyPair, d: Seq<u8>,
    path: PathId, now: u64, rand: Seq<u8>, n: SpecH3Server, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        h3s_step_refeed_kp(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1),
    ensures
        n.conn.now == o.conn.now || n.conn.now == clamped(now, o.conn.now),
{
    reveal(h3s_step_refeed_kp);
    let rx = rx_of_kp(o.conn, seq![None, None, keys[2]], kp, f, nn, d, now).0;
    if n.conn != o.conn {
        lemma_shut_heard(o.conn, n.conn, path, quic::api_spec::pipe_step::again_len(o.conn, path, d), rx.packets, rx.error, now, rand);
    }
}

/// The clock of `receive` past its pipeline.
#[verifier::spinoff_prover]
proof fn lemma_receive_clock(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        s1.h3s.conn.now == clamped(now, old.h3s.conn.now),
    ensures
        new.h3s.conn.now == s1.h3s.conn.now,
{
    hide(crate::api_spec::qs_ensures::qs_ensures_settle);
    lemma_aead_clock(s3, s3c, now);
    lemma_settle_clock(SpecQuicServer { stash: new.stash, ..s3c }, new, ev);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_refeed_clock(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh);
    }
}

/// `receive`: the pipeline, then TLS and h3.
proof fn lemma_shut_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        conn_shut(old.h3s.conn, new.h3s.conn, now),
{
    hide(receive_mid_kp);
    hide(conn_cids_by);
    hide(conn_tail_ended);
    hide(log_grown);
    hide(conn_shut_now);
    let (s1, s2, s2b, s3, s3c) = lemma_receive_ids(old, d, path, now, r, new, ev);
    crate::cids::lemma_mid_pipe(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_shut_pipe(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh);
    lemma_receive_clock(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_ids_tail(s1.h3s.conn, new.h3s.conn, qs_rand_cids(r));
    lemma_grown_on(old.h3s.conn, s1.h3s.conn, new.h3s.conn);
    lemma_shut_then(old.h3s.conn, s1.h3s.conn, new.h3s.conn, now);
}

/// `accept`: the first datagram's step, then TLS and h3.
pub proof fn lemma_shut_born(c0: SpecConn, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer, new: SpecQuicServer, now: u64, r: SpecRand,
    max: nat, ev: Seq<AppEvent>)
    requires
        conn_shut_now(c0, c),
        c.now == now,
        quic::conn::conn_rx_ended(c0, c),
        c0.now == now,
        s1.h3s.conn == c,
        c.v_out_log() == c0.v_out_log(),
        qs_ensures_tls_step(s1, s2, now, r, max),
        qs_ensures_settle(s2, new, Seq::empty(), ev),
    ensures
        conn_shut(c0, new.h3s.conn, now),
{
    hide(qs_ensures_settle);
    lemma_settle_cids(s2, new, Seq::empty(), ev);
    lemma_settle_clock(s2, new, ev);
    lemma_cids_by_trans(c, s2.h3s.conn, new.h3s.conn, qs_rand_cids(r));
    lemma_ids_tail(c, new.h3s.conn, qs_rand_cids(r));
    lemma_shut_then(c0, c, new.h3s.conn, now);
}

/// The datagrams sent, over two steps.
proof fn lemma_grown_on(a: SpecConn, b: SpecConn, c: SpecConn)
    requires
        log_grown(a.v_out_log(), b.v_out_log()),
        log_grown(b.v_out_log(), c.v_out_log()),
    ensures
        log_grown(a.v_out_log(), c.v_out_log()),
{
}

/// What `conn_cids_by` says of the end and the datagrams sent.
proof fn lemma_ids_tail(a: SpecConn, b: SpecConn, ks: Seq<Seq<u8>>)
    requires
        conn_cids_by(a, b, ks),
    ensures
        conn_tail_ended(a, b),
        log_grown(a.v_out_log(), b.v_out_log()),
{
}

/// AEAD_LIMIT_REACHED's check: the clock stays, or is the call's.
proof fn lemma_aead_clock(o: SpecQuicServer, n: SpecQuicServer, now: u64)
    requires
        qs_aead_close(o, n, now),
    ensures
        n.h3s.conn.now == o.h3s.conn.now || n.h3s.conn.now == clamped(now, o.h3s.conn.now),
{
    lemma_unfold_v_now_spec(o.h3s.conn);
    lemma_unfold_v_now_spec(n.h3s.conn);
}

/// `settle` reads no clock.
proof fn lemma_settle_clock(o: SpecQuicServer, n: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_ensures_settle(o, n, Seq::empty(), ev),
    ensures
        n.h3s.conn.now == o.h3s.conn.now,
{
    reveal(h3s_step_pump);
}

/// The feed of a pump: the stream limits it sends, and the clock.
#[verifier::spinoff_prover]
proof fn lemma_rest_fed(v1: SpecQuicServer, v2: SpecQuicServer, now: u64, r: SpecRand)
    requires
        pump_feed(v1, v2, now, r),
    ensures
        conn_cids_by(v1.h3s.conn, v2.h3s.conn, qs_rand_cids(r)) || v2 == v1,
        v2.h3s.conn.now == v1.h3s.conn.now,
{
    reveal(pump_feed);
}

/// A refeed of a pump, and the close it may make.
#[verifier::spinoff_prover]
proof fn lemma_rest_refed(v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand, d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer)
    requires
        pump_refed(v2, s3, now, r, d, p, s2b),
        qs_aead_close(s3, v3, now),
    ensures
        conn_cids_by(v2.h3s.conn, v3.h3s.conn, qs_rand_cids(r)),
        now <= v2.h3s.conn.now ==> v3.h3s.conn.now == v2.h3s.conn.now,
{
    let ks = qs_rand_cids(r);
    lemma_refeed_cids(v2.h3s, v2.keys, v2.kp, v2.failed_lh, qs_nn(v2), d, p, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh);
    lemma_cids_by_rand(v2.h3s.conn, s2b.h3s.conn, r.refeed, r);
    crate::qsg::kp::lemma_aead_close_kept(s3, v3, now);
    lemma_cids_by_trans(v2.h3s.conn, s2b.h3s.conn, s3.h3s.conn, ks);
    lemma_cids_by_trans(v2.h3s.conn, s3.h3s.conn, v3.h3s.conn, ks);
    lemma_refeed_clock(v2.h3s, v2.keys, v2.kp, v2.failed_lh, qs_nn(v2), d, p, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh);
    lemma_aead_clock(s3, v3, now);
}

#[verifier::spinoff_prover]
proof fn lemma_rest_refeed(v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand)
    requires
        pump_refeed(v2, v3, now, r),
    ensures
        conn_cids_by(v2.h3s.conn, v3.h3s.conn, qs_rand_cids(r)) || v3.h3s == v2.h3s,
        now <= v2.h3s.conn.now ==> v3.h3s.conn.now == v2.h3s.conn.now,
{
    reveal(pump_refeed);
    if v3 != (SpecQuicServer { stash: v3.stash, ..v2 }) {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        lemma_rest_refed(v2, v3, now, r, d, p, s2b, s3);
    }
}

/// `pump_backlog` past its first step.
#[verifier::spinoff_prover]
pub proof fn lemma_pump_rest(v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer, new: SpecQuicServer, now: u64, r: SpecRand,
    ev: Seq<AppEvent>)
    requires
        pump_feed(v1, v2, now, r),
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, new, Seq::empty(), ev),
    ensures
        conn_tail_ended(v1.h3s.conn, new.h3s.conn),
        now <= v1.h3s.conn.now ==> new.h3s.conn.now == v1.h3s.conn.now,
{
    lemma_rest_fed(v1, v2, now, r);
    lemma_rest_refeed(v2, v3, now, r);
    lemma_settle_cids(v3, new, Seq::empty(), ev);
    lemma_settle_clock(v3, new, ev);
}

/// `pump_backlog`: its first step brings the clock to the turn's time.
#[verifier::spinoff_prover]
proof fn lemma_shut_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, p: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, p),
    ensures
        conn_shut(old.h3s.conn, new.h3s.conn, now),
{
    reveal(pump_step);
    let (a, c) = (old.h3s.conn, new.h3s.conn);
    if a.v_phase_spec() is Open {
        let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer| #[trigger]
            pump_mid(old, now, r, new, ev, v1, v2, v3);
        lemma_pump_rest(v1, v2, v3, new, now, r, ev);
        lemma_shut_calm(a, v1.h3s.conn, c, now);
    } else {
        reveal(conn_shut);
    }
}

/// `on_reset_candidate`: the tail's step, then h3's pump.
proof fn lemma_shut_reset(old: SpecQuicServer, d: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, d, now, new, ev),
    ensures
        conn_shut(old.h3s.conn, new.h3s.conn, now),
{
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, d, now)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    let (a, b, c) = (old.h3s.conn, m.conn, new.h3s.conn);
    lemma_pump_cids(m, new.h3s, Seq::empty(), ev);
    lemma_unfold_v_now_spec(a);
    lemma_unfold_v_now_spec(b);
    assert(c.v_out_log() == b.v_out_log() && c.now == b.now) by {
        reveal(h3s_step_pump);
    }
    lemma_shut_then(a, b, c, now);
}

/// `on_timeout`: the timers close nothing but silently, and h3's pump may.
#[verifier::spinoff_prover]
proof fn lemma_shut_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        conn_shut(old.h3s.conn, new.h3s.conn, now),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    let (a, b, c) = (old.h3s.conn, m.conn, new.h3s.conn);
    lemma_pump_cids(m, new.h3s, Seq::empty(), ev);
    lemma_unfold_v_now_spec(a);
    lemma_unfold_v_now_spec(b);
    lemma_unfold_v_timed_out(b, a, now);
    lemma_unfold_v_phase_spec(a);
    lemma_unfold_v_phase_spec(b);
    assert(c.v_out_log() == b.v_out_log() && c.now == b.now) by {
        reveal(h3s_step_pump);
    }
    reveal(conn_shut);
}

/// `on_timeout`: it hears and sends nothing, and what it closes for good a timer did.
pub proof fn lemma_timed_ends(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        ({
            let (a, c) = (old.h3s.conn, new.h3s.conn);
            &&& (!(a.v_phase_spec() is Open) ==> c.rx_log == a.rx_log) && c.out_log == a.out_log
            &&& quic::lifecycle::phase_le(a.v_phase_spec(), c.v_phase_spec())
            &&& c.v_phase_spec() is Closed && !(a.v_phase_spec() is Closed) ==> crate::ends::timer_over(a, now)
        }),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    let (a, b, c) = (old.h3s.conn, m.conn, new.h3s.conn);
    lemma_pump_cids(m, new.h3s, Seq::empty(), ev);
    crate::resets::lemma_drained_pump(m, new.h3s, Seq::empty(), ev);
    lemma_unfold_v_now_spec(a);
    lemma_unfold_v_now_spec(b);
    lemma_unfold_v_timed_out(b, a, now);
    lemma_unfold_v_phase_spec(a);
    lemma_unfold_v_phase_spec(b);
    lemma_unfold_v_out_log(a);
    lemma_unfold_v_out_log(b);
    crate::closing::lemma_close_kept(old, new);
    assert(c.out_log == a.out_log);
    assert(!(a.v_phase_spec() is Open) ==> c.rx_log == a.rx_log);
    assert(quic::lifecycle::phase_le(a.v_phase_spec(), b.v_phase_spec()));
    assert(quic::lifecycle::phase_le(b.v_phase_spec(), c.v_phase_spec()));
    assert(b.v_phase_spec() is Closed && !(a.v_phase_spec() is Closed) ==> crate::ends::timer_over(a, now));
}

/// `transmit`: the AEAD limits' close, then the poll, whose datagram is the close that is counted.
#[verifier::spinoff_prover]
proof fn lemma_shut_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        conn_shut(old.h3s.conn, new.h3s.conn, now),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    lemma_unfold_v_now_spec(old.h3s.conn);
    lemma_unfold_v_now_spec(m.h3s.conn);
    lemma_unfold_v_now_spec(new.h3s.conn);
    lemma_shut_polled(old.h3s.conn, m.h3s.conn, new.h3s.conn, now, dg);
}

/// A `transmit` that leaves the connection open sends no CONNECTION_CLOSE (RFC 9000 §10.2.1).
#[verifier::spinoff_prover]
pub proof fn lemma_open_sends_no_close(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
        new.h3s.conn.v_phase_spec() is Open,
    ensures
        new.h3s.conn.v_out_log() == old.h3s.conn.v_out_log() || new.h3s.conn.v_out_log() == old.h3s.conn.v_out_log().push(
            new.h3s.conn.v_out_log().last()) && !closes_it(new.h3s.conn.v_out_log().last()),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    let (a, b, c) = (old.h3s.conn, m.h3s.conn, new.h3s.conn);
    assert(i.h3s.conn == a);
    assert(b == a || conn_tail_ended(a, b) && conn_shut_now(a, b) && b.now == clamped(now, a.now) && b.v_out_log() == a.v_out_log());
    lemma_polled_close(b, c, now, dg);
    if let Some(d) = dg {
        assert(v_transmit_ok(b, c, d));
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_transmit_ok(b, c, d);
        assert(c.v_out_log().last() == d);
    }
}

/// A `transmit` whose datagram begins with a CONNECTION_CLOSE sends nothing but the close that the connection has recorded from then on,
/// each packet's frames as its level has them (RFC 9000 §10.2.3).
#[verifier::spinoff_prover]
pub proof fn lemma_sent_close_framed(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
        p is Some,
        closes_it(new.h3s.conn.v_out_log().last()),
    ensures
        new.h3s.conn.v_close_spec() matches Some(x) && forall|i: int, j: int|
            0 <= i < new.h3s.conn.v_out_log().last().packets.len() && 0 <= j < new.h3s.conn.v_out_log().last().packets[i].frames.len()
                ==> #[trigger] new.h3s.conn.v_out_log().last().packets[i].frames[j] == close_frame_spec(x.0, x.1, x.2,
                new.h3s.conn.v_out_log().last().packets[i].kind),
        new.h3s.conn.v_phase_spec() is Closing,
{
    hide(conn_step_poll_transmit);
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    let (b, c) = (m.h3s.conn, new.h3s.conn);
    lemma_polled_close(b, c, now, dg);
    assert(c.v_out_log().last() == dg->0);
    lemma_polled_framed(b, c, now, dg->0);
    lemma_transmit_close_same(old, now, new, p, o, b);
}

/// The close that a `transmit`'s datagram carries is the one recorded after the call.
#[verifier::spinoff_prover]
proof fn lemma_transmit_close_same(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>, b: SpecConn)
    requires
        transmit_step(old, now, new, p, o),
        b.v_phase_spec() is Closing,
        exists|m: SpecQuicServer| #[trigger] qs_aead_close(qs_updated(old, now, p is Some), m, now) && m.h3s.conn == b
            && qs_tx_kp(m, now, new, p, o),
    ensures
        new.h3s.conn.v_close_spec() == b.v_close_spec(),
{
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(qs_updated(old, now, p is Some), m, now) && m.h3s.conn == b
        && qs_tx_kp(m, now, new, p, o);
    if old.h3s.conn.v_phase_spec() is Open {
        assert(qs_close_due(qs_updated(old, now, p is Some), now));
        crate::closing::lemma_close_dgram(old, now, new, p, o);
    } else {
        assert(m == qs_updated(old, now, p is Some));
        crate::closing::lemma_close_kept(old, new);
        assert(quic::conn::conn_why_kept(old.v_conn_spec(), new.v_conn_spec()));
    }
}

/// The datagram that a connection polled, if it begins with a close: the connection was closing, and every frame is the recorded close.
#[verifier::spinoff_prover]
proof fn lemma_polled_framed(b: SpecConn, c: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        conn_step_poll_transmit(b, c, now, Some(d)),
        closes_it(d),
    ensures
        b.v_phase_spec() is Closing,
        b.v_close_spec() matches Some(x) && forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len()
            ==> #[trigger] d.packets[i].frames[j] == close_frame_spec(x.0, x.1, x.2, d.packets[i].kind),
        c.v_out_log().last() == d,
        c.v_phase_spec() is Closing,
{
    lemma_polled_close(b, c, now, Some(d));
    assert(v_transmit_ok(b, c, d));
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_transmit_ok(b, c, d);
    assert(b.v_phase_spec() is Closing);
    assert(close_tx_ok(b, Some(d)));
    assert(close_carries(b, d));
}

/// A datagram with a CONNECTION_CLOSE in it is a close: an open connection sends none, and a closing one nothing else.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_has_close(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>, i: int, j: int)
    requires
        transmit_step(old, now, new, p, o),
        p is Some,
        0 <= i < new.h3s.conn.v_out_log().last().packets.len(),
        0 <= j < new.h3s.conn.v_out_log().last().packets[i].frames.len(),
        new.h3s.conn.v_out_log().last().packets[i].frames[j] is ConnectionClose,
    ensures
        closes_it(new.h3s.conn.v_out_log().last()),
{
    hide(conn_step_poll_transmit);
    reveal(transmit_step);
    let u = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(u, m, now) && qs_tx_kp(m, now, new, p, o);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    let (b, c) = (m.h3s.conn, new.h3s.conn);
    lemma_polled_close(b, c, now, dg);
    assert(c.v_out_log().last() == dg->0);
    lemma_polled_has_close(b, c, now, dg->0, i, j);
}

#[verifier::spinoff_prover]
proof fn lemma_polled_has_close(b: SpecConn, c: SpecConn, now: u64, d: SpecOutDatagram, i: int, j: int)
    requires
        conn_step_poll_transmit(b, c, now, Some(d)),
        0 <= i < d.packets.len(),
        0 <= j < d.packets[i].frames.len(),
        d.packets[i].frames[j] is ConnectionClose,
    ensures
        closes_it(d),
{
    lemma_polled_close(b, c, now, Some(d));
    assert(v_transmit_ok(b, c, d));
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_transmit_ok(b, c, d);
    assert(b.v_phase_spec() is Closing);
    assert(close_tx_ok(b, Some(d)));
    assert(close_carries(b, d));
    let x = b.v_close_spec()->Some_0;
    assert(d.packets[0].frames.len() > 0);
    assert(d.packets[0].frames[0] == close_frame_spec(x.0, x.1, x.2, d.packets[0].kind));
}

/// The `transmit` that sends the first close of a closing period, one the server need not make, leaves the period's end three PTOs after
/// the call at least, and the close counted as sent (`lifecycle::sent_restarted`; RFC 9000 §10.2, "at least").
#[verifier::spinoff_prover]
pub proof fn lemma_sent_restarts(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
        close_logged(old.h3s.conn),
        forall|n: int| 0 <= n < old.h3s.conn.v_out_log().len() ==> !closes_it(#[trigger] old.h3s.conn.v_out_log()[n]),
        new.h3s.conn.v_phase_spec() is Closing,
        exists|n: int| 0 <= n < new.h3s.conn.v_out_log().len() && closes_it(#[trigger] new.h3s.conn.v_out_log()[n]),
    ensures
        new.h3s.conn.v_closes() > 0,
        sent_restarted(0, new.h3s.conn.v_closes(), new.h3s.conn.lc.lc.choice_spec(), new.h3s.conn.v_phase_spec(), new.h3s.conn.lc.lc.deadline_spec(),
            clamped(now, old.h3s.conn.now), new.h3s.conn.v_pto_spec()),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    let (a, b, c) = (old.h3s.conn, m.h3s.conn, new.h3s.conn);
    assert(i.h3s.conn == a);
    lemma_unfold_v_now_spec(a);
    lemma_unfold_v_now_spec(b);
    lemma_unfold_v_now_spec(c);
    assert(b == a || conn_tail_ended(a, b) && conn_shut_now(a, b) && b.now == clamped(now, a.now) && b.v_out_log() == a.v_out_log());
    lemma_first_sent(a, b, c, now, dg);
}

/// `lemma_sent_restarts`'s two steps (split from it for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_first_sent(a: SpecConn, b: SpecConn, c: SpecConn, now: u64, dg: Option<SpecOutDatagram>)
    requires
        b == a || conn_tail_ended(a, b) && conn_shut_now(a, b) && b.now == clamped(now, a.now) && b.v_out_log() == a.v_out_log(),
        conn_step_poll_transmit(b, c, now, dg),
        close_logged(a),
        forall|n: int| 0 <= n < a.v_out_log().len() ==> !closes_it(#[trigger] a.v_out_log()[n]),
        c.v_phase_spec() is Closing,
        exists|n: int| 0 <= n < c.v_out_log().len() && closes_it(#[trigger] c.v_out_log()[n]),
    ensures
        c.v_closes() > 0,
        sent_restarted(0, c.v_closes(), c.lc.lc.choice_spec(), c.v_phase_spec(), c.lc.lc.deadline_spec(), clamped(now, a.now), c.v_pto_spec()),
{
    hide(conn_step_poll_transmit);
    if b != a {
        lemma_shut_then(a, b, b, now);
    }
    assert(close_logged(b)) by {
        reveal(conn_shut);
    }
    assert(b.v_out_log() == a.v_out_log());
    lemma_polled_close(b, c, now, dg);
    lemma_unfold_v_now_spec(a);
    lemma_unfold_v_now_spec(b);
    assert(c.now == clamped(now, a.now));
    assert(b.v_closes() == 0);
    assert(dg is Some) by {
        if dg is None {
            assert(c.v_out_log() == a.v_out_log());
        }
    }
    lemma_polled_restarts(b, c, now, dg->0);
}

proof fn lemma_polled_restarts(b: SpecConn, c: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        conn_step_poll_transmit(b, c, now, Some(d)),
        b.v_phase_spec() is Closing,
    ensures
        c.v_closes() == b.v_closes() + 1,
        sent_restarted(b.v_closes(), c.v_closes(), c.lc.lc.choice_spec(), c.v_phase_spec(), c.lc.lc.deadline_spec(), c.now, c.v_pto_spec()),
{
    lemma_unfold_v_now_spec(c);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_close_sent(c, b, quic::datagram::out_datagram_len(d));
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_close_restarted(c, b);
}

/// What a poll says of a closing connection.
pub proof fn lemma_polled_close(b: SpecConn, c: SpecConn, now: u64, dg: Option<SpecOutDatagram>)
    requires
        conn_step_poll_transmit(b, c, now, dg),
    ensures
        quic::conn::conn_ended_less(b, c),
        c.now == clamped(now, b.now),
        c.v_phase_spec() is Closing ==> b.v_phase_spec() is Closing,
        c.v_phase_spec() is Draining ==> b.v_phase_spec() is Draining,
        c.v_out_log() == match dg {
            Some(d) => b.v_out_log().push(d),
            None => b.v_out_log(),
        },
        dg is None && b.v_phase_spec() is Closing ==> c.v_closes() == b.v_closes(),
        c.v_phase_spec() is Open ==> b.v_phase_spec() is Open,
        b.v_phase_spec() is Closing ==> (dg matches Some(d) ==> closes_it(d)),
{
    lemma_unfold_v_now_spec(b);
    lemma_unfold_v_now_spec(c);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_send_ends(c, b, dg is Some);
    if let Some(d) = dg {
        if b.v_phase_spec() is Closing {
            assert(quic::api_spec::p9c::close_carries(b, d));
            assert(d.packets[0].frames.len() > 0);
            let z = b.v_close_spec()->Some_0;
            assert(d.packets[0].frames[0] == quic::api_spec::p9c::close_frame_spec(z.0, z.1, z.2, d.packets[0].kind));
        }
    }
}

/// `transmit`'s two steps: `b` once the AEAD limits' close, if one was due, was made.
proof fn lemma_shut_polled(a: SpecConn, b: SpecConn, c: SpecConn, now: u64, dg: Option<SpecOutDatagram>)
    requires
        b == a || conn_tail_ended(a, b) && conn_shut_now(a, b) && b.now == clamped(now, a.now) && b.v_out_log() == a.v_out_log(),
        conn_step_poll_transmit(b, c, now, dg),
        quic::api_spec::p9c::closes_ok(c),
    ensures
        conn_shut(a, c, now),
{
    hide(conn_step_poll_transmit);
    lemma_polled_close(b, c, now, dg);
    reveal(conn_shut);
    if close_logged(b) && c.v_phase_spec() is Closing && c.v_closes() > 0 {
        if let Some(d) = dg {
            assert(closes_it(c.v_out_log()[b.v_out_log().len() as int]));
        }
        assert(close_logged(c));
    }
}

/// The application's calls, and the shell's own.
#[verifier::spinoff_prover]
proof fn lemma_shut_app(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    requires
        qs_end_step(old, new, t) || still_call(old, new),
    ensures
        conn_shut(old.h3s.conn, new.h3s.conn, t),
{
    let (a, b) = (old.h3s.conn, new.h3s.conn);
    lemma_unfold_v_now_spec(a);
    lemma_unfold_v_now_spec(b);
    if qs_end_step(old, new, t) {
        lemma_shut_then(a, b, b, t);
    } else if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) {
        lemma_unfold_v_out_log(a);
        lemma_unfold_v_out_log(b);
        lemma_shut_same(a, b, t);
    } else if crate::api::qs_count_step(old, new) {
        crate::cids::lemma_issues_count(old, new);
        lemma_shut_same(a, b, t);
    } else if qs_retire_step(old, new) {
        lemma_issues_retire(old, new);
        reveal(conn_shut);
    } else if exists|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev) {
        let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev);
        lemma_issues_goaway(old, new, ev);
        reveal(h3s_step_shutdown);
        lemma_unfold_v_out_log(a);
        lemma_unfold_v_out_log(b);
        lemma_shut_same(a, b, t);
    } else if exists|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) {
        let (id, resp, fin, e, x) = choose|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x);
        lemma_issues_respond(old, id, resp, fin, new, e, x);
        reveal(respond_step);
        reveal(h3s_step_send_response);
        lemma_shut_same(a, b, t);
    } else {
        let (id, data, fin, e, x) = choose|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
            send_body_step(old, id, data, fin, new, e, x);
        lemma_issues_body(old, id, data, fin, new, e, x);
        reveal(send_body_step);
        reveal(h3s_step_send_body);
        lemma_shut_same(a, b, t);
    }
}

/// Those calls hear and send nothing, and do not end the connection for good.
pub proof fn lemma_still_ends(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    requires
        qs_end_step(old, new, t) || still_call(old, new),
    ensures
        ({
            let (a, b) = (old.h3s.conn, new.h3s.conn);
            &&& (!(a.v_phase_spec() is Open) ==> b.rx_log == a.rx_log) && b.out_log == a.out_log
            &&& b.v_phase_spec() == a.v_phase_spec() || a.v_phase_spec() is Open && b.v_phase_spec() is Closing
        }),
{
    let (a, b) = (old.h3s.conn, new.h3s.conn);
    lemma_unfold_v_out_log(a);
    lemma_unfold_v_out_log(b);
    lemma_unfold_v_phase_spec(a);
    lemma_unfold_v_phase_spec(b);
    crate::closing::lemma_close_kept(old, new);
    if qs_end_step(old, new, t) {
    } else if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) {
    } else if crate::api::qs_count_step(old, new) {
        crate::cids::lemma_issues_count(old, new);
    } else if qs_retire_step(old, new) {
        lemma_issues_retire(old, new);
    } else if exists|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev) {
        let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev);
        lemma_issues_goaway(old, new, ev);
        reveal(h3s_step_shutdown);
    } else if exists|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) {
        let (id, resp, fin, e, x) = choose|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x);
        lemma_issues_respond(old, id, resp, fin, new, e, x);
        reveal(respond_step);
        reveal(h3s_step_send_response);
    } else {
        let (id, data, fin, e, x) = choose|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
            send_body_step(old, id, data, fin, new, e, x);
        lemma_issues_body(old, id, data, fin, new, e, x);
        reveal(send_body_step);
        reveal(h3s_step_send_body);
    }
}

/// And keep a connection that is not open (`shut_kept`).
#[verifier::spinoff_prover]
pub proof fn lemma_still_shut(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    requires
        qs_end_step(old, new, t) || still_call(old, new),
    ensures
        quic::api_spec::numbered::shut_kept(old.h3s.conn, new.h3s.conn),
{
    let (a, b) = (old.h3s.conn, new.h3s.conn);
    lemma_unfold_v_phase_spec(a);
    lemma_unfold_v_phase_spec(b);
    if qs_end_step(old, new, t) {
        quic::api_spec::numbered::lemma_shut_kept(a, b);
    } else if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) {
        quic::api_spec::numbered::lemma_shut_kept(a, b);
    } else if qs_retire_step(old, new) {
        // Only a Closed connection moves, and one stays Closed.
        lemma_still_ends(old, new, t);
        reveal(quic::api_spec::numbered::shut_kept);
    } else if crate::api::qs_count_step(old, new) {
        // A record processed: no phase and no space moves.
        quic::api_spec::numbered::lemma_shut_counted(a, b);
    } else if exists|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev) {
        reveal(h3s_step_shutdown);
        quic::api_spec::numbered::lemma_shut_kept(a, b);
    } else if exists|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) {
        reveal(respond_step);
        reveal(h3s_step_send_response);
        quic::api_spec::numbered::lemma_shut_kept(a, b);
    } else {
        reveal(send_body_step);
        reveal(h3s_step_send_body);
        quic::api_spec::numbered::lemma_shut_kept(a, b);
    }
}

/// The calls that read no clock leave an open connection open.
pub proof fn lemma_still_open(old: SpecQuicServer, new: SpecQuicServer)
    requires
        still_call(old, new),
    ensures
        old.h3s.conn.v_phase_spec() is Open ==> new.h3s.conn.v_phase_spec() is Open,
{
    let (a, b) = (old.h3s.conn, new.h3s.conn);
    lemma_unfold_v_phase_spec(a);
    lemma_unfold_v_phase_spec(b);
    if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) {
    } else if crate::api::qs_count_step(old, new) {
        crate::cids::lemma_issues_count(old, new);
    } else if qs_retire_step(old, new) {
        lemma_issues_retire(old, new);
    } else if exists|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev) {
        reveal(h3s_step_shutdown);
    } else if exists|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) {
        reveal(respond_step);
        reveal(h3s_step_send_response);
    } else {
        reveal(send_body_step);
        reveal(h3s_step_send_body);
    }
}

/// Every call at `t`, of a server whose connection was already there.
pub open spec fn call_at(old: SpecQuicServer, new: SpecQuicServer, t: u64) -> bool {
    ||| exists|d: Seq<u8>, path: PathId, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(old, d, path, t, r, new, ev)
    ||| exists|rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, t, rand, new, ev)
    ||| exists|r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, t, r, new, ev, p)
    ||| exists|d: Seq<u8>, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, t, new, ev)
    ||| exists|p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, t, new, p, o)
    ||| qs_end_step(old, new, t)
    ||| still_call(old, new)
}

/// The calls that read no clock and close nothing.
pub open spec fn still_call(old: SpecQuicServer, new: SpecQuicServer) -> bool {
    ||| exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out)
    ||| qs_retire_step(old, new)
    ||| crate::api::qs_count_step(old, new)
    ||| exists|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev)
    ||| exists|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x)
    ||| exists|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
        send_body_step(old, id, data, fin, new, e, x)
}

/// Every call.
pub proof fn lemma_shut(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    requires
        call_at(old, new, t),
    ensures
        conn_shut(old.h3s.conn, new.h3s.conn, t),
{
    if exists|d: Seq<u8>, path: PathId, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(old, d, path, t, r, new, ev) {
        let (d, path, r, ev) = choose|d: Seq<u8>, path: PathId, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, t, r, new, ev);
        lemma_shut_receive(old, d, path, t, r, new, ev);
    } else if exists|rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, t, rand, new, ev) {
        let (rand, ev) = choose|rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, t, rand, new, ev);
        lemma_shut_timeout(old, t, rand, new, ev);
    } else if exists|r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, t, r, new, ev, p) {
        let (r, ev, p) = choose|r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, t, r, new, ev, p);
        lemma_shut_pump(old, t, r, new, ev, p);
    } else if exists|d: Seq<u8>, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, t, new, ev) {
        let (d, ev) = choose|d: Seq<u8>, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, t, new, ev);
        lemma_shut_reset(old, d, t, new, ev);
    } else if exists|p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, t, new, p, o) {
        let (p, o) = choose|p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, t, new, p, o);
        lemma_shut_transmit(old, t, new, p, o);
    } else {
        lemma_shut_app(old, new, t);
    }
}

} // verus!
