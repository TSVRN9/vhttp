//! The call that ended an open connection and took one packet, without calling TLS (`lemma_one_heard`): loss recovery took the first few of its frames,
//! or all of them, and did nothing else that a frame decides; the client's transport parameters are as they were. So the closing or draining period
//! that began there (RFC 9000 §10.2) is as long as what the connection had heard before, and those frames, ask.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use super::cuts::*;
use super::rans::*;
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_held::{lemma_ext_trans, log_ext};
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_acts::{acts_ok, done_at, got_ok, got_pkts, may_follow, may_take};
use crate::api_spec::qs_late::{app_only, late, undone};
use crate::api_spec::qs_tls::tls_fold;
use crate::api_spec::qs_link::rx_pkts;
use crate::api_spec::qs_ran::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::{recs_told, rx_logged};
use crate::api_spec::qs_view::*;
use crate::api_spec::tls_broke::*;
use crate::glue::TlsCall;
use crate::shut::{call_at, still_call};
use quic::aead::SpecKeyPair;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::api_spec::ld_gone::*;
use quic::api_spec::ld_frames::*;
use quic::api_spec::ld_named::by_ack;
use quic::api_spec::ld_path::*;
use quic::api_spec::ld_run::*;
use quic::api_spec::p4d::SpecKeyPhase;
use quic::api_spec::p4d_pipe::*;
use quic::api_spec::pipe_step::pass_cx;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use quic::api_spec::passes::{lemma_passes_keep, open_next_kp, pass_at};
use quic::conn::conn_ld_ok;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api::conn::conn_inv;
use quic::datagram::{PathId, SpecOutDatagram, SpecPlain};
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::conn::took_hs;
use quic::rfc_conn::{conn_took_logged, marked_pkts};
use super::unheard::*;
use quic::frame::SpecFrame;

verus! {

/// The log `b` has a Handshake packet that `a`, its beginning, has not.
#[verifier::opaque]
pub open spec fn more_hs(a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    exists|i: int| got_pkts(a).len() <= i < got_pkts(b).len() && (#[trigger] got_pkts(b)[i]).kind is Handshake
}

/// The spaces in use are as they were, but that a Handshake packet may have ended the Initial space (RFC 9001 §4.9.1).
pub open spec fn live_kept(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    let (x, y) = (a.h3s.conn.live, b.h3s.conn.live);
    y.complete == x.complete && y.live_h == x.live_h && (y.live_i == x.live_i || x.live_i && more_hs(a.log, b.log))
}

/// Part of a call: if it did not call TLS, it left the client's transport parameters, and the spaces but for a Handshake packet.
#[verifier::opaque]
pub open spec fn tp_kept(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    log_ext(a.log, b.log) && (unfed(a.log, b.log) ==> b.h3s.conn.hs.peer_tp == a.h3s.conn.hs.peer_tp && live_kept(a, b))
}

proof fn lemma_pkts_ext(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        log_ext(a, b),
    ensures
        got_pkts(a).is_prefix_of(got_pkts(b)),
    decreases b.len(),
{
    reveal(log_ext);
    if b.len() == a.len() {
        assert(b =~= a);
    } else {
        let c = b.drop_last();
        assert forall|i: int| 0 <= i < a.len() implies c[i] == #[trigger] a[i] by {}
        lemma_pkts_ext(a, c);
        assert(got_pkts(c).is_prefix_of(got_pkts(b)));
        assert(got_pkts(a) =~= got_pkts(b).take(got_pkts(a).len() as int));
    }
}

proof fn lemma_more_hs(a: Seq<TlsCall>, b: Seq<TlsCall>, c: Seq<TlsCall>)
    requires
        log_ext(a, b),
        log_ext(b, c),
        more_hs(a, b) || more_hs(b, c),
    ensures
        more_hs(a, c),
{
    lemma_pkts_ext(a, b);
    lemma_pkts_ext(b, c);
    reveal(more_hs);
    let (x, y, z) = (got_pkts(a), got_pkts(b), got_pkts(c));
    if more_hs(a, b) {
        let i = choose|i: int| x.len() <= i < y.len() && (#[trigger] y[i]).kind is Handshake;
        assert(z.take(y.len() as int)[i] == z[i]);
        assert(z[i].kind is Handshake);
    } else {
        let i = choose|i: int| y.len() <= i < z.len() && (#[trigger] z[i]).kind is Handshake;
        assert(z[i].kind is Handshake);
    }
}

/// A Handshake packet processed is logged.
proof fn lemma_marked_hs(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        took_hs(ps, took),
    ensures
        exists|i: int| 0 <= i < marked_pkts(path, now, sent, ps, took).len() && (#[trigger] marked_pkts(path, now, sent, ps, took)[i]).p.kind is Handshake,
    decreases took.len(),
{
    let t = took.drop_last();
    let (xs, ys) = (marked_pkts(path, now, sent, ps, t), marked_pkts(path, now, sent, ps, took));
    let v = choose|v: int| 0 <= v < took.len() && #[trigger] took[v] && ps[v].kind is Handshake;
    if v < t.len() {
        assert(t[v]);
        lemma_marked_hs(path, now, sent, ps, t);
        let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).p.kind is Handshake;
        assert(ys[i] == xs[i]);
    } else {
        assert(ys[ys.len() - 1].p == ps[v]);
    }
}

/// The spaces of `x` are as `o`'s, but that a Handshake packet processed since may have ended the Initial space.
spec fn hs_kept(o: SpecConn, x: SpecConn) -> bool {
    &&& x.hs.peer_tp == o.hs.peer_tp
    &&& x.live.complete == o.live.complete && x.live.live_h == o.live.live_h
    &&& o.rx_log.len() <= x.rx_log.len()
    &&& forall|i: int| 0 <= i < o.rx_log.len() ==> #[trigger] x.rx_log[i] == o.rx_log[i]
    &&& x.live.live_i == o.live.live_i || o.live.live_i && exists|i: int| o.rx_log.len() <= i < x.rx_log.len() && (#[trigger] x.rx_log[i]).p.kind is Handshake
}

/// One pass over a datagram.
#[verifier::spinoff_prover]
proof fn lemma_hs_pass(o: SpecConn, a: SpecConn, m: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64,
    rand: Seq<u8>, first: bool)
    requires
        hs_kept(o, a),
        conn_step_pass(a, m, path, len, ps, e, now, rand, first),
    ensures
        hs_kept(o, m),
{
    let took = choose|took: Seq<bool>| took.len() == ps.len() && #[trigger] m.v_dgram_in(a, ps, took, e) && (m.v_phase_spec() is Open
        ==> m.v_dgram_took(a, path, ps, took)) && conn_took_logged(a, m, path, len, now, ps, e, took);
    reveal(conn_took_logged);
    lemma_unfold_v_dgram_in(m, a, ps, took, e);
    lemma_unfold_v_live(a, PacketKind::Initial);
    lemma_unfold_v_live(m, PacketKind::Initial);
    assert(frame_on_datagram(a, m));
    let t = quic::rfc_conn::rx_time(a, now);
    let ms = marked_pkts(path, t, a.out_log.len(), ps, took);
    assert(m.rx_log == a.rx_log + ms);
    assert forall|i: int| 0 <= i < o.rx_log.len() implies #[trigger] m.rx_log[i] == o.rx_log[i] by {
        assert(m.rx_log[i] == a.rx_log[i]);
    }
    if m.live.live_i != o.live.live_i {
        if m.live.live_i != a.live.live_i {
            lemma_marked_hs(path, t, a.out_log.len(), ps, took);
            let i = choose|i: int| 0 <= i < ms.len() && (#[trigger] ms[i]).p.kind is Handshake;
            assert(m.rx_log[a.rx_log.len() + i] == ms[i]);
        } else {
            let i = choose|i: int| o.rx_log.len() <= i < a.rx_log.len() && (#[trigger] a.rx_log[i]).p.kind is Handshake;
            assert(m.rx_log[i] == a.rx_log[i]);
        }
    }
}

/// The pipeline's passes.
#[verifier::spinoff_prover]
proof fn lemma_live_pass(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>)
    requires
        hs_kept(a.h3s.conn, b.h3s.conn),
        rx_logged(a, b, d),
    ensures
        live_kept(a, b),
{
    let (o, m) = (a.h3s.conn, b.h3s.conn);
    if m.live.live_i != o.live.live_i {
        assert(recs_told(a, b)) by {
            reveal(rx_logged);
        }
        reveal(recs_told);
        let n = o.rx_log.len();
        assert(got_pkts(a.log).len() == n);
        let i = choose|i: int| n <= i < m.rx_log.len() && (#[trigger] m.rx_log[i]).p.kind is Handshake;
        assert(rx_pkts(b.h3s.conn)[i] == m.rx_log[i].p);
        assert(got_pkts(b.log)[i].kind is Handshake);
        reveal(more_hs);
    }
}

proof fn lemma_unfed_parts(a: Seq<TlsCall>, b: Seq<TlsCall>, c: Seq<TlsCall>)
    requires
        log_ext(a, b),
        log_ext(b, c),
        unfed(a, c),
    ensures
        unfed(a, b),
        unfed(b, c),
{
    reveal(log_ext);
    reveal(unfed);
    assert forall|i: int| a.len() <= i < b.len() implies !((#[trigger] b[i]) is Fed) by {
        assert(c[i] == b[i]);
    }
}

proof fn lemma_kept_trans(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer)
    requires
        tp_kept(a, b),
        tp_kept(b, c),
    ensures
        tp_kept(a, c),
{
    reveal(tp_kept);
    lemma_ext_trans(a.log, b.log, c.log);
    if unfed(a.log, c.log) {
        lemma_unfed_parts(a.log, b.log, c.log);
        if more_hs(a.log, b.log) || more_hs(b.log, c.log) {
            lemma_more_hs(a.log, b.log, c.log);
        }
    }
}

/// What enters nothing and stands.
proof fn lemma_kept_stood(a: SpecQuicServer, b: SpecQuicServer)
    requires
        b.log == a.log,
        stood(a.h3s.conn, b.h3s.conn),
    ensures
        tp_kept(a, b),
{
    reveal(tp_kept);
    crate::api_spec::qs_held::lemma_ext_refl(a.log);
}

proof fn lemma_kept_pipe(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_receive_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        rx_logged(a, b, d),
    ensures
        tp_kept(a, b),
{
    reveal(tp_kept);
    lemma_logged_len(a, b, d);
    lemma_hs_pipe(a, b, d, path, now, rand);
    lemma_live_pass(a, b, d);
}

/// The pipeline's steps over a datagram, the passes and the reset tail.
#[verifier::spinoff_prover]
proof fn lemma_hs_pipe(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_receive_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
    ensures
        hs_kept(a.h3s.conn, b.h3s.conn),
{
    let (o, n) = (a.h3s.conn, b.h3s.conn);
    let x = rx_of_kp(o, a.keys, a.kp, a.failed_lh, qs_nn(a), d, now);
    let rx = x.0;
    let w = pass_cx(o, a.keys, qs_nn(a), d, path, now, rand);
    let (m, c) = crate::closing::lemma_pipe_states(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh);
    lemma_hs_pass(o, o, m, path, d.len() as usize, rx.packets, rx.error, now, rand, true);
    let inv = |y: SpecConn| hs_kept(o, y);
    assert forall|p: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, q: SpecConn| inv(p) && #[trigger] pass_at(w, p, z, k, g, q) implies inv(q) by {
        let r = open_next_kp(w, z, k, g);
        lemma_hs_pass(o, p, q, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
    }
    lemma_passes_keep(w, m, rx.end, x.1, x.2, c, b.kp, b.failed_lh, inv);
}

proof fn lemma_kept_told(a: SpecQuicServer, b: SpecQuicServer)
    requires
        tls_told(a, b),
        log_ext(a.log, b.log),
    ensures
        tp_kept(a, b),
{
    reveal(tp_kept);
    reveal(tls_told);
}

/// 1-RTT newly live, TLS was called.
proof fn lemma_kept_live(old: SpecQuicServer, s2: SpecQuicServer, s3: SpecQuicServer)
    requires
        tp_kept(old, s2),
        log_ext(s2.log, s3.log),
        !old.h3s.conn.live.complete && s2.h3s.conn.live.complete,
    ensures
        tp_kept(old, s3),
{
    reveal(tp_kept);
    lemma_ext_trans(old.log, s2.log, s3.log);
    if unfed(old.log, s3.log) {
        lemma_unfed_parts(old.log, s2.log, s3.log);
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn lemma_kept_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        tp_kept(old, new),
{
    hide(receive_mid_kp);
    assert(exists|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c)) by {
        reveal(receive_step);
    }
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_kept_head(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_quiet_again(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_kept_tail(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    if s3 != s2 {
        lemma_kept_live(old, s2, s3);
    }
    lemma_kept_trans(old, s3, new);
}

#[verifier::spinoff_prover]
proof fn lemma_kept_head(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer,
    s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        tp_kept(old, s2),
{
    lemma_kept_pipe(old, s1, d, path, now, r.conn);
    lemma_told_ext(s1, s2, r);
    lemma_kept_told(s1, s2);
    lemma_kept_trans(old, s1, s2);
}

proof fn lemma_kept_tail(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer,
    s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        tp_kept(s3, new),
{
    lemma_stood_settle(s3, s3c, SpecQuicServer { stash: new.stash, ..s3c }, new, now, ev);
    lemma_kept_stood(s3, new);
}

// =====================================================================================================================
// One packet
// =====================================================================================================================

/// Entry `k` of the log `b` is the one packet taken since `a`, and TLS was not called.
pub open spec fn one_got(a: Seq<TlsCall>, b: Seq<TlsCall>, k: int) -> bool {
    &&& a.len() <= k < b.len() && b[k] is Got
    &&& forall|i: int| a.len() <= i < b.len() && i != k ==> !((#[trigger] b[i]) is Got)
    &&& unfed(a, b)
}

proof fn lemma_seen_short(b: Seq<TlsCall>, seen: nat, k: int)
    requires
        seen <= k <= b.len(),
    ensures
        b.take(k).take(seen as int) == b.take(seen as int),
{
    assert(b.take(k).take(seen as int) =~= b.take(seen as int));
}

/// Loss recovery, of a connection that ended in a call which took the packet of entry `k` alone: it did the steps of the first `f` frames, and
/// others that no frame decides.
#[verifier::opaque]
pub open spec fn took_first(o: SpecConn, n: SpecConn, b: Seq<TlsCall>, k: int, f: int, now: u64) -> bool {
    let p = b[k]->Got_p;
    0 <= f <= p.frames.len() && ld_frames(o.ld, n.ld, of_kind(p.kind, p.frames.take(f)), now, ack_tp_in(b.take(b[k]->Got_seen as int)))
}

/// The entries before the packet's do no step that a frame decides.
proof fn lemma_ran_to(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, k: int, now: u64) -> (r: (LdRun, LdRun))
    requires
        log_ran(o, n, b, i, now),
        i <= k < b.len(),
        b[k] is Got,
        forall|v: int| i <= v < b.len() && v != k ==> !((#[trigger] b[v]) is Got),
    ensures
        ld_idle(o, r.0),
        entry_ran(r.0, r.1, b.take(k), b[k], now),
        ld_idle(r.1, n),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    let c = b.drop_last();
    let m = choose|m: LdRun| log_ran(o, m, c, i, now) && #[trigger] entry_ran(m, n, c, b.last(), now);
    if k == b.len() - 1 {
        assert forall|v: int| i <= v < c.len() implies !((#[trigger] c[v]) is Got) by {
            assert(c[v] == b[v]);
        }
        lemma_deaf_ran(o, m, c, i, now);
        assert(b.take(k) =~= c);
        lemma_idle_refl(n);
        (m, n)
    } else {
        assert(c[k] == b[k]);
        assert forall|v: int| i <= v < c.len() && v != k implies !((#[trigger] c[v]) is Got) by {
            assert(c[v] == b[v]);
        }
        let r = lemma_ran_to(o, m, c, i, k, now);
        assert(c.take(k) =~= b.take(k));
        assert(!(b[b.len() - 1] is Got));
        lemma_idle_cat(r.1, m, n);
        r
    }
}

proof fn lemma_kinds_take(k: PacketKind, fs: Seq<SpecFrame>, f: int)
    requires
        0 <= f <= fs.len(),
    ensures
        of_kind(k, fs).take(f) == of_kind(k, fs.take(f)),
{
    assert(of_kind(k, fs).take(f) =~= of_kind(k, fs.take(f)));
}

/// `log_cut` of a log with one packet.
proof fn lemma_cut_one(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, k: int, now: u64) -> (r: (int, LdRun, LdRun))
    requires
        log_cut(o, n, b, i, now),
        i <= k < b.len(),
        b[k] is Got && b[k]->Got_seen <= k,
        forall|v: int| i <= v < b.len() && v != k ==> !((#[trigger] b[v]) is Got),
    ensures
        0 <= r.0 <= b[k]->Got_p.frames.len(),
        ld_idle(o, r.1),
        ld_frames(r.1, r.2, of_kind(b[k]->Got_p.kind, b[k]->Got_p.frames.take(r.0)), now, ack_tp_in(b.take(b[k]->Got_seen as int))),
        ld_idle(r.2, n),
{
    assert(exists|j: int, m: LdRun| #[trigger] cut_at(o, n, b, i, now, j, m)) by {
        reveal(log_cut);
    }
    let (j, m) = choose|j: int, m: LdRun| #[trigger] cut_at(o, n, b, i, now, j, m);
    let (p, seen) = (b[k]->Got_p, b[k]->Got_seen);
    let c = b.take(j);
    assert(b.take(b.len() as int) =~= b);
    if j <= k {
        assert(j == k) by {
            assert(j == k || !(b[j] is Got));
        }
        assert forall|v: int| i <= v < c.len() implies !((#[trigger] c[v]) is Got) by {
            assert(c[v] == b[v]);
        }
        lemma_deaf_ran(o, m, c, i, now);
        // the entry after the first `j` is the packet's
        let xs = of_kind(p.kind, p.frames);
        lemma_seen_short(b, seen, k);
        assert(exists|f: int| 0 <= f <= xs.len() && ld_frames(m, n, #[trigger] xs.take(f), now, ack_tp_in(b.take(k).take(seen as int)))) by {
            reveal(ld_upto);
        }
        let f = choose|f: int| 0 <= f <= xs.len() && ld_frames(m, n, #[trigger] xs.take(f), now, ack_tp_in(b.take(k).take(seen as int)));
        lemma_kinds_take(p.kind, p.frames, f);
        lemma_idle_refl(n);
        (f, m, n)
    } else {
        assert(c[k] == b[k]);
        assert forall|v: int| i <= v < c.len() && v != k implies !((#[trigger] c[v]) is Got) by {
            assert(c[v] == b[v]);
        }
        let r = lemma_ran_to(o, m, c, i, k, now);
        assert(c.take(k) =~= b.take(k));
        lemma_seen_short(b, seen, k);
        assert(p.frames.take(p.frames.len() as int) =~= p.frames);
        assert(ld_idle(r.1, n)) by {
            if j == b.len() {
                lemma_idle_cat(r.1, m, n);
            } else {
                assert(b[j] is Got);
            }
        }
        (p.frames.len() as int, r.0, r.1)
    }
}

pub proof fn lemma_one_pkt(a: Seq<TlsCall>, b: Seq<TlsCall>, k: int)
    requires
        log_ext(a, b),
        one_got(a, b, k),
    ensures
        got_pkts(b) == got_pkts(a).push(b[k]->Got_p),
    decreases b.len(),
{
    reveal(log_ext);
    let c = b.drop_last();
    assert(b.last() == b[b.len() - 1]);
    assert forall|i: int| 0 <= i < a.len() implies c[i] == #[trigger] a[i] by {}
    if k < c.len() {
        assert(unfed(a, c)) by {
            reveal(unfed);
            assert forall|i: int| a.len() <= i < c.len() implies !((#[trigger] c[i]) is Fed) by {
                assert(c[i] == b[i]);
            }
        }
        assert forall|i: int| a.len() <= i < c.len() && i != k implies !((#[trigger] c[i]) is Got) by {
            assert(c[i] == b[i]);
        }
        lemma_one_pkt(a, c, k);
    } else {
        assert forall|i: int| a.len() <= i < c.len() implies !((#[trigger] c[i]) is Fed) && !(c[i] is Got) by {
            reveal(unfed);
            assert(c[i] == b[i]);
        }
        lemma_deaf_pkts(a, c);
    }
}

/// TLS stands where it stood while it is not called.
pub proof fn lemma_fold_unfed(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, b: Seq<TlsCall>, n: int)
    requires
        log_ext(a, b),
        a.len() <= n <= b.len(),
        forall|i: int| a.len() <= i < n ==> !((#[trigger] b[i]) is Fed),
    ensures
        tls_fold(cfg, tp, b.take(n)) == tls_fold(cfg, tp, a),
    decreases n,
{
    reveal(log_ext);
    if n > a.len() {
        lemma_fold_unfed(cfg, tp, a, b, n - 1);
        assert(b.take(n).drop_last() =~= b.take(n - 1));
        assert(b.take(n).last() == b[n - 1]);
    } else {
        assert(b.take(n) =~= a);
    }
}

/// No backlog step does that: it opens a packet kept only once TLS, called in the step, has completed the handshake (RFC 9001 §5.7).
#[verifier::spinoff_prover]
pub proof fn lemma_pump_fed(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, p: (nat, nat, nat), k: int)
    requires
        pump_step(old, now, r, new, ev, p),
        new.tls.cfg == old.tls.cfg && new.tls.tp == old.tls.tp,
        unfed(old.log, new.log),
        old.log.len() <= k < new.log.len() && new.log[k] is Got,
    ensures
        false,
{
    let (cfg, tp, a, b) = (new.tls.cfg, new.tls.tp, old.log, new.log);
    assert(late(old.tls.cfg, old.tls.tp, a, b) && acts_ok(cfg, tp, b) && old.tls.cfg == cfg && old.tls.tp == tp && log_ext(a, b)) by {
        reveal(pump_step);
        reveal(crate::api_spec::qs_heard::log_by);
    }
    reveal(late);
    reveal(unfed);
    assert(app_only(b[k]) && undone(cfg, tp, a));
    lemma_fold_unfed(cfg, tp, a, b, k);
    assert(may_follow(cfg, tp, b.take(k), b[k])) by {
        reveal(acts_ok);
    }
    assert(done_at(cfg, tp, b.take(k))) by {
        reveal(got_ok);
        reveal(may_take);
    }
}

/// The steps of the call that took that packet and ended the connection.
pub proof fn lemma_one_heard(old: SpecQuicServer, d: Seq<u8>, path: PathId, t: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, k: int) -> (f: int)
    requires
        receive_step(old, d, path, t, r, new, ev),
        old.h3s.conn.v_phase_spec() is Open,
        !(new.h3s.conn.v_phase_spec() is Open),
        one_got(old.log, new.log, k),
        new.log[k]->Got_seen <= k,
    ensures
        took_first(old.h3s.conn, new.h3s.conn, new.log, k, f, clamped(t, old.h3s.conn.now)),
        new.h3s.conn.hs.peer_tp == old.h3s.conn.hs.peer_tp,
        conn_ld_ok(old.h3s.conn) && conn_ld_ok(new.h3s.conn),
        crate::api_spec::qs_gone::timer_told(old),
        // RFC 9001 §4.9.1: only a Handshake packet ends a space, the Initial one
        some_early(old.h3s.conn.ld.now_state(), new.h3s.conn.ld.now_state()) ==> new.log[k]->Got_p.kind is Handshake && !given_up(
            old.h3s.conn.ld.now_state(),
            PacketKind::Initial,
        ),
{
    assert(call_at(old, new, t));
    lemma_call_led(old, new, t);
    lemma_kept_receive(old, d, path, t, r, new, ev);
    lemma_cut_receive(old, d, path, t, r, new, ev);
    reveal(tp_kept);
    if more_hs(old.log, new.log) {
        lemma_one_pkt(old.log, new.log, k);
        reveal(more_hs);
    }
    let (a, b, i) = (old.h3s.conn.ld, new.h3s.conn.ld, old.log.len());
    let now = clamped(t, old.h3s.conn.now);
    reveal(cut);
    let (f, m, z) = lemma_cut_one(a, b, new.log, i, k, now);
    let p = new.log[k]->Got_p;
    let (xs, none, tp) = (of_kind(p.kind, p.frames.take(f)), Seq::<(PacketKind, SpecFrame)>::empty(), ack_tp_in(new.log.take(new.log[k]->Got_seen as int)));
    lemma_frames_idle(m, z, b, xs, now, tp);
    lemma_frames_nil(a, m, none, now, tp);
    lemma_frames_cat(a, m, b, none, xs, now, tp);
    assert(none + xs =~= xs);
    reveal(took_first);
    reveal(conn_ld_ok);
    f
}

/// ... and if the close is an application's (RFC 9114 §8), which HTTP/3's pump alone makes, loss recovery took all the packet's frames: what
/// came before the pump closes with no such error, so it had left the connection open.
#[verifier::spinoff_prover]
pub proof fn lemma_one_app(old: SpecQuicServer, d: Seq<u8>, path: PathId, t: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, k: int)
    requires
        receive_step(old, d, path, t, r, new, ev),
        old.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.v_phase_spec() is Closing,
        new.h3s.conn.v_close_spec() matches Some((app, _, _)) && app,
        one_got(old.log, new.log, k),
        new.log[k]->Got_seen <= k,
    ensures
        took_first(old.h3s.conn, new.h3s.conn, new.log, k, new.log[k]->Got_p.frames.len() as int, clamped(t, old.h3s.conn.now)),
{
    hide(receive_mid_kp);
    assert(exists|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, t, r, new, ev, s1, s2, s2b, s3, s3c)) by {
        reveal(receive_step);
    }
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, t, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_app_open(old, d, path, t, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_ran_rx(old, d, path, t, r, new, ev, s1, s2, s2b, s3, s3c);
    let (b, i, now) = (new.log, old.log.len(), clamped(t, old.h3s.conn.now));
    let (x, z) = (old.h3s.conn.ld, new.h3s.conn.ld);
    assert(b == s3.log && z == s3.h3s.conn.ld && log_ran(x, z, b, i, now)) by {
        reveal(ran);
    }
    assert forall|v: int| i <= v < b.len() && v != k implies !((#[trigger] b[v]) is Got) by {}
    let y = lemma_ran_to(x, z, b, i, k, now);
    let p = b[k]->Got_p;
    let (xs, none, tp) = (of_kind(p.kind, p.frames), Seq::<(PacketKind, SpecFrame)>::empty(), ack_tp_in(b.take(b[k]->Got_seen as int)));
    lemma_seen_short(b, b[k]->Got_seen, k);
    lemma_frames_idle(y.0, y.1, z, xs, now, tp);
    lemma_frames_nil(x, y.0, none, now, tp);
    lemma_frames_cat(x, y.0, z, none, xs, now, tp);
    assert(none + xs =~= xs);
    assert(p.frames.take(p.frames.len() as int) =~= p.frames);
    reveal(took_first);
}

/// The pipeline and TLS had left it open, and the pump's close moved no step of loss recovery.
#[verifier::spinoff_prover]
proof fn lemma_app_open(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer,
    s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        old.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.v_phase_spec() is Closing,
        new.h3s.conn.v_close_spec() matches Some((app, _, _)) && app,
    ensures
        s3.h3s.conn.v_phase_spec() is Open,
        new.log == s3.log,
        new.h3s.conn.ld == s3.h3s.conn.ld,
{
    crate::closing_read::lemma_receive_plain(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    let m = SpecQuicServer { stash: new.stash, ..s3c };
    assert(s3c.h3s.conn.v_phase_spec() is Open && new.h3s.conn.ld == s3c.h3s.conn.ld && new.log == s3c.log) by {
        reveal(h3s_step_pump);
    }
}

/// With one packet in the entries from `i`, all of it run: its frames, from the history before to that after.
pub proof fn lemma_ran_one(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, k: int, now: u64)
    requires
        log_ran(o, n, b, i, now),
        i <= k < b.len(),
        b[k] is Got && b[k]->Got_seen <= k,
        forall|v: int| i <= v < b.len() && v != k ==> !((#[trigger] b[v]) is Got),
    ensures
        ld_frames(o, n, of_kind(b[k]->Got_p.kind, b[k]->Got_p.frames), now, ack_tp_in(b.take(b[k]->Got_seen as int))),
{
    let r = lemma_ran_to(o, n, b, i, k, now);
    let (p, seen) = (b[k]->Got_p, b[k]->Got_seen);
    lemma_seen_short(b, seen, k);
    let (xs, none, tp) = (of_kind(p.kind, p.frames), Seq::<(PacketKind, SpecFrame)>::empty(), ack_tp_in(b.take(seen as int)));
    assert(ld_frames(r.0, r.1, xs, now, tp));
    lemma_frames_idle(r.0, r.1, n, xs, now, tp);
    lemma_frames_nil(o, r.0, none, now, tp);
    lemma_frames_cat(o, r.0, n, none, xs, now, tp);
    assert(none + xs =~= xs);
}

} // verus!
