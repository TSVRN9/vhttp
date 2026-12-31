//! The call that ended an open connection and neither took a packet nor called TLS (a close of ours, of HTTP/3's or for the AEAD's limit; a
//! stateless reset; a packet refused): it left the client's transport parameters and the packet number spaces as they were, and the probe timeout no shorter
//! (`lemma_unheard`). So the closing or draining period that began there (RFC 9000 §10.2) is as long as what the connection had heard before asks.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use super::cuts::*;
use super::rans::*;
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_held::{lemma_ext_trans, log_ext};
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_acts::got_pkts;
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
use quic::datagram::{PathId, SpecOutDatagram, SpecPlain};
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::rfc_conn::conn_took_logged;

verus! {

/// The client's transport parameters and the packet number spaces in use are as they were.
pub open spec fn stood(a: SpecConn, b: SpecConn) -> bool {
    b.hs.peer_tp == a.hs.peer_tp && b.live == a.live
}

/// ... and loss recovery took no step that a frame of the client's decides, nor discarded the 1-RTT space. Transitive.
#[verifier::opaque]
pub open spec fn undisturbed(a: SpecConn, b: SpecConn) -> bool {
    &&& stood(a, b)
    &&& b.ld.grew(a.ld)
    &&& forall|i: int| a.ld.steps.len() <= i < b.ld.steps.len() ==> unasked((#[trigger] b.ld.steps[i]).act)
}

pub open spec fn unasked(x: LdAct) -> bool {
    !by_ack(x) && !(x is Reset) && x != (LdAct::Discard { k: PacketKind::OneRtt })
}

pub proof fn lemma_undisturbed_refl(a: SpecConn)
    ensures
        undisturbed(a, a),
{
    reveal(undisturbed);
    lemma_grew_refl(a.ld);
}

pub proof fn lemma_undisturbed_trans(a: SpecConn, b: SpecConn, c: SpecConn)
    requires
        undisturbed(a, b),
        undisturbed(b, c),
    ensures
        undisturbed(a, c),
{
    reveal(undisturbed);
    lemma_grew_trans(a.ld, b.ld, c.ld);
    quic::api_spec::ld_rtt::lemma_steps_kept(a.ld, b.ld, c.ld);
    assert forall|i: int| a.ld.steps.len() <= i < c.ld.steps.len() implies unasked((#[trigger] c.ld.steps[i]).act) by {
        if i < b.ld.steps.len() {
            assert(c.ld.steps[i] == b.ld.steps[i]);
        }
    }
}

/// The backoff got no lower, and no step moved the RTT's estimate: the probe timeout did not get shorter.
pub proof fn lemma_undisturbed_count(a: SpecConn, b: SpecConn)
    requires
        undisturbed(a, b),
        conn_ld_ok(a),
        conn_ld_ok(b),
        a.ld.now_state().v.pto_count <= quic::api::recovery::MAX_PTO_SHIFT,
    ensures
        stood(a, b),
        b.ld.grew(a.ld),
        forall|i: int| a.ld.steps.len() <= i < b.ld.steps.len() ==> !((#[trigger] b.ld.steps[i]).act is Sample) && !(b.ld.steps[i].act is Reset),
        a.ld.now_state().v.pto_count <= b.ld.now_state().v.pto_count,
{
    reveal(undisturbed);
    reveal(conn_ld_ok);
    lemma_kept_backoff(a.ld, b.ld);
}

// =====================================================================================================================
// The connection's own steps
// =====================================================================================================================

/// A datagram of which no packet was processed.
proof fn lemma_stood_pass(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>,
    first: bool)
    requires
        conn_step_pass(a, b, path, len, ps, e, now, rand, first),
    ensures
        a.rx_log.len() <= b.rx_log.len(),
        b.rx_log.len() == a.rx_log.len() ==> stood(a, b),
{
    let took = choose|took: Seq<bool>| took.len() == ps.len() && #[trigger] b.v_dgram_in(a, ps, took, e) && (b.v_phase_spec() is Open
        ==> b.v_dgram_took(a, path, ps, took)) && conn_took_logged(a, b, path, len, now, ps, e, took);
    reveal(conn_took_logged);
    quic::rfc_conn::lemma_marked_some(path, quic::rfc_conn::rx_time(a, now), a.out_log.len(), ps, took);
    lemma_unfold_v_dgram_in(b, a, ps, took, e);
    lemma_unfold_v_live(a, PacketKind::Initial);
    lemma_unfold_v_live(b, PacketKind::Initial);
    if b.rx_log.len() == a.rx_log.len() {
        assert(!took.contains(true));
        assert(b.live =~= a.live);
    }
}

/// The datagram's pass, if the log is as long after it.
pub(super) proof fn lemma_logged_len(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>)
    requires
        rx_logged(a, b, d),
    ensures
        log_ext(a.log, b.log),
        deaf(a.log, b.log) ==> b.h3s.conn.rx_log.len() == a.h3s.conn.rx_log.len(),
{
    if deaf(a.log, b.log) {
        super::logrx::lemma_rx_ext(a, b, d);
        lemma_deaf_pkts(a.log, b.log);
    }
    super::logrx::lemma_rx_ext(a, b, d);
    assert(rx_pkts(a.h3s.conn).len() == a.h3s.conn.rx_log.len() && rx_pkts(b.h3s.conn).len() == b.h3s.conn.rx_log.len());
    assert(recs_told(a, b)) by {
        reveal(rx_logged);
    }
    reveal(recs_told);
}

/// `receive`'s pipeline.
proof fn lemma_stood_pipe(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_receive_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        b.h3s.conn.rx_log.len() == a.h3s.conn.rx_log.len(),
    ensures
        stood(a.h3s.conn, b.h3s.conn),
{
    let (o, n) = (a.h3s.conn, b.h3s.conn);
    let x = rx_of_kp(o, a.keys, a.kp, a.failed_lh, qs_nn(a), d, now);
    let rx = x.0;
    let w = pass_cx(o, a.keys, qs_nn(a), d, path, now, rand);
    let (m, c) = crate::closing::lemma_pipe_states(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh);
    lemma_stood_pass(o, m, path, d.len() as usize, rx.packets, rx.error, now, rand, true);
    let inv = |y: SpecConn| o.rx_log.len() <= y.rx_log.len() && (y.rx_log.len() == o.rx_log.len() ==> stood(o, y));
    assert forall|p: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, q: SpecConn| inv(p) && #[trigger] pass_at(w, p, z, k, g, q) implies inv(q) by {
        let r = open_next_kp(w, z, k, g);
        lemma_stood_pass(p, q, w.path, w.d.len() as usize, r.0, r.1, w.now, w.rand, false);
    }
    lemma_passes_keep(w, m, rx.end, x.1, x.2, c, b.kp, b.failed_lh, inv);
}

/// A refeed.
proof fn lemma_stood_refeed(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_refeed_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        b.h3s.conn.rx_log.len() == a.h3s.conn.rx_log.len(),
    ensures
        stood(a.h3s.conn, b.h3s.conn),
{
    reveal(h3s_step_refeed_kp);
    let (o, n) = (a.h3s.conn, b.h3s.conn);
    let rx = rx_of_kp(o, seq![None, None, a.keys[2]], a.kp, a.failed_lh, qs_nn(a), d, now).0;
    if n != o {
        lemma_stood_pass(o, n, path, quic::api_spec::pipe_step::again_len(o, path, d), rx.packets, rx.error, now, rand, true);
    }
}

proof fn lemma_stood_told(a: SpecQuicServer, b: SpecQuicServer)
    requires
        tls_told(a, b),
        deaf(a.log, b.log),
    ensures
        stood(a.h3s.conn, b.h3s.conn),
{
    reveal(unfed);
    reveal(tls_told);
}

/// AEAD_LIMIT_REACHED's check, then `settle`.
pub(super) proof fn lemma_stood_settle(s: SpecQuicServer, c: SpecQuicServer, m: SpecQuicServer, n: SpecQuicServer, now: u64, ev: Seq<AppEvent>)
    requires
        qs_aead_close(s, c, now),
        m == (SpecQuicServer { stash: m.stash, ..c }),
        qs_ensures_settle(m, n, Seq::empty(), ev),
    ensures
        stood(s.h3s.conn, n.h3s.conn),
        n.log == s.log,
{
    reveal(h3s_step_pump);
}

/// What the log `b` has more than `a` is neither a packet taken nor a call of TLS.
pub open spec fn deaf(a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    forall|i: int| a.len() <= i < b.len() ==> !((#[trigger] b[i]) is Fed) && !(b[i] is Got)
}

/// The parts of a deaf call are.
proof fn lemma_deaf_parts(a: Seq<TlsCall>, b: Seq<TlsCall>, c: Seq<TlsCall>)
    requires
        log_ext(a, b),
        log_ext(b, c),
        deaf(a, c),
    ensures
        deaf(a, b),
        deaf(b, c),
{
    reveal(log_ext);
    assert forall|i: int| a.len() <= i < b.len() implies !((#[trigger] b[i]) is Fed) && !(b[i] is Got) by {
        assert(c[i] == b[i]);
    }
}

/// ... and take no packet.
pub proof fn lemma_deaf_pkts(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        log_ext(a, b),
        deaf(a, b),
    ensures
        got_pkts(b) == got_pkts(a),
    decreases b.len(),
{
    reveal(log_ext);
    if b.len() == a.len() {
        assert(b =~= a);
    } else {
        let c = b.drop_last();
        assert(b.last() == b[b.len() - 1]);
        assert forall|i: int| a.len() <= i < c.len() implies !((#[trigger] c[i]) is Fed) && !(c[i] is Got) by {
            assert(c[i] == b[i]);
        }
        assert forall|i: int| 0 <= i < a.len() implies c[i] == #[trigger] a[i] by {}
        lemma_deaf_pkts(a, c);
    }
}

// =====================================================================================================================
// Every call
// =====================================================================================================================

/// Part of a call, that stands if it entered nothing.
#[verifier::opaque]
spec fn quiet(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    log_ext(a.log, b.log) && (deaf(a.log, b.log) ==> stood(a.h3s.conn, b.h3s.conn))
}

proof fn lemma_quiet_trans(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer)
    requires
        quiet(a, b),
        quiet(b, c),
    ensures
        quiet(a, c),
{
    reveal(quiet);
    lemma_ext_trans(a.log, b.log, c.log);
    if deaf(a.log, c.log) {
        lemma_deaf_parts(a.log, b.log, c.log);
    }
}

proof fn lemma_quiet_pipe(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_receive_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        rx_logged(a, b, d),
    ensures
        quiet(a, b),
{
    reveal(quiet);
    lemma_logged_len(a, b, d);
    if deaf(a.log, b.log) {
        lemma_stood_pipe(a, b, d, path, now, rand);
    }
}

proof fn lemma_quiet_step(a: SpecQuicServer, b: SpecQuicServer, now: u64, r: SpecRand, max: nat)
    requires
        qs_ensures_tls_step(a, b, now, r, max),
        tls_told(a, b),
    ensures
        quiet(a, b),
{
    reveal(quiet);
    lemma_told_ext(a, b, r);
    if deaf(a.log, b.log) {
        lemma_stood_told(a, b);
    }
}

proof fn lemma_quiet_end(s: SpecQuicServer, c: SpecQuicServer, m: SpecQuicServer, n: SpecQuicServer, now: u64, ev: Seq<AppEvent>)
    requires
        qs_aead_close(s, c, now),
        m == (SpecQuicServer { stash: m.stash, ..c }),
        qs_ensures_settle(m, n, Seq::empty(), ev),
    ensures
        quiet(s, n),
{
    reveal(quiet);
    lemma_stood_settle(s, c, m, n, now, ev);
    crate::api_spec::qs_held::lemma_ext_refl(s.log);
}

/// The two first parts of `receive`: 1-RTT newly live after them, the log has grown, and what is refed is of no account.
proof fn lemma_quiet_refed(old: SpecQuicServer, s2: SpecQuicServer, s3: SpecQuicServer)
    requires
        quiet(old, s2),
        log_ext(s2.log, s3.log),
        !old.h3s.conn.live.complete && s2.h3s.conn.live.complete,
    ensures
        quiet(old, s3),
{
    reveal(quiet);
    lemma_ext_trans(old.log, s2.log, s3.log);
    if deaf(old.log, s3.log) {
        lemma_deaf_parts(old.log, s2.log, s3.log);
    }
}

proof fn lemma_quiet_head(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer,
    s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        quiet(old, s2),
{
    lemma_quiet_pipe(old, s1, d, path, now, r.conn);
    lemma_quiet_step(s1, s2, now, r, feed_max(d));
    lemma_quiet_trans(old, s1, s2);
}

pub(super) proof fn lemma_quiet_again(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer,
    s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        s3 == s2 || (log_ext(s2.log, s3.log) && !old.h3s.conn.live.complete && s2.h3s.conn.live.complete),
{
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_unfold_v_live(old.h3s.conn, PacketKind::OneRtt);
        lemma_unfold_v_live(s2.h3s.conn, PacketKind::OneRtt);
        lemma_logged_len(s2, s2b, d);
        lemma_refed_ext(s2b, s3, now, r, feed_max(d));
        lemma_ext_trans(s2.log, s2b.log, s3.log);
    }
}

proof fn lemma_quiet_tail(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer,
    s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        quiet(s3, new),
{
    lemma_quiet_end(s3, s3c, SpecQuicServer { stash: new.stash, ..s3c }, new, now, ev);
}

#[verifier::spinoff_prover]
proof fn lemma_stood_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        deaf(old.log, new.log),
    ensures
        stood(old.h3s.conn, new.h3s.conn),
{
    hide(receive_mid_kp);
    assert(exists|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c)) by {
        reveal(receive_step);
    }
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_quiet_head(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_quiet_again(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_quiet_tail(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    if s3 != s2 {
        lemma_quiet_refed(old, s2, s3);
    }
    lemma_quiet_trans(old, s3, new);
    reveal(quiet);
}

/// TLS's step only adds to the log.
pub(super) proof fn lemma_told_ext(s1: SpecQuicServer, s2: SpecQuicServer, r: SpecRand)
    requires
        exists|now: u64, max: nat| #[trigger] qs_ensures_tls_step(s1, s2, now, r, max),
    ensures
        log_ext(s1.log, s2.log),
{
    reveal(crate::api_spec::qs_heard::log_by);
}

pub(super) proof fn lemma_refed_ext(s2b: SpecQuicServer, s3: SpecQuicServer, now: u64, r: SpecRand, max: nat)
    requires
        exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, tls::flight::Level::OneRtt, now, r, true, max, ok, w, wb),
    ensures
        log_ext(s2b.log, s3.log),
{
    reveal(qs_ensures_feed);
    reveal(crate::api_spec::qs_heard::log_by);
}

/// The stash's refeed in a pump, and what follows it.
#[verifier::spinoff_prover]
proof fn lemma_stood_stash(v2: SpecQuicServer, v3: SpecQuicServer, v4: SpecQuicServer, now: u64, r: SpecRand, ev: Seq<AppEvent>)
    requires
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
    ensures
        log_ext(v2.log, v4.log),
        deaf(v2.log, v4.log) ==> stood(v2.h3s.conn, v4.h3s.conn),
{
    hide(qs_ensures_settle);
    reveal(pump_refeed);
    if v3 == (SpecQuicServer { stash: v3.stash, ..v2 }) {
        assert(v4.log == v2.log && stood(v2.h3s.conn, v4.h3s.conn)) by {
            reveal(h3s_step_pump);
            reveal(qs_ensures_settle);
        }
        crate::api_spec::qs_held::lemma_ext_refl(v2.log);
    } else {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        lemma_stood_settle(s3, v3, v3, v4, now, ev);
        lemma_logged_len(v2, s2b, d);
        lemma_refed_ext(s2b, s3, now, r, d.len());
        lemma_ext_trans(v2.log, s2b.log, s3.log);
        if deaf(v2.log, v4.log) {
            lemma_deaf_parts(v2.log, s2b.log, s3.log);
            lemma_stood_refeed(v2, s2b, d, p, now, r.refeed);
            lemma_stood_told(s2b, s3);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_stood_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
        old.h3s.conn.v_phase_spec() is Open,
        deaf(old.log, new.log),
    ensures
        stood(old.h3s.conn, new.h3s.conn),
{
    reveal(pump_step);
    let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer| #[trigger]
        pump_mid(old, now, r, new, ev, v1, v2, v3);
    lemma_stood_stash(v2, v3, new, now, r, ev);
    assert(log_ext(v1.log, v2.log)) by {
        reveal(pump_feed);
        reveal(crate::api_spec::qs_heard::log_by);
        crate::api_spec::qs_held::lemma_ext_refl(v1.log);
    }
    lemma_deaf_parts(v1.log, v2.log, new.log);
    lemma_stood_told(v1, v2);
}

proof fn lemma_stood_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        stood(old.h3s.conn, new.h3s.conn),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand) && h3s_conn_only(old.h3s, m)
        && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
}

proof fn lemma_stood_polled(m: SpecH3Server, n: SpecH3Server, now: u64, dg: Option<SpecOutDatagram>)
    requires
        h3s_step_transmit(m, n, now, dg),
    ensures
        stood(m.conn, n.conn),
{
    reveal(h3s_step_transmit);
}

#[verifier::spinoff_prover]
proof fn lemma_stood_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        stood(old.h3s.conn, new.h3s.conn),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, out);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    lemma_stood_polled(m.h3s, new.h3s, now, dg);
    assert(stood(old.h3s.conn, m.h3s.conn));
}

proof fn lemma_stood_reset(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, tail, now, new, ev),
    ensures
        stood(old.h3s.conn, new.h3s.conn),
{
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
}

/// Every such call.
proof fn lemma_stood_call(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    requires
        call_at(old, new, t),
        deaf(old.log, new.log),
        old.h3s.conn.v_phase_spec() is Open,
        !(new.h3s.conn.v_phase_spec() is Open),
    ensures
        stood(old.h3s.conn, new.h3s.conn),
{
    if exists|d: Seq<u8>, path: PathId, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(old, d, path, t, r, new, ev) {
        let (d, path, r, ev) = choose|d: Seq<u8>, path: PathId, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, t, r, new, ev);
        lemma_stood_receive(old, d, path, t, r, new, ev);
    } else if exists|rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, t, rand, new, ev) {
        let (rand, ev) = choose|rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, t, rand, new, ev);
        lemma_stood_timeout(old, t, rand, new, ev);
    } else if exists|r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, t, r, new, ev, p) {
        let (r, ev, p) = choose|r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, t, r, new, ev, p);
        lemma_stood_pump(old, t, r, new, ev, p);
    } else if exists|d: Seq<u8>, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, t, new, ev) {
        let (d, ev) = choose|d: Seq<u8>, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, t, new, ev);
        lemma_stood_reset(old, d, t, new, ev);
    } else if exists|p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, t, new, p, o) {
        let (p, o) = choose|p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, t, new, p, o);
        lemma_stood_transmit(old, t, new, p, o);
    } else if still_call(old, new) {
        crate::shut::lemma_still_open(old, new);
    }
}

/// The recovery of the connection it ended is where its history led.
pub proof fn lemma_call_led(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    requires
        call_at(old, new, t),
        old.h3s.conn.v_phase_spec() is Open,
        !(new.h3s.conn.v_phase_spec() is Open),
    ensures
        conn_ld_ok(old.h3s.conn) && conn_ld_ok(new.h3s.conn),
        crate::api_spec::qs_gone::timer_told(old),
{
    reveal(receive_step);
    reveal(timeout_step);
    reveal(pump_step);
    reveal(qs_reset_step);
    reveal(transmit_step);
    if still_call(old, new) {
        crate::shut::lemma_still_open(old, new);
    }
}

/// ... so what the probe timeout is made of is as it was before it.
pub proof fn lemma_unheard(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    requires
        call_at(old, new, t),
        deaf(old.log, new.log),
        old.h3s.conn.v_phase_spec() is Open,
        !(new.h3s.conn.v_phase_spec() is Open),
    ensures
        undisturbed(old.h3s.conn, new.h3s.conn),
        conn_ld_ok(old.h3s.conn) && conn_ld_ok(new.h3s.conn),
        crate::api_spec::qs_gone::timer_told(old),
{
    lemma_call_led(old, new, t);
    lemma_stood_call(old, new, t);
    lemma_ended_by(old, new, t);
    let (a, b) = (old.h3s.conn.ld, new.h3s.conn.ld);
    let now = clamped(t, old.h3s.conn.now);
    let m = choose|m: LdRun| #[trigger] calm(a, m) && log_cut(m, b, new.log, old.log.len(), now);
    assert(calm(a, m) && log_cut(m, b, new.log, old.log.len(), now)) by {
        reveal(ended_by);
    }
    assert(ld_idle(m, b)) by {
        reveal(log_cut);
        let (j, z) = choose|j: int, z: LdRun| #[trigger] cut_at(m, b, new.log, old.log.len(), now, j, z);
        assert(j == new.log.len()) by {
            if j < new.log.len() {
                assert(new.log[j] is Got);
            }
        }
        lemma_deaf_ran(m, z, new.log.take(j), old.log.len(), now);
        lemma_idle_cat(m, z, b);
    }
    lemma_unheard_steps(old.h3s.conn, new.h3s.conn, m);
}

/// A transmit, whatever became of the connection in it.
#[verifier::spinoff_prover]
pub proof fn lemma_undisturbed_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        undisturbed(old.h3s.conn, new.h3s.conn),
        new.log == old.log,
        conn_ld_ok(old.h3s.conn) && conn_ld_ok(new.h3s.conn),
        crate::api_spec::qs_gone::timer_told(old),
{
    lemma_stood_transmit(old, now, new, p, out);
    super::acked::lemma_tx_mid(old, now, new, p, out);
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, out);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    lemma_calm_sent(m.h3s.conn.ld, new.h3s.conn.ld, m.h3s.conn.v_peer_mad_spec(), p is None);
    lemma_idle_refl(new.h3s.conn.ld);
    lemma_unheard_steps(old.h3s.conn, new.h3s.conn, new.h3s.conn.ld);
}

/// Entries that are no packet's do no step that a frame decides.
pub(super) proof fn lemma_deaf_ran(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        log_ran(o, n, b, i, now),
        forall|k: int| i <= k < b.len() ==> !((#[trigger] b[k]) is Got),
    ensures
        ld_idle(o, n),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    if b.len() > i {
        let c = b.drop_last();
        let m = choose|m: LdRun| log_ran(o, m, c, i, now) && #[trigger] entry_ran(m, n, c, b.last(), now);
        assert forall|k: int| i <= k < c.len() implies !((#[trigger] c[k]) is Got) by {
            assert(c[k] == b[k]);
        }
        assert(!(b[b.len() - 1] is Got));
        lemma_deaf_ran(o, m, c, i, now);
        lemma_idle_cat(o, m, n);
    }
}

/// Steps no frame decides.
proof fn lemma_unheard_steps(o: SpecConn, n: SpecConn, m: LdRun)
    requires
        stood(o, n),
        calm(o.ld, m),
        ld_idle(m, n.ld),
    ensures
        undisturbed(o, n),
{
    let (a, b) = (o.ld, n.ld);
    quic::api_spec::ld_after::lemma_idle_grew(m, b);
    reveal(undisturbed);
    reveal(calm);
    reveal(ld_idle);
    lemma_grew_trans(a, m, b);
    assert forall|x: int| a.steps.len() <= x < b.steps.len() implies unasked((#[trigger] b.steps[x]).act) by {
        if x < m.steps.len() {
            assert(b.steps.take(m.steps.len() as int)[x] == m.steps[x]);
        } else {
            assert(no_frames(b.steps[x].act));
        }
    }
}

/// The calls that hear nothing log nothing.
pub proof fn lemma_log_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        new.log == old.log,
{
    reveal(timeout_step);
}

pub proof fn lemma_log_reset(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, tail, now, new, ev),
    ensures
        new.log == old.log,
{
    reveal(qs_reset_step);
}

pub proof fn lemma_log_still(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    requires
        qs_end_step(old, new, t) || still_call(old, new),
    ensures
        new.log == old.log,
{
    reveal(qs_end_step);
    reveal(qs_poll_cids_step);
    reveal(qs_retire_step);
    reveal(qs_goaway_step);
    reveal(respond_step);
    reveal(send_body_step);
}

} // verus!
