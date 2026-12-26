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
use quic::api_spec::pipe_step::pipe_mid;
use quic::conn::conn_ld_ok;
use quic::datagram::{PathId, SpecOutDatagram, SpecPlain};
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::rfc_conn::conn_took_logged;
use super::unheard::*;
use quic::frame::SpecFrame;

verus! {

/// Part of a call: if it did not call TLS, it left the client's transport parameters, and whether the handshake is complete.
#[verifier::opaque]
pub open spec fn tp_kept(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    log_ext(a.log, b.log) && (unfed(a.log, b.log) ==> b.h3s.conn.hs.peer_tp == a.h3s.conn.hs.peer_tp && b.h3s.conn.live.complete
        == a.h3s.conn.live.complete)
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

#[verifier::spinoff_prover]
proof fn lemma_kept_pipe(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_receive_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        rx_logged(a, b, d),
    ensures
        tp_kept(a, b),
{
    reveal(tp_kept);
    lemma_logged_len(a, b, d);
    reveal(h3s_step_receive_kp);
    let (o, n) = (a.h3s.conn, b.h3s.conn);
    let rx = rx_of_kp(o, a.keys, a.kp, a.failed_lh, qs_nn(a), d, now).0;
    let m = choose|m: SpecConn| #[trigger] pipe_mid(o, rx, d, path, now, rand, m, n);
    assert(frame_on_datagram(o, m));
}

#[verifier::spinoff_prover]
proof fn lemma_kept_refeed(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_refeed_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        rx_logged(a, b, d),
    ensures
        tp_kept(a, b),
{
    reveal(tp_kept);
    lemma_logged_len(a, b, d);
    reveal(h3s_step_refeed_kp);
    let (o, n) = (a.h3s.conn, b.h3s.conn);
    if n != o {
        assert(frame_on_datagram(o, n));
    }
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
proof fn lemma_kept_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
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

#[verifier::spinoff_prover]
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

/// The stash's refeed in a pump, and what follows it.
#[verifier::spinoff_prover]
proof fn lemma_kept_stash(v2: SpecQuicServer, v3: SpecQuicServer, v4: SpecQuicServer, now: u64, r: SpecRand, ev: Seq<AppEvent>)
    requires
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
    ensures
        tp_kept(v2, v4),
{
    hide(qs_ensures_settle);
    reveal(pump_refeed);
    if v3 == (SpecQuicServer { stash: v3.stash, ..v2 }) {
        assert(v4.log == v2.log && stood(v2.h3s.conn, v4.h3s.conn)) by {
            reveal(h3s_step_pump);
            reveal(qs_ensures_settle);
        }
        lemma_kept_stood(v2, v4);
    } else {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        lemma_stood_settle(s3, v3, v3, v4, now, ev);
        lemma_kept_stood(s3, v4);
        lemma_kept_refeed(v2, s2b, d, p, now, r.refeed);
        lemma_refed_ext(s2b, s3, now, r, d.len());
        lemma_kept_told(s2b, s3);
        lemma_kept_trans(v2, s2b, s3);
        lemma_kept_trans(v2, s3, v4);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_kept_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
        old.h3s.conn.v_phase_spec() is Open,
    ensures
        tp_kept(old, new),
{
    reveal(pump_step);
    let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer| #[trigger]
        pump_mid(old, now, r, new, ev, v1, v2, v3);
    lemma_kept_stash(v2, v3, new, now, r, ev);
    assert(log_ext(v1.log, v2.log)) by {
        reveal(pump_feed);
        reveal(crate::api_spec::qs_heard::log_by);
        crate::api_spec::qs_held::lemma_ext_refl(v1.log);
    }
    lemma_kept_told(v1, v2);
    lemma_kept_trans(v1, v2, new);
    assert(v1.log == old.log && stood(old.h3s.conn, v1.h3s.conn));
    lemma_kept_stood(old, v1);
    lemma_kept_trans(old, v1, new);
}

/// Every call that took a packet.
#[verifier::spinoff_prover]
pub proof fn lemma_tp_kept(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    requires
        call_at(old, new, t),
        old.h3s.conn.v_phase_spec() is Open,
        !(new.h3s.conn.v_phase_spec() is Open),
        unfed(old.log, new.log),
    ensures
        new.h3s.conn.hs.peer_tp == old.h3s.conn.hs.peer_tp,
{
    if exists|d: Seq<u8>, path: PathId, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(old, d, path, t, r, new, ev) {
        let (d, path, r, ev) = choose|d: Seq<u8>, path: PathId, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, t, r, new, ev);
        lemma_kept_receive(old, d, path, t, r, new, ev);
    } else if exists|r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, t, r, new, ev, p) {
        let (r, ev, p) = choose|r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, t, r, new, ev, p);
        lemma_kept_pump(old, t, r, new, ev, p);
    } else {
        assert(deaf(old.log, new.log)) by {
            if exists|rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, t, rand, new, ev) {
                let (rand, ev) = choose|rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, t, rand, new, ev);
                lemma_log_timeout(old, t, rand, new, ev);
            } else if exists|d: Seq<u8>, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, t, new, ev) {
                let (d, ev) = choose|d: Seq<u8>, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, t, new, ev);
                lemma_log_reset(old, d, t, new, ev);
            } else if exists|p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, t, new, p, o) {
                let (p, o) = choose|p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, t, new, p, o);
                lemma_undisturbed_transmit(old, t, new, p, o);
            } else {
                lemma_log_still(old, new, t);
            }
        }
        lemma_stood_call(old, new, t);
    }
    reveal(tp_kept);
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

/// From `o` to `n` by steps that no frame decides.
#[verifier::opaque]
pub open spec fn deaf_run(o: LdRun, n: LdRun) -> bool {
    n.grew(o) && forall|i: int| o.steps.len() <= i < n.steps.len() ==> unasked((#[trigger] n.steps[i]).act) && !(n.steps[i].act is Named)
}

proof fn lemma_calm_idle(a: LdRun, m: LdRun, n: LdRun)
    requires
        calm(a, m),
        ld_idle(m, n),
    ensures
        deaf_run(a, n),
{
    quic::api_spec::ld_after::lemma_idle_grew(m, n);
    reveal(calm);
    reveal(ld_idle);
    lemma_grew_trans(a, m, n);
    assert forall|x: int| a.steps.len() <= x < n.steps.len() implies unasked((#[trigger] n.steps[x]).act) && !(n.steps[x].act is Named) by {
        if x < m.steps.len() {
            assert(n.steps.take(m.steps.len() as int)[x] == m.steps[x]);
        } else {
            assert(no_frames(n.steps[x].act));
        }
    }
    reveal(deaf_run);
}

proof fn lemma_seen_short(b: Seq<TlsCall>, seen: nat, k: int)
    requires
        seen <= k <= b.len(),
    ensures
        b.take(k).take(seen as int) == b.take(seen as int),
{
    assert(b.take(k).take(seen as int) =~= b.take(seen as int));
}

/// Loss recovery, of a connection that ended in a call which took the packet of entry `k` alone: it did steps no frame decides, those of the first
/// `f` frames, and steps no frame decides.
#[verifier::opaque]
pub open spec fn took_first(o: SpecConn, n: SpecConn, b: Seq<TlsCall>, k: int, f: int, now: u64, m: LdRun, z: LdRun) -> bool {
    &&& 0 <= f <= b[k]->Got_p.frames.len()
    &&& deaf_run(o.ld, m)
    &&& ld_frames(m, z, of_kind(b[k]->Got_p.kind, b[k]->Got_p.frames.take(f)), now, ack_tp_in(b.take(b[k]->Got_seen as int)))
    &&& ld_idle(z, n.ld)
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
#[verifier::spinoff_prover]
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

/// The steps of the call that took that packet and ended the connection.
#[verifier::spinoff_prover]
pub proof fn lemma_one_heard(old: SpecQuicServer, new: SpecQuicServer, t: u64, k: int) -> (r: (int, LdRun, LdRun))
    requires
        call_at(old, new, t),
        old.h3s.conn.v_phase_spec() is Open,
        !(new.h3s.conn.v_phase_spec() is Open),
        one_got(old.log, new.log, k),
        new.log[k]->Got_seen <= k,
    ensures
        took_first(old.h3s.conn, new.h3s.conn, new.log, k, r.0, clamped(t, old.h3s.conn.now), r.1, r.2),
        new.h3s.conn.hs.peer_tp == old.h3s.conn.hs.peer_tp,
        conn_ld_ok(old.h3s.conn) && conn_ld_ok(new.h3s.conn),
        crate::api_spec::qs_gone::timer_told(old),
{
    lemma_call_led(old, new, t);
    lemma_tp_kept(old, new, t);
    lemma_ended_by(old, new, t);
    let (a, b, i) = (old.h3s.conn.ld, new.h3s.conn.ld, old.log.len());
    let now = clamped(t, old.h3s.conn.now);
    assert(exists|m: LdRun| #[trigger] calm(a, m) && log_cut(m, b, new.log, i, now)) by {
        reveal(ended_by);
    }
    let m = choose|m: LdRun| #[trigger] calm(a, m) && log_cut(m, b, new.log, i, now);
    let r = lemma_cut_one(m, b, new.log, i, k, now);
    lemma_calm_idle(a, m, r.1);
    assert(took_first(old.h3s.conn, new.h3s.conn, new.log, k, r.0, now, r.1, r.2)) by {
        reveal(took_first);
    }
    r
}

} // verus!
