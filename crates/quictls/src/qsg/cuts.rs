//! What one call made loss recovery do when it ended the connection (rans.rs has the calls that left it open): it took the frames of the packets
//! the call entered in the log, in order, the last packet's perhaps not to the end, for that packet may have ended the connection (`log_cut`).
//! Before them came at most steps no frame decides (`calm`), and after them none but spaces given up. So the probe timeout that a closing or
//! draining period is counted by (RFC 9000 §10.2) is the one those packets leave.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use crate::api_spec::qs_late::{app_only, only_app};
use vstd::prelude::*;

use super::rans::*;
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_acts::{is_tls, no_rx};
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_held::{lemma_ext_refl, lemma_ext_trans, log_ext};
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_late::{app_only, late};
use crate::api_spec::qs_ran::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::{born_logged, one_got, rx_logged};
use crate::api_spec::qs_view::*;
use crate::api_spec::qs_tls::{answers, fold_ok, tls_fold};
use tls::api_spec::SpecTls;
use tls::config::SpecCertChain;
use tls::rfc8446_run::{tls_run, SpecTlsFeed};
use crate::glue::TlsCall;
use crate::shut::{call_at, still_call};
use h3::message::SpecResponse;
use quic::api::conn::*;
use quic::aead::SpecKeyPair;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_now_spec, lemma_unfold_v_phase_spec};
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::api_spec::ld_frames::*;
use quic::api_spec::ld_path::*;
use quic::api_spec::ld_run::{clamped, LdRun};
use quic::api_spec::p4d_pipe::*;
use quic::protect::SpecRx;
use quic::api_spec::pipe_step::pipe_mid;
use quic::datagram::{PathId, SpecOutDatagram, SpecPlain};
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::rfc_conn::conn_took_logged;
use quic::route::CidUpdate;
use quic::tp::TransportParams;
use tls::flight::Level;

verus! {

/// If a call at `t`, or a part of it, took the open `a` to `b`, no longer open: loss recovery took the frames of the packets entered in the log
/// between, the last packet's perhaps not to the end.
#[verifier::opaque]
pub open spec fn cut(a: SpecQuicServer, b: SpecQuicServer, t: u64) -> bool {
    a.h3s.conn.v_phase_spec() is Open && !(b.h3s.conn.v_phase_spec() is Open) ==> {
        &&& log_ext(a.log, b.log)
        &&& log_cut(a.h3s.conn.ld, b.h3s.conn.ld, b.log, a.log.len(), clamped(t, a.h3s.conn.now))
    }
}

/// What a call does once the connection has ended: it takes no packet, and loss recovery no step a frame decides.
#[verifier::opaque]
pub open spec fn spent(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    !(a.h3s.conn.v_phase_spec() is Open) ==> {
        &&& !(b.h3s.conn.v_phase_spec() is Open)
        &&& log_ext(a.log, b.log)
        &&& none_got(b.log, a.log.len() as int)
        &&& ld_idle(a.h3s.conn.ld, b.h3s.conn.ld)
    }
}

/// The call at `t` that ended the connection `a`, to `b`.
#[verifier::opaque]
pub open spec fn ended_by(a: SpecQuicServer, b: SpecQuicServer, t: u64) -> bool {
    a.h3s.conn.v_phase_spec() is Open && !(b.h3s.conn.v_phase_spec() is Open) ==> {
        &&& log_ext(a.log, b.log)
        &&& exists|m: LdRun| #[trigger] calm(a.h3s.conn.ld, m) && log_cut(m, b.h3s.conn.ld, b.log, a.log.len(), clamped(t, a.h3s.conn.now))
    }
}

proof fn lemma_ext_take(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        log_ext(a, b),
    ensures
        a.len() <= b.len(),
        b.take(a.len() as int) == a,
{
    reveal(log_ext);
    assert(b.take(a.len() as int) =~= a);
}

/// Two parts of a call.
pub proof fn lemma_cut_trans(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer, t: u64)
    requires
        ran(a, b, t),
        within(a, b, t),
        cut(a, b, t),
        cut(b, c, t),
        spent(b, c),
    ensures
        cut(a, c, t),
{
    reveal(cut);
    if a.h3s.conn.v_phase_spec() is Open && !(c.h3s.conn.v_phase_spec() is Open) {
        assert(log_ext(b.log, c.log)) by {
            reveal(spent);
        }
        lemma_ext_trans(a.log, b.log, c.log);
        lemma_ext_take(a.log, b.log);
        lemma_ext_take(b.log, c.log);
        let now = clamped(t, a.h3s.conn.now);
        if b.h3s.conn.v_phase_spec() is Open {
            assert(clamped(t, b.h3s.conn.now) == now);
            lemma_cut_cat(a.h3s.conn.ld, b.h3s.conn.ld, c.h3s.conn.ld, b.log, c.log, a.log.len(), now);
        } else {
            reveal(spent);
            lemma_cut_tail(a.h3s.conn.ld, b.h3s.conn.ld, c.h3s.conn.ld, b.log, c.log, a.log.len(), now);
        }
    }
}

/// What a call does once the connection has ended, in two parts.
pub proof fn lemma_spent_trans(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer)
    requires
        spent(a, b),
        spent(b, c),
    ensures
        spent(a, c),
{
    reveal(spent);
    if !(a.h3s.conn.v_phase_spec() is Open) {
        lemma_ext_trans(a.log, b.log, c.log);
        lemma_idle_cat(a.h3s.conn.ld, b.h3s.conn.ld, c.h3s.conn.ld);
        lemma_ext_take(b.log, c.log);
        lemma_ext_take(a.log, b.log);
        assert forall|k: int| a.log.len() <= k < c.log.len() implies !((#[trigger] c.log[k]) is Got) by {
            if k < b.log.len() {
                assert(c.log.take(b.log.len() as int)[k] == b.log[k]);
            }
        }
    }
}

proof fn lemma_no_rx_got(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        no_rx(a, b),
    ensures
        log_ext(a, b),
        none_got(b, a.len() as int),
{
    reveal(no_rx);
    assert forall|k: int| a.len() <= k < b.len() implies !((#[trigger] b[k]) is Got) by {
        assert(is_tls(b[k]));
    }
}

/// A step that enters no packet, and no frame decides.
pub proof fn lemma_cut_quiet(a: SpecQuicServer, b: SpecQuicServer, t: u64)
    requires
        no_rx(a.log, b.log),
        ld_idle(a.h3s.conn.ld, b.h3s.conn.ld),
        b.h3s.conn.v_phase_spec() is Open ==> a.h3s.conn.v_phase_spec() is Open,
    ensures
        cut(a, b, t),
        spent(a, b),
{
    lemma_no_rx_got(a.log, b.log);
    reveal(cut);
    reveal(spent);
    let (o, now) = (a.h3s.conn.ld, clamped(t, a.h3s.conn.now));
    lemma_ext_take(a.log, b.log);
    lemma_idle_refl(o);
    lemma_ran_none(o, o, a.log, now);
    lemma_cut_ran(o, o, a.log, a.log.len(), now);
    lemma_cut_tail(o, o, b.h3s.conn.ld, a.log, b.log, a.log.len(), now);
}

/// `v_fed_kept`'s steps: TLS's and the glue's.
pub proof fn lemma_cut_fed(a: SpecQuicServer, b: SpecQuicServer, t: u64)
    requires
        no_rx(a.log, b.log),
        v_fed_kept(b.h3s.conn, a.h3s.conn),
    ensures
        cut(a, b, t),
        spent(a, b),
{
    lemma_shed_idle(a.h3s.conn.ld, b.h3s.conn.ld);
    lemma_cut_quiet(a, b, t);
}

/// `settle`, after AEAD_LIMIT_REACHED's check.
pub proof fn lemma_cut_settle(s: SpecQuicServer, c: SpecQuicServer, m: SpecQuicServer, n: SpecQuicServer, now: u64, t: u64, ev: Seq<AppEvent>)
    requires
        qs_aead_close(s, c, now),
        m == (SpecQuicServer { stash: m.stash, ..c }),
        qs_ensures_settle(m, n, Seq::empty(), ev),
    ensures
        cut(s, n, t),
        spent(s, n),
{
    reveal(h3s_step_pump);
    crate::api_spec::qs_acts::lemma_no_rx_refl(s.log);
    lemma_idle_refl(s.h3s.conn.ld);
    assert(n.h3s.conn.ld == c.h3s.conn.ld);
    assert(c.h3s.conn.ld == s.h3s.conn.ld);
    lemma_cut_quiet(s, n, t);
}

/// The pipeline's pass of a datagram, which has moved the clock if it ended the connection.
proof fn lemma_cut_pass(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, t: u64)
    requires
        rx_logged(a, b, d),
        b.h3s.conn == a.h3s.conn || b.h3s.conn.now == clamped(t, a.h3s.conn.now),
    ensures
        cut(a, b, t),
{
    super::logrx::lemma_rx_ext(a, b, d);
    reveal(cut);
    if a.h3s.conn.v_phase_spec() is Open && !(b.h3s.conn.v_phase_spec() is Open) {
        lemma_unfold_v_now_spec(b.h3s.conn);
        reveal(rx_logged);
        reveal(conn_cut);
    }
}

/// A datagram on a connection that has ended: loss recovery hears nothing of it.
proof fn lemma_heard_spent(a: SpecConn, b: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>)
    requires
        conn_step_on_datagram(a, b, path, len, ps, e, now, rand),
        !(a.v_phase_spec() is Open),
    ensures
        ld_idle(a.ld, b.ld),
{
    let took = choose|took: Seq<bool>| took.len() == ps.len() && #[trigger] b.v_dgram_in(a, ps, took, e) && (b.v_phase_spec() is Open ==> b.v_dgram_took(
        a,
        path,
        ps,
        took,
    )) && conn_took_logged(a, b, path, len, now, ps, e, took);
    assert(forall|i: int| 0 <= i < took.len() ==> !#[trigger] took[i]) by {
        reveal(conn_took_logged);
        reveal(quic::conn::conn_marked);
    }
    assert(kinds_upto(a.ld, b.ld, ps, took, b.now, b.v_peer_ack_tp_spec())) by {
        reveal(conn_took_logged);
    }
    lemma_kinds_still(a.ld, b.ld, ps, took, b.now, b.v_peer_ack_tp_spec());
}

/// A refeed.
proof fn lemma_cut_refeed(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_refeed_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        rx_logged(a, b, d),
    ensures
        cut(a, b, now),
        spent(a, b),
{
    let (c0, c1) = (a.h3s.conn, b.h3s.conn);
    crate::shut::lemma_refeed_clock(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh);
    assert(c1 == c0 || c1.now == clamped(now, c0.now)) by {
        reveal(h3s_step_refeed_kp);
        lemma_unfold_v_now_spec(c0);
        lemma_unfold_v_now_spec(c1);
    }
    lemma_cut_pass(a, b, d, now);
    reveal(spent);
    if !(c0.v_phase_spec() is Open) {
        assert(b.log == a.log && !(c1.v_phase_spec() is Open)) by {
            reveal(rx_logged);
        }
        lemma_ext_refl(a.log);
        assert(ld_idle(c0.ld, c1.ld)) by {
            reveal(h3s_step_refeed_kp);
            let rx = rx_of_kp(c0, seq![None, None, a.keys[2]], a.kp, a.failed_lh, qs_nn(a), d, now).0;
            if c1 == c0 {
                lemma_idle_refl(c0.ld);
            } else {
                lemma_heard_spent(c0, c1, path, 0, rx.packets, rx.error, now, rand);
            }
        }
    }
}

/// The datagram's first pass.
proof fn lemma_cut_first(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_receive_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        rx_logged(a, b, d),
    ensures
        cut(a, b, now),
{
    crate::shut::lemma_shut_pipe(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh);
    lemma_cut_pass(a, b, d, now);
}

/// A refeed and the feed after it.
proof fn lemma_cut_again(s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, max: nat)
    requires
        h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh),
        rx_logged(s2, s2b, d),
        s2b.h3s.conn == s2.h3s.conn ==> s2b.log == s2.log || s2.h3s.conn.now >= now,
        exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, max, ok, w, wb),
        qs_kp_glue(s2b, s3),
    ensures
        cut(s2, s3, now),
        spent(s2, s3),
{
    lemma_ran_refeed(s2, s2b, d, path, now, r.refeed);
    lemma_cut_refeed(s2, s2b, d, path, now, r.refeed);
    lemma_cut_fed(s2b, s3, now);
    lemma_cut_trans(s2, s2b, s3, now);
    lemma_spent_trans(s2, s2b, s3);
}

/// A part of a call, from `a` to `b`: whether it left the connection open or ended it.
#[verifier::opaque]
pub open spec fn part(a: SpecQuicServer, b: SpecQuicServer, t: u64) -> bool {
    ran(a, b, t) && within(a, b, t) && cut(a, b, t)
}

proof fn lemma_part_trans(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer, t: u64)
    requires
        part(a, b, t),
        part(b, c, t),
        spent(b, c),
    ensures
        part(a, c, t),
{
    reveal(part);
    lemma_ran_trans(a, b, c, t);
    lemma_cut_trans(a, b, c, t);
}

/// `receive`'s pipeline.
proof fn lemma_part_first(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        part(old, s1, now),
{
    lemma_ran_first(old, s1, d, path, now, r.conn);
    lemma_cut_first(old, s1, d, path, now, r.conn);
    reveal(part);
}

/// Its feed.
proof fn lemma_part_fed(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        part(s1, s2, now),
        spent(s1, s2),
{
    lemma_ran_fed(s1, s2, now);
    lemma_cut_fed(s1, s2, now);
    reveal(part);
}

/// Its refeed under the 1-RTT keys that the feed gave.
#[verifier::spinoff_prover]
proof fn lemma_part_again(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        part(old, s2, now),
    ensures
        part(old, s3, now),
{
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        assert(s2b.h3s.conn == s2.h3s.conn ==> s2b.log == s2.log || s2.h3s.conn.now >= now) by {
            lemma_receive_late(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        }
        lemma_cut_again(s2, s2b, s3, d, path, now, r, feed_max(d));
        if s2.h3s.conn.v_phase_spec() is Open {
            lemma_ran_again(s2, s2b, s3, d, path, now, r, feed_max(d));
        } else {
            lemma_ran_ended(s2, s2b, s3, d, path, now, r, feed_max(d));
        }
        assert(part(s2, s3, now)) by {
            reveal(part);
        }
        lemma_part_trans(old, s2, s3, now);
    }
}

/// The clock is at the call's time by then, if anything was refed.
proof fn lemma_receive_late(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) ==> (s2b.h3s.conn == s2.h3s.conn ==> s2b.log == s2.log
            || s2.h3s.conn.now >= now),
{
    if s2.h3s.conn.v_phase_spec() is Open {
        lemma_ran_first(old, s1, d, path, now, r.conn);
    } else if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        reveal(rx_logged);
    }
}

/// `receive`'s steps before its pump, if they left the connection open: loss recovery took all the frames of the packets entered.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_ran_rx(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        ran(old, s3, now),
{
    lemma_part_first(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_part_fed(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_part_trans(old, s1, s2, now);
    lemma_part_again(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    reveal(part);
}

/// `receive`.
proof fn lemma_cut_mid(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        cut(old, new, now),
{
    lemma_part_first(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_part_fed(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_part_trans(old, s1, s2, now);
    lemma_part_again(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_cut_settle(s3, s3c, SpecQuicServer { stash: new.stash, ..s3c }, new, now, now, ev);
    reveal(part);
    lemma_cut_trans(old, s3, new, now);
}

/// The stash's refeed in a pump.
#[verifier::spinoff_prover]
proof fn lemma_cut_stash(v2: SpecQuicServer, v3: SpecQuicServer, v4: SpecQuicServer, now: u64, r: SpecRand, ev: Seq<AppEvent>)
    requires
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
    ensures
        cut(v2, v4, now),
        spent(v2, v4),
{
    reveal(pump_refeed);
    if v3 == (SpecQuicServer { stash: v3.stash, ..v2 }) {
        reveal(h3s_step_pump);
        crate::api_spec::qs_acts::lemma_no_rx_refl(v2.log);
        lemma_idle_refl(v2.h3s.conn.ld);
        lemma_cut_quiet(v2, v4, now);
    } else {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        lemma_cut_again(v2, s2b, s3, d, p, now, r, d.len());
        lemma_ran_again(v2, s2b, s3, d, p, now, r, d.len());
        lemma_cut_settle(s3, v3, v3, v4, now, now, ev);
        lemma_cut_trans(v2, s3, v4, now);
        lemma_spent_trans(v2, s3, v4);
    }
}

proof fn lemma_ended_from(a: SpecQuicServer, m: SpecQuicServer, b: SpecQuicServer, t: u64)
    requires
        m.log == a.log,
        a.h3s.conn.v_phase_spec() is Open ==> m.h3s.conn.v_phase_spec() is Open && calm(a.h3s.conn.ld, m.h3s.conn.ld),
        clamped(t, m.h3s.conn.now) == clamped(t, a.h3s.conn.now),
        cut(m, b, t),
    ensures
        ended_by(a, b, t),
{
    reveal(cut);
    reveal(ended_by);
}

/// A call that enters no packet: whatever it did of loss recovery, no frame decided.
proof fn lemma_ended_calm(a: SpecQuicServer, b: SpecQuicServer, t: u64)
    requires
        b.log == a.log,
        a.h3s.conn.v_phase_spec() is Open ==> calm(a.h3s.conn.ld, b.h3s.conn.ld),
    ensures
        ended_by(a, b, t),
{
    let n = b.h3s.conn.ld;
    lemma_ext_refl(a.log);
    lemma_idle_refl(n);
    lemma_ran_none(n, n, a.log, clamped(t, a.h3s.conn.now));
    lemma_cut_ran(n, n, a.log, a.log.len(), clamped(t, a.h3s.conn.now));
    reveal(ended_by);
}

proof fn lemma_ended_same(a: SpecQuicServer, b: SpecQuicServer, t: u64)
    requires
        b.log == a.log,
        b.h3s.conn.ld == a.h3s.conn.ld,
    ensures
        ended_by(a, b, t),
{
    lemma_calm_refl(a.h3s.conn.ld);
    lemma_ended_calm(a, b, t);
}

/// `receive`: no step comes before the packets' own.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_cut_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        cut(old, new, now),
{
    assert(exists|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c)) by {
        reveal(receive_step);
    }
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_cut_mid(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
}

proof fn lemma_ended_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        ended_by(old, new, now),
{
    lemma_cut_receive(old, d, path, now, r, new, ev);
    lemma_calm_refl(old.h3s.conn.ld);
    lemma_ended_from(old, old, new, now);
}

#[verifier::spinoff_prover]
proof fn lemma_ended_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
    ensures
        ended_by(old, new, now),
{
    if old.h3s.conn.v_phase_spec() is Open {
        reveal(pump_step);
        let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer| #[trigger]
            pump_mid(old, now, r, new, ev, v1, v2, v3);
        assert(v_fed_kept(v2.h3s.conn, v1.h3s.conn)) by {
            reveal(pump_feed);
            super::inv::lemma_kept_refl(v1.h3s.conn);
        }
        lemma_ran_fed(v1, v2, now);
        lemma_cut_fed(v1, v2, now);
        lemma_cut_stash(v2, v3, new, now, r, ev);
        lemma_cut_trans(v1, v2, new, now);
        let (o, m) = (old.h3s.conn, v1.h3s.conn);
        assert(calm(o.ld, m.ld)) by {
            reveal(quic::conn::conn_ld_pumped);
            lemma_calm_refl(o.ld);
            if m.ld != o.ld {
                lemma_calm_pumped(o.ld, m.ld, o.v_peer_mad_spec());
            }
        }
        lemma_ended_from(old, v1, new, now);
    } else {
        reveal(ended_by);
    }
}

/// TLS's entries before and after those of a refeed leave it the only one that takes a packet.
proof fn lemma_one_got_between(a: Seq<TlsCall>, b: Seq<TlsCall>, c: Seq<TlsCall>, d: Seq<TlsCall>)
    requires
        no_rx(a, b),
        log_ext(b, c),
        one_got(b, c),
        no_rx(c, d),
    ensures
        one_got(a, d),
{
    reveal(no_rx);
    reveal(log_ext);
    reveal(one_got);
    assert forall|k: int, i: int| a.len() <= k < i < d.len() && (#[trigger] d[i]) is Got implies !((#[trigger] d[k]) is Got || d[k] is Bad) by {
        assert(i < c.len()) by {
            if i >= c.len() {
                assert(is_tls(d[i]));
            }
        }
        assert(log_ext(c, d));
        assert(c[i] == c[i] && c[k] == c[k]);
        assert(d[i] == c[i] && d[k] == c[k]);
        assert(i >= b.len()) by {
            if i < b.len() {
                assert(b[i] == b[i] && c[i] == b[i]);
                assert(is_tls(b[i]));
            }
        }
        if k < b.len() {
            assert(b[k] == b[k] && c[k] == b[k]);
            assert(is_tls(b[k]));
        }
    }
}

/// So a pump takes one packet at most: the stashed datagram's (RFC 9000 §12.2).
pub proof fn lemma_pump_one_got(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
        old.h3s.conn.v_phase_spec() is Open,
    ensures
        one_got(old.log, new.log),
        log_ext(old.log, new.log),
        forall|i: int| old.log.len() <= i < new.log.len() && (#[trigger] new.log[i]) is Got ==> app_only(new.log[i]),
{
    reveal(pump_step);
    reveal(late);
    assert(log_ext(old.log, new.log)) by {
        reveal(crate::api_spec::qs_heard::log_by);
    }
    crate::api_spec::qs_acts::lemma_no_rx_refl(old.log);
    let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer| #[trigger]
        pump_mid(old, now, r, new, ev, v1, v2, v3);
    assert(no_rx(old.log, v2.log)) by {
        reveal(pump_feed);
    }
    crate::api_spec::qs_acts::lemma_no_rx_refl(v2.log);
    assert(no_rx(v3.log, new.log));
    reveal(pump_refeed);
    if v3 == (SpecQuicServer { stash: v3.stash, ..v2 }) {
        assert(one_got(v2.log, v2.log)) by {
            reveal(one_got);
        }
        lemma_one_got_between(old.log, v2.log, v2.log, new.log);
    } else {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        super::logrx::lemma_rx_ext(v2, s2b, d);
        assert(no_rx(s2b.log, new.log)) by {
            assert(no_rx(s2b.log, s3.log));
            crate::api_spec::qs_acts::lemma_no_rx_trans(s2b.log, s3.log, new.log);
        }
        lemma_one_got_between(old.log, v2.log, s2b.log, new.log);
    }
}

proof fn lemma_ended_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        ended_by(old, new, now),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand) && h3s_conn_only(old.h3s, m)
        && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
    if old.h3s.conn.v_phase_spec() is Open {
        lemma_calm_timed(old.h3s.conn.ld, m.conn.ld, m.conn.v_ld_env(), m.conn.v_now_spec());
    }
    lemma_ended_calm(old, new, now);
}

/// `transmit`: a close for the AEAD's limit takes no step, and a poll's steps no frame decides.
#[verifier::spinoff_prover]
proof fn lemma_ended_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        ended_by(old, new, now),
{
    super::acked::lemma_tx_mid(old, now, new, p, out);
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, out);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    lemma_calm_sent(m.h3s.conn.ld, new.h3s.conn.ld, m.h3s.conn.v_peer_mad_spec(), p is None);
    lemma_ended_calm(old, new, now);
}

proof fn lemma_ended_reset(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, tail, now, new, ev),
    ensures
        ended_by(old, new, now),
{
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
    lemma_ended_same(old, new, now);
}

/// The application's calls, and the shell's own: they end an open connection by a close alone, if at all.
proof fn lemma_ended_app(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    requires
        qs_end_step(old, new, t) || still_call(old, new),
    ensures
        ended_by(old, new, t),
{
    if qs_end_step(old, new, t) {
        lemma_ended_same(old, new, t);
    } else {
        crate::shut::lemma_still_open(old, new);
        reveal(ended_by);
    }
}

/// A datagram's call that ended the connection: its history went on from the connection's own by the log's new entries, the last packet's
/// perhaps not to the end, with no step between.
pub proof fn lemma_receive_cut(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        old.h3s.conn.v_phase_spec() is Open,
        !(new.h3s.conn.v_phase_spec() is Open),
    ensures
        log_ext(old.log, new.log),
        log_cut(old.h3s.conn.ld, new.h3s.conn.ld, new.log, old.log.len(), clamped(now, old.h3s.conn.now)),
        quic::conn::conn_ld_ok(new.h3s.conn),
{
    lemma_cut_receive(old, d, path, now, r, new, ev);
    reveal(cut);
    assert(crate::shut::call_at(old, new, now));
    super::unheard::lemma_call_led(old, new, now);
}

/// A call that ends a connection leaves it a history of loss recovery that RFC 9002 allows.
pub proof fn lemma_call_ld_ok(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    requires
        crate::shut::call_at(old, new, t),
        old.h3s.conn.v_phase_spec() is Open,
        !(new.h3s.conn.v_phase_spec() is Open),
    ensures
        quic::conn::conn_ld_ok(old.h3s.conn),
        quic::conn::conn_ld_ok(new.h3s.conn),
{
    super::unheard::lemma_call_led(old, new, t);
}

/// Every call that ends a connection.
pub proof fn lemma_ended_by(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    requires
        call_at(old, new, t),
    ensures
        ended_by(old, new, t),
{
    if exists|d: Seq<u8>, path: PathId, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(old, d, path, t, r, new, ev) {
        let (d, path, r, ev) = choose|d: Seq<u8>, path: PathId, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, t, r, new, ev);
        lemma_ended_receive(old, d, path, t, r, new, ev);
    } else if exists|rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, t, rand, new, ev) {
        let (rand, ev) = choose|rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, t, rand, new, ev);
        lemma_ended_timeout(old, t, rand, new, ev);
    } else if exists|r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, t, r, new, ev, p) {
        let (r, ev, p) = choose|r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, t, r, new, ev, p);
        lemma_ended_pump(old, t, r, new, ev, p);
    } else if exists|d: Seq<u8>, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, t, new, ev) {
        let (d, ev) = choose|d: Seq<u8>, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, t, new, ev);
        lemma_ended_reset(old, d, t, new, ev);
    } else if exists|p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, t, new, p, o) {
        let (p, o) = choose|p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, t, new, p, o);
        lemma_ended_transmit(old, t, new, p, o);
    } else {
        lemma_ended_app(old, new, t);
    }
}

// =====================================================================================================================
// A call in which TLS failed
// =====================================================================================================================

/// From `z` on no packet was entered in the log, and loss recovery took no step that a frame decides.
#[verifier::opaque]
pub open spec fn tail_of(z: SpecQuicServer, q: SpecQuicServer) -> bool {
    &&& log_ext(z.log, q.log)
    &&& none_got(q.log, z.log.len() as int)
    &&& ld_idle(z.h3s.conn.ld, q.h3s.conn.ld)
}

proof fn lemma_tail_refl(a: SpecQuicServer)
    ensures
        tail_of(a, a),
{
    reveal(tail_of);
    lemma_ext_refl(a.log);
    lemma_idle_refl(a.h3s.conn.ld);
}

proof fn lemma_tail_trans(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer)
    requires
        tail_of(a, b),
        tail_of(b, c),
    ensures
        tail_of(a, c),
{
    reveal(tail_of);
    lemma_ext_trans(a.log, b.log, c.log);
    lemma_idle_cat(a.h3s.conn.ld, b.h3s.conn.ld, c.h3s.conn.ld);
    lemma_ext_take(a.log, b.log);
    lemma_ext_take(b.log, c.log);
    assert forall|k: int| a.log.len() <= k < c.log.len() implies !((#[trigger] c.log[k]) is Got) by {
        if k < b.log.len() {
            assert(c.log.take(b.log.len() as int)[k] == b.log[k]);
        }
    }
}

/// TLS's steps and the glue's.
proof fn lemma_tail_fed(a: SpecQuicServer, b: SpecQuicServer)
    requires
        no_rx(a.log, b.log),
        v_fed_kept(b.h3s.conn, a.h3s.conn),
    ensures
        tail_of(a, b),
{
    reveal(tail_of);
    lemma_no_rx_got(a.log, b.log);
    lemma_shed_idle(a.h3s.conn.ld, b.h3s.conn.ld);
}

proof fn lemma_tail_settle(s: SpecQuicServer, c: SpecQuicServer, m: SpecQuicServer, n: SpecQuicServer, now: u64, ev: Seq<AppEvent>)
    requires
        qs_aead_close(s, c, now),
        m == (SpecQuicServer { stash: m.stash, ..c }),
        qs_ensures_settle(m, n, Seq::empty(), ev),
    ensures
        tail_of(s, n),
        n.log == s.log,
{
    reveal(tail_of);
    reveal(h3s_step_pump);
    lemma_idle_refl(s.h3s.conn.ld);
    assert(n.h3s.conn.ld == c.h3s.conn.ld);
    assert(c.h3s.conn.ld == s.h3s.conn.ld);
    lemma_ext_refl(s.log);
}

/// A refeed of a connection that has ended, and the feed after it: nothing logged.
proof fn lemma_tail_shut(s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, max: nat)
    requires
        !(s2.h3s.conn.v_phase_spec() is Open),
        h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh),
        rx_logged(s2, s2b, d),
        exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, max, ok, w, wb),
        crate::api_spec::tls_broke::tls_told(s2b, s3),
        qs_kp_glue(s2b, s3),
    ensures
        tail_of(s2, s3),
        s3.log == s2.log,
{
    reveal(tail_of);
    lemma_cut_refeed(s2, s2b, d, path, now, r.refeed);
    assert(s2b.log == s2.log && !(s2b.h3s.conn.v_phase_spec() is Open)) by {
        reveal(spent);
        reveal(rx_logged);
    }
    assert(s3.log == s2b.log) by {
        reveal(crate::api_spec::tls_broke::tls_told);
    }
    let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
        qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, max, ok, w, wb);
    lemma_cut_fed(s2b, s3, now);
    reveal(spent);
    lemma_idle_cat(s2.h3s.conn.ld, s2b.h3s.conn.ld, s3.h3s.conn.ld);
    lemma_ext_refl(s2.log);
}

/// TLS's steps keep its configuration and our parameters.
proof fn lemma_fed_keeps(o: SpecTls, fs: Seq<SpecTlsFeed>)
    ensures
        tls_run(o, fs).cfg == o.cfg && tls_run(o, fs).tp == o.tp,
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_fed_keeps(o, fs.drop_last());
    }
}

/// Entries of which none is fed to TLS do not move it.
proof fn lemma_unfed_fold(o: SpecQuicServer, b: Seq<TlsCall>)
    requires
        fold_ok(o.log, o.tls),
        log_ext(o.log, b),
        forall|k: int| o.log.len() <= k < b.len() ==> !((#[trigger] b[k]) is Fed),
    ensures
        fold_ok(b, o.tls),
    decreases b.len(),
{
    hide(tls::server::spec_on_crypto);
    lemma_ext_take(o.log, b);
    if b.len() == o.log.len() {
        assert(b =~= o.log);
    } else {
        let c = b.drop_last();
        assert(log_ext(o.log, c)) by {
            reveal(log_ext);
            assert(c.take(o.log.len() as int) =~= o.log);
        }
        assert forall|k: int| o.log.len() <= k < c.len() implies !((#[trigger] c[k]) is Fed) by {
            assert(c[k] == b[k]);
        }
        lemma_unfed_fold(o, c);
        assert(b.last() == b[b.len() - 1]);
        assert(!(b.last() is Fed));
        assert(tls_fold(o.tls.cfg, o.tls.tp, b) == tls_fold(o.tls.cfg, o.tls.tp, c));
        assert(answers(b) =~= answers(c));
    }
}

/// A datagram's first pass calls TLS not once.
proof fn lemma_first_got(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>)
    requires
        rx_logged(a, b, d),
    ensures
        log_ext(a.log, b.log),
        forall|k: int| a.log.len() <= k < b.log.len() ==> !((#[trigger] b.log[k]) is Fed),
{
    super::logrx::lemma_rx_ext(a, b, d);
    reveal(crate::api_spec::qs_taken::rx_ext);
}

/// Where TLS is not where it was, loss recovery took every packet entered in the log, to its last frame: a packet that ends the connection
/// leaves TLS unread (RFC 9000 §10.2).
pub open spec fn ran_full(a: SpecQuicServer, b: SpecQuicServer, m: LdRun, t: u64) -> bool {
    &&& log_ext(a.log, b.log)
    &&& log_ran(m, b.h3s.conn.ld, b.log, a.log.len(), clamped(t, a.h3s.conn.now))
}

/// Loss recovery had taken them in `z`, and nothing more since.
proof fn lemma_full_at(a: SpecQuicServer, z: SpecQuicServer, b: SpecQuicServer, m: LdRun, t: u64)
    requires
        ran_full(a, z, m, t),
        tail_of(z, b),
    ensures
        ran_full(a, b, m, t),
{
    reveal(tail_of);
    let now = clamped(t, a.h3s.conn.now);
    lemma_ext_trans(a.log, z.log, b.log);
    lemma_ext_take(a.log, z.log);
    lemma_ext_take(z.log, b.log);
    lemma_ran_gotless(m, z.h3s.conn.ld, z.log, b.log, a.log.len(), now);
    lemma_idle_refl(m);
    lemma_ran_idle(m, m, z.h3s.conn.ld, b.h3s.conn.ld, b.log, a.log.len(), now);
}

/// From `a` to `b` TLS failed, by the calls the two logs hold.
#[verifier::opaque]
pub open spec fn failed_in(cs: Seq<SpecCertChain>, tp: Seq<u8>, a: SpecQuicServer, b: SpecQuicServer) -> bool {
    &&& fold_ok(a.log, a.tls)
    &&& a.tls.cfg == cs && a.tls.tp == tp
    &&& tls_fold(cs, tp, a.log).2 is None
    &&& tls_fold(cs, tp, b.log).2 is Some
}

/// A call in which TLS failed did not log what it had logged while TLS had not.
proof fn lemma_failed_moved(cs: Seq<SpecCertChain>, tp: Seq<u8>, a: SpecQuicServer, b: SpecQuicServer, l: Seq<TlsCall>)
    requires
        failed_in(cs, tp, a, b),
        tls_fold(cs, tp, l).2 is None,
    ensures
        b.log != l,
{
    reveal(failed_in);
}

/// Where the log holds nothing TLS was fed since `a`, it did not fail.
proof fn lemma_not_in(cs: Seq<SpecCertChain>, tp: Seq<u8>, a: SpecQuicServer, b: Seq<TlsCall>)
    requires
        fold_ok(a.log, a.tls),
        a.tls.cfg == cs && a.tls.tp == tp,
        tls_fold(cs, tp, a.log).2 is None,
        log_ext(a.log, b),
        forall|k: int| a.log.len() <= k < b.len() ==> !((#[trigger] b[k]) is Fed),
    ensures
        tls_fold(cs, tp, b).2 is None,
        fold_ok(b, a.tls),
{
    hide(tls::server::spec_on_crypto);
    lemma_unfed_fold(a, b);
}

/// TLS's step that leaves the connection open has not failed.
proof fn lemma_stepped_open(cs: Seq<SpecCertChain>, tp: Seq<u8>, s1: SpecQuicServer, s2: SpecQuicServer, now: u64, r: SpecRand, max: nat)
    requires
        qs_ensures_tls_step(s1, s2, now, r, max),
        s2.h3s.conn.v_phase_spec() is Open,
        fold_ok(s1.log, s1.tls),
        s1.tls.cfg == cs && s1.tls.tp == tp,
        tls_fold(cs, tp, s1.log).2 is None,
    ensures
        fold_ok(s2.log, s2.tls),
        s2.tls.cfg == cs && s2.tls.tp == tp,
        tls_fold(cs, tp, s2.log).2 is None,
{
    hide(tls::server::spec_on_crypto);
    reveal(tls::rfc8446_run::tls_fed_by);
    let fs = choose|fs: Seq<SpecTlsFeed>| #[trigger] tls_run(s1.tls, fs) == s2.tls && forall|i: int|
        0 <= i < fs.len() ==> (#[trigger] fs[i]).rand == r.tls;
    lemma_fed_keeps(s1.tls, fs);
    assert(open_told(s1, s2));
}

/// `receive`'s middle, up to the refeed: the pipeline's pass and TLS's step.
#[verifier::spinoff_prover]
proof fn lemma_full_head(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        rx_logged(old, s1, d),
        s1.tls == old.tls,
        part(old, s1, now),
        spent(s1, s2),
        qs_ensures_tls_step(s1, s2, now, r, feed_max(d)),
        qs_kp_glue(s1, s2),
        crate::api_spec::tls_broke::tls_told(s1, s2),
        tail_of(s3, new),
        new.log == s3.log,
        !(!old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)) ==> s3 == s2,
{
    lemma_part_first(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_part_fed(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    let m = SpecQuicServer { stash: new.stash, ..s3c };
    lemma_tail_settle(s3, s3c, m, new, now, ev);
}

/// ... and the refeed's facts, if TLS completed on this datagram.
#[verifier::spinoff_prover]
proof fn lemma_full_refed(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt),
    ensures
        refed_as(d, path, now, r, s2, s2b, s3),
{
    hide(qs_ensures_feed);
    reveal(refed_as);
    lemma_receive_late(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
}

/// What the refeed did, if TLS completed on this datagram.
#[verifier::opaque]
pub open spec fn refed_as(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer) -> bool {
    &&& h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh)
    &&& rx_logged(s2, s2b, d)
    &&& only_app(s2.log, s2b.log)
    &&& s2b.tls == s2.tls
    &&& s2b.h3s.conn == s2.h3s.conn ==> s2b.log == s2.log || s2.h3s.conn.now >= now
    &&& exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
        qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, feed_max(d), ok, w, wb)
    &&& qs_kp_glue(s2b, s3)
    &&& crate::api_spec::tls_broke::tls_told(s2b, s3)
}

/// ... where TLS's step left the connection ended.
#[verifier::spinoff_prover]
proof fn lemma_full_ended(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, cs: Seq<SpecCertChain>, tp: Seq<u8>, again: bool)
    requires
        failed_in(cs, tp, old, new),
        tls_fold(cs, tp, s1.log).2 is None,
        part(old, s1, now),
        tail_of(s1, s2),
        crate::api_spec::tls_broke::tls_told(s1, s2),
        !(s2.h3s.conn.v_phase_spec() is Open),
        again ==> refed_as(d, path, now, r, s2, s2b, s3),
        !again ==> s3 == s2,
        tail_of(s3, new),
        new.log == s3.log,
    ensures
        ran_full(old, new, old.h3s.conn.ld, now),
{
    hide(qs_ensures_feed);
    if again {
        reveal(refed_as);
        lemma_tail_shut(s2, s2b, s3, d, path, now, r, feed_max(d));
    } else {
        lemma_tail_refl(s2);
    }
    if !(s1.h3s.conn.v_phase_spec() is Open) {
        lemma_shut_first(s1, s2);
        assert(s3.log == s2.log);
    }
    lemma_full_shut(old, now, new, s1, s2, s3, cs, tp);
}

/// ... and where it left it open.
#[verifier::spinoff_prover]
proof fn lemma_full_open(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, cs: Seq<SpecCertChain>, tp: Seq<u8>, again: bool)
    requires
        failed_in(cs, tp, old, new),
        fold_ok(s1.log, s1.tls),
        s1.tls.cfg == cs && s1.tls.tp == tp,
        tls_fold(cs, tp, s1.log).2 is None,
        part(old, s1, now),
        spent(s1, s2),
        qs_ensures_tls_step(s1, s2, now, r, feed_max(d)),
        qs_kp_glue(s1, s2),
        s2.h3s.conn.v_phase_spec() is Open,
        again ==> refed_as(d, path, now, r, s2, s2b, s3),
        !again ==> s3 == s2,
        tail_of(s3, new),
        new.log == s3.log,
    ensures
        ran_full(old, new, old.h3s.conn.ld, now),
{
    hide(tls::server::spec_on_crypto);
    hide(qs_ensures_tls_step);
    hide(qs_ensures_feed);
    lemma_part_shut(s1, s2, now, r, feed_max(d));
    lemma_stepped_open(cs, tp, s1, s2, now, r, feed_max(d));
    if again {
        lemma_part_open(old, s1, now);
        lemma_full_again(old, d, path, now, r, new, s1, s2, s2b, s3, cs, tp);
    } else {
        assert(new.log == s2.log);
        lemma_failed_moved(cs, tp, old, new, s2.log);
    }
}

/// `receive`: a call in which TLS failed took every packet it entered to its last frame.
#[verifier::spinoff_prover]
proof fn lemma_full_mid(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer, cs: Seq<SpecCertChain>, tp: Seq<u8>)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        old.h3s.conn.v_phase_spec() is Open,
        failed_in(cs, tp, old, new),
    ensures
        ran_full(old, new, old.h3s.conn.ld, now),
{
    hide(receive_mid_kp);
    hide(qs_ensures_tls_step);
    hide(qs_ensures_feed);
    lemma_full_head(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_full_first(old, d, new, s1, cs, tp);
    let again = !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt);
    if again {
        lemma_full_refed(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    }
    lemma_stepped_tail(s1, s2, now, r, feed_max(d));
    if !(s2.h3s.conn.v_phase_spec() is Open) {
        lemma_full_ended(old, d, path, now, r, new, s1, s2, s2b, s3, cs, tp, again);
    } else {
        lemma_full_open(old, d, path, now, r, new, s1, s2, s2b, s3, cs, tp, again);
    }
}

proof fn lemma_full_first(old: SpecQuicServer, d: Seq<u8>, new: SpecQuicServer, s1: SpecQuicServer, cs: Seq<SpecCertChain>, tp: Seq<u8>)
    requires
        failed_in(cs, tp, old, new),
        rx_logged(old, s1, d),
        s1.tls == old.tls,
    ensures
        fold_ok(s1.log, s1.tls),
        s1.tls.cfg == cs && s1.tls.tp == tp,
        tls_fold(cs, tp, s1.log).2 is None,
{
    reveal(failed_in);
    lemma_first_got(old, s1, d);
    lemma_not_in(cs, tp, old, s1.log);
}

/// The refeed's packets are run as the first pass's were.
#[verifier::spinoff_prover]
proof fn lemma_again_ran(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer)
    requires
        ran(old, s1, now),
        within(old, s1, now),
        qs_ensures_tls_step(s1, s2, now, r, feed_max(d)),
        qs_kp_glue(s1, s2),
        s2.h3s.conn.v_phase_spec() is Open,
        h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh),
        rx_logged(s2, s2b, d),
        s2b.tls == s2.tls,
        s2b.h3s.conn == s2.h3s.conn ==> s2b.log == s2.log || s2.h3s.conn.now >= now,
        s2b.h3s.conn.v_phase_spec() is Open,
    ensures
        ran_full(old, s2b, old.h3s.conn.ld, now),
{
    hide(qs_ensures_tls_step);
    lemma_step_ran(s1, s2, now, r, feed_max(d));
    lemma_ran_trans(old, s1, s2, now);
    lemma_ran_refeed(s2, s2b, d, path, now, r.refeed);
    lemma_ran_trans(old, s2, s2b, now);
}

proof fn lemma_part_open(a: SpecQuicServer, b: SpecQuicServer, t: u64)
    requires
        part(a, b, t),
    ensures
        ran(a, b, t),
        within(a, b, t),
{
    reveal(part);
}

/// ... where TLS's step left the connection ended.
#[verifier::spinoff_prover]
proof fn lemma_full_shut(old: SpecQuicServer, now: u64, new: SpecQuicServer,
    s1: SpecQuicServer, s2: SpecQuicServer, s3: SpecQuicServer, cs: Seq<SpecCertChain>, tp: Seq<u8>)
    requires
        failed_in(cs, tp, old, new),
        tls_fold(cs, tp, s1.log).2 is None,
        part(old, s1, now),
        tail_of(s1, s2),
        tail_of(s2, s3),
        tail_of(s3, new),
        crate::api_spec::tls_broke::tls_told(s1, s2),
        new.log == s3.log,
        !(s1.h3s.conn.v_phase_spec() is Open) ==> s3.log == s2.log,
    ensures
        ran_full(old, new, old.h3s.conn.ld, now),
{
    lemma_tail_trans(s2, s3, new);
    lemma_tail_trans(s1, s2, new);
    if !(s1.h3s.conn.v_phase_spec() is Open) {
        lemma_shut_first(s1, s2);
        lemma_failed_moved(cs, tp, old, new, s1.log);
        assert(false);
    } else {
        lemma_shut_after(old, s1, new, now);
    }
}

/// TLS's step: a tail.
proof fn lemma_stepped_tail(s1: SpecQuicServer, s2: SpecQuicServer, now: u64, r: SpecRand, max: nat)
    requires
        qs_ensures_tls_step(s1, s2, now, r, max),
        qs_kp_glue(s1, s2),
    ensures
        tail_of(s1, s2),
{
    lemma_tail_fed(s1, s2);
}

proof fn lemma_part_shut(s1: SpecQuicServer, s2: SpecQuicServer, now: u64, r: SpecRand, max: nat)
    requires
        spent(s1, s2),
        s2.h3s.conn.v_phase_spec() is Open,
    ensures
        s1.h3s.conn.v_phase_spec() is Open,
{
    reveal(spent);
}

/// A step of TLS on an ended connection logs nothing.
proof fn lemma_shut_first(s1: SpecQuicServer, s2: SpecQuicServer)
    requires
        crate::api_spec::tls_broke::tls_told(s1, s2),
        !(s1.h3s.conn.v_phase_spec() is Open),
    ensures
        s2.log == s1.log,
{
    reveal(crate::api_spec::tls_broke::tls_told);
}

proof fn lemma_shut_after(old: SpecQuicServer, s1: SpecQuicServer, new: SpecQuicServer, now: u64)
    requires
        part(old, s1, now),
        tail_of(s1, new),
        s1.h3s.conn.v_phase_spec() is Open,
    ensures
        ran_full(old, new, old.h3s.conn.ld, now),
{
    lemma_part_open(old, s1, now);
    assert(ran_full(old, s1, old.h3s.conn.ld, now));
    lemma_full_at(old, s1, new, old.h3s.conn.ld, now);
}

/// ... where TLS's step left the connection open, and the refeed left it ended: no feed, so no failure.
#[verifier::spinoff_prover]
proof fn lemma_again_ended(old: SpecQuicServer, new: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
    d: Seq<u8>, cs: Seq<SpecCertChain>, tp: Seq<u8>)
    requires
        failed_in(cs, tp, old, new),
        fold_ok(s2.log, s2.tls),
        s2.tls.cfg == cs && s2.tls.tp == tp,
        tls_fold(cs, tp, s2.log).2 is None,
        rx_logged(s2, s2b, d),
        !(s2b.h3s.conn.v_phase_spec() is Open),
        crate::api_spec::tls_broke::tls_told(s2b, s3),
        new.log == s3.log,
    ensures
        false,
{
    hide(tls::server::spec_on_crypto);
    lemma_first_got(s2, s2b, d);
    lemma_not_in(cs, tp, s2, s2b.log);
    lemma_shut_first(s2b, s3);
    lemma_failed_moved(cs, tp, old, new, s2b.log);
}

/// ... or left it open: the failure was in the feed that followed, after every packet.
#[verifier::spinoff_prover]
proof fn lemma_again_open(old: SpecQuicServer, now: u64, new: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, r: SpecRand, max: nat)
    requires
        ran_full(old, s2b, old.h3s.conn.ld, now),
        exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, max, ok, w, wb),
        qs_kp_glue(s2b, s3),
        tail_of(s3, new),
    ensures
        ran_full(old, new, old.h3s.conn.ld, now),
{
    hide(qs_ensures_feed);
    lemma_fed_tail(s2b, s3, now, r, max);
    lemma_tail_trans(s2b, s3, new);
    lemma_full_at(old, s2b, new, old.h3s.conn.ld, now);
}

/// ... where TLS's step left the connection open, and the refeed and its feed followed.
#[verifier::spinoff_prover]
proof fn lemma_full_again(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, cs: Seq<SpecCertChain>, tp: Seq<u8>)
    requires
        failed_in(cs, tp, old, new),
        ran(old, s1, now),
        within(old, s1, now),
        qs_ensures_tls_step(s1, s2, now, r, feed_max(d)),
        qs_kp_glue(s1, s2),
        s2.h3s.conn.v_phase_spec() is Open,
        fold_ok(s2.log, s2.tls),
        s2.tls.cfg == cs && s2.tls.tp == tp,
        tls_fold(cs, tp, s2.log).2 is None,
        refed_as(d, path, now, r, s2, s2b, s3),
        tail_of(s3, new),
        new.log == s3.log,
    ensures
        ran_full(old, new, old.h3s.conn.ld, now),
{
    hide(tls::server::spec_on_crypto);
    hide(qs_ensures_tls_step);
    hide(qs_ensures_feed);
    reveal(refed_as);
    if !(s2b.h3s.conn.v_phase_spec() is Open) {
        lemma_again_ended(old, new, s2, s2b, s3, d, cs, tp);
    } else {
        lemma_again_ran(old, d, path, now, r, s1, s2, s2b);
        lemma_again_open(old, now, new, s2b, s3, r, feed_max(d));
    }
}

proof fn lemma_step_ran(s1: SpecQuicServer, s2: SpecQuicServer, now: u64, r: SpecRand, max: nat)
    requires
        qs_ensures_tls_step(s1, s2, now, r, max),
        qs_kp_glue(s1, s2),
    ensures
        ran(s1, s2, now),
        within(s1, s2, now),
{
    lemma_ran_fed(s1, s2, now);
}

proof fn lemma_fed_tail(a: SpecQuicServer, b: SpecQuicServer, now: u64, r: SpecRand, max: nat)
    requires
        exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(a, b, Level::OneRtt, now, r, true, max, ok, w, wb),
        qs_kp_glue(a, b),
    ensures
        tail_of(a, b),
{
    lemma_tail_fed(a, b);
}

pub proof fn lemma_full_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    cs: Seq<SpecCertChain>, tp: Seq<u8>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        old.h3s.conn.v_phase_spec() is Open,
        failed_in(cs, tp, old, new),
    ensures
        ran_full(old, new, old.h3s.conn.ld, now),
{
    assert(exists|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c)) by {
        reveal(receive_step);
    }
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_full_mid(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c, cs, tp);
}

/// Entries after `n` that hold a packet hold a 1-RTT one.
#[verifier::opaque]
pub open spec fn app_from(b: Seq<TlsCall>, n: int) -> bool {
    forall|k: int| n <= k < b.len() && (#[trigger] b[k]) is Got ==> b[k]->Got_p.kind is OneRtt
}

proof fn lemma_app_tail(z: Seq<TlsCall>, q: Seq<TlsCall>, n: int)
    requires
        0 <= n,
        app_from(z, n),
        log_ext(z, q),
        none_got(q, z.len() as int),
    ensures
        app_from(q, n),
{
    reveal(app_from);
    reveal(log_ext);
    reveal(none_got);
    assert forall|k: int| n <= k < q.len() && (#[trigger] q[k]) is Got implies q[k]->Got_p.kind is OneRtt by {
        if k < z.len() {
            assert(q[k] == z[k]);
        }
    }
}

proof fn lemma_app_more(a: Seq<TlsCall>, b: Seq<TlsCall>, n: int)
    requires
        0 <= n,
        app_from(a, n),
        log_ext(a, b),
        only_app(a, b),
    ensures
        app_from(b, n),
{
    reveal(app_from);
    reveal(log_ext);
    reveal(crate::api_spec::qs_late::only_app);
    assert forall|k: int| n <= k < b.len() && (#[trigger] b[k]) is Got implies b[k]->Got_p.kind is OneRtt by {
        if k < a.len() {
            assert(b[k] == a[k]);
        } else {
            assert(app_only(b[k]));
        }
    }
}

proof fn lemma_app_glue(a: SpecQuicServer, b: SpecQuicServer, n: int)
    requires
        0 <= n,
        app_from(a.log, n),
        qs_kp_glue(a, b),
    ensures
        app_from(b.log, n),
{
    lemma_no_rx_got(a.log, b.log);
    lemma_app_tail(a.log, b.log, n);
}

#[verifier::spinoff_prover]
proof fn lemma_app_refeed(v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand, n: int)
    requires
        0 <= n,
        pump_refeed(v2, v3, now, r),
        app_from(v2.log, n),
    ensures
        app_from(v3.log, n),
{
    reveal(pump_refeed);
    if !(v3 == (SpecQuicServer { stash: v3.stash, ..v2 }) && (v3.stash == v2.stash || v3.stash is None)) {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        lemma_app_refed(v2, s2b, s3, now, r, d, p, n);
        assert(v3.log == s3.log);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_app_refed(v2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, now: u64, r: SpecRand, d: Seq<u8>, p: PathId, n: int)
    requires
        0 <= n,
        pump_refed(v2, s3, now, r, d, p, s2b),
        app_from(v2.log, n),
    ensures
        app_from(s3.log, n),
{
    lemma_app_rx(v2, s2b, d);
    lemma_app_more(v2.log, s2b.log, n);
    lemma_app_glue(s2b, s3, n);
}

proof fn lemma_app_rx(v2: SpecQuicServer, s2b: SpecQuicServer, d: Seq<u8>)
    requires
        crate::api_spec::qs_taken::rx_logged(v2, s2b, d),
    ensures
        log_ext(v2.log, s2b.log),
{
    super::logrx::lemma_rx_ext(v2, s2b, d);
    reveal(crate::api_spec::qs_taken::rx_ext);
}

/// `pump_backlog`: a packet it took is a 1-RTT one, the stash being all it opens.
#[verifier::spinoff_prover]
pub proof fn lemma_pump_app(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
        old.h3s.conn.v_phase_spec() is Open,
    ensures
        app_from(new.log, old.log.len() as int),
{
    reveal(app_from);
    reveal(pump_step);
    let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer| #[trigger]
        pump_mid(old, now, r, new, ev, v1, v2, v3);
    let n = old.log.len() as int;
    assert(v1.log == old.log);
    assert(app_from(v1.log, n));
    if v2 != v1 {
        lemma_app_fed(v1, v2, now, r, n);
    }
    lemma_app_refeed(v2, v3, now, r, n);
    lemma_app_glue(v3, new, n);
}

proof fn lemma_app_fed(v1: SpecQuicServer, v2: SpecQuicServer, now: u64, r: SpecRand, n: int)
    requires
        0 <= n,
        pump_feed(v1, v2, now, r),
        v2 != v1,
        qs_kp_glue(v1, v2),
        app_from(v1.log, n),
    ensures
        app_from(v2.log, n),
{
    lemma_app_glue(v1, v2, n);
}

/// The 1-RTT packets alone are taken once TLS has been fed.
proof fn lemma_behind_parts(o: Seq<TlsCall>, s1: SpecQuicServer, s2: SpecQuicServer, s3: SpecQuicServer, new: SpecQuicServer)
    requires
        forall|k: int| o.len() <= k < s1.log.len() ==> !((#[trigger] s1.log[k]) is Fed),
        tail_of(s1, s2),
        log_ext(s1.log, s3.log),
        app_from(s3.log, s1.log.len() as int),
        tail_of(s3, new),
    ensures
        app_behind(o, new.log),
{
    lemma_tail_logs(s3, new);
    lemma_app_tail(s3.log, new.log, s1.log.len() as int);
    lemma_ext_trans(s1.log, s3.log, new.log);
    lemma_app_behind(o, s1.log, new.log);
}

proof fn lemma_app_behind(a: Seq<TlsCall>, z: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        forall|k: int| a.len() <= k < z.len() ==> !((#[trigger] z[k]) is Fed),
        log_ext(z, b),
        app_from(b, z.len() as int),
    ensures
        app_behind(a, b),
{
    reveal(app_from);
    reveal(log_ext);
    assert forall|k1: int, k2: int|
        a.len() <= k1 < k2 < b.len() && (#[trigger] b[k1]) is Fed && (#[trigger] b[k2]) is Got implies b[k2]->Got_p.kind is OneRtt by {
        if k1 < z.len() {
            assert(b[k1] == z[k1]);
        }
    }
}

proof fn lemma_tail_logs(z: SpecQuicServer, q: SpecQuicServer)
    requires
        tail_of(z, q),
    ensures
        log_ext(z.log, q.log),
        none_got(q.log, z.log.len() as int),
{
    reveal(tail_of);
}

/// ... the refeed's among them.
#[verifier::spinoff_prover]
proof fn lemma_behind_refed(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer,
    s3: SpecQuicServer)
    requires
        refed_as(d, path, now, r, s2, s2b, s3),
        tail_of(s1, s2),
    ensures
        log_ext(s1.log, s3.log),
        app_from(s3.log, s1.log.len() as int),
{
    reveal(app_from);
    let n = s1.log.len() as int;
    reveal(refed_as);
    lemma_tail_logs(s1, s2);
    lemma_app_tail(s1.log, s2.log, n);
    lemma_first_got(s2, s2b, d);
    lemma_app_more(s2.log, s2b.log, n);
    lemma_fed_tail(s2b, s3, now, r, feed_max(d));
    lemma_tail_logs(s2b, s3);
    lemma_app_tail(s2b.log, s3.log, n);
    lemma_ext_trans(s1.log, s2.log, s2b.log);
    lemma_ext_trans(s1.log, s2b.log, s3.log);
}

proof fn lemma_behind_same(s1: SpecQuicServer, s2: SpecQuicServer)
    requires
        tail_of(s1, s2),
    ensures
        log_ext(s1.log, s2.log),
        app_from(s2.log, s1.log.len() as int),
{
    reveal(app_from);
    lemma_tail_logs(s1, s2);
    lemma_app_tail(s1.log, s2.log, s1.log.len() as int);
}

#[verifier::spinoff_prover]
proof fn lemma_behind_mid(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        app_behind(old.log, new.log),
{
    hide(receive_mid_kp);
    hide(qs_ensures_tls_step);
    hide(qs_ensures_feed);
    lemma_full_head(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_first_got(old, s1, d);
    lemma_stepped_tail(s1, s2, now, r, feed_max(d));
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_full_refed(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        lemma_behind_refed(d, path, now, r, s1, s2, s2b, s3);
    } else {
        lemma_behind_same(s1, s2);
    }
    lemma_behind_parts(old.log, s1, s2, s3, new);
}

/// `receive`: a packet it took after TLS was fed is a 1-RTT one.
pub proof fn lemma_receive_behind(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        app_behind(old.log, new.log),
{
    hide(receive_mid_kp);
    assert(exists|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c)) by {
        reveal(receive_step);
    }
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_behind_mid(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
}

/// No packet taken after TLS was fed, from `a` to `b`, but a 1-RTT one.
pub open spec fn app_behind(a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    forall|k1: int, k2: int|
        a.len() <= k1 < k2 < b.len() && (#[trigger] b[k1]) is Fed && (#[trigger] b[k2]) is Got ==> b[k2]->Got_p.kind is OneRtt
}

/// Loss recovery went on from `a` to `b` with no step that an ACK frame decides, and no path's estimate was started again: what the probe
/// timeout is made of is no lower (RFC 9002 §6.2.1).
#[verifier::opaque]
pub open spec fn unsampled(a: LdRun, b: LdRun) -> bool {
    &&& b.grew(a)
    &&& forall|i: int| a.steps.len() <= i < b.steps.len() ==> !quic::api_spec::ld_named::by_ack((#[trigger] b.steps[i]).act) && !(b.steps[i].act is Reset)
}

proof fn lemma_unsampled_idle(a: LdRun, b: LdRun)
    requires
        ld_idle(a, b),
    ensures
        unsampled(a, b),
{
    quic::api_spec::ld_after::lemma_idle_grew(a, b);
    reveal(unsampled);
    reveal(ld_idle);
    assert forall|i: int| a.steps.len() <= i < b.steps.len() implies !quic::api_spec::ld_named::by_ack((#[trigger] b.steps[i]).act) && !(b.steps[i].act is Reset) by {
        assert(no_frames(b.steps[i].act));
    }
}

proof fn lemma_unsampled_calm(a: LdRun, b: LdRun)
    requires
        calm(a, b),
    ensures
        unsampled(a, b),
{
    reveal(calm);
    reveal(unsampled);
}

pub proof fn lemma_unsampled_trans(a: LdRun, b: LdRun, c: LdRun)
    requires
        unsampled(a, b),
        unsampled(b, c),
    ensures
        unsampled(a, c),
{
    reveal(unsampled);
    quic::api_spec::ld_run::lemma_grew_trans(a, b, c);
    quic::api_spec::ld_rtt::lemma_steps_kept(a, b, c);
    assert forall|i: int| a.steps.len() <= i < c.steps.len() implies !quic::api_spec::ld_named::by_ack((#[trigger] c.steps[i]).act) && !(c.steps[i].act is Reset) by {
        if i < b.steps.len() {
            assert(c.steps[i] == b.steps[i]);
        }
    }
}

proof fn lemma_spent_unsampled(a: SpecQuicServer, b: SpecQuicServer)
    requires
        spent(a, b),
        !(a.h3s.conn.v_phase_spec() is Open),
    ensures
        unsampled(a.h3s.conn.ld, b.h3s.conn.ld),
        !(b.h3s.conn.v_phase_spec() is Open),
{
    reveal(spent);
    lemma_unsampled_idle(a.h3s.conn.ld, b.h3s.conn.ld);
}

/// The datagram's first pass on a connection that had ended.
#[verifier::spinoff_prover]
proof fn lemma_spent_first(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        h3s_step_receive_kp(a.h3s, a.keys, a.kp, a.failed_lh, qs_nn(a), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        rx_logged(a, b, d),
        !(a.h3s.conn.v_phase_spec() is Open),
    ensures
        spent(a, b),
{
    let (c0, c2) = (a.h3s.conn, b.h3s.conn);
    assert(b.log == a.log && !(c2.v_phase_spec() is Open)) by {
        reveal(rx_logged);
    }
    lemma_ext_refl(a.log);
    let w = quic::api_spec::pipe_step::pass_cx(c0, a.keys, qs_nn(a), d, path, now, rand);
    let x = rx_of_kp(c0, a.keys, a.kp, a.failed_lh, qs_nn(a), d, now);
    reveal(h3s_step_receive_kp);
    let (m, c1) = choose|m: SpecConn, c1: SpecConn| #[trigger] pipe_mid(w, c0, x.0, x.1, x.2, m, c1, c2, b.kp, b.failed_lh);
    lemma_heard_spent(c0, m, path, d.len() as usize, x.0.packets, x.0.error, now, rand);
    assert(!(m.v_phase_spec() is Open)) by {
        crate::shut::lemma_shut_heard(c0, m, path, d.len() as usize, x.0.packets, x.0.error, now, rand);
    }
    quic::api_spec::passes::lemma_passes_ended(w, m, x.0.end, x.1, x.2, c1, b.kp, b.failed_lh);
    assert(c2.ld == m.ld);
    assert(ld_idle(m.ld, c2.ld)) by {
        lemma_idle_refl(m.ld);
    }
    lemma_idle_cat(c0.ld, m.ld, c2.ld);
    reveal(spent);
}

/// `receive` on a connection that had ended.
#[verifier::spinoff_prover]
proof fn lemma_spent_mid(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        !(old.h3s.conn.v_phase_spec() is Open),
    ensures
        spent(old, new),
{
    lemma_spent_first(old, s1, d, path, now, r.conn);
    assert(spent(s1, s2) && !(s1.h3s.conn.v_phase_spec() is Open)) by {
        lemma_part_fed(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        reveal(spent);
    }
    lemma_spent_trans(old, s1, s2);
    assert(spent(old, s2) && !(s2.h3s.conn.v_phase_spec() is Open)) by {
        reveal(spent);
    }
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        assert(s2b.h3s.conn == s2.h3s.conn ==> s2b.log == s2.log || s2.h3s.conn.now >= now) by {
            lemma_receive_late(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        }
        lemma_cut_again(s2, s2b, s3, d, path, now, r, feed_max(d));
        lemma_spent_trans(old, s2, s3);
    } else {
        assert(s3 == s2);
    }
    assert(!(s3.h3s.conn.v_phase_spec() is Open)) by {
        reveal(spent);
    }
    lemma_cut_settle(s3, s3c, SpecQuicServer { stash: new.stash, ..s3c }, new, now, now, ev);
    lemma_spent_trans(old, s3, new);
}

/// Every call on a connection that had ended and is not yet Closed (no packet is sent after that).
pub proof fn lemma_call_unsampled(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    requires
        call_at(old, new, t),
        !(old.h3s.conn.v_phase_spec() is Open),
        !(old.h3s.conn.v_phase_spec() is Closed),
    ensures
        unsampled(old.h3s.conn.ld, new.h3s.conn.ld),
        !(new.h3s.conn.v_phase_spec() is Open),
{
    crate::shut::lemma_shut(old, new, t);
    assert(!(new.h3s.conn.v_phase_spec() is Open)) by {
        reveal(crate::shut::conn_shut);
    }
    if exists|d: Seq<u8>, path: PathId, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(old, d, path, t, r, new, ev) {
        let (d, path, r, ev) = choose|d: Seq<u8>, path: PathId, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, t, r, new, ev);
        lemma_unsampled_receive(old, d, path, t, r, new, ev);
    } else if exists|rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, t, rand, new, ev) {
        let (rand, ev) = choose|rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, t, rand, new, ev);
        lemma_unsampled_timeout(old, t, rand, new, ev);
    } else if exists|r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, t, r, new, ev, p) {
        let (r, ev, p) = choose|r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, t, r, new, ev, p);
        lemma_unsampled_pump(old, t, r, new, ev, p);
    } else if exists|d: Seq<u8>, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, t, new, ev) {
        let (d, ev) = choose|d: Seq<u8>, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, t, new, ev);
        lemma_unsampled_reset(old, d, t, new, ev);
    } else if exists|p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, t, new, p, o) {
        let (p, o) = choose|p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, t, new, p, o);
        lemma_unsampled_transmit(old, t, new, p, o);
    } else {
        lemma_unsampled_app(old, new, t);
    }
}

proof fn lemma_unsampled_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        !(old.h3s.conn.v_phase_spec() is Open),
    ensures
        unsampled(old.h3s.conn.ld, new.h3s.conn.ld),
{
    assert(exists|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c)) by {
        reveal(receive_step);
    }
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_spent_mid(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_spent_unsampled(old, new);
}

/// `pump_step` says it: the pump's own lemma.
proof fn lemma_unsampled_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
        !(old.h3s.conn.v_phase_spec() is Open),
        !(old.h3s.conn.v_phase_spec() is Closed),
    ensures
        unsampled(old.h3s.conn.ld, new.h3s.conn.ld),
{
    reveal(pump_step);
}

/// The pump of a connection that had ended and is not Closed, from its steps: the backlog's reports decide no estimate, nothing is read
/// for TLS, and the stash is refed in vain.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_unsampled_steps(v0: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer, v4: SpecQuicServer,
    now: u64, r: SpecRand, ev: Seq<AppEvent>)
    requires
        !(v0.h3s.conn.v_phase_spec() is Open),
        !(v0.h3s.conn.v_phase_spec() is Closed),
        conn_step_backlog_step(v0.h3s.conn, v1.h3s.conn),
        v2 == v1,
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
    ensures
        unsampled(v0.h3s.conn.ld, v4.h3s.conn.ld),
{
    let (o, m) = (v0.h3s.conn, v1.h3s.conn);
    assert(calm(o.ld, m.ld) && !(m.v_phase_spec() is Open)) by {
        reveal(quic::conn::conn_ld_pumped);
        lemma_calm_refl(o.ld);
        if m.ld != o.ld {
            lemma_calm_pumped(o.ld, m.ld, o.v_peer_mad_spec());
        }
    }
    lemma_unsampled_calm(o.ld, m.ld);
    lemma_cut_stash(v2, v3, v4, now, r, ev);
    lemma_spent_unsampled(v2, v4);
    lemma_unsampled_trans(o.ld, m.ld, v4.h3s.conn.ld);
}

pub proof fn lemma_unsampled_refl(a: LdRun)
    ensures
        unsampled(a, a),
{
    lemma_idle_refl(a);
    lemma_unsampled_idle(a, a);
}

proof fn lemma_unsampled_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        unsampled(old.h3s.conn.ld, new.h3s.conn.ld),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand) && h3s_conn_only(old.h3s, m)
        && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
    lemma_calm_timed(old.h3s.conn.ld, m.conn.ld, m.conn.v_ld_env(), m.conn.v_now_spec());
    lemma_unsampled_calm(old.h3s.conn.ld, m.conn.ld);
    assert(new.h3s.conn.ld == m.conn.ld);
}

#[verifier::spinoff_prover]
proof fn lemma_unsampled_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        unsampled(old.h3s.conn.ld, new.h3s.conn.ld),
{
    super::acked::lemma_tx_mid(old, now, new, p, out);
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, out);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    lemma_calm_sent(m.h3s.conn.ld, new.h3s.conn.ld, m.h3s.conn.v_peer_mad_spec(), p is None);
    assert(m.h3s.conn.ld == old.h3s.conn.ld);
    lemma_unsampled_calm(old.h3s.conn.ld, new.h3s.conn.ld);
}

proof fn lemma_unsampled_reset(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, tail, now, new, ev),
    ensures
        unsampled(old.h3s.conn.ld, new.h3s.conn.ld),
{
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
    lemma_idle_refl(old.h3s.conn.ld);
    assert(new.h3s.conn.ld == old.h3s.conn.ld);
    lemma_unsampled_idle(old.h3s.conn.ld, new.h3s.conn.ld);
}

proof fn lemma_unsampled_app(old: SpecQuicServer, new: SpecQuicServer, t: u64)
    requires
        qs_end_step(old, new, t) || still_call(old, new),
        !(old.h3s.conn.v_phase_spec() is Open),
        !(old.h3s.conn.v_phase_spec() is Closed),
    ensures
        unsampled(old.h3s.conn.ld, new.h3s.conn.ld),
{
    lemma_unfold_v_phase_spec(old.h3s.conn);
    if qs_end_step(old, new, t) {
        reveal(qs_end_step);
    } else if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) {
        reveal(qs_poll_cids_step);
    } else if qs_retire_step(old, new) {
        reveal(qs_retire_step);
        assert(new == old);
    } else if crate::api::qs_count_step(old, new) {
        // A record processed: the pump's step of loss recovery, which hears no ACK frame.
        let (o, m) = (old.h3s.conn, new.h3s.conn);
        assert(calm(o.ld, m.ld)) by {
            reveal(quic::conn::conn_ld_pumped);
            lemma_calm_refl(o.ld);
            if m.ld != o.ld {
                lemma_calm_pumped(o.ld, m.ld, o.v_peer_mad_spec());
            }
        }
        lemma_unsampled_calm(o.ld, m.ld);
        return;
    } else if exists|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev) {
        reveal(qs_goaway_step);
        reveal(h3s_step_shutdown);
    } else if exists|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) {
        reveal(respond_step);
        reveal(h3s_step_send_response);
    } else {
        reveal(send_body_step);
        reveal(h3s_step_send_body);
    }
    lemma_idle_refl(old.h3s.conn.ld);
    assert(new.h3s.conn.ld == old.h3s.conn.ld);
    lemma_unsampled_idle(old.h3s.conn.ld, new.h3s.conn.ld);
}
} // verus!
