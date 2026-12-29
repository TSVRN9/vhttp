//! What one call made loss recovery do when it ended the connection (rans.rs has the calls that left it open): it took the frames of the packets
//! the call entered in the log, in order, the last packet's perhaps not to the end, for that packet may have ended the connection (`log_cut`).
//! Before them came at most steps no frame decides (`calm`), and after them none but spaces given up. So the probe timeout that a closing or
//! draining period is counted by (RFC 9000 §10.2) is the one those packets leave.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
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

} // verus!
