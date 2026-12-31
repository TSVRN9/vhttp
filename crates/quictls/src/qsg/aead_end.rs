//! A call that ended an open connection with AEAD_LIMIT_REACHED (RFC 9001 §6.6) and took one packet (`lemma_one_aead`): the close is the
//! call's own, made once the packets were through, so loss recovery took all the frames of that packet. No frame and no packet refused is
//! a reason for that code, and TLS has none.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use super::cuts::*;
use super::heard_one::*;
use super::logrx::lemma_rx_ext;
use super::unheard::{lemma_refed_ext, lemma_told_ext};
use crate::api_spec::qs_held::log_ext;
use crate::cids::{lemma_pipe_cids, lemma_refeed_cids};
use super::rans::*;
use crate::api_spec::qs_acts::{acts_ok, bad_ok, is_bad, may_follow, removed};
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_ran::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::{closed_told, rx_logged};
use crate::api_spec::qs_tls::tls_fold;
use crate::api_spec::qs_view::*;
use quic::api_spec::h3s_compose::h3s_step_transmit;
use crate::api_spec::tls_broke::*;
use crate::glue::TlsCall;
use tls::flight::Level;
use tls::rfc8446_run::params_in;
use crate::api_spec::qs_refused::rfc_crypto_late;
use crate::api_spec::tls_stop::{stopped, tls_stop};
use quic::api_spec::conn_step::conn_step_close;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::p4d_pipe::{h3s_step_receive_kp, h3s_step_refeed_kp};
use quic::api_spec::ld_frames::*;
use quic::api_spec::ld_run::{clamped, LdRun};
use quic::codes::*;
use quic::datagram::{PathId, SpecOutDatagram};
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::rfc_conn::{frame_may, frame_ended, lawful_at, rx_judged};

verus! {

/// `v` is not closing for the AEAD's limits.
pub open spec fn not_aead(v: SpecConn) -> bool {
    v.v_phase_spec() is Closing ==> (v.v_close_spec() matches Some((app, c, _)) && c != AEAD_LIMIT_REACHED)
}

/// `v` closed for them, with a transport close.
pub open spec fn aead_closed(v: SpecConn) -> bool {
    v.v_phase_spec() is Closing && (v.v_close_spec() matches Some((app, c, _)) && !app && c == AEAD_LIMIT_REACHED)
}

/// No frame is a reason for it.
proof fn lemma_frame_code(p: quic::rfc_conn::Ends, g: Seq<quic::rfc_conn::RxFr>, log: Seq<quic::datagram::SpecOutDatagram>, x: quic::rfc_conn::RxFr, c: u64)
    requires
        frame_may(p, g, log, x, c),
    ensures
        c != AEAD_LIMIT_REACHED,
{
}

/// ... so a close that a frame made has another code.
proof fn lemma_ended_code(v: SpecConn)
    requires
        frame_ended(v),
        v.v_close_spec() is Some,
    ensures
        v.v_close_spec()->Some_0.1 != AEAD_LIMIT_REACHED,
{
    reveal(frame_ended);
    let j = choose|j: int| #[trigger] lawful_at(v, Some(j));
    let (p, l, log) = (quic::rfc_conn::ends_of(v), v.rx_log, v.out_log);
    let x = l.last();
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_close_spec(v);
    let add = quic::rfc_conn::pkt_frames(quic::rfc_conn::pkt_cut(x, j + 1));
    let g = quic::rfc_conn::rx_of(l.drop_last());
    let c = v.v_close_spec()->Some_0.1;
    assert(rx_judged(p, g, log.take(x.sent as int), add, Some(c)));
    lemma_frame_code(p, g + add.drop_last(), log.take(x.sent as int), add.last(), c);
}

/// A frame body is refused with another code.
proof fn lemma_body_code(ty: u64, b: Seq<u8>)
    ensures
        quic::frame::rfc_frame_body(ty, b) matches Err(e) ==> e != AEAD_LIMIT_REACHED,
{
}

/// ... and so is a payload.
proof fn lemma_frames_code(b: Seq<u8>, p: int, k: PacketKind)
    requires
        0 <= p,
    ensures
        quic::payload::rfc_frames(b, p, k) matches Err(e) ==> e != AEAD_LIMIT_REACHED,
    decreases (if p < b.len() { b.len() - p } else { 0 }),
{
    if p < b.len() {
        let c = b.skip(p);
        if let Ok((ty, n)) = quic::frame::rfc_frame_type(c) {
            lemma_body_code(ty, c.skip(n as int));
            if let Ok((f, m)) = quic::frame::rfc_frame_body(ty, c.skip(n as int)) {
                if p + n + m > p {
                    lemma_frames_code(b, p + n + m, k);
                }
            }
        }
    }
}

/// ... and a packet.
proof fn lemma_unprotect_code(d: Seq<u8>, off: nat, k: PacketKind, key: quic::aead::SpecKeyPair, lg: Option<u64>)
    ensures
        quic::api_spec::opened::unprotected_at(d, off, k, key, lg) matches Err((c, _)) ==> c != AEAD_LIMIT_REACHED,
{
    assert forall|pt: Seq<u8>, kind: PacketKind| #![trigger quic::payload::rfc_payload(pt, kind)] (quic::payload::rfc_payload(pt, kind) matches Err(e) ==> e != AEAD_LIMIT_REACHED) by {
        lemma_frames_code(pt, 0, kind);
    }
}

/// So no packet refused has it.
proof fn lemma_bad_code(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, k: int)
    requires
        acts_ok(cfg, tp, log),
        0 <= k < log.len(),
        log[k] is Bad,
    ensures
        log[k]->Bad_code != AEAD_LIMIT_REACHED,
{
    assert(may_follow(cfg, tp, log.take(k), log[k])) by {
        reveal(acts_ok);
    }
    if let TlsCall::Bad { d, off, gen, seen, code, p } = log[k] {
        reveal(bad_ok);
        let key = choose|key: quic::aead::SpecKeyPair| is_bad(#[trigger] removed(log.take(k), d, off, seen, p.kind, key), gen, code, p);
        lemma_unprotect_code(d, off, p.kind, key, quictls_largest(log.take(k).take(seen as int), p.kind));
    }
}

spec fn quictls_largest(a: Seq<TlsCall>, k: PacketKind) -> Option<u64> {
    crate::api_spec::qs_acts::largest_got(a, k)
}

/// A connection that had ended keeps the close it had.
proof fn lemma_kept_code(o: SpecQuicServer, n: SpecQuicServer)
    requires
        not_aead(o.h3s.conn),
        !(o.h3s.conn.v_phase_spec() is Open),
        end_kept(o, n),
    ensures
        not_aead(n.h3s.conn),
{
}

/// Packets close with another code.
proof fn lemma_rx_code(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, log: Seq<TlsCall>)
    requires
        not_aead(o.h3s.conn),
        rx_logged(o, n, d),
        end_kept(o, n),
        exists|cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>| #[trigger] acts_ok(cfg, tp, log),
        log_ext(n.log, log),
    ensures
        not_aead(n.h3s.conn),
{
    reveal(rx_logged);
    let c = n.h3s.conn;
    if o.h3s.conn.v_phase_spec() is Open && c.v_phase_spec() is Closing {
        let code = c.v_close_spec()->Some_0.1;
        assert(closed_told(c, o.log, n.log, code));
        reveal(closed_told);
        if frame_ended(c) {
            lemma_ended_code(c);
        } else {
            let i = choose|i: int| o.log.len() <= i < n.log.len() && (#[trigger] n.log[i] matches TlsCall::Bad { code: x, .. } && x == code);
            assert(i < log.len() && log[i] == n.log[i]) by {
                reveal(log_ext);
            }
            let (cfg, tp) = choose|cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>| #[trigger] acts_ok(cfg, tp, log);
            lemma_bad_code(cfg, tp, log, i);
        }
    } else if !(o.h3s.conn.v_phase_spec() is Open) {
        lemma_kept_code(o, n);
    }
}

/// TLS, which has not failed, closes with another code.
proof fn lemma_tls_code(o: SpecQuicServer, n: SpecQuicServer)
    requires
        not_aead(o.h3s.conn),
        tls_told(o, n),
        tls_fold(n.tls.cfg, n.tls.tp, n.log).2 is None,
    ensures
        not_aead(n.h3s.conn),
{
    reveal(tls_told);
    if !(o.h3s.conn.v_phase_spec() is Open) {
        lemma_kept_code(o, n);
    } else if n.h3s.conn.v_phase_spec() is Closing {
        reveal(closed_by_tls);
        reveal(tls_broke);
        let b = params_in(tls_fold(n.tls.cfg, n.tls.tp, n.log).1);
        if b is Some {
            quic::tp::lemma_tp_code(b->0, 0, true, quic::tp::spec_default_tp(), 0, Seq::empty());
        }
    }
}

/// The pipeline and TLS's step close with another code.
#[verifier::spinoff_prover]
proof fn lemma_first_code(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, s1: SpecQuicServer,
    s2: SpecQuicServer)
    requires
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh),
        rx_logged(old, s1, d),
        tls_told(s1, s2),
        old.h3s.conn.v_phase_spec() is Open,
        acts_ok(new.tls.cfg, new.tls.tp, new.log),
        log_ext(s1.log, new.log),
        tls_fold(s2.tls.cfg, s2.tls.tp, s2.log).2 is None,
    ensures
        not_aead(s2.h3s.conn),
{
    lemma_pipe_cids(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh);
    lemma_rx_code(old, s1, d, new.log);
    lemma_tls_code(s1, s2);
}

/// ... and so do the refeed and TLS's step after it.
#[verifier::spinoff_prover]
proof fn lemma_again_code(s2: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, s2b: SpecQuicServer,
    s3: SpecQuicServer)
    requires
        h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh),
        rx_logged(s2, s2b, d),
        tls_told(s2b, s3),
        not_aead(s2.h3s.conn),
        acts_ok(new.tls.cfg, new.tls.tp, new.log),
        log_ext(s2b.log, new.log),
        tls_fold(s3.tls.cfg, s3.tls.tp, s3.log).2 is None,
    ensures
        not_aead(s3.h3s.conn),
{
    lemma_refeed_cids(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh);
    lemma_rx_code(s2, s2b, d, new.log);
    lemma_tls_code(s2b, s3);
}

/// TLS's step keeps its configuration,
#[verifier::spinoff_prover]
proof fn lemma_step_cfg(a: SpecQuicServer, b: SpecQuicServer, r: SpecRand)
    requires
        exists|now: u64, max: nat| #[trigger] qs_ensures_tls_step(a, b, now, r, max),
    ensures
        b.tls.cfg == a.tls.cfg && b.tls.tp == a.tls.tp,
{
    hide(quic::conn::conn_cids_by);
    hide(initial_fed);
    hide(stopped);
    hide(tls_stop);
    hide(open_told);
    hide(rfc_crypto_late);
    let (now, max) = choose|now: u64, max: nat| #[trigger] qs_ensures_tls_step(a, b, now, r, max);
    assert(tls::rfc8446_run::tls_fed_by(a.tls, b.tls, r.tls));
    tls::rfc8446_run::lemma_fed_same(a.tls, b.tls, r.tls);
}

/// ... and so does a feed of it.
proof fn lemma_feed_cfg(a: SpecQuicServer, b: SpecQuicServer, now: u64, r: SpecRand, max: nat)
    requires
        exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger] qs_ensures_feed(a, b, Level::OneRtt, now, r, true, max, ok, w, wb),
    ensures
        b.tls.cfg == a.tls.cfg && b.tls.tp == a.tls.tp,
{
    reveal(qs_ensures_feed);
}

/// TLS's configuration is one across the steps.
#[verifier::spinoff_prover]
proof fn lemma_steps_tls(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        s2.tls.cfg == old.tls.cfg && s2.tls.tp == old.tls.tp,
        s3.tls.cfg == old.tls.cfg && s3.tls.tp == old.tls.tp,
        new.tls == s3.tls,
{
    assert(s1.tls == old.tls);
    assert(exists|t: u64, max: nat| #[trigger] qs_ensures_tls_step(s1, s2, t, r, max));
    lemma_step_cfg(s1, s2, r);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        assert(s2b.tls == s2.tls);
        lemma_feed_cfg(s2b, s3, now, r, feed_max(d));
    }
    assert(s3c.tls == s3.tls);
}

/// The logs of the steps.
#[verifier::spinoff_prover]
proof fn lemma_steps_log(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        new.log == s3.log,
        log_ext(old.log, new.log),
        log_ext(old.log, s2.log),
        log_ext(s1.log, new.log),
        log_ext(s2.log, new.log),
        log_ext(s3.log, new.log),
        !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) ==> log_ext(s2b.log, new.log),
{
    let again = !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt);
    lemma_rx_ext(old, s1, d);
    lemma_told_ext(s1, s2, r);
    if again {
        lemma_rx_ext(s2, s2b, d);
        lemma_refed_ext(s2b, s3, now, r, feed_max(d));
    }
    assert(new.log == s3.log);
    reveal(log_ext);
}

/// What of `receive`'s steps is used here.
pub open spec fn steps(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer,
    s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer) -> bool {
    &&& h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh)
    &&& rx_logged(old, s1, d)
    &&& tls_told(s1, s2)
    &&& if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        &&& h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp, s2b.failed_lh)
        &&& rx_logged(s2, s2b, d)
        &&& tls_told(s2b, s3)
    } else {
        s2b == s2 && s3 == s2
    }
    &&& qs_aead_close(s3, s3c, now)
    &&& qs_ensures_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev)
}

#[verifier::spinoff_prover]
proof fn lemma_steps(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        steps(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
{
}

/// The steps before the glue's close left a connection that closed for no limit of the AEAD's.
#[verifier::spinoff_prover]
proof fn lemma_aead_open(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer,
    s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        steps(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        old.h3s.conn.v_phase_spec() is Open,
        acts_ok(new.tls.cfg, new.tls.tp, new.log),
        log_ext(s1.log, new.log),
        !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) ==> log_ext(s2b.log, new.log),
        tls_fold(s2.tls.cfg, s2.tls.tp, s2.log).2 is None,
        tls_fold(s3.tls.cfg, s3.tls.tp, s3.log).2 is None,
    ensures
        not_aead(s3.h3s.conn),
{
    lemma_first_code(old, d, path, now, r, new, s1, s2);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_again_code(s2, d, path, now, r, new, s2b, s3);
    }
}

/// The glue's close and `settle`: a connection closed for the AEAD's limits after them, and not by then, was open.
#[verifier::spinoff_prover]
proof fn lemma_after_glue(s3: SpecQuicServer, s3c: SpecQuicServer, st: SpecQuicServer, new: SpecQuicServer, now: u64, ev: Seq<AppEvent>)
    requires
        qs_aead_close(s3, s3c, now),
        st == (SpecQuicServer { stash: st.stash, ..s3c }),
        qs_ensures_settle(st, new, Seq::empty(), ev),
        not_aead(s3.h3s.conn),
        aead_closed(new.h3s.conn),
    ensures
        s3.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.ld == s3.h3s.conn.ld,
{
    reveal(h3s_step_pump);
    assert(new.h3s.conn.ld == s3c.h3s.conn.ld);
    assert(s3c.h3s.conn.ld == s3.h3s.conn.ld);
}

/// TLS stands after each step where it stands at the end.
proof fn lemma_fold_at(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, b: Seq<TlsCall>, c: Seq<TlsCall>)
    requires
        unfed(a, b),
        log_ext(a, b),
        log_ext(c, b),
        a.len() <= c.len(),
    ensures
        tls_fold(cfg, tp, c) == tls_fold(cfg, tp, b),
{
    reveal(log_ext);
    reveal(unfed);
    assert(c =~= b.take(c.len() as int));
    assert(b =~= b.take(b.len() as int));
    lemma_fold_unfed(cfg, tp, a, b, c.len() as int);
    lemma_fold_unfed(cfg, tp, a, b, b.len() as int);
}

/// TLS has not failed on an open connection.
proof fn lemma_open_fold(o: SpecQuicServer)
    requires
        unbroken(o),
        o.h3s.conn.v_phase_spec() is Open,
    ensures
        tls_fold(o.tls.cfg, o.tls.tp, o.log).2 is None,
{
    reveal(clean);
    reveal(tls_broke);
    if let Some(e) = tls_fold(o.tls.cfg, o.tls.tp, o.log).2 {
        assert(tls_broke(o.tls.cfg, o.tls.tp, o.log, o.h3s.conn.v_client_scid_spec(), v_report_code(e)));
    }
}

/// A `transmit` on a connection that had ended, which leaves it closing or sends a CONNECTION_CLOSE, found it closing.
pub proof fn lemma_shut_sent(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
        !(old.h3s.conn.v_phase_spec() is Open),
        new.h3s.conn.v_phase_spec() is Closing || p is Some && !quic::conn::no_close(new.h3s.conn.v_out_log().last()),
    ensures
        old.h3s.conn.v_phase_spec() is Closing,
{
    crate::closing::lemma_close_kept(old, new);
    crate::closing_why::lemma_transmit_why(old, now, new, p, o);
    if !(new.h3s.conn.v_phase_spec() is Closing) {
        reveal(transmit_step);
        let i = qs_updated(old, now, p is Some);
        let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
        reveal(qs_tx_kp);
        let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg) && (p is Some <==> dg is Some) && (
        dg matches Some(x) ==> p == Some(x.path));
        reveal(h3s_step_transmit);
        let d = dg->0;
        let (c, n) = (m.h3s.conn, new.h3s.conn);
        assert(n.v_out_log().last() == d);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_transmit_ok(c, n, d);
        assert(c.v_phase_spec() is Closing);
    }
}

/// The call that took that packet and ended the connection for the AEAD's limits: loss recovery took all the packet's frames.
#[verifier::spinoff_prover]
pub proof fn lemma_one_aead(old: SpecQuicServer, d: Seq<u8>, path: PathId, t: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, k: int)
    requires
        receive_step(old, d, path, t, r, new, ev),
        old.h3s.conn.v_phase_spec() is Open,
        aead_closed(new.h3s.conn),
        one_got(old.log, new.log, k),
        new.log[k]->Got_seen <= k,
        acts_ok(new.tls.cfg, new.tls.tp, new.log),
        unbroken(old),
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
    lemma_steps_tls(old, d, path, t, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_steps_log(old, d, path, t, r, new, ev, s1, s2, s2b, s3, s3c);
    assert(unfed(old.log, new.log));
    lemma_open_fold(old);
    assert(tls_fold(new.tls.cfg, new.tls.tp, new.log).2 is None) by {
        assert(log_ext(new.log, new.log)) by {
            reveal(log_ext);
        }
        assert(old.log.len() <= new.log.len()) by {
            reveal(log_ext);
        }
        assert(log_ext(old.log, old.log)) by {
            reveal(log_ext);
        }
        lemma_fold_at(new.tls.cfg, new.tls.tp, old.log, new.log, old.log);
    }
    assert(old.log.len() <= s2.log.len() && old.log.len() <= s3.log.len()) by {
        reveal(log_ext);
    }
    lemma_fold_at(new.tls.cfg, new.tls.tp, old.log, new.log, s2.log);
    lemma_fold_at(new.tls.cfg, new.tls.tp, old.log, new.log, s3.log);
    lemma_steps(old, d, path, t, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_aead_open(old, d, path, t, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_after_glue(s3, s3c, SpecQuicServer { stash: new.stash, ..s3c }, new, t, ev);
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

} // verus!
