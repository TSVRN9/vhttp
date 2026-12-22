//! `feed` (legacy `QuicServer::feed_b`): a level's next in-order CRYPTO bytes to TLS. `feed_read` reads them through
//! `H3ServerApi::crypto_read` and counts them; `feed_tls` hands them to `TlsApi::on_crypto` and applies its events.
use vstd::prelude::*;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_held::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_link::*;
use crate::api_spec::qs_kp::*;
#[allow(unused_imports)]
use quic::api::p4d::H3sKpApi;
#[cfg(verus_keep_ghost)]
use quic::api::p4d::opt_kp_wf;
#[allow(unused_imports)]
use super::kp::*;
#[cfg(verus_keep_ghost)]
use quic::conn::{cids_kept, conn_cids_by, lemma_cids_by_trans};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_view::{h3s_moved, qs_rand_cids};

use super::cost::*;
#[cfg(verus_keep_ghost)]
use super::hello::lemma_hello_order;
use super::inv::*;
use super::*;
use byteq::budget::{tick, Budget};
use tls::api_spec::SpecTls;
#[cfg(verus_keep_ghost)]
use tls::{api::tls_params_fit, api_spec::tls_step};
#[cfg(verus_keep_ghost)]
use crate::glue::{level_kind, level_rank};
use crate::glue::MAX_FEED;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::conn_step_crypto_read;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::h3s_conn_only;
use quic::payload::PacketKind;
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use quic::conn::conn_rec_kept;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
use super::apply::*;
use super::events::*;
use crate::api_spec::qs_ensures::*;
#[cfg(verus_keep_ghost)]
use crate::api::qs_rand;
use crate::glue::{Rand, TlsCall};
use quic::codes::INTERNAL_ERROR;
use quic::crypto_stream::MAX_CRYPTO_BUFFER;
use crate::api_spec::qs_view::SpecRand;
use tls::flight::{SpecTlsEvent, TlsEvent};
use tls::hs_exec::EV_CAP;
#[cfg(verus_keep_ghost)]
use tls::api::{tls_events, tls_send_bytes, TLS_SEND_MAX};
#[cfg(verus_keep_ghost)]
use super::tls_tp::x_tls_tp;
#[cfg(verus_keep_ghost)]
use tls::api::allowed_tls_err;
#[cfg(verus_keep_ghost)]
use tls::server::*;
#[cfg(verus_keep_ghost)]
use tls::config::SpecCertChain;

#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_tls::*;

verus! {

/// `level_kind`, executable.
pub fn kind(l: Level) -> (k: PacketKind)
    ensures
        k == level_kind(l),
{
    match l {
        Level::Initial => PacketKind::Initial,
        Level::Handshake => PacketKind::Handshake,
        Level::OneRtt => PacketKind::OneRtt,
    }
}

/// `feed_read`'s charge: the read of at most `max` bytes, and the end getter that bounds the count, at the glue's
/// largest size.
pub open spec fn x_feed_read(max: nat) -> nat {
    0x10_0000 * (max + 1) + 2 * k_h3s()
}

/// What TLS's step at level `l` may send (`TlsApi::on_crypto`, ruling TLSI-R3b): the flight answers Initial data only.
pub open spec fn send_max(l: Level) -> nat {
    if l is Initial {
        TLS_SEND_MAX as nat
    } else {
        0
    }
}

/// `feed_tls`'s charge: TLS's step on `d` bytes of level `l` (the transport parameters' parse among them), its events applied (at most `EV_CAP`, sending at most
/// `send_max(l)` bytes), and their free, one unit per allocation (ruling QSG-R7).
pub open spec fn x_feed_tls(l: Level, d: nat) -> nat {
    x_tls_tp(d) + x_apply(EV_CAP as nat, send_max(l)) + EV_CAP as nat + 1
}

/// `x_feed_tls` is monotone.
pub proof fn lemma_feed_tls_le(l: Level, d: nat, m: nat)
    requires
        d <= m,
    ensures
        x_feed_tls(l, d) <= x_feed_tls(l, m),
{
    assert(tls::api::c_tls_byte() * (d + 1) <= tls::api::c_tls_byte() * (m + 1)) by (nonlinear_arith)
        requires d <= m;
    assert(quic::tp_exec::c_tp_byte() * d <= quic::tp_exec::c_tp_byte() * m) by (nonlinear_arith)
        requires d <= m;
}

/// TLS's step on non-empty data: what the glue reads of it (`theorem_event_discipline`, `lemma_ok_not_failed`).
pub proof fn lemma_fed(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, l: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        data.len() > 0,
    ensures
        ({
            let (s2, res) = spec_on_crypto(cfg, tp, s, l, data, rand);
            &&& spec_rank(s2.phase) <= spec_rank(s.phase)
            &&& res matches Ok(evs) ==> {
                &&& !(l is OneRtt)
                &&& !(s.phase is Failed) ==> !(s2.phase is Failed)
                &&& forall|i: int| 0 <= i < evs.len() ==> !spec_send_level(#[trigger] evs[i], Level::OneRtt)
                &&& forall|i: int| 0 <= i < evs.len() && #[trigger] evs[i] is PeerParams ==> (s.phase is Start
                    || s.phase is HrrSent) && s2.phase is WaitFinished
                &&& forall|i: int, j: int|
                    0 <= i < evs.len() && 0 <= j < evs.len() && #[trigger] evs[i] is PeerParams
                        && #[trigger] evs[j] is PeerParams ==> i == j
            }
        }),
{
    hide(spec_drain);
    if !(s.phase is Failed) {
        lemma_ok_not_failed(cfg, tp, s, l, data, rand);
    }
    theorem_event_discipline(cfg, tp, s, l, data, rand);
}

/// A `Fed` call at or above TLS's level keeps the log's clauses.
pub proof fn lemma_log_fed(log: Seq<TlsCall>, l: Level, cur: Level, data: Seq<u8>, rand: Seq<u8>, out: Option<Seq<SpecTlsEvent>>)
    requires
        qsg_log_ok(log),
        level_rank(l) >= level_rank(cur),
    ensures
        qsg_log_ok(log.push(TlsCall::Fed { level: l, current: cur, data, rand, out })),
{
    reveal(qsg_log_ok);
    let l2 = log.push(TlsCall::Fed { level: l, current: cur, data, rand, out });
    assert forall|i: int| 0 <= i < l2.len() implies (#[trigger] l2[i] matches TlsCall::Fed { level, current, .. }
        ==> level_rank(level) >= level_rank(current)) by {
        if i < log.len() {
            assert(l2[i] == log[i]);
        }
    }
    assert forall|i: int| 0 <= i < l2.len() implies (#[trigger] l2[i] matches TlsCall::KeyChange { unread, .. }
        ==> unread == 0) by {
        if i < log.len() {
            assert(l2[i] == log[i]);
        }
    }
}

/// An install keeps the log's clauses.
pub proof fn lemma_log_installed(log: Seq<TlsCall>, l: Level, client: Seq<u8>, server: Seq<u8>)
    requires
        qsg_log_ok(log),
    ensures
        qsg_log_ok(log.push(TlsCall::Installed { level: l, client, server })),
{
    reveal(qsg_log_ok);
    let l2 = log.push(TlsCall::Installed { level: l, client, server });
    assert forall|i: int| 0 <= i < l2.len() implies (#[trigger] l2[i] matches TlsCall::Fed { level, current, .. }
        ==> level_rank(level) >= level_rank(current)) by {
        if i < log.len() {
            assert(l2[i] == log[i]);
        }
    }
    assert forall|i: int| 0 <= i < l2.len() implies (#[trigger] l2[i] matches TlsCall::KeyChange { unread, .. }
        ==> unread == 0) by {
        if i < log.len() {
            assert(l2[i] == log[i]);
        }
    }
}

/// TLS's step does not raise its phase rank, so `qsg_phase_ok` holds of the new handshake, nor what it may still send
/// past the connection's room (`TlsApi::on_crypto`'s bound); `qsg_known_ok` waits for its events.
pub proof fn lemma_core_tls(v0: SpecQuicServer, v1: SpecQuicServer)
    requires
        qsg_calls_ok(v0),
        qsg_log_ok(v1.log),
        unkeyed_ok(v1.log, v1.tls.hs.phase),
        qsg_new_data_ok(v1.log, v1.tls),
        v1 == (SpecQuicServer { tls: v1.tls, log: v1.log, ..v0 }),
        spec_rank(v1.tls.hs.phase) <= spec_rank(v0.tls.hs.phase),
        tls::send_bound::send_pot(v1.tls.hs.phase) <= v0.h3s.conn.v_tls_left_spec(),
    ensures
        qsg_batch_ok(v1),
{
    reveal(qsg_phase_ok);
    reveal(qsg_send_ok);
}

/// `tls_call`'s outcome from `v0`: TLS's answer to `data`, logged, and what it leaves to carry out.
#[verifier::opaque]
pub open spec fn called(v0: SpecQuicServer, v: SpecQuicServer, l: Level, data: Seq<u8>, rand: Seq<u8>, res: Result<(), u64>,
    ev: Seq<SpecTlsEvent>) -> bool {
    let t = v0.tls;
    let out = spec_on_crypto(t.cfg, t.tp, t.hs, l, data, rand);
    &&& qsg_batch_ok(v)
    &&& v.tls == (SpecTls { hs: out.0, ..t })
    &&& told_at(v, match out.1 {
        Ok(evs) => evs,
        Err(_) => Seq::empty(),
    }, 0)
    &&& tls_send_bytes(ev) <= send_max(l)
    &&& kp_step(v0, v)
    &&& match out.1 {
        Err(e) => res == Err::<(), u64>(e),
        Ok(evs) => res is Ok && !(l is OneRtt) && ev == evs && events_ok(v, evs) && (!(t.hs.phase is Failed)
            ==> !(v.tls.hs.phase is Failed)),
    }
    // Acceptance (rule 5): TLS's own clause, RFC 8446 §6.2 by way of `on_crypto`.
    &&& res matches Err(e) ==> allowed_tls_err(t.cfg, t.tp, t.hs, l, data, rand, e)
}

/// The state and the log after a call of TLS.
proof fn lemma_called_state(v0: SpecQuicServer, v: SpecQuicServer, l: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        qsg_calls_ok(v0),
        told_upto(v0, l, data, answers(v0.log).len() as int),
        v0.h3s.conn.v_phase_spec() is Open,
        level_rank(l) >= level_rank(v0.level),
        data.len() > 0,
        v == (SpecQuicServer {
            tls: SpecTls { hs: spec_on_crypto(v0.tls.cfg, v0.tls.tp, v0.tls.hs, l, data, rand).0, ..v0.tls },
            log: v0.log.push(fed_entry(l, v0.level, data, rand, spec_on_crypto(v0.tls.cfg, v0.tls.tp, v0.tls.hs, l, data, rand).1)),
            ..v0
        }),
        tls::send_bound::send_pot(v.tls.hs.phase) <= v0.h3s.conn.v_tls_left_spec(),
    ensures
        qsg_batch_ok(v),
        kp_step(v0, v),
{
    hide(spec_on_crypto);
    let t0 = v0.tls;
    let e = fed_entry(l, v0.level, data, rand, spec_on_crypto(t0.cfg, t0.tp, t0.hs, l, data, rand).1);
    lemma_fed(t0.cfg, t0.tp, t0.hs, l, data, rand);
    lemma_log_fed(v0.log, l, v0.level, data, rand, e->Fed_out);
    lemma_other_kept(v0.log, e, v0.keys, t0.cfg, t0.tp);
    lemma_secrets_new(v0.log.push(e), t0, l, data, rand);
    assert(qsg_new_data_ok(v.log, v.tls)) by {
        lemma_new_data_push(v0.log, v0.tls, v.tls, e);
    }
    lemma_core_tls(v0, v);
    if kp_ok(v0) && !(l is OneRtt) {
        lemma_fed_next(v0, l, data, answers(v0.log).len() as int);
    }
    lemma_kp_logged(v0, v, e);
}

/// The events of a call of TLS.
proof fn lemma_called_events(v0: SpecQuicServer, v: SpecQuicServer, l: Level, data: Seq<u8>, rand: Seq<u8>, evs: Seq<SpecTlsEvent>)
    requires
        qsg_calls_ok(v0),
        data.len() > 0,
        v.h3s == v0.h3s,
        v.tls == (SpecTls { hs: spec_on_crypto(v0.tls.cfg, v0.tls.tp, v0.tls.hs, l, data, rand).0, ..v0.tls }),
        v.log == v0.log.push(fed_entry(l, v0.level, data, rand, spec_on_crypto(v0.tls.cfg, v0.tls.tp, v0.tls.hs, l, data, rand).1)),
        spec_on_crypto(v0.tls.cfg, v0.tls.tp, v0.tls.hs, l, data, rand).1 == Ok::<Seq<SpecTlsEvent>, u64>(evs),
        tls_params_fit(evs),
        tls_send_bytes(evs) + tls::send_bound::send_pot(v.tls.hs.phase) <= v0.h3s.conn.v_tls_left_spec(),
    ensures
        !(l is OneRtt),
        events_ok(v, evs),
        !(v0.tls.hs.phase is Failed) ==> !(v.tls.hs.phase is Failed),
{
    hide(spec_on_crypto);
    let t0 = v0.tls;
    let e = fed_entry(l, v0.level, data, rand, spec_on_crypto(t0.cfg, t0.tp, t0.hs, l, data, rand).1);
    lemma_fed(t0.cfg, t0.tp, t0.hs, l, data, rand);
    lemma_hello_order(t0.cfg, t0.tp, t0.hs, l, data, rand);
    lemma_other_kept(v0.log, e, v0.keys, t0.cfg, t0.tp);
    lemma_secrets_new(v0.log.push(e), t0, l, data, rand);
    theorem_new_data_level(t0.cfg, t0.tp, t0.hs, l, data, rand);
    assert(log_no_secrets(v0.log) ==> log_no_secrets(v.log));
    reveal(qsg_new_data_ok);
    reveal(qsg_phase_ok);
    reveal(qsg_known_ok);
    reveal(qsg_done_ok);
}

/// `called`, from what `TlsTp::on_crypto` ensures.
proof fn lemma_called(v0: SpecQuicServer, v: SpecQuicServer, l: Level, data: Seq<u8>, rand: Seq<u8>, res: Result<(), u64>,
    ev: Seq<SpecTlsEvent>)
    requires
        qsg_calls_ok(v0),
        told_upto(v0, l, data, answers(v0.log).len() as int),
        v0.h3s.conn.v_phase_spec() is Open,
        level_rank(l) >= level_rank(v0.level),
        data.len() > 0,
        v == (SpecQuicServer {
            tls: v.tls,
            log: v0.log.push(fed_entry(l, v0.level, data, rand, spec_on_crypto(v0.tls.cfg, v0.tls.tp, v0.tls.hs, l, data, rand).1)),
            ..v0
        }),
        tls_step(v0.tls, l, data, rand, v.tls, Seq::empty(), ev, res),
        res matches Err(e) ==> allowed_tls_err(v0.tls.cfg, v0.tls.tp, v0.tls.hs, l, data, rand, e),
        tls_send_bytes(ev) <= send_max(l),
        tls_params_fit(ev),
        tls_send_bytes(ev) + tls::send_bound::send_pot(v.tls.hs.phase) <= tls::send_bound::send_pot(v0.tls.hs.phase),
    ensures
        called(v0, v, l, data, rand, res, ev),
{
    hide(spec_on_crypto);
    let t = v0.tls;
    let out = spec_on_crypto(t.cfg, t.tp, t.hs, l, data, rand);
    assert(tls::send_bound::send_pot(t.hs.phase) <= v0.h3s.conn.v_tls_left_spec()) by {
        reveal(qsg_send_ok);
    }
    assert(v.tls == (SpecTls { hs: out.0, ..t }));
    lemma_called_state(v0, v, l, data, rand);
    lemma_told_fed(v0, v, l, v0.level, data, rand);
    if let Ok(evs) = out.1 {
        assert(Seq::<SpecTlsEvent>::empty() + evs =~= evs);
        lemma_called_events(v0, v, l, data, rand, evs);
    }
    reveal(called);
}

/// `feed_tls`'s outcome from `v0` (legacy `feed_tls_b`'s ensures over the view).
#[verifier::opaque]
pub open spec fn feed_tls_post(
    v0: SpecQuicServer,
    v: SpecQuicServer,
    l: Level,
    data: Seq<u8>,
    rt: Seq<u8>,
    was: bool,
    ok: bool,
) -> bool {
    &&& qsg_core_ok(v)
    &&& v == (SpecQuicServer {
        h3s: h3s_moved(v0.h3s, v.h3s),
        tls: v.tls,
        keys: v.keys, kp: v.kp, sec: v.sec,
        level: v.level,
        init_end: v.init_end,
        init_rx: v.init_rx,
        log: v.log,
        ..v0
    })
    &&& kp_step(v0, v)
    &&& v_fed_kept(v.h3s.conn, v0.h3s.conn)
    &&& v.h3s.conn.v_out_log() == v0.h3s.conn.v_out_log()
    &&& v.tls.cfg == v0.tls.cfg
    &&& ok && !(v0.tls.hs.phase is Failed) ==> !(v.tls.hs.phase is Failed)
    &&& v.tls.hs.phase is Failed && !(v0.tls.hs.phase is Failed) && !was ==> v.keys[2] is None
    &&& was ==> v.keys[2] == v0.keys[2]
    &&& ok == (v.h3s.conn.v_phase_spec() is Open)
    // Acceptance (P7): a stop only for a TLS alert `allowed_tls_err` allows, closed with its report code, or for a
    // refusal of its events' application.
    &&& !ok ==> v.h3s.conn.v_phase_spec() is Closing && (v.h3s.conn.v_close_spec() matches Some((false, code, why))
        && why == Seq::<u8>::empty() && allowed_qs_feed_err(v0, v.tls.hs, v0.tls.cfg, v0.tls.tp, l, data, rt, code))
    // Rule 6: every TLS failure closes so (RFC 9001 §4.8, RFC 8446 §6.2).
    &&& spec_on_crypto(v0.tls.cfg, v0.tls.tp, v0.tls.hs, l, data, rt).1 matches Err(e) ==> !ok
        && v.h3s.conn.v_close_spec() == Some((false, v_report_code(e), Seq::<u8>::empty()))
}

/// `allowed_qs_feed_err`'s TLS branch: TLS's own alert.
pub proof fn lemma_feed_refusal_err(w: SpecQuicServer, h: SpecServerHs, l: Level, data: Seq<u8>, rand: Seq<u8>, e: u64)
    requires
        spec_on_crypto(w.tls.cfg, w.tls.tp, w.tls.hs, l, data, rand).1 == Err::<Seq<SpecTlsEvent>, u64>(e),
    ensures
        allowed_qs_feed_err(w, h, w.tls.cfg, w.tls.tp, l, data, rand, v_report_code(e)),
{
}

/// `allowed_qs_feed_err`'s events branch: a refusal of the batch on the state after TLS's step.
pub proof fn lemma_feed_refusal_ok(
    w: SpecQuicServer,
    v1: SpecQuicServer,
    l: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
    dv: Seq<SpecTlsEvent>,
    code: u64,
)
    requires
        spec_on_crypto(w.tls.cfg, w.tls.tp, w.tls.hs, l, data, rand).1 == Ok::<Seq<SpecTlsEvent>, u64>(dv),
        v1 == (SpecQuicServer { tls: v1.tls, log: v1.log, ..w }),
        v1.tls == (SpecTls { hs: spec_on_crypto(w.tls.cfg, w.tls.tp, w.tls.hs, l, data, rand).0, ..w.tls }),
        allowed_qs_apply_err(v1, dv, code),
    ensures
        allowed_qs_feed_err(w, v1.tls.hs, w.tls.cfg, w.tls.tp, l, data, rand, code),
{
    let s2 = SpecQuicServer { tls: SpecTls { hs: v1.tls.hs, ..w.tls }, ..w };
    assert(allowed_qs_apply_err(s2, dv, code) == allowed_qs_apply_err(v1, dv, code));
}

/// `feed`'s charge: the read, TLS's step and its events, and the read buffer's free.
pub open spec fn x_feed(l: Level, max: nat) -> nat {
    x_feed_read(max) + x_feed_tls(l, max) + 1
}

/// What `feed` reads of the CRYPTO read of level `k`, up to `max`: the fed bound, the drained level, the backlog's
/// fall and D6's induction step.
#[verifier::spinoff_prover]
pub proof fn lemma_read_feed(o: SpecConn, c: SpecConn, k: PacketKind, max: u64, out: Seq<u8>)
    requires
        conn_step_crypto_read(o, c, k, max, Seq::empty(), out),
        conn_inv(o),
        conn_inv(c),
    ensures
        v_fed_kept(c, o),
        c.v_phase_spec() is Open && o.v_crypto_contiguous_spec(k) <= o.v_crypto_base_spec(k) + max
            ==> v_crypto_drained(c, k),
        o.v_phase_spec() is Open ==> c.v_crypto_backlog() + v_crypto_read_len(o, k, max) <= o.v_crypto_backlog(),
        c.v_phase_spec() is Open && o.v_crypto_held(k) <= quic::crypto_stream::MAX_CRYPTO_BUFFER + max
            ==> c.v_crypto_held(k) <= quic::crypto_stream::MAX_CRYPTO_BUFFER,
{
    lemma_read_elim(c, o, Some(k));
    lemma_unfold_v_read_same(c, o);
    lemma_done_same(c, o);
    reveal(conn_rec_kept);
    if c.v_phase_spec() is Open && o.v_crypto_held(k) <= quic::crypto_stream::MAX_CRYPTO_BUFFER + max {
        if out.len() < max {
            assert(v_crypto_drained(c, k));
        }
    }
}

/// `feed_read`'s bytes are the next of the client's stream: read, and not yet given to TLS.
#[verifier::spinoff_prover]
pub proof fn lemma_read_told(v0: SpecQuicServer, w: SpecQuicServer, l: Level, max: u64, out: Seq<u8>)
    requires
        qsg_core_ok(v0),
        conn_inv(v0.h3s.conn),
        conn_step_crypto_read(v0.h3s.conn, w.h3s.conn, level_kind(l), max, Seq::empty(), out),
        w == (SpecQuicServer { h3s: w.h3s, fed_i: w.fed_i, fed_h: w.fed_h, ..v0 }),
        w.v_fed_spec(Level::Initial) == v0.v_fed_spec(Level::Initial) + (if l is Initial { out.len() } else { 0 }),
        w.v_fed_spec(Level::Handshake) == v0.v_fed_spec(Level::Handshake) + (if l is Handshake { out.len() } else { 0 }),
    ensures
        told_upto(w, l, out, answers(w.log).len() as int),
{
    let (c, o, k) = (w.h3s.conn, v0.h3s.conn, level_kind(l));
    lemma_read_elim(c, o, Some(k));
    lemma_unfold_v_crypto_kept_but(c, o, Some(k));
    lemma_kept_told(c, o, Some(k), 0);
    reveal(qsg_fed_ok);
    if out.len() > 0 && !(l is OneRtt) {
        assert(o.v_phase_spec() is Open);
        if !o.v_live(k) {
            assert(v_crypto_drained(o, k));
        }
    }
    lemma_told_read(v0, w, l, out);
}

/// What `feed` knows of its read: `feed_read`'s step from `v0` to `w`, read through `lemma_read_feed`.
#[verifier::opaque]
pub open spec fn feed_read_post(v0: SpecQuicServer, w: SpecQuicServer, l: Level, max: nat, data: Seq<u8>) -> bool {
    &&& w == (SpecQuicServer { h3s: h3s_moved(v0.h3s, w.h3s), fed_i: w.fed_i, fed_h: w.fed_h, ..v0 })
    &&& w.v_fed_spec(l) == v0.v_fed_spec(l) + (if l is OneRtt { 0 } else { data.len() })
    &&& data.len() <= max
    &&& data == v_crypto_read_bytes(v0.h3s.conn, level_kind(l), data.len())
    &&& w.h3s.conn.v_phase_spec() == v0.h3s.conn.v_phase_spec()
    &&& w.h3s.conn.v_read_same(v0.h3s.conn)
    &&& w.h3s.conn.v_out_log() == v0.h3s.conn.v_out_log()
    &&& v_fed_kept(w.h3s.conn, v0.h3s.conn)
    &&& w.h3s.conn.v_phase_spec() is Open && v0.h3s.conn.v_crypto_contiguous_spec(level_kind(l))
        <= v0.h3s.conn.v_crypto_base_spec(level_kind(l)) + max ==> v_crypto_drained(w.h3s.conn, level_kind(l))
    &&& v0.h3s.conn.v_phase_spec() is Open ==> w.h3s.conn.v_crypto_backlog() + v_crypto_read_len(
        v0.h3s.conn,
        level_kind(l),
        max as u64,
    ) <= v0.h3s.conn.v_crypto_backlog()
    &&& w.h3s.conn.v_phase_spec() is Open && v0.h3s.conn.v_crypto_held(level_kind(l)) <= MAX_CRYPTO_BUFFER + max
        ==> w.h3s.conn.v_crypto_held(level_kind(l)) <= MAX_CRYPTO_BUFFER
}

/// `feed` with nothing read: `qs_ensures_feed` of the read alone.
pub proof fn lemma_feed_empty(v0: SpecQuicServer, w: SpecQuicServer, l: Level, now: u64, r: SpecRand, was: bool,
    max: nat, data: Seq<u8>)
    requires
        feed_read_post(v0, w, l, max, data),
        data.len() == 0,
        cids_kept(v0.h3s.conn, w.h3s.conn),
    ensures
        qs_ensures_feed(v0, w, l, now, r, was, max, true, w, data),
        kp_step(v0, w),
        // `feed`'s frame (as in `lemma_feed_full`).
        w.tls.cfg == v0.tls.cfg,
        w == (SpecQuicServer {
            h3s: h3s_moved(v0.h3s, w.h3s),
            tls: w.tls,
            keys: w.keys, kp: w.kp, sec: w.sec,
            level: w.level,
            init_end: w.init_end,
            fed_i: w.fed_i,
            fed_h: w.fed_h,
            init_rx: w.init_rx,
            log: w.log,
            ..v0
        }),
{
    reveal(feed_read_post);
    lemma_kp_same(v0, w);
}

/// `feed` with bytes read and handed to TLS: `qs_ensures_feed` of the read, then `feed_tls`.
pub proof fn lemma_feed_full(v0: SpecQuicServer, w: SpecQuicServer, v: SpecQuicServer, l: Level, now: u64,
    r: SpecRand, was: bool, max: nat, data: Seq<u8>, ok: bool)
    requires
        feed_read_post(v0, w, l, max, data),
        feed_tls_post(w, v, l, data, r.tls, was, ok),
        cids_kept(v0.h3s.conn, w.h3s.conn),
        conn_cids_by(w.h3s.conn, v.h3s.conn, qs_rand_cids(r)),
    ensures
        qs_ensures_feed(v0, v, l, now, r, was, max, ok, w, data),
        kp_step(v0, v),
        // `feed`'s frame (here so `feed` needs neither post's body: rlimit headroom, NEEDS-2).
        qsg_core_ok(v),
        v.tls.cfg == v0.tls.cfg,
        v == (SpecQuicServer {
            h3s: h3s_moved(v0.h3s, v.h3s),
            tls: v.tls,
            keys: v.keys, kp: v.kp, sec: v.sec,
            level: v.level,
            init_end: v.init_end,
            fed_i: v.fed_i,
            fed_h: v.fed_h,
            init_rx: v.init_rx,
            log: v.log,
            ..v0
        }),
{
    reveal(feed_read_post);
    reveal(feed_tls_post);
    lemma_kp_same(v0, w);
    lemma_kp_step_trans(v0, w, v);
    lemma_fed_kept_trans(v.h3s.conn, w.h3s.conn, v0.h3s.conn);
    lemma_cids_by_trans(v0.h3s.conn, w.h3s.conn, v.h3s.conn, qs_rand_cids(r));
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3sKpApi> QuicServerG<'a, C, T, H, S> {
    /// At most `max` of level `l`'s in-order CRYPTO bytes, by move, counted in the fed counts.
    #[verifier::spinoff_prover]
    pub(super) fn feed_read(&mut self, l: Level, max: usize, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<u8>)
        requires
            old(self).s.wf(),
            qsg_core_ok(old(self).view()),
            level_rank(l) >= level_rank(old(self).view().level),
            max <= MAX_FEED,
            old(b).n() >= x_feed_read(max as nat),
        ensures
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).keys == old(self).keys,
            final(self).view() == (SpecQuicServer {
                h3s: h3s_moved(old(self).view().h3s, final(self).view().h3s),
                fed_i: final(self).view().fed_i,
                fed_h: final(self).view().fed_h,
                ..old(self).view()
            }),
            conn_step_crypto_read(
                old(self).view().h3s.conn,
                final(self).view().h3s.conn,
                level_kind(l),
                max as u64,
                Seq::empty(),
                r@,
            ),
            h3s_conn_only(old(self).view().h3s, final(self).view().h3s),
            final(self).view().v_fed_spec(l) == old(self).view().v_fed_spec(l) + (if l is OneRtt { 0 } else { r@.len() }),
            qsg_calls_ok(final(self).view()),
            told_upto(final(self).view(), l, r@, answers(final(self).view().log).len() as int),
            r.wf(),
            r@.len() <= max,
            old(b).n() - final(b).n() <= x_feed_read(max as nat),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            lemma_h3s_cost_values();
            assert(v_crypto_read_len(v0.h3s.conn, level_kind(l), max as u64) <= max);
        }
        let k = kind(l);
        let r = self.s.crypto_read(k, max as u64, Tracked(b));
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        // Bounds the count: what TLS has been handed is the stream up to the read offset.
        let _ = self.s.crypto_end(k, Tracked(b));
        proof {
            let c = self.view().h3s.conn;
            let o = v0.h3s.conn;
            lemma_read_elim(c, o, Some(k));
            reveal(qsg_fed_ok);
            if r@.len() > 0 {
                assert(o.v_phase_spec() is Open);
                if !o.v_live(k) {
                    assert(v_crypto_drained(o, k));
                }
                assert(c.v_crypto_base_spec(k) <= c.v_crypto_end_spec(k));
            }
        }
        if r.len() > 0 {
            match l {
                Level::Initial => self.fed_i = self.fed_i + r.len() as u64,
                Level::Handshake => self.fed_h = self.fed_h + r.len() as u64,
                Level::OneRtt => {},
            }
        }
        proof {
            lemma_tp_kept_same(self.view().h3s.conn, v0.h3s.conn);
            lemma_core_read(v0, self.view(), l, r@.len());
            lemma_read_told(v0, self.view(), l, max as u64, r@);
        }
        r
    }

    /// TLS's step on `data` at `l`, logged: its result and events, by move.
    fn tls_call(&mut self, l: Level, data: &CapVec<u8>, r: &Rand, Tracked(b): Tracked<&mut Budget>) -> (res: (
        Result<(), u64>,
        CapVec<TlsEvent>,
    ))
        requires
            old(self).tls.wf(),
            data.wf(),
            qsg_calls_ok(old(self).view()),
            told_upto(old(self).view(), l, data@, answers(old(self).view().log).len() as int),
            old(self).view().h3s.conn.v_phase_spec() is Open,
            level_rank(l) >= level_rank(old(self).view().level),
            0 < data@.len() <= MAX_FEED,
            old(b).n() >= x_tls_tp(data@.len() as nat),
        ensures
            final(self).s == old(self).s,
            final(self).tls.wf(),
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).keys == old(self).keys,
            final(self).view() == (SpecQuicServer {
                tls: final(self).view().tls,
                log: final(self).view().log,
                ..old(self).view()
            }),
            called(old(self).view(), final(self).view(), l, data@, r.tls@, res.0, tls_events(res.1@)),
            // Rule 5: TLS refuses only what `allowed_tls_err` names.
            res.0 matches Err(e) ==> allowed_tls_err(old(self).view().tls.cfg, old(self).view().tls.tp, old(self).view().tls.hs, l, data@, r.tls@, e),
            res.1.wf(),
            res.1@.len() <= EV_CAP,
            final(self).tls.ready(tls_events(res.1@)),
            old(b).n() - final(b).n() <= x_tls_tp(data@.len() as nat),
    {
        hide(spec_on_crypto);
        let ghost v0 = self.view();
        let ghost t0 = v0.tls;
        let ghost e = fed_entry(l, self.level, data@, r.tls@, spec_on_crypto(t0.cfg, t0.tp, t0.hs, l, data@, r.tls@).1);
        self.log = Ghost(self.log@.push(e));
        let res = self.tls.on_crypto(l, data.as_slice(), &r.tls, Tracked(b));
        proof {
            lemma_called(v0, self.view(), l, data@, r.tls@, res.0, tls_events(res.1@));
        }
        res
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.8
    //# A TLS alert is converted into a QUIC connection error.  The
    //# AlertDescription value is added to 0x0100 to produce a QUIC error
    //# code from the range reserved for CRYPTO_ERROR; see Section 20.1 of
    //# [QUIC-TRANSPORT].
    /// TLS failed: the 1-RTT keys go unless the handshake had completed (RFC 8446 §6), and the connection closes
    /// with the alert's code (RFC 9001 §4.8).
    #[verifier::spinoff_prover]
    fn tls_failed(&mut self, code: u64, was: bool, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            qsg_batch_ok(old(self).view()),
            told(old(self).view()),
            old(b).n() >= k_bytes(0),
        ensures
            // N9 (SCT-R10): no CID issued, none polled.
            cids_kept(old(self).view().h3s.conn, final(self).view().h3s.conn),
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).view() == (SpecQuicServer {
                h3s: h3s_moved(old(self).view().h3s, final(self).view().h3s),
                keys: final(self).view().keys, kp: final(self).view().kp, sec: final(self).view().sec,
                ..old(self).view()
            }),
            qsg_core_ok(final(self).view()),
            v_fed_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            !(final(self).view().h3s.conn.v_phase_spec() is Open),
            old(self).view().h3s.conn.v_phase_spec() is Open ==> final(self).view().h3s.conn.v_phase_spec() is Closing,
            old(self).view().h3s.conn.v_phase_spec() is Open ==> final(self).view().h3s.conn.v_close_spec() == Some(
                (false, v_report_code(code), Seq::<u8>::empty()),
            ),
            kp_step(old(self).view(), final(self).view()),
            !was ==> final(self).view().keys[2] is None,
            was ==> final(self).view().keys[2] == old(self).view().keys[2],
            old(b).n() - final(b).n() <= k_bytes(0),
    {
        //= https://www.rfc-editor.org/rfc/rfc8446#section-6
        //# Servers and
        //# clients MUST forget the secret values and keys established in failed
        //# connections, with the exception of the PSKs associated with session
        //# tickets, which SHOULD be discarded if possible.
        let ghost v0 = self.view();
        if !was {
            forget_pair(&mut self.keys[2]);
            self.kp = None;
            forget_sec(&mut self.sec);
        }
        let rc = if code <= 0x3fff_ffff_ffff_ffff { code } else { INTERNAL_ERROR };
        proof {
            assert(self.keys.deep_view()[2] == self.keys@[2].deep_view());
            assert(v0.keys[2] == old(self).keys@[2].deep_view());
            assert(self.keys.deep_view()[1] == self.keys@[1].deep_view());
            assert(v0.keys[1] == old(self).keys@[1].deep_view());
            lemma_ext_refl(v0.log);
            lemma_no_rx_refl(v0.log);
            if kp_ok(v0) {
                lemma_held_forget(v0.log, v0.keys, self.view().keys, v0.tls.cfg, v0.tls.tp);
            }
        }
        self.shut(rc, now, Tracked(b));
        proof {
            if kp_ok(v0) {
                lemma_taken_kept(self.view().h3s.conn, v0.h3s.conn, v0.log);
            }
            lemma_upto_kept(v0, self.view(), answers(v0.log).len() as int);
        }
    }

    /// TLS failed on `data`: `feed_tls`'s stop with the alert's code.
    #[verifier::spinoff_prover]
    fn feed_tls_err(&mut self, code: u64, was: bool, now: u64, Ghost(v0): Ghost<SpecQuicServer>, Ghost(l): Ghost<Level>,
        Ghost(data): Ghost<Seq<u8>>, Ghost(rt): Ghost<Seq<u8>>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            qsg_batch_ok(old(self).view()),
            told_at(old(self).view(), Seq::empty(), 0),
            old(self).view() == (SpecQuicServer { tls: old(self).view().tls, log: old(self).view().log, ..v0 }),
            old(self).view().tls == (SpecTls {
                hs: spec_on_crypto(v0.tls.cfg, v0.tls.tp, v0.tls.hs, l, data, rt).0,
                ..v0.tls
            }),
            spec_on_crypto(v0.tls.cfg, v0.tls.tp, v0.tls.hs, l, data, rt).1 == Err::<Seq<SpecTlsEvent>, u64>(code),
            kp_step(v0, old(self).view()),
            v0.h3s.conn.v_phase_spec() is Open,
            was ==> l is OneRtt,
            old(b).n() >= k_bytes(0),
        ensures
            // N9 (SCT-R10): no CID issued, none polled.
            cids_kept(old(self).view().h3s.conn, final(self).view().h3s.conn),
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            feed_tls_post(v0, final(self).view(), l, data, rt, was, false),
            old(b).n() - final(b).n() <= k_bytes(0),
    {
        let ghost v1 = self.view();
        proof {
            lemma_told_end(v1, Seq::empty());
        }
        self.tls_failed(code, was, now, Tracked(b));
        proof {
            lemma_kp_step_trans(v0, v1, self.view());
            lemma_feed_refusal_err(v0, self.view().tls.hs, l, data, rt, code);
            reveal(feed_tls_post);
        }
    }

    /// TLS's events on `data` applied: `feed_tls`'s outcome when TLS succeeded.
    #[verifier::spinoff_prover]
    fn feed_tls_ok(&mut self, ev: &CapVec<TlsEvent>, was: bool, now: u64, r: &Rand, Ghost(v0): Ghost<SpecQuicServer>,
        Ghost(l): Ghost<Level>, Ghost(data): Ghost<Seq<u8>>, Tracked(b): Tracked<&mut Budget>) -> (ok: bool)
        requires
            old(self).s.wf(),
            old(self).tls.wf(),
            ev.wf(),
            ev@.len() <= EV_CAP,
            tls_send_bytes(tls_events(ev@)) <= send_max(l),
            old(self).tls.ready(tls_events(ev@)),
            qsg_batch_ok(old(self).view()),
            told_at(old(self).view(), tls_events(ev@), 0),
            old(self).view() == (SpecQuicServer { tls: old(self).view().tls, log: old(self).view().log, ..v0 }),
            kp_step(v0, old(self).view()),
            old(self).view().tls == (SpecTls {
                hs: spec_on_crypto(v0.tls.cfg, v0.tls.tp, v0.tls.hs, l, data, r.tls@).0,
                ..v0.tls
            }),
            spec_on_crypto(v0.tls.cfg, v0.tls.tp, v0.tls.hs, l, data, r.tls@).1 == Ok::<Seq<SpecTlsEvent>, u64>(
                tls_events(ev@),
            ),
            !(l is OneRtt),
            was ==> l is OneRtt,
            !(v0.tls.hs.phase is Failed) ==> !(old(self).view().tls.hs.phase is Failed),
            events_ok(old(self).view(), tls_events(ev@)),
            v0.h3s.conn.v_phase_spec() is Open,
            old(b).n() >= x_apply(EV_CAP as nat, send_max(l)),
        ensures
            // N9 (SCT-R10): the CIDs issued are the draws' only, none polled.
            conn_cids_by(old(self).view().h3s.conn, final(self).view().h3s.conn, qs_rand_cids(qs_rand(*r))),
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            feed_tls_post(v0, final(self).view(), l, data, r.tls@, was, ok),
            // Every byte TLS sent is queued, in order (`batch_sent`).
            ok ==> batch_sent(final(self).view().h3s.conn, v0.h3s.conn, tls_events(ev@)),
            old(b).n() - final(b).n() <= x_apply(EV_CAP as nat, send_max(l)),
    {
        let ghost v1 = self.view();
        proof {
            lemma_apply_le(ev@.len(), tls_send_bytes(tls_events(ev@)), EV_CAP as nat, send_max(l));
        }
        let ok = self.apply(ev, now, r, Tracked(b));
        proof {
            if !ok {
                let code = self.view().h3s.conn.v_close_spec().unwrap().1;
                lemma_feed_refusal_ok(v0, v1, l, data, r.tls@, tls_events(ev@), code);
            }
            lemma_kp_step_trans(v0, v1, self.view());
            reveal(feed_tls_post);
        }
        ok
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.8
    //# A TLS alert is converted into a QUIC connection error.  The
    //# AlertDescription value is added to 0x0100 to produce a QUIC error
    //# code from the range reserved for CRYPTO_ERROR; see Section 20.1 of
    //# [QUIC-TRANSPORT].
    /// The bytes `data` of level `l` to TLS, then its events applied.
    #[verifier::spinoff_prover]
    pub(super) fn feed_tls(&mut self, l: Level, data: &CapVec<u8>, now: u64, r: &Rand, was: bool,
        Tracked(b): Tracked<&mut Budget>) -> (ok: bool)
        requires
            old(self).s.wf(),
            old(self).tls.wf(),
            data.wf(),
            qsg_calls_ok(old(self).view()),
            told_upto(old(self).view(), l, data@, answers(old(self).view().log).len() as int),
            level_rank(l) >= level_rank(old(self).view().level),
            was ==> l is OneRtt,
            0 < data@.len() <= MAX_FEED,
            old(self).view().h3s.conn.v_phase_spec() is Open,
            old(b).n() >= x_feed_tls(l, data@.len() as nat),
        ensures
            // N9 (SCT-R10): the CIDs issued are the draws' only, none polled.
            conn_cids_by(old(self).view().h3s.conn, final(self).view().h3s.conn, qs_rand_cids(qs_rand(*r))),
            final(self).s.wf(),
            final(self).tls.wf(),
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            feed_tls_post(old(self).view(), final(self).view(), l, data@, r.tls@, was, ok),
            // Every byte TLS sent in answer is queued, in order (`batch_sent`).
            ok ==> batch_sent(
                final(self).view().h3s.conn,
                old(self).view().h3s.conn,
                spec_on_crypto(old(self).view().tls.cfg, old(self).view().tls.tp, old(self).view().tls.hs, l, data@, r.tls@).1->Ok_0,
            ),
            old(b).n() - final(b).n() <= x_feed_tls(l, data@.len() as nat),
    {
        let ghost v0 = self.view();
        let (tr, ev) = self.tls_call(l, data, r, Tracked(b));
        proof {
            reveal(called);
        }
        // The events drop at the end of this call: one unit per allocation (ruling QSG-R7).
        tick(Tracked(b), EV_CAP as u64 + 1);
        match tr {
            Err(code) => {
                proof {
                    lemma_cost_floor(0, 0, 0);
                    lemma_h3s_cost_values();
                    assert(x_apply(EV_CAP as nat, send_max(l)) >= k_bytes(0));
                }
                self.feed_tls_err(code, was, now, Ghost(v0), Ghost(l), Ghost(data@), Ghost(r.tls@), Tracked(b));
                false
            },
            Ok(()) => self.feed_tls_ok(&ev, was, now, r, Ghost(v0), Ghost(l), Ghost(data@), Tracked(b)),
        }
    }

    /// `feed_read`, its buffer's free, and what `feed` reads of it (`feed_read_post`).
    #[verifier::spinoff_prover]
    fn feed_read_p(&mut self, l: Level, max: usize, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<u8>)
        requires
            old(self).s.wf(),
            qsg_core_ok(old(self).view()),
            level_rank(l) >= level_rank(old(self).view().level),
            max <= MAX_FEED,
            old(b).n() >= x_feed_read(max as nat) + 1,
        ensures
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).view() == (SpecQuicServer {
                h3s: h3s_moved(old(self).view().h3s, final(self).view().h3s),
                fed_i: final(self).view().fed_i,
                fed_h: final(self).view().fed_h,
                ..old(self).view()
            }),
            qsg_calls_ok(final(self).view()),
            told_upto(final(self).view(), l, r@, answers(final(self).view().log).len() as int),
            feed_read_post(old(self).view(), final(self).view(), l, max as nat, r@),
            cids_kept(old(self).view().h3s.conn, final(self).view().h3s.conn),
            r@.len() > 0 ==> final(self).view().h3s.conn.v_phase_spec() is Open,
            r.wf(),
            r@.len() <= max,
            old(b).n() - final(b).n() <= x_feed_read(max as nat) + 1,
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
        }
        let data = self.feed_read(l, max, Tracked(b));
        let ghost w = self.view();
        proof {
            self.s.lemma_wf();
            lemma_read_feed(v0.h3s.conn, w.h3s.conn, level_kind(l), max as u64, data@);
            assert(feed_read_post(v0, w, l, max as nat, data@)) by {
                reveal(feed_read_post);
            }
            lemma_read_elim(w.h3s.conn, v0.h3s.conn, Some(level_kind(l)));
        }
        // The read buffer drops at the end of `feed`: one allocation.
        tick(Tracked(b), 1);
        data
    }

    /// At most `max` of level `l`'s in-order CRYPTO bytes to TLS (`feed_read`, then `feed_tls`), and the witness of
    /// its acceptance clause: the server after the read and the bytes read.
    #[verifier::spinoff_prover]
    pub(super) fn feed(&mut self, l: Level, now: u64, r: &Rand, was: bool, max: usize, Tracked(b): Tracked<&mut Budget>)
        -> (res: (bool, Ghost<(SpecQuicServer, Seq<u8>)>))
        requires
            old(self).s.wf(),
            old(self).tls.wf(),
            qsg_core_ok(old(self).view()),
            level_rank(l) >= level_rank(old(self).view().level),
            was ==> l is OneRtt,
            max <= MAX_FEED,
            old(b).n() >= x_feed(l, max as nat),
        ensures
            final(self).view().tls.cfg == old(self).view().tls.cfg,
            final(self).s.wf(),
            final(self).tls.wf(),
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            qsg_core_ok(final(self).view()),
            final(self).view() == (SpecQuicServer {
                h3s: h3s_moved(old(self).view().h3s, final(self).view().h3s),
                tls: final(self).view().tls,
                keys: final(self).view().keys, kp: final(self).view().kp, sec: final(self).view().sec,
                level: final(self).view().level,
                init_end: final(self).view().init_end,
                fed_i: final(self).view().fed_i,
                fed_h: final(self).view().fed_h,
                init_rx: final(self).view().init_rx,
                log: final(self).view().log,
                ..old(self).view()
            }),
            qs_ensures_feed(old(self).view(), final(self).view(), l, now, qs_rand(*r), was, max as nat, res.0, res.1@.0,
                res.1@.1),
            kp_step(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_feed(l, max as nat),
    {
        hide(qs_ensures_feed);
        let ghost v0 = self.view();
        let data = self.feed_read_p(l, max, Tracked(b));
        let ghost w = self.view();
        if data.len() == 0 {
            proof {
                lemma_gap_none(w, l, data@, answers(w.log).len() as int);
                lemma_feed_empty(v0, w, l, now, qs_rand(*r), was, max as nat, data@);
            }
            return (true, Ghost((w, data@)));
        }
        proof {
            lemma_feed_tls_le(l, data@.len() as nat, max as nat);
        }
        let ok = self.feed_tls(l, &data, now, r, was, Tracked(b));
        proof {
            lemma_feed_full(v0, w, self.view(), l, now, qs_rand(*r), was, max as nat, data@, ok);
        }
        (ok, Ghost((w, data@)))
    }
}

} // verus!
