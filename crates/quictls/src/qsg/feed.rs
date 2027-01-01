//! `feed` (legacy `QuicServer::feed_b`): a level's next in-order CRYPTO bytes to TLS. `feed_read` reads them through
//! `H3ServerApi::crypto_read` and counts them; `feed_tls` hands them to `TlsApi::on_crypto` and applies its events.
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_order::*;
use vstd::prelude::*;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_fed::*;
use crate::api_spec::qs_heard::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::tls_broke::*;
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
#[cfg(verus_keep_ghost)]
use super::rx::*;
use super::*;
use byteq::budget::{tick, Budget};
use tls::api_spec::SpecTls;
#[cfg(verus_keep_ghost)]
use tls::{api::tls_params_fit, api_spec::{tls_next, tls_step}};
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
#[cfg(verus_keep_ghost)]
use crate::api_spec::tls_stop::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_hs_known_same;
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
use tls::rfc8446::rfc8446_server;
#[cfg(verus_keep_ghost)]
use tls::rfc8446_run::{lemma_next_rx, lemma_next_secrets, secrets_all};
#[cfg(verus_keep_ghost)]
use tls::config::SpecCertChain;

#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_tls::*;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::api_spec::mem_ask::*;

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
pub proof fn lemma_core_tls(v0: SpecQuicServer, v1: SpecQuicServer, l: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        qsg_owed_ok(v0, l, data),
        !(v0.tls.wire.out is Alert),
        log_ext(v0.log, v1.log),
        v1.tls == tls_next(v0.tls, l, data, rand),
        qsg_log_ok(v1.log),
        unkeyed_ok(v1.log, v1.tls.hs.phase),
        qsg_new_data_ok(v1.log, v1.tls),
        v1 == (SpecQuicServer { tls: v1.tls, log: v1.log, ..v0 }),
        super::out::qsg_out_ok(v0.h3s.conn, v1.tls.wire),
        super::out::qsg_tp_ok(v0.h3s.conn, v1.tls),
        spec_rank(v1.tls.hs.phase) <= spec_rank(v0.tls.hs.phase),
        tls::send_bound::send_pot(v1.tls.hs.phase) <= v0.h3s.conn.v_tls_left_spec(),
        secrets_kept(v0.tls.wire, v1.tls.wire),
    ensures
        qsg_batch_ok(v1),
{
    reveal(secrets_kept);
    lemma_rx_tls(v0.h3s.conn, v0.tls, l, data, rand, v0.fed_i, v0.fed_h);
    crate::api_spec::qs_keyed::lemma_wrote_log(v0.h3s.conn, v0.log, v1.log);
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
    &&& tls_called(v0, v, l, data, rand, res, ev)
    &&& told_at(v, match out.1 {
        Ok(evs) => evs,
        Err(_) => Seq::empty(),
    }, 0)
    &&& tls_send_bytes(ev) <= send_max(l)
    &&& kp_step(v0, v)
    &&& match out.1 {
        Err(e) => res == Err::<(), u64>(e),
        Ok(evs) => res is Ok && !(l is OneRtt) && ev == evs && events_ok(v, evs),
    }
    // The log gives the alert as the reason to close.
    &&& res matches Err(e) ==> tls_broke(v.tls.cfg, v.tls.tp, v.log, v.h3s.conn.v_client_scid_spec(), v_report_code(e))
    // Acceptance (rule 5): TLS's own clause, RFC 8446 §6.2 by way of `on_crypto`.
    &&& res matches Err(e) ==> allowed_tls_err(t.cfg, t.tp, t.hs, l, data, rand, e)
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
    &&& kp_ok(v0) ==> tls_told(v0, v)
    &&& v_fed_kept(v.h3s.conn, v0.h3s.conn)
    &&& v.h3s.conn.now == v0.h3s.conn.now
    &&& ended_ok(v0) ==> ended_ok(v)
    &&& h3s_conn_only(v0.h3s, v.h3s)
    &&& v.h3s.conn.v_out_log() == v0.h3s.conn.v_out_log()
    &&& v.tls == tls_next(v0.tls, l, data, rt)
    &&& log_by(v0.log, v.log, None, rt)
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
    &&& tls_exact(v0, v, l, data, rt, ok)
}

/// `batch_stop` does not read the log.
pub proof fn lemma_bytes_stop_ok(w: SpecQuicServer, v1: SpecQuicServer, l: Level, data: Seq<u8>, rand: Seq<u8>, dv: Seq<SpecTlsEvent>)
    requires
        spec_on_crypto(w.tls.cfg, w.tls.tp, w.tls.hs, l, data, rand).1 == Ok::<Seq<SpecTlsEvent>, u64>(dv),
        v1 == (SpecQuicServer { tls: v1.tls, log: v1.log, ..w }),
        v1.tls == tls_next(w.tls, l, data, rand),
    ensures
        bytes_stop(w, l, data, rand) == batch_stop(v1, dv),
{
    lemma_kept_refl(w.h3s.conn);
    lemma_read_same_refl(w.h3s.conn);
    lemma_batch_stop_same(with_hs(w, v1.tls.hs), v1, dv);
}

/// A connection's read history is its own.
proof fn lemma_read_same_refl(c: SpecConn)
    ensures
        c.v_read_same(c),
{
    lemma_unfold_v_read_same(c, c);
    lemma_unfold_v_hs_known_same(c, c);
    lemma_unfold_v_tp_same(c, c);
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
        v1.tls == tls_next(w.tls, l, data, rand),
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
pub proof fn lemma_read_feed(o: SpecConn, c: SpecConn, k: PacketKind, max: u64, out: Seq<u8>)
    requires
        conn_step_crypto_read(o, c, k, max, Seq::empty(), out),
        conn_inv(o),
        conn_inv(c),
    ensures
        o.v_phase_spec() is Open ==> out.len() == v_crypto_read_len(o, k, max),
        v_fed_kept(c, o),
        c.v_phase_spec() is Open && o.v_crypto_contiguous_spec(k) <= o.v_crypto_base_spec(k) + max
            ==> v_crypto_drained(c, k),
        o.v_phase_spec() is Open ==> c.v_crypto_backlog() + v_crypto_read_len(o, k, max) <= o.v_crypto_backlog(),
        c.v_phase_spec() is Open && o.v_crypto_held(k) <= quic::crypto_stream::MAX_CRYPTO_BUFFER + max
            ==> c.v_crypto_held(k) <= quic::crypto_stream::MAX_CRYPTO_BUFFER,
{
    quic::api_spec::conn_rx::lemma_rx_run_same(o, c);
    quic::api_spec::conn_on::lemma_on_kept(o, c);
    quic::api_spec::ld_frames::lemma_shed_op(o, c);
    quic::api_spec::numbered::lemma_shut_kept(o, c);
    reveal(quic::conn::conn_rec_kept);
    quic::api_spec::conn_fed::lemma_fed_kept(o, c, None, 0);
    lemma_unfold_v_phase_spec(o);
    lemma_unfold_v_phase_spec(c);
    quic::api_spec::conn_rx::lemma_turned_same(o, c);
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
    if out.len() > 0 && l is OneRtt {
        assert(o.v_crypto_base_spec(k) == read_of(v0.log, l).len()) by {
            reveal(super::rx::qsg_rx_ok);
            reveal(qsg_known_ok);
            reveal(ran_ok);
        }
    }
    lemma_told_read(v0, w, l, out);
}

/// What `feed` knows of its read: `feed_read`'s step from `v0` to `w`, read through `lemma_read_feed`.
#[verifier::opaque]
pub open spec fn feed_read_post(v0: SpecQuicServer, w: SpecQuicServer, l: Level, max: nat, data: Seq<u8>) -> bool {
    &&& w == (SpecQuicServer { h3s: h3s_moved(v0.h3s, w.h3s), fed_i: w.fed_i, fed_h: w.fed_h, ..v0 })
    &&& w.v_fed_spec(l) == v0.v_fed_spec(l) + (if l is OneRtt { 0 } else { data.len() })
    &&& read_exact(v0, w, l, max, data)
    &&& data.len() <= max
    &&& data == v_crypto_read_bytes(v0.h3s.conn, level_kind(l), data.len())
    &&& w.h3s.conn.v_phase_spec() == v0.h3s.conn.v_phase_spec()
    &&& quic::conn::conn_close_kept(v0.h3s.conn, w.h3s.conn)
    &&& w.h3s.conn.v_read_same(v0.h3s.conn)
    &&& w.h3s.conn.hs.local_tp == v0.h3s.conn.hs.local_tp
    &&& w.h3s.conn.v_out_log() == v0.h3s.conn.v_out_log()
    &&& v_fed_kept(w.h3s.conn, v0.h3s.conn)
    &&& w.h3s.conn.now == v0.h3s.conn.now
    &&& crate::api_spec::tls_broke::uncalled(v0, w)
    &&& h3s_conn_only(v0.h3s, w.h3s)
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

/// The handshake is not complete where TLS is to be given Handshake bytes.
pub open spec fn on_level(v: SpecQuicServer, l: Level) -> bool {
    l is Handshake && v.h3s.conn.v_phase_spec() is Open ==> !v.h3s.conn.v_live(PacketKind::OneRtt)
}

proof fn lemma_read_on(v0: SpecQuicServer, w: SpecQuicServer, l: Level, max: nat, data: Seq<u8>)
    requires
        feed_read_post(v0, w, l, max, data),
        on_level(v0, l),
    ensures
        on_level(w, l),
        w.h3s.conn.v_live(PacketKind::OneRtt) == v0.h3s.conn.v_live(PacketKind::OneRtt),
{
    reveal(feed_read_post);
    lemma_unfold_v_read_same(w.h3s.conn, v0.h3s.conn);
    lemma_unfold_v_live(w.h3s.conn, PacketKind::OneRtt);
    lemma_unfold_v_live(v0.h3s.conn, PacketKind::OneRtt);
}

/// The read keeps the key phase's part.
#[verifier::spinoff_prover]
proof fn lemma_read_kp(v0: SpecQuicServer, w: SpecQuicServer, l: Level, max: nat, data: Seq<u8>)
    requires
        feed_read_post(v0, w, l, max, data),
    ensures
        kp_step(v0, w),
{
    hide(kp_slots);
    hide(crate::api_spec::qs_link::link_ok);
    reveal(feed_read_post);
    lemma_kp_same(v0, w);
}

/// `lemma_feed_empty`'s exact close: none, and nothing given (split from it for the rlimit).
proof fn lemma_empty_exact(v0: SpecQuicServer, w: SpecQuicServer, l: Level, rt: Seq<u8>, max: nat, data: Seq<u8>)
    requires
        feed_read_post(v0, w, l, max, data),
        data.len() == 0,
    ensures
        feed_exact(v0, w, l, max, rt, true),
{
    reveal(read_exact);
    reveal(feed_read_post);
}

/// The read took what waited, `max` bytes at most.
proof fn lemma_read_len(v0: SpecQuicServer, w: SpecQuicServer, l: Level, max: nat, data: Seq<u8>)
    requires
        feed_read_post(v0, w, l, max, data),
    ensures
        v0.v_conn_spec().v_phase_spec() is Open ==> data.len() == v_crypto_read_len(v0.v_conn_spec(), level_kind(l), max as u64),
{
    reveal(read_exact);
    reveal(feed_read_post);
}

/// `lemma_feed_empty`'s step (split from it for the rlimit).
proof fn lemma_empty_stepped(v0: SpecQuicServer, w: SpecQuicServer, l: Level, now: u64, r: SpecRand, was: bool, max: nat, data: Seq<u8>)
    requires
        feed_read_post(v0, w, l, max, data),
        data.len() == 0,
        cids_kept(v0.h3s.conn, w.h3s.conn),
    ensures
        qs_ensures_feed(v0, w, l, now, r, was, max, true, w, data),
{
    hide(feed_exact);
    lemma_empty_exact(v0, w, l, r.tls, max, data);
    lemma_read_len(v0, w, l, max, data);
    reveal(feed_read_post);
    lemma_by_refl(v0.log, None, r.tls);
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
    hide(kp_step);
    hide(qs_ensures_feed);
    lemma_read_kp(v0, w, l, max, data);
    lemma_empty_stepped(v0, w, l, now, r, was, max, data);
    reveal(feed_read_post);
}

/// TLS's step keeps its configuration and parameters.
proof fn lemma_next_cfg(t: SpecTls, l: Level, data: Seq<u8>, rand: Seq<u8>)
    ensures
        tls_next(t, l, data, rand).cfg == t.cfg,
        tls_next(t, l, data, rand).tp == t.tp,
{
}

/// `lemma_feed_full`'s step (split from it for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_feed_stepped(v0: SpecQuicServer, w: SpecQuicServer, v: SpecQuicServer, l: Level, now: u64,
    r: SpecRand, was: bool, max: nat, data: Seq<u8>, ok: bool)
    requires
        data.len() > 0,
        feed_read_post(v0, w, l, max, data),
        feed_tls_post(w, v, l, data, r.tls, was, ok),
        cids_kept(v0.h3s.conn, w.h3s.conn),
        conn_cids_by(w.h3s.conn, v.h3s.conn, qs_rand_cids(r)),
    ensures
        qs_ensures_feed(v0, v, l, now, r, was, max, ok, w, data),
{
    reveal(feed_read_post);
    reveal(feed_tls_post);
    lemma_feed_exact(v0, w, v, l, r.tls, max, data, ok);
    lemma_read_len(v0, w, l, max, data);
    lemma_fed_kept_trans(v.h3s.conn, w.h3s.conn, v0.h3s.conn);
    lemma_cids_by_trans(v0.h3s.conn, w.h3s.conn, v.h3s.conn, qs_rand_cids(r));
}

/// `feed` with bytes read and handed to TLS: `qs_ensures_feed` of the read, then `feed_tls`.
pub proof fn lemma_feed_full(v0: SpecQuicServer, w: SpecQuicServer, v: SpecQuicServer, l: Level, now: u64,
    r: SpecRand, was: bool, max: nat, data: Seq<u8>, ok: bool)
    requires
        data.len() > 0,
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
    hide(qs_ensures_feed);
    lemma_feed_stepped(v0, w, v, l, now, r, was, max, data, ok);
    lemma_next_cfg(w.tls, l, data, r.tls);
    lemma_read_kp(v0, w, l, max, data);
    reveal(feed_read_post);
    reveal(feed_tls_post);
    lemma_kp_step_trans(v0, w, v);
}

/// TLS's step on `data` from `v0` to `v1`, with result `res` and events `dv`. Opaque: the exec fns only hand it on.
#[verifier::opaque]
pub open spec fn tls_called(v0: SpecQuicServer, v1: SpecQuicServer, l: Level, data: Seq<u8>, rt: Seq<u8>,
    res: Result<(), u64>, dv: Seq<SpecTlsEvent>) -> bool {
    &&& v1 == (SpecQuicServer { tls: v1.tls, log: v1.log, ..v0 })
    &&& v1.tls == tls_next(v0.tls, l, data, rt)
    &&& secrets_kept(v0.tls.wire, v1.tls.wire)
    &&& log_by(v0.log, v1.log, None, rt)
    &&& !crate::api_spec::tls_broke::unfed(v0.log, v1.log)
    &&& match spec_on_crypto(v0.tls.cfg, v0.tls.tp, v0.tls.hs, l, data, rt).1 {
        Err(e) => res == Err::<(), u64>(e) && v1.tls.wire.out == tls::rfc8446::SpecHsOut::Alert(e),
        Ok(evs) => res is Ok && !(l is OneRtt) && dv == evs && (!(v0.tls.hs.phase is Failed) ==> !(
        v1.tls.hs.phase is Failed)),
    }
}

/// The secrets of one TLS call: on the record, each level's once (`rfc8446_server` has no `bad`).
proof fn lemma_call_secrets(t: SpecTls, l: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        rfc8446_server(tls_next(t, l, data, rand).cfg, tls_next(t, l, data, rand).tp, tls_next(t, l, data, rand).wire),
    ensures
        secrets_kept(t.wire, tls_next(t, l, data, rand).wire),
        !(t.wire.out is Alert) ==> (spec_on_crypto(t.cfg, t.tp, t.hs, l, data, rand).1 matches Ok(evs) ==> secrets_all(
            tls_next(t, l, data, rand).wire,
            evs,
        )),
{
    hide(tls_next);
    reveal(rfc8446_server);
    reveal(secrets_kept);
    lemma_next_secrets(t, l, data, rand);
}

proof fn lemma_fed_entry(a: Seq<TlsCall>, e: TlsCall)
    requires
        e is Fed,
    ensures
        !crate::api_spec::tls_broke::unfed(a, a.push(e)),
{
    reveal(crate::api_spec::tls_broke::unfed);
    assert(a.push(e)[a.len() as int] is Fed);
}

/// The log's entry of TLS's call on `data`.
pub open spec fn called_entry(v0: SpecQuicServer, l: Level, data: Seq<u8>, rand: Seq<u8>) -> TlsCall {
    fed_entry(l, v0.level, data, rand, spec_on_crypto(v0.tls.cfg, v0.tls.tp, v0.tls.hs, l, data, rand).1)
}

/// The log with a `Fed` of the bytes owed.
proof fn lemma_log_owed(v0: SpecQuicServer, l: Level, data: Seq<u8>, rand: Seq<u8>, out: Option<Seq<SpecTlsEvent>>)
    requires
        qsg_owed_ok(v0, l, data),
        level_rank(l) >= level_rank(v0.level),
    ensures
        qsg_log_ok(v0.log.push(TlsCall::Fed { level: l, current: v0.level, data, rand, out })),
{
    lemma_log_fed(v0.log, l, v0.level, data, rand, out);
}

/// `feed_tls_post` once TLS's events are applied: `v1` after TLS's step, `v` after `apply`.
#[verifier::spinoff_prover]
proof fn lemma_fed_applied(v0: SpecQuicServer, v1: SpecQuicServer, v: SpecQuicServer, l: Level, data: Seq<u8>,
    rt: Seq<u8>, was: bool, dv: Seq<SpecTlsEvent>, ok: bool)
    requires
        tls_called(v0, v1, l, data, rt, Ok(()), dv),
        !was,
        kp_step(v0, v1),
        kp_step(v1, v),
        tls_only(v1.log, v.log),
        qsg_core_ok(v),
        v == (SpecQuicServer {
            h3s: h3s_moved(v1.h3s, v.h3s),
            keys: v.keys, kp: v.kp, sec: v.sec,
            level: v.level,
            init_end: v.init_end,
            init_rx: v.init_rx,
            log: v.log,
            ..v1
        }),
        v_fed_kept(v.h3s.conn, v1.h3s.conn),
        v.h3s.conn.now == v1.h3s.conn.now,
        v.h3s.conn.v_out_log() == v1.h3s.conn.v_out_log(),
        ok == (v.h3s.conn.v_phase_spec() is Open),
        !ok ==> v.h3s.conn.v_phase_spec() is Closing && (v.h3s.conn.v_close_spec() matches Some((false, code, why)) && why
            == Seq::<u8>::empty() && allowed_qs_apply_err(v1, dv, code)),
        ok ==> !allowed_qs_key_changes_err(v1, dv),
        h3s_conn_only(v1.h3s, v.h3s),
        stopped(v.h3s.conn, batch_stop(v1, dv)),
        ok == (batch_stop(v1, dv) is None),
        qsg_batch_ok(v1),
        told_at(v1, dv, 0),
        events_ok(v1, dv),
        v1.h3s.conn.v_phase_spec() is Open,
        v0.h3s.conn.v_phase_spec() is Open,
        !(v0.tls.wire.out is Alert),
    ensures
        feed_tls_post(v0, v, l, data, rt, was, ok),
{
    reveal(tls_called);
    assert(log_by(v0.log, v.log, None, rt)) by {
        reveal(tls_only);
        assert(log_by(v1.log, v.log, None, rt));
        lemma_by_trans(v0.log, v1.log, v.log, None, rt);
    }
    if !ok {
        let code = v.h3s.conn.v_close_spec().unwrap().1;
        lemma_feed_refusal_ok(v0, v1, l, data, rt, dv, code);
    }
    lemma_kp_step_trans(v0, v1, v);
    if ok && ended_ok(v0) {
        lemma_ended_called(v0, v1, l, data, rt, dv);
        lemma_ended_kept(v, v1);
    }
    if !ok {
        reveal(ended_ok);
    }
    assert(tls_exact(v0, v, l, data, rt, ok)) by {
        reveal(tls_exact);
        lemma_bytes_stop_ok(v0, v1, l, data, rt, dv);
    }
    lemma_applied_told(v0, v1, v, dv);
    reveal(feed_tls_post);
}

/// The batch refused: the log says why.
#[verifier::spinoff_prover]
proof fn lemma_applied_told(v0: SpecQuicServer, v1: SpecQuicServer, v: SpecQuicServer, dv: Seq<SpecTlsEvent>)
    requires
        kp_step(v0, v1),
        kp_step(v1, v),
        tls_only(v1.log, v.log),
        !crate::api_spec::tls_broke::unfed(v0.log, v1.log),
        v.tls == v1.tls,
        told_at(v1, dv, 0),
        events_ok(v1, dv),
        v1.h3s.conn.v_phase_spec() is Open,
        stopped(v.h3s.conn, batch_stop(v1, dv)),
        (v.h3s.conn.v_phase_spec() is Open) == (batch_stop(v1, dv) is None),
    ensures
        kp_ok(v0) ==> tls_told(v0, v),
{
    hide(told_at);
    hide(batch_stop);
    if kp_ok(v0) {
        assert(v0.h3s.conn.v_phase_spec() is Open);
        assert(!crate::api_spec::tls_broke::unfed(v0.log, v.log)) by {
            reveal(tls_only);
            reveal(log_by);
            reveal(crate::api_spec::qs_held::log_ext);
            reveal(crate::api_spec::tls_broke::unfed);
            let i = choose|i: int| v0.log.len() <= i < v1.log.len() && (#[trigger] v1.log[i]) is Fed;
            assert(v.log[i] is Fed);
        }
        if v.h3s.conn.v_phase_spec() is Open {
            lemma_tls_told_on(v0, v);
        } else {
            lemma_scid_same(v.h3s.conn, v1.h3s.conn);
            reveal(tls_only);
            lemma_batch_closed(v1, v, dv, batch_stop(v1, dv)->0);
            reveal(tls_told);
        }
    }
}

/// TLS called on `data`, no level it leaves with data unread: those levels ended with what it read.
#[verifier::spinoff_prover]
proof fn lemma_ended_called(v0: SpecQuicServer, v1: SpecQuicServer, l: Level, data: Seq<u8>, rt: Seq<u8>, dv: Seq<SpecTlsEvent>)
    requires
        ended_ok(v0),
        tls_called(v0, v1, l, data, rt, Ok(()), dv),
        qsg_batch_ok(v1),
        v0.h3s.conn.v_phase_spec() is Open,
        !(v0.tls.wire.out is Alert),
        !allowed_qs_key_changes_err(v1, dv),
    ensures
        ended_ok(v1),
{
    reveal(tls_called);
    reveal(ended_ok);
    reveal(super::rx::qsg_rx_ok);
    lemma_next_rx(v0.tls, l, data, rt);
    super::out::lemma_call_ends(v0.tls, l, data, rt, dv);
}

/// A CRYPTO read receives nothing.
proof fn lemma_ended_read(v0: SpecQuicServer, w: SpecQuicServer, l: Level, max: nat, data: Seq<u8>)
    requires
        feed_read_post(v0, w, l, max, data),
        w.tls == v0.tls,
    ensures
        ended_ok(v0) ==> ended_ok(w),
{
    reveal(feed_read_post);
    if ended_ok(v0) {
        lemma_ended_kept(w, v0);
    }
}

proof fn lemma_told_after(v0: SpecQuicServer, w: SpecQuicServer, v: SpecQuicServer)
    requires
        w.h3s.conn.v_phase_spec() == v0.h3s.conn.v_phase_spec(),
        tls_told(v0, w),
        w.tls == v0.tls,
        w.log == v0.log,
        crate::api_spec::tls_broke::uncalled(v0, w),
        tls_told(w, v),
    ensures
        tls_told(v0, v),
{
    assert(crate::api_spec::tls_broke::unfed(v0.log, w.log)) by {
        reveal(crate::api_spec::tls_broke::unfed);
    }
    reveal(tls_told);
}

/// A read ends nothing; what TLS then does with the bytes is told.
proof fn lemma_feed_told(v0: SpecQuicServer, w: SpecQuicServer, v: SpecQuicServer, l: Level, max: nat, data: Seq<u8>, rt: Seq<u8>, was: bool, ok: bool)
    requires
        feed_read_post(v0, w, l, max, data),
        cids_kept(v0.h3s.conn, w.h3s.conn),
        v == w && data.len() == 0 || feed_tls_post(w, v, l, data, rt, was, ok),
    ensures
        kp_ok(v0) ==> tls_told(v0, v),
{
    reveal(feed_read_post);
    lemma_tls_told_on(v0, w);
    lemma_kp_same(v0, w);
    if v != w || data.len() > 0 {
        assert(kp_ok(w) ==> tls_told(w, v)) by {
            reveal(feed_tls_post);
        }
        if kp_ok(v0) {
            lemma_told_after(v0, w, v);
        }
    }
}

/// All that `feed` ensures of the views when nothing was read (one lemma, for `feed`'s rlimit).
proof fn lemma_feed_none(v0: SpecQuicServer, v: SpecQuicServer, l: Level, now: u64, r: SpecRand, was: bool, max: nat, data: Seq<u8>)
    requires
        feed_read_post(v0, v, l, max, data),
        data.len() == 0,
        cids_kept(v0.h3s.conn, v.h3s.conn),
        v.tls == v0.tls,
    ensures
        qs_ensures_feed(v0, v, l, now, r, was, max, true, v, data),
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
        ended_ok(v0) ==> ended_ok(v),
        kp_step(v0, v),
        kp_ok(v0) ==> tls_told(v0, v),
{
    hide(qs_ensures_feed);
    lemma_feed_empty(v0, v, l, now, r, was, max, data);
    lemma_ended_read(v0, v, l, max, data);
    lemma_feed_told(v0, v, v, l, max, data, r.tls, was, true);
}

/// The same when TLS was given what was read.
#[verifier::spinoff_prover]
proof fn lemma_feed_some(v0: SpecQuicServer, w: SpecQuicServer, v: SpecQuicServer, l: Level, now: u64, r: SpecRand, was: bool, max: nat,
    data: Seq<u8>, ok: bool)
    requires
        data.len() > 0,
        feed_read_post(v0, w, l, max, data),
        feed_tls_post(w, v, l, data, r.tls, was, ok),
        cids_kept(v0.h3s.conn, w.h3s.conn),
        conn_cids_by(w.h3s.conn, v.h3s.conn, qs_rand_cids(r)),
        w.tls == v0.tls,
    ensures
        qs_ensures_feed(v0, v, l, now, r, was, max, ok, w, data),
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
        ended_ok(v0) ==> ended_ok(v),
        kp_step(v0, v),
        kp_ok(v0) ==> tls_told(v0, v),
{
    hide(qs_ensures_feed);
    lemma_ended_read(v0, w, l, max, data);
    assert(ended_ok(w) ==> ended_ok(v)) by {
        reveal(feed_tls_post);
    }
    lemma_feed_full(v0, w, v, l, now, r, was, max, data, ok);
    lemma_feed_told(v0, w, v, l, max, data, r.tls, was, ok);
}

/// Clause C of `T` alone.
proof fn lemma_tls_rfc<'a, T: TlsApi<'a>>(t: &super::tls_tp::TlsTp<T>)
    requires
        t.wf(),
    ensures
        rfc8446_server(t.view().cfg, t.view().tp, t.view().wire),
{
    t.lemma_wf();
}

/// TLS called on `data`: the step, and the glue's invariant over it.
#[verifier::spinoff_prover]
proof fn lemma_called_batch(v0: SpecQuicServer, v1: SpecQuicServer, l: Level, data: Seq<u8>, rand: Seq<u8>,
    res: Result<(), u64>, dv: Seq<SpecTlsEvent>)
    requires
        qsg_owed_ok(v0, l, data),
        v0.h3s.conn.v_phase_spec() is Open,
        data.len() > 0,
        tls::api_spec::tls_step(v0.tls, l, data, rand, v1.tls, Seq::empty(), dv, res),
        tls_send_bytes(dv) + tls::send_bound::send_pot(v1.tls.hs.phase) <= tls::send_bound::send_pot(v0.tls.hs.phase),
        v1.log == v0.log.push(called_entry(v0, l, data, rand)),
        v1 == (SpecQuicServer { tls: v1.tls, log: v1.log, ..v0 }),
        qsg_log_ok(v1.log),
        rfc8446_server(v1.tls.cfg, v1.tls.tp, v1.tls.wire),
    ensures
        qsg_batch_ok(v1),
        tls_called(v0, v1, l, data, rand, res, dv),
{
    reveal(tls_called);
    let t0 = v0.tls;
    lemma_fed(t0.cfg, t0.tp, t0.hs, l, data, rand);
    reveal(qsg_phase_ok);
    reveal(qsg_send_ok);
    reveal(qsg_known_ok);
    let e = called_entry(v0, l, data, rand);
    lemma_by_push(v0.log, e, rand);
    lemma_fed_entry(v0.log, e);
    lemma_other_kept(v0.log, e, v0.keys, t0.cfg, t0.tp);
    lemma_secrets_new(v0.log, t0, l, data, rand);
    lemma_new_data_push(v0.log, t0, v1.tls, e);
    super::out::lemma_out_called(v0.h3s.conn, t0, l, data, rand);
    super::out::lemma_tp_called(v0.h3s.conn, t0, l, data, rand);
    lemma_ext_push(v0.log, e);
    lemma_call_secrets(t0, l, data, rand);
    lemma_core_tls(v0, v1, l, data, rand);
}

/// TLS called on `data`: the parameters and the keys in its events `dv` (`events_ok`'s clauses of `lemma_hello_order`).
proof fn lemma_called_hello(v0: SpecQuicServer, v1: SpecQuicServer, l: Level, data: Seq<u8>, rand: Seq<u8>,
    res: Result<(), u64>, dv: Seq<SpecTlsEvent>)
    requires
        qsg_owed_ok(v0, l, data),
        v0.h3s.conn.v_phase_spec() is Open,
        data.len() > 0,
        tls::api_spec::tls_step(v0.tls, l, data, rand, v1.tls, Seq::empty(), dv, res),
        tls_send_bytes(dv) + tls::send_bound::send_pot(v1.tls.hs.phase) <= tls::send_bound::send_pot(v0.tls.hs.phase),
        v1.log == v0.log.push(called_entry(v0, l, data, rand)),
        v1 == (SpecQuicServer { tls: v1.tls, log: v1.log, ..v0 }),
        res is Ok,
    ensures
        v1.h3s.conn.v_phase_spec() is Open ==> forall|k: int|
            0 <= k < dv.len() && #[trigger] dv[k] is Complete ==> tp_known(v1.h3s.conn),
        v1.h3s.conn.v_phase_spec() is Open && past_hello(v1.tls.hs.phase) ==> tp_known(v1.h3s.conn) || exists|k: int|
            0 <= k < dv.len() && #[trigger] dv[k] is PeerParams,
        v1.h3s.conn.v_phase_spec() is Open ==> readers_empty(v1.tls.hs) || (if v1.tls.hs.phase is Complete {
            v_spec_key_events(dv).1
        } else {
            v_spec_key_events(dv).0
        }),
        v1.h3s.conn.v_phase_spec() is Open ==> (v1.tls.hs.phase is Complete <==> v1.h3s.conn.v_live(PacketKind::OneRtt)
            || !super::events::no_done_before(dv, dv.len() as int)),
{
    let t0 = v0.tls;
    lemma_fed(t0.cfg, t0.tp, t0.hs, l, data, rand);
    lemma_hello_order(t0.cfg, t0.tp, t0.hs, l, data, rand);
    reveal(qsg_phase_ok);
    reveal(qsg_known_ok);
    reveal(qsg_done_ok);
}

/// TLS called on `data`: the glue's level is past Initial, or its events take it there.
proof fn lemma_called_level(v0: SpecQuicServer, v1: SpecQuicServer, l: Level, data: Seq<u8>, rand: Seq<u8>,
    res: Result<(), u64>, dv: Seq<SpecTlsEvent>)
    requires
        qsg_owed_ok(v0, l, data),
        v0.h3s.conn.v_phase_spec() is Open,
        tls_called(v0, v1, l, data, rand, res, dv),
        res is Ok,
    ensures
        level_due(v1, dv),
{
    hide(tls_next);
    reveal(level_due);
    reveal(tls_called);
    reveal(qsg_known_ok);
    super::out::lemma_call_ends(v0.tls, l, data, rand, dv);
    lemma_called_app(v0, v1, l, data, rand, res, dv);
}

/// TLS called on `data`: the 1-RTT keys are installed once its flight is sent, or this batch gives them.
proof fn lemma_called_app(v0: SpecQuicServer, v1: SpecQuicServer, l: Level, data: Seq<u8>, rand: Seq<u8>,
    res: Result<(), u64>, dv: Seq<SpecTlsEvent>)
    requires
        level_told(v0),
        v0.h3s.conn.v_phase_spec() is Open,
        tls_called(v0, v1, l, data, rand, res, dv),
        res is Ok,
    ensures
        past_hello(v1.tls.hs.phase) ==> installed(v1.log, Level::OneRtt) || (super::hello::gives_app(dv, 0) && super::hello::no_complete(dv, 0)),
{
    hide(spec_on_crypto);
    reveal(tls_called);
    lemma_hello_order(v0.tls.cfg, v0.tls.tp, v0.tls.hs, l, data, rand);
    if installed(v0.log, Level::OneRtt) {
        reveal(log_by);
        lemma_ext_installed(v0.log, v1.log, Level::OneRtt);
    }
}

/// TLS called on `data`: what `apply` needs of its events, apart from their sizes.
#[verifier::spinoff_prover]
proof fn lemma_called_events(v0: SpecQuicServer, v1: SpecQuicServer, l: Level, data: Seq<u8>, rand: Seq<u8>,
    res: Result<(), u64>, dv: Seq<SpecTlsEvent>)
    requires
        qsg_owed_ok(v0, l, data),
        v0.h3s.conn.v_phase_spec() is Open,
        data.len() > 0,
        tls::api_spec::tls_step(v0.tls, l, data, rand, v1.tls, Seq::empty(), dv, res),
        tls_send_bytes(dv) + tls::send_bound::send_pot(v1.tls.hs.phase) <= tls::send_bound::send_pot(v0.tls.hs.phase),
        v1.log == v0.log.push(called_entry(v0, l, data, rand)),
        v1 == (SpecQuicServer { tls: v1.tls, log: v1.log, ..v0 }),
        res is Ok,
        tls::api::tls_params_fit(dv),
        rfc8446_server(v1.tls.cfg, v1.tls.tp, v1.tls.wire),
    ensures
        !(l is OneRtt) && events_ok(v1, dv),
{
    hide(level_told);
    let t0 = v0.tls;
    let e = called_entry(v0, l, data, rand);
    lemma_called_hello(v0, v1, l, data, rand, res, dv);
    lemma_fed(t0.cfg, t0.tp, t0.hs, l, data, rand);
    theorem_new_data_level(t0.cfg, t0.tp, t0.hs, l, data, rand);
    lemma_other_kept(v0.log, e, v0.keys, t0.cfg, t0.tp);
    lemma_secrets_new(v0.log, t0, l, data, rand);
    lemma_secrets_wire(v1.log, SpecTls { hs: v1.tls.hs, ..t0 }, v1.tls, dv);
    assert(log_no_secrets(v0.log) ==> log_no_secrets(v1.log));
    reveal(qsg_new_data_ok);
    reveal(qsg_phase_ok);
    reveal(qsg_send_ok);
    reveal(qsg_known_ok);
    lemma_next_rx(t0, l, data, rand);
    super::out::lemma_out_called(v0.h3s.conn, t0, l, data, rand);
    super::out::lemma_tp_called(v0.h3s.conn, t0, l, data, rand);
    lemma_call_secrets(t0, l, data, rand);
}

/// `secrets_new` reads nothing of the record.
proof fn lemma_secrets_wire(log: Seq<TlsCall>, a: SpecTls, b: SpecTls, dv: Seq<SpecTlsEvent>)
    requires
        secrets_new(log, a, dv),
        a.hs == b.hs,
        a.cfg == b.cfg,
        a.tp == b.tp,
    ensures
        secrets_new(log, b, dv),
{
    reveal(secrets_new);
}

/// The log's entry of the call follows what came before, and the key phase and the keys held stay.
proof fn lemma_called_kp(v0: SpecQuicServer, v1: SpecQuicServer, l: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        data.len() > 0,
        !level_left(v0.tls.cfg, v0.tls.tp, v0.log, l),
        told_upto(v0, l, data, answers(v0.log).len() as int),
        v0.h3s.conn.v_phase_spec() is Open,
        v1.log == v0.log.push(called_entry(v0, l, data, rand)),
        v1.tls == tls_next(v0.tls, l, data, rand),
        v1 == (SpecQuicServer { tls: v1.tls, log: v1.log, ..v0 }),
        secrets_kept(v0.tls.wire, v1.tls.wire),
    ensures
        kp_step(v0, v1),
{
    hide(spec_on_crypto);
    if kp_ok(v0) {
        lemma_fed_next(v0, l, data, answers(v0.log).len() as int);
    }
    lemma_kp_logged(v0, v1, called_entry(v0, l, data, rand));
}

/// TLS is still at level `l`.
proof fn lemma_still_at(v0: SpecQuicServer, l: Level, data: Seq<u8>)
    requires
        qsg_owed_ok(v0, l, data),
        told_upto(v0, l, data, answers(v0.log).len() as int),
        v0.h3s.conn.v_phase_spec() is Open,
        level_rank(l) >= level_rank(v0.level),
        on_level(v0, l),
        tls::api_spec::tls_left_ok(v0.tls),
    ensures
        !level_left(v0.tls.cfg, v0.tls.tp, v0.log, l),
        !(v0.tls.wire.out is Alert),
{
    reveal(qsg_known_ok);
    reveal(qsg_done_ok);
    lemma_level_on(v0.log, v0.tls, l);
}

/// `called`, from what `TlsTp::on_crypto` ensures.
#[verifier::spinoff_prover]
proof fn lemma_called(v0: SpecQuicServer, v1: SpecQuicServer, l: Level, data: Seq<u8>, rand: Seq<u8>,
    res: Result<(), u64>, dv: Seq<SpecTlsEvent>)
    requires
        qsg_owed_ok(v0, l, data),
        told_upto(v0, l, data, answers(v0.log).len() as int),
        v0.h3s.conn.v_phase_spec() is Open,
        level_rank(l) >= level_rank(v0.level),
        on_level(v0, l),
        tls::api_spec::tls_left_ok(v0.tls),
        data.len() > 0,
        tls::api_spec::tls_step(v0.tls, l, data, rand, v1.tls, Seq::empty(), dv, res),
        res matches Err(e) ==> allowed_tls_err(v0.tls.cfg, v0.tls.tp, v0.tls.hs, l, data, rand, e),
        tls_send_bytes(dv) <= send_max(l),
        tls_send_bytes(dv) + tls::send_bound::send_pot(v1.tls.hs.phase) <= tls::send_bound::send_pot(v0.tls.hs.phase),
        v1.log == v0.log.push(called_entry(v0, l, data, rand)),
        v1 == (SpecQuicServer { tls: v1.tls, log: v1.log, ..v0 }),
        res is Ok ==> tls::api::tls_params_fit(dv),
        rfc8446_server(v1.tls.cfg, v1.tls.tp, v1.tls.wire),
    ensures
        called(v0, v1, l, data, rand, res, dv),
{
    hide(spec_on_crypto);
    hide(events_ok);
    hide(told_upto);
    let t = v0.tls;
    let out = spec_on_crypto(t.cfg, t.tp, t.hs, l, data, rand);
    lemma_log_owed(v0, l, data, rand, called_entry(v0, l, data, rand)->Fed_out);
    lemma_called_batch(v0, v1, l, data, rand, res, dv);
    lemma_call_secrets(t, l, data, rand);
    lemma_still_at(v0, l, data);
    lemma_told_fed(v0, v1, l, v0.level, data, rand);
    lemma_called_kp(v0, v1, l, data, rand);
    if let Err(e) = out.1 {
        assert(ran_ok(v0.log, t)) by { reveal(told_upto) }
        lemma_alert_broke(v0.log, t, l, v0.level, data, rand, e, v0.h3s.conn.v_client_scid_spec());
    }
    if let Ok(evs) = out.1 {
        assert(Seq::<SpecTlsEvent>::empty() + evs =~= evs);
        lemma_called_events(v0, v1, l, data, rand, res, dv);
    }
    reveal(called);
}

/// `v` without its 1-RTT keys, unless `was`.
pub open spec fn app_dropped(v: SpecQuicServer, was: bool) -> SpecQuicServer {
    if was {
        v
    } else {
        SpecQuicServer { keys: v.keys.update(2, None), kp: None, sec: None, ..v }
    }
}

/// `tls_failed`: the 1-RTT keys dropped (`vf`), then the close (`v`).
#[verifier::spinoff_prover]
proof fn lemma_failed_step(v0: SpecQuicServer, vf: SpecQuicServer, v: SpecQuicServer, was: bool)
    requires
        v0.keys.len() == 3,
        vf == app_dropped(v0, was),
        v == (SpecQuicServer { h3s: v.h3s, ..vf }),
        v.h3s.conn.v_frames_same(v0.h3s.conn),
        v.h3s.conn.v_pns_keyed(v0.h3s.conn),
        !was ==> !v0.h3s.conn.v_live(PacketKind::OneRtt),
        v.h3s.conn.rx_log == v0.h3s.conn.rx_log,
        v.h3s.conn.v_live(PacketKind::Initial) ==> v0.h3s.conn.v_live(PacketKind::Initial),
        v.h3s.conn.v_live(PacketKind::OneRtt) == v0.h3s.conn.v_live(PacketKind::OneRtt),
        v.h3s.conn.v_out_log() == v0.h3s.conn.v_out_log(),
        v.h3s.conn.hs.local_tp == v0.h3s.conn.hs.local_tp,
        !(v.h3s.conn.v_phase_spec() is Open),
        !(v0.h3s.conn.v_phase_spec() is Open) ==> v.h3s.conn.v_close_spec() == v0.h3s.conn.v_close_spec(),
    ensures
        kp_step(v0, v),
{
    hide(crate::keys::rfc_initial_keys);
    hide(quic::api_spec::p4d::kp_inv);
    lemma_ext_refl(v0.log);
    lemma_no_rx_refl(v0.log);
    if kp_ok(v0) {
        lemma_held_forget(v0.log, v0.keys, vf.keys, v0.tls.cfg, v0.tls.tp);
        lemma_slots_forget(v0, vf);
        lemma_taken_kept(v.h3s.conn, v0.h3s.conn, v0.log);
        let w = SpecQuicServer { h3s: v.h3s, ..v0 };
        crate::api_spec::qs_keyed::lemma_keyed_kept(v0, w);
        crate::api_spec::qs_keyed::lemma_keyed_forget(w, v);
        lemma_logged_same(v0.h3s.conn.v_out_log(), v0.kp, v.kp);
    }
}

/// The fed count with a read's bytes fits: it stays within the CRYPTO stream received (split from `feed_read` for the rlimit).
proof fn lemma_read_counted(v0: SpecQuicServer, c: SpecConn, l: Level, max: u64, out: Seq<u8>)
    requires
        qsg_core_ok(v0),
        conn_inv(v0.h3s.conn),
        conn_inv(c),
        conn_step_crypto_read(v0.h3s.conn, c, level_kind(l), max, Seq::empty(), out),
        c.v_crypto_end_spec(level_kind(l)) <= u64::MAX,
    ensures
        !(l is OneRtt) ==> v0.v_fed_spec(l) + out.len() <= u64::MAX,
{
    let o = v0.h3s.conn;
    let k = level_kind(l);
    lemma_read_elim(c, o, Some(k));
    reveal(qsg_fed_ok);
    if out.len() > 0 {
        assert(o.v_phase_spec() is Open);
        if !o.v_live(k) {
            assert(v_crypto_drained(o, k));
        }
        assert(c.v_crypto_base_spec(k) <= c.v_crypto_end_spec(k));
    }
}

/// `feed_read`'s bytes, counted: owed to TLS, and next in the client's stream (split from it for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_read_fed(v0: SpecQuicServer, w: SpecQuicServer, l: Level, max: u64, out: Seq<u8>)
    requires
        qsg_core_ok(v0),
        level_rank(l) >= level_rank(v0.level),
        conn_inv(v0.h3s.conn),
        conn_inv(w.h3s.conn),
        conn_step_crypto_read(v0.h3s.conn, w.h3s.conn, level_kind(l), max, Seq::empty(), out),
        w == (SpecQuicServer { h3s: w.h3s, fed_i: w.fed_i, fed_h: w.fed_h, ..v0 }),
        w.v_fed_spec(Level::Initial) == v0.v_fed_spec(Level::Initial) + (if l is Initial { out.len() } else { 0 }),
        w.v_fed_spec(Level::Handshake) == v0.v_fed_spec(Level::Handshake) + (if l is Handshake { out.len() } else { 0 }),
    ensures
        told_upto(w, l, out, answers(w.log).len() as int),
        qsg_owed_ok(w, l, out),
{
    lemma_tp_kept_same(w.h3s.conn, v0.h3s.conn);
    lemma_core_read(v0, w, l, out.len());
    lemma_read_told(v0, w, l, max, out);
    lemma_rx_read(v0, w, l, max, out);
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
            final(self).view() == (SpecQuicServer { h3s: final(self).view().h3s, ..with_fed(old(self).view(), l, r@.len()) }),
            told_upto(final(self).view(), l, r@, answers(final(self).view().log).len() as int),
            qsg_owed_ok(final(self).view(), l, r@),
            r.wf(),
            r@.len() <= max,
            old(b).n() - final(b).n() <= x_feed_read(max as nat),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_crypto_read(max as nat),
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
            lemma_read_counted(v0, self.view().h3s.conn, l, max as u64, r@);
        }
        if r.len() > 0 {
            match l {
                Level::Initial => self.fed_i = self.fed_i + r.len() as u64,
                Level::Handshake => self.fed_h = self.fed_h + r.len() as u64,
                Level::OneRtt => {},
            }
        }
        proof {
            lemma_read_fed(v0, self.view(), l, max as u64, r@);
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
            told_upto(old(self).view(), l, data@, answers(old(self).view().log).len() as int),
            qsg_owed_ok(old(self).view(), l, data@),
            old(self).view().h3s.conn.v_phase_spec() is Open,
            level_rank(l) >= level_rank(old(self).view().level),
            on_level(old(self).view(), l),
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
            res.0 is Ok ==> !(l is OneRtt) && level_due(final(self).view(), tls_events(res.1@)),
            res.1.wf(),
            res.1@.len() <= EV_CAP,
            final(self).tls.ready(tls_events(res.1@)),
            old(b).n() - final(b).n() <= x_tls_tp(data@.len() as nat),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + a_tls(data@.len() as nat),
    {
        hide(spec_on_crypto);
        let ghost v0 = self.view();
        proof {
            self.tls.lemma_wf();
        }
        let res = self.tls.on_crypto(l, data.as_slice(), &r.tls, Tracked(b));
        self.log = Ghost(self.log@.push(called_entry(v0, l, data@, r.tls@)));
        proof {
            lemma_tls_rfc(&self.tls);
            lemma_called(v0, self.view(), l, data@, r.tls@, res.0, tls_events(res.1@));
            reveal(called);
            if res.0 is Ok {
                lemma_called_level(v0, self.view(), l, data@, r.tls@, res.0, tls_events(res.1@));
            }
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
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            qsg_batch_ok(old(self).view()),
            told(old(self).view()),
            old(self).view().h3s.conn.v_phase_spec() is Open,
            old(self).view().tls.wire.out == tls::rfc8446::SpecHsOut::Alert(code),
            old(self).view().tls.hs.phase is Failed,
            // A complete handshake keeps its keys: its close goes in a 1-RTT packet (RFC 9000 §10.2.3).
            !was ==> !old(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            // What TLS read of the client before it failed, the connection was given.
            crate::api_spec::qs_view::failed_heard(old(self).view().h3s.conn, old(self).view().tls),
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
            final(self).view().h3s.conn.now == old(self).view().h3s.conn.now,
            h3s_conn_only(old(self).view().h3s, final(self).view().h3s),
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
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_close(0),
    {
        //= https://www.rfc-editor.org/rfc/rfc8446#section-6
        //# Servers and
        //# clients MUST forget the secret values and keys established in failed
        //# connections, with the exception of the PSKs associated with session
        //# tickets, which SHOULD be discarded if possible.
        let ghost v0 = self.view();
        self.drop_app(was);
        let ghost vf = self.view();
        let rc = if code <= 0x3fff_ffff_ffff_ffff { code } else { INTERNAL_ERROR };
        self.shut(rc, now, Tracked(b));
        proof {
            lemma_failed_step(v0, vf, self.view(), was);
            lemma_upto_kept(v0, self.view(), answers(v0.log).len() as int);
        }
    }

    /// The 1-RTT keys, their key phase and their secrets forgotten, unless `was`.
    fn drop_app(&mut self, was: bool)
        ensures
            final(self).s == old(self).s,
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).view() == app_dropped(old(self).view(), was),
    {
        if !was {
            forget_pair(&mut self.keys[2]);
            self.kp = None;
            forget_sec(&mut self.sec);
            proof {
                assert(self.keys.deep_view() =~= old(self).keys.deep_view().update(2, None));
            }
        }
    }

    /// TLS failed on `data`: `feed_tls`'s stop with the alert's code.
    #[verifier::spinoff_prover]
    fn feed_tls_err(&mut self, code: u64, was: bool, now: u64, Ghost(v0): Ghost<SpecQuicServer>, Ghost(l): Ghost<Level>,
        Ghost(data): Ghost<Seq<u8>>, Ghost(rt): Ghost<Seq<u8>>, Ghost(dv): Ghost<Seq<SpecTlsEvent>>,
        Tracked(b): Tracked<&mut Budget>)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            qsg_batch_ok(old(self).view()),
            told_at(old(self).view(), Seq::empty(), 0),
            old(self).view() == (SpecQuicServer { tls: old(self).view().tls, log: old(self).view().log, ..v0 }),
            old(self).view().tls == tls_next(v0.tls, l, data, rt),
            old(self).view().tls.wire.out == tls::rfc8446::SpecHsOut::Alert(code),
            old(self).view().tls.hs.phase is Failed,
            spec_on_crypto(v0.tls.cfg, v0.tls.tp, v0.tls.hs, l, data, rt).1 == Err::<Seq<SpecTlsEvent>, u64>(code),
            tls_broke(old(self).view().tls.cfg, old(self).view().tls.tp, old(self).view().log, old(self).view().h3s.conn.v_client_scid_spec(),
                v_report_code(code)),
            kp_step(v0, old(self).view()),
            log_by(v0.log, old(self).view().log, None, rt),
            !crate::api_spec::tls_broke::unfed(v0.log, old(self).view().log),
            v0.h3s.conn.v_phase_spec() is Open,
            !was ==> !v0.h3s.conn.v_live(PacketKind::OneRtt),
            was ==> l is OneRtt,
            // What TLS had read of the client before this call, the connection was given.
            v0.tls.wire.peer_tp is Some ==> v0.h3s.conn.v_peer_tp_known_spec(),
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
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_close(0),
    {
        let ghost v1 = self.view();
        proof {
            lemma_told_end(v1, Seq::empty());
            lemma_unfold_v_peer_tp_known_spec(v1.h3s.conn);
            assert(v1.tls.wire.peer_tp == v0.tls.wire.peer_tp);
        }
        self.tls_failed(code, was, now, Tracked(b));
        proof {
            lemma_kp_step_trans(v0, v1, self.view());
            lemma_feed_refusal_err(v0, self.view().tls.hs, l, data, rt, code);
            if kp_ok(v0) {
                lemma_scid_same(self.view().h3s.conn, v1.h3s.conn);
                reveal(closed_by_tls);
                reveal(tls_told);
            }
            reveal(ended_ok);
            assert(tls_exact(v0, self.view(), l, data, rt, false)) by { reveal(tls_exact); }
            reveal(feed_tls_post);
        }
    }

    /// TLS's events on `data` applied: `feed_tls`'s outcome when TLS succeeded.
    #[verifier::spinoff_prover]
    fn feed_tls_ok(&mut self, ev: &CapVec<TlsEvent>, was: bool, now: u64, r: &Rand, Ghost(v0): Ghost<SpecQuicServer>,
        Ghost(l): Ghost<Level>, Ghost(data): Ghost<Seq<u8>>, Tracked(b): Tracked<&mut Budget>) -> (ok: bool)
        requires
            !(v0.tls.hs.phase is Failed),
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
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
            tls_called(v0, old(self).view(), l, data, r.tls@, Ok(()), tls_events(ev@)),
            old(self).view().tls == tls_next(v0.tls, l, data, r.tls@),
            spec_on_crypto(v0.tls.cfg, v0.tls.tp, v0.tls.hs, l, data, r.tls@).1 == Ok::<Seq<SpecTlsEvent>, u64>(
                tls_events(ev@),
            ),
            !(l is OneRtt),
            was ==> l is OneRtt,
            !(v0.tls.hs.phase is Failed) ==> !(old(self).view().tls.hs.phase is Failed),
            !(v0.tls.wire.out is Alert),
            !was,
            events_ok(old(self).view(), tls_events(ev@)),
            level_due(old(self).view(), tls_events(ev@)),
            old(self).view().h3s.conn.v_phase_spec() is Open,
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
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + a_apply(),
    {
        let ghost v1 = self.view();
        proof {
            lemma_apply_le(ev@.len(), tls_send_bytes(tls_events(ev@)), EV_CAP as nat, send_max(l));
            lemma_apply_asks(ev@.len(), tls_send_bytes(tls_events(ev@)));
        }
        let ok = self.apply(ev, now, r, Tracked(b));
        proof {
            lemma_fed_applied(v0, v1, self.view(), l, data, r.tls@, was, tls_events(ev@), ok);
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
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            old(self).tls.wf(),
            data.wf(),
            told_upto(old(self).view(), l, data@, answers(old(self).view().log).len() as int),
            qsg_owed_ok(old(self).view(), l, data@),
            level_rank(l) >= level_rank(old(self).view().level),
            on_level(old(self).view(), l),
            was ==> l is OneRtt,
            !was ==> !old(self).view().h3s.conn.v_live(PacketKind::OneRtt),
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
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + a_tls(0x1_0000) + a_apply(),
    {
        let ghost v0 = self.view();
        let (tr, ev) = self.tls_call(l, data, r, Tracked(b));
        proof {
            reveal(called);
            reveal(tls_called);
        }
        // The events drop at the end of this call: one unit per allocation (ruling QSG-R7).
        tick(Tracked(b), EV_CAP as u64 + 1);
        match tr {
            Err(code) => {
                proof {
                    lemma_cost_floor(0, 0, 0);
                    lemma_h3s_cost_values();
                    assert(x_apply(EV_CAP as nat, send_max(l)) >= k_bytes(0));
                    // `tls_left_ok`: the alert is on the record, so TLS has failed.
                    self.tls.lemma_wf();
                }
                assert(v0.tls.wire.peer_tp is Some ==> v0.h3s.conn.v_peer_tp_known_spec()) by {
                    reveal(qsg_known_ok);
                    if !past_hello(v0.tls.hs.phase) {
                        super::hello_params::lemma_unheard_params(v0.log, v0.tls);
                    }
                }
                self.feed_tls_err(code, was, now, Ghost(v0), Ghost(l), Ghost(data@), Ghost(r.tls@),
                    Ghost(tls_events(ev@)), Tracked(b));
                false
            },
            Ok(u) => {
                assert(u == ());
                self.feed_tls_ok(&ev, was, now, r, Ghost(v0), Ghost(l), Ghost(data@), Tracked(b))
            },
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
            told_upto(final(self).view(), l, r@, answers(final(self).view().log).len() as int),
            qsg_owed_ok(final(self).view(), l, r@),
            r@.len() == 0 ==> qsg_core_ok(final(self).view()),
            feed_read_post(old(self).view(), final(self).view(), l, max as nat, r@),
            cids_kept(old(self).view().h3s.conn, final(self).view().h3s.conn),
            r@.len() > 0 ==> final(self).view().h3s.conn.v_phase_spec() is Open,
            r.wf(),
            r@.len() <= max,
            old(b).n() - final(b).n() <= x_feed_read(max as nat) + 1,
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_crypto_read(max as nat),
    {
        proof {
            reveal(quic::api_spec::conn_paths::v_armed);
            reveal(quic::api_spec::conn_paths::v_due);
        }
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
        }
        let data = self.feed_read(l, max, Tracked(b));
        let ghost w = self.view();
        proof {
            self.s.lemma_wf();
            lemma_read_feed(v0.h3s.conn, w.h3s.conn, level_kind(l), max as u64, data@);
            if data@.len() == 0 {
                lemma_rx_none(w.h3s.conn, w.tls.wire, l, data@, w.fed_i, w.fed_h);
                lemma_gap_none(w, l, data@, answers(w.log).len() as int);
            }
            assert(read_exact(v0, w, l, max as nat, data@)) by {
                reveal(read_exact);
                assert(max as nat as u64 == max as u64);
                assert(w.v_conn_spec().v_read_same(v0.v_conn_spec()));
                assert(data@ == v_crypto_read_bytes(v0.v_conn_spec(), level_kind(l), data@.len()));
                assert(w == (SpecQuicServer { h3s: w.h3s, ..with_fed(v0, l, data@.len()) }));
            }
            assert(feed_read_post(v0, w, l, max as nat, data@)) by {
                reveal(feed_read_post);
            }
            lemma_read_elim(w.h3s.conn, v0.h3s.conn, Some(level_kind(l)));
        }
        // The read buffer drops at the end of `feed`: one allocation.
        tick(Tracked(b), 1);
        data
    }

    /// `feed`'s second half: the bytes read, `data`, to TLS. `v0` is the server before the read (split for the rlimit).
    #[verifier::spinoff_prover]
    fn feed_given(&mut self, l: Level, data: &CapVec<u8>, now: u64, r: &Rand, was: bool, Ghost(v0): Ghost<SpecQuicServer>,
        Ghost(max): Ghost<nat>, Tracked(b): Tracked<&mut Budget>) -> (ok: bool)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            old(self).tls.wf(),
            data.wf(),
            feed_read_post(v0, old(self).view(), l, max, data@),
            cids_kept(v0.h3s.conn, old(self).view().h3s.conn),
            old(self).view().tls == v0.tls,
            told_upto(old(self).view(), l, data@, answers(old(self).view().log).len() as int),
            qsg_owed_ok(old(self).view(), l, data@),
            level_rank(l) >= level_rank(old(self).view().level),
            on_level(old(self).view(), l),
            was ==> l is OneRtt,
            !was ==> !old(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            0 < data@.len() <= MAX_FEED,
            old(self).view().h3s.conn.v_phase_spec() is Open,
            old(b).n() >= x_feed_tls(l, data@.len() as nat),
        ensures
            final(self).view().tls.cfg == v0.tls.cfg,
            final(self).s.wf(),
            final(self).tls.wf(),
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            qsg_core_ok(final(self).view()),
            final(self).view() == (SpecQuicServer {
                h3s: h3s_moved(v0.h3s, final(self).view().h3s),
                tls: final(self).view().tls,
                keys: final(self).view().keys, kp: final(self).view().kp, sec: final(self).view().sec,
                level: final(self).view().level,
                init_end: final(self).view().init_end,
                fed_i: final(self).view().fed_i,
                fed_h: final(self).view().fed_h,
                init_rx: final(self).view().init_rx,
                log: final(self).view().log,
                ..v0
            }),
            ended_ok(v0) ==> ended_ok(final(self).view()),
            qs_ensures_feed(v0, final(self).view(), l, now, qs_rand(*r), was, max, ok, old(self).view(), data@),
            kp_step(v0, final(self).view()),
            kp_ok(v0) ==> tls_told(v0, final(self).view()),
            old(b).n() - final(b).n() <= x_feed_tls(l, data@.len() as nat),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + a_tls(0x1_0000) + a_apply(),
    {
        let ghost w = self.view();
        let ok = self.feed_tls(l, data, now, r, was, Tracked(b));
        proof {
            lemma_feed_some(v0, w, self.view(), l, now, qs_rand(*r), was, max, data@, ok);
        }
        ok
    }

    /// At most `max` of level `l`'s in-order CRYPTO bytes to TLS (`feed_read`, then `feed_tls`), and the witness of
    /// its acceptance clause: the server after the read and the bytes read.
    #[verifier::spinoff_prover]
    pub(super) fn feed(&mut self, l: Level, now: u64, r: &Rand, was: bool, max: usize, Tracked(b): Tracked<&mut Budget>)
        -> (res: (bool, Ghost<(SpecQuicServer, Seq<u8>)>))
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            old(self).tls.wf(),
            qsg_core_ok(old(self).view()),
            level_rank(l) >= level_rank(old(self).view().level),
            on_level(old(self).view(), l),
            was ==> l is OneRtt,
            !was && old(self).view().h3s.conn.v_phase_spec() is Open ==> !old(self).view().h3s.conn.v_live(PacketKind::OneRtt),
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
            ended_ok(old(self).view()) ==> ended_ok(final(self).view()),
            qs_ensures_feed(old(self).view(), final(self).view(), l, now, qs_rand(*r), was, max as nat, res.0, res.1@.0,
                res.1@.1),
            kp_step(old(self).view(), final(self).view()),
            kp_ok(old(self).view()) ==> tls_told(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_feed(l, max as nat),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_feed(),
    {
        hide(qs_ensures_feed);
        let ghost v0 = self.view();
        let data = self.feed_read_p(l, max, Tracked(b));
        let ghost w = self.view();
        if data.len() == 0 {
            proof {
                lemma_feed_none(v0, w, l, now, qs_rand(*r), was, max as nat, data@);
            }
            return (true, Ghost((w, data@)));
        }
        proof {
            lemma_feed_tls_le(l, data@.len() as nat, max as nat);
            lemma_read_on(v0, w, l, max as nat, data@);
        }
        let ok = self.feed_given(l, &data, now, r, was, Ghost(v0), Ghost(max as nat), Tracked(b));
        (ok, Ghost((w, data@)))
    }
}

} // verus!
