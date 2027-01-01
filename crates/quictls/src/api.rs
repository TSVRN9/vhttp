//! `QuicServerApi` (SC-1b, design §7.1, §9.3): one QUIC+TLS+HTTP/3 connection's frozen contract, today's
//! `quictls::server::QuicServer`, to be implemented as `QuicServerG<C: ConnApi, T: TlsApi, H: H3Api, S: H3ServerApi>`
//! which reaches the connection and h3 only through `S`. It is stated over the view `SpecQuicServer`
//! (api_spec/qs_view.rs). Each method ensures its step relation: Task 19's (`accepted_ok`, `receive_step`,
//! `transmit_step`, `timeout_step`, `pump_step`, `respond_step`, api_spec/qs_step.rs), or, for the calls Task 19 left
//! without one, `qs_poll_cids_step`, `qs_reset_step` and `qs_retire_step` below, each today's ensures with its
//! composition through `H3ServerApi` and its frame. Events come back by move.
//!
//! Named fill, not stated here (S19's split; a strengthening §7.5 allows): `accepted_ok`'s Retry clauses (§9.11, SH-9/QT;
//! `accept` takes no `RetryInfo` until that type exists). TLS's transcript is stated: its steps are `tls_fed_by` in
//! `accepted_ok`, `receive_step` and `pump_step`, and `lemma_wf` ties its record to the CRYPTO bytes both ways
//! (`rfc8446_server`, `v_tls_fed`, `v_tls_sent`; docs/rfc8446-server.md).
//!
//! The satisfiability witnesses (§7.3) are relative to the connection's, as `H3ServerApi`'s are: each `sat_qs_*`
//! takes as premises the connection-level facts `ConnApi`'s witness (Task 20) supplies.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_held::{installed, lemma_ext_refl, lemma_held_start};
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::*;
use crate::glue::{Rand, TlsCall};
#[cfg(verus_keep_ghost)]  // N9 and N11 (SCT-R10): the shell's `QsNeeds::lemma_issues` and `lemma_routed`, one call each
pub use crate::cids::{adds_known, id_known, ids_on, lemma_accept_kept, lemma_hs_timeout, lemma_issues, lemma_routed, polled_out, qs_clean, qs_routed, routed_kept};
#[cfg(verus_keep_ghost)]  // the handshake deadline
pub use crate::cids::{accept_kept, hs_open};
#[cfg(verus_keep_ghost)]
pub use crate::keys_run::{key_carried, key_moved, kp_grown, kp_installed, lemma_accept_installed, lemma_key_step};
#[cfg(verus_keep_ghost)]
pub use crate::rest_run::{lemma_accept_rest, lemma_rest_step, rest_carried};
#[cfg(verus_keep_ghost)]  // the reset tokens
pub use crate::cids::{ids_held, lemma_ids_held, lemma_routes_grew, lemma_issued_routed, lemma_issued_token, lemma_sent_token, qs_issued, qs_reset_key, qs_resets_with, tp_token};
#[cfg(verus_keep_ghost)]  // why a connection ended in silence
pub use crate::closing::{conn_ended, end_ground, end_ok, lemma_accept_end, lemma_end_ground, lemma_end_transmit, timer_ground};
#[cfg(verus_keep_ghost)]  // the graceful shutdown (RFC 9114 §5.2)
pub use crate::{api_spec::qs_ensures::{qs_told, qs_told_kept}, told::lemma_told};
use byteq::budget::Budget;
use byteq::capvec::CapVec;
use h3::message::{Response, SpecResponse};
use quic::aead::{SpecKeyPair, MAX_UDP_PAYLOAD};
use quic::api_spec::conn_view::SpecConn;
#[allow(unused_imports)]
use quic::api_spec::conn_vocab::*;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::codes::MAX_CID_LEN;
use quic::conn::{B_PUMP, RAND_LEN};
use quic::datagram::{PathId, MAX_DATAGRAM};
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::h3_server_api::*;
use quic::payload::PacketKind;
use quic::route::CidUpdate;
use quic::tp::TransportParams;
use tls::api_spec::SpecTls;
use tls::config::ServerConfig;
use tls::flight::Level;
// Spec fns: erased from a plain (non-Verus) build, so imported only where ghost code is kept.
#[cfg(verus_keep_ghost)]
use h3::api::cost_log2;
#[cfg(verus_keep_ghost)]
use h3::conn::{fields_size, resp_fields};
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_droppable;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::integ_limit;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::{h3s_step_receive_kp, lemma_rx_kp_none, pipe_receive_rx, rx_of_kp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::{conn_reset_at, conn_step_close, conn_step_on_reset_candidate, conn_step_on_timeout, conn_step_poll_cid_updates, conn_step_poll_transmit};
#[cfg(verus_keep_ghost)]
use h3::codes::H3_NO_ERROR;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::pipe_step::{allowed_accept_err, pass_cx, pipe_mid, pipe_receive_step};

verus! {

/// `Rand`'s view.
pub open spec fn qs_rand(r: Rand) -> SpecRand {
    SpecRand { conn: r.conn@, refeed: r.refeed@, complete: r.complete@, tls: r.tls@ }
}

/// What callers may use of `wf`: no 1-RTT key outlives a failed handshake, the CRYPTO memory bound (D6), three key
/// slots, and the glue's own invariant.
pub open spec fn qs_inv(v: SpecQuicServer) -> bool {
    &&& v.v_one_rtt_forgotten()
    &&& v_crypto_held_ok(v.v_conn_spec())
    &&& v.keys.len() == 3
    &&& h3s_inv(v.h3s)
    // h3's tables are within the transport's stream credit (`H3Api`'s own invariant).
    &&& h3::api::h3_load_ok(v.h3s.h3)
    &&& qs_kp_inv(v)
    &&& qs_complete_ok(v)
    &&& qs_keys_discarded(v)
    // What arrived for TLS and can be handed to it was (`v_crypto_pending_spec` says whether some is left).
    &&& crate::api_spec::qs_ate::all_ate(v)
    // And what waits is at the level TLS reads, no more of it than a buffer.
    &&& crate::api_spec::qs_ate::all_waits(v)
    // What TLS said is queued, whole.
    &&& crate::api_spec::qs_ate::all_queued(v)
    // 1-RTT keys are live only once TLS answered that the handshake is complete.
    &&& crate::api_spec::qs_tls::done_told(v.h3s.conn, crate::api_spec::qs_tls::answers(v.log))
    // And from then on for good.
    &&& crate::api_spec::qs_tls::done_stays(v.h3s.conn, crate::api_spec::qs_tls::answers(v.log))
}

/// `poll_cid_updates() -> out`: today's ensures; the connection's step through `H3ServerApi`; only the glue and the
/// key slots move.
pub open spec fn qs_poll_cids_step(old: SpecQuicServer, new: SpecQuicServer, out: Seq<CidUpdate>) -> bool {
    &&& qs_ensures_poll_cid_updates(old, new, Seq::empty(), out)
    &&& qs_h3s_only(old, new)
    &&& conn_step_poll_cid_updates(old.h3s.conn, new.h3s.conn, Seq::empty(), out)
    &&& h3s_conn_only(old.h3s, new.h3s)
    &&& h3s_held_ok(new.h3s)
    // Each reset token it leaves registered came in a packet processed (RFC 9000 §10.3.1).
    &&& quic::rfc_tokens::registered_told(new.h3s.conn)
    // HTTP/3 of an open connection has started and been told all that the streams had for it.
    &&& crate::api_spec::qs_view::h3_on(new)
}

/// `on_reset_candidate(tail, now) -> ev`: today's ensures; the connection's step on the tail, then h3's `pump`; only
/// the glue and the key slots move.
#[verifier::opaque]
pub open spec fn qs_reset_step(
    old: SpecQuicServer,
    tail: Seq<u8>,
    now: u64,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
) -> bool {
    &&& qs_ensures_on_reset_candidate(old, new, tail, now, Seq::empty(), ev)
    // N6: one pump's events.
    &&& ev.len() <= qs_ev_cap()
    &&& qs_h3s_only(old, new)
    &&& exists|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev)
    // HTTP/3 of an open connection has started and been told all that the streams had for it.
    &&& crate::api_spec::qs_view::h3_on(new)
    // The streams the client allows us are those its log says.
    &&& crate::api_spec::qs_credit::few_told(new)
    // RFC 9002 §6: its recovery is where its history led, open or not (so what a closing period's probe timeout is made of is told).
    &&& quic::conn::conn_ld_ok(old.v_conn_spec()) && quic::conn::conn_ld_ok(new.v_conn_spec())
    // RFC 9002 §6.2.1: what the loss detection timer reads was told by its log.
    &&& crate::api_spec::qs_gone::timer_told(old)
}

/// `count_record()`: one record of loss recovery's queue processed. Only the connection moves, by `count_record`'s
/// relation; nothing is received, and h3 and the glue's fields stay.
pub open spec fn qs_count_step(old: SpecQuicServer, new: SpecQuicServer) -> bool {
    &&& qs_h3s_only(old, new)
    &&& h3s_conn_only(old.h3s, new.h3s)
    &&& quic::api_spec::conn_record::conn_step_counted(old.v_conn_spec(), new.v_conn_spec())
    // RFC 9002 §6.2.1: what the loss detection timer reads was told by its log.
    &&& crate::api_spec::qs_gone::timer_told(old)
    &&& h3s_held_ok(new.h3s)
    &&& crate::api_spec::qs_view::h3_on(new)
}

/// `count_record`'s work: the connection's step and the key slots' sync, both constants.
pub open spec fn x_qs_count() -> nat {
    quic::api::cost::x_bstep() + 4 * crate::qsg::cost::k_h3s()
}

/// `qs_reset_step` of a datagram that came by `path` (RFC 9000 §10.3.1): the connection's step drains only for a token of an ID sent with on it.
pub open spec fn qs_reset_at(old: SpecQuicServer, tail: Seq<u8>, path: PathId, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>) -> bool {
    &&& qs_reset_step(old, tail, now, new, ev)
    &&& exists|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now)
        && conn_reset_at(old.h3s.conn, m.conn, tail, path) && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev)
}

/// `retire()`: today's `retire_closed` ensures (a Closed connection's structures to its teardown slots, the backlog
/// measure not raised); only the connection and the key slots move, and those of a connection not Closed stay.
pub open spec fn qs_retire_step(old: SpecQuicServer, new: SpecQuicServer) -> bool {
    &&& qs_ensures_retire_closed(old, new)
    &&& qs_h3s_only(old, new)
    &&& h3s_conn_only(old.h3s, new.h3s)
    // The histories go on, and nothing is sent.
    &&& quic::api_spec::conn_on::conn_on(old.v_conn_spec(), new.v_conn_spec())
    // Nothing is received.
    &&& quic::api_spec::conn_fed::conn_fed(old.v_conn_spec(), new.v_conn_spec(), None, 0)
    // N7 (COORD-R3): the paths kept.
    &&& quic::api_spec::conn_paths::conn_paths_kept(old.v_conn_spec(), new.v_conn_spec())
    &&& new.v_conn_spec().paths.paths == old.v_conn_spec().paths.paths
    // C34 (ruling COORD-R6): every request h3 lets the application answer is held.
    &&& h3s_held_ok(new.h3s)
    // HTTP/3 of an open connection has started and been told all that the streams had for it.
    &&& crate::api_spec::qs_view::h3_on(new)
    // Nothing moves but under a Closed connection.
    &&& !(old.v_conn_spec().v_phase_spec() is Closed) ==> new.h3s == old.h3s
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
//# Endpoints initiate the graceful shutdown of an HTTP/3 connection by sending a GOAWAY frame.
/// `goaway() -> ev`: h3's GOAWAY through `H3ServerApi::shutdown` (`h3s_step_shutdown`: a started h3 is told, the first
/// time by one GOAWAY frame on the control stream); only the glue and the key slots move, and no timer comes earlier.
pub open spec fn qs_goaway_step(old: SpecQuicServer, new: SpecQuicServer, ev: Seq<AppEvent>) -> bool {
    &&& qs_h3s_only(old, new)
    &&& h3s_step_shutdown(old.h3s, new.h3s, Seq::empty(), ev)
    &&& v_crypto_held_ok(new.v_conn_spec())
    &&& new.v_one_rtt_forgotten()
    &&& old.h3s.started ==> qs_told(new)
    &&& new.v_conn_spec().v_phase_spec() is Open ==> old.v_conn_spec().v_phase_spec() is Open
    // No timer moves to a time `on_timeout` has passed (`shell::wake`).
    &&& new.v_conn_spec().v_keeps_later(old.v_conn_spec())
    // N7 (COORD-R3): the paths kept.
    &&& quic::api_spec::conn_paths::conn_paths_kept(old.v_conn_spec(), new.v_conn_spec())
    &&& new.v_conn_spec().paths.paths == old.v_conn_spec().paths.paths
    // C34 (ruling COORD-R6): every request h3 lets the application answer is held.
    &&& h3s_held_ok(new.h3s)
    // HTTP/3 of an open connection has started and been told all that the streams had for it.
    &&& crate::api_spec::qs_view::h3_on(new)
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
//# An endpoint that completes a
//# graceful shutdown SHOULD use the H3_NO_ERROR error code when closing
//# the connection.
/// `end(now)`: the server's own end of the connection, an application close with H3_NO_ERROR and no reason (RFC 9000
/// §10.2). An Open connection is Closing after it, any other is as it was; h3 and its queue do not move.
pub open spec fn qs_end_step(old: SpecQuicServer, new: SpecQuicServer, now: u64) -> bool {
    &&& qs_h3s_only(old, new)
    &&& h3s_conn_only(old.h3s, new.h3s)
    &&& conn_step_close(old.v_conn_spec(), new.v_conn_spec(), H3_NO_ERROR, true, Seq::empty(), now)
    &&& v_crypto_held_ok(new.v_conn_spec())
    &&& new.v_one_rtt_forgotten()
    &&& !(new.v_conn_spec().v_phase_spec() is Open)
    // C34 (ruling COORD-R6): every request h3 lets the application answer is held.
    &&& h3s_held_ok(new.h3s)
    // HTTP/3 of an open connection has started and been told all that the streams had for it.
    &&& crate::api_spec::qs_view::h3_on(new)
    // HTTP/3 had started if the handshake was complete.
    &&& old.v_conn_spec().v_phase_spec() is Open && crate::api_spec::qs_credit::log_done(old.tls.cfg, old.tls.tp, old.log) ==> old.h3s.started
    // RFC 9002 §6: its recovery is where its history led, open or not (so what a closing period's probe timeout is made of is told).
    &&& quic::conn::conn_ld_ok(old.v_conn_spec()) && quic::conn::conn_ld_ok(new.v_conn_spec())
    // RFC 9002 §6.2.1: what the loss detection timer reads was told by its log.
    &&& crate::api_spec::qs_gone::timer_told(old)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.1
//# Senders MUST NOT send data in excess of either limit.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# A server
//# sends zero or more interim HTTP responses on the same stream as the
//# request, followed by a single final HTTP response, as detailed below.
/// When `send_response` may refuse (rule 5): where the glue may (`allowed_h3s_send_err`: `Busy` while earlier output
/// waits for send room, `Rejected` where h3 may refuse or the response is over what the glue holds at once).
pub open spec fn allowed_qs_send_err(v: SpecQuicServer, id: u64, r: SpecResponse, fin: bool, e: SendError) -> bool {
    allowed_h3s_send_err(v.h3s, id, r, fin, e)
}

/// `allowed_qs_send_err` is not vacuous: with nothing waiting, `Busy` is refused.
proof fn lemma_allowed_qs_send_err_rejects(v: SpecQuicServer, id: u64, r: SpecResponse, fin: bool)
    requires
        v.h3s.v_idle_spec(),
    ensures
        !allowed_qs_send_err(v, id, r, fin, SendError::Busy),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.1
//# Senders MUST NOT send data in excess of either limit.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# A server
//# sends zero or more interim HTTP responses on the same stream as the
//# request, followed by a single final HTTP response, as detailed below.
/// When `send_body` may refuse (rule 5): where the glue may (`allowed_h3s_body_err`).
pub open spec fn allowed_qs_body_err(v: SpecQuicServer, id: u64, d: Seq<u8>, e: SendError) -> bool {
    allowed_h3s_body_err(v.h3s, id, d, e)
}

/// `allowed_qs_body_err` is not vacuous: with nothing waiting, `Busy` is refused.
proof fn lemma_allowed_qs_body_err_rejects(v: SpecQuicServer, id: u64, d: Seq<u8>)
    requires
        v.h3s.v_idle_spec(),
    ensures
        !allowed_qs_body_err(v, id, d, SendError::Busy),
{
}

/// Cost constants (§7.5: set with headroom, at most the shell turn's per unit, at least `H3ServerApi`'s and the
/// TLS step's; a fill may lower one, never raise it without a ruling): per byte, per call, per tree level.
/// Raised by Task 23 under the coordinator's rulings (b)/(c) of 2026-12-03 (RCA C23): each must cover what one call makes of `H3ServerApi`'s and `TlsApi`'s calls
/// (`compose::lemma_qs_cost_covers`).
pub closed spec fn c_qs_byte() -> nat {
    0x200_0000
}

/// Raised by QS-G under ruling QSG-R2 (2026-12-09; RCA cost-callee-fixed): a call's fixed work is its callees' fixed
/// terms, not unit data: `H3ServerApi::pump`'s and `crypto_drop`'s `B_PUMP` flush (`c_h3s_byte · B_PUMP` each) and the
/// CRYPTO writes of TLS's flights (`TLS_SEND_MAX` bytes at `c_h3s_byte`), within the shell's `x_unit`.
pub closed spec fn c_qs_unit() -> nat {
    0x20_0000_0000
}

pub closed spec fn c_qs_level() -> nat {
    0x1_0000
}

/// The memory one connection holds at most, TLS, h3 and the glue included (T7): the shell's per-slot reservation.
/// Raised by Task 23 under the coordinator's rulings (b)/(c) of 2026-12-03 (RCA C23): the glue's, TLS's and its own (`compose::lemma_qs_mem_parts`).
/// Raised with `mem_h3s` by F-QREC (ruling R5, 2026-12-03: recovery's derived `rec_mem_cap`).
pub closed spec fn mem_qs() -> nat {
    0xd2_3000
}

/// The constants' values, for the layers that compose them (Task 23's cost and memory sums).
pub proof fn lemma_qs_cost_values()
    ensures
        c_qs_byte() == 0x200_0000,
        c_qs_unit() == 0x20_0000_0000,
        c_qs_level() == 0x1_0000,
        mem_qs() == 0xd2_3000,
{
}

pub open spec fn x_qs_call(n: nat) -> nat {
    c_qs_unit() + c_qs_level() * (cost_log2(n) + 1)
}

/// `d` bytes taken or produced, on a state of size `n`.
pub open spec fn x_qs_bytes(d: nat, n: nat) -> nat {
    c_qs_byte() * (d + 1) + x_qs_call(n)
}

/// The stream events the connection holds for h3 (fed at this call's `pump`).
pub open spec fn qs_events(v: SpecQuicServer) -> nat {
    h3s_pending_events(v.h3s)
}

/// N4's bound: one unit per queued stream event (`EV_CAP`) and their payload bytes (`EV_DATA_CAP`).
pub open spec fn qs_events_cap() -> nat {
    quic::streams::EV_CAP as nat + quic::streams::EV_DATA_CAP as nat
}

pub open spec fn x_qs_accept(d: nat) -> nat {
    x_qs_bytes(d, 0) + mem_qs()
}

/// `pump_backlog`: `B_PUMP` teardown nodes, `B_PUMP` CRYPTO bytes to TLS, the stash refed, h3 fed, `B_PUMP` flushed.
pub open spec fn x_qs_pump(v: SpecQuicServer, n: nat) -> nat {
    x_qs_bytes(3 * B_PUMP as nat + MAX_UDP_PAYLOAD as nat + qs_events(v), n)
}

pub open spec fn x_qs_respond(r: SpecResponse, n: nat) -> nat {
    x_qs_bytes(fields_size(resp_fields(r)) as nat + r.body.len() + B_PUMP as nat, n)
}

/// `send_body`: the piece taken (at most `H3S_BODY_CHUNK` bytes) and a flush.
pub open spec fn x_qs_body(d: nat, n: nat) -> nat {
    x_qs_bytes(quic::h3_server_api::h3s_body_taken(d) + B_PUMP as nat, n)
}

pub trait QuicServerApi<'a>: Sized {
    spec fn view(&self) -> SpecQuicServer;

    spec fn wf(&self) -> bool;

    spec fn mem_len(&self) -> nat;

    /// Whether each call keeps its cap of `mem_ask` in the bytes it asks the allocator for. An implementation
    /// whose calls are proved to says `mem_ask::sized()`; `false` claims nothing.
    spec fn capped() -> bool;

    /// The sizes rustc gives the types are all that the caps rest on (`mem_ask::sizes_ok` checks them before start-up).
    proof fn lemma_capped()
        ensures
            crate::api_spec::mem_ask::sized() ==> Self::capped(),
    ;

    /// What callers may use of `wf`.
    proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            qs_inv(self.view()),
            self.mem_len() <= mem_qs(),
            // UNITS-C N4 and N5: what the connection holds for h3 and for the route table is bounded.
            qs_events(self.view()) <= qs_events_cap(),
            self.view().v_conn_spec().v_updates_spec().len() <= quic::conn::CID_UPDATES_CAP as nat,
            // N8: the connection's own invariant (`ConnApi::lemma_wf`), which `lemma_drained_droppable` reads; it holds
            // RFC 9000 §9.5 over every datagram sent (`quic::api_spec::cid_hist::cid_reuse_ok`).
            quic::api::conn::conn_inv(self.view().v_conn_spec()),
            // Clause C: the TLS handshake over what TLS was fed, sent and derived so far is RFC 8446's (tls::rfc8446).
            tls::rfc8446::rfc8446_server(self.view().tls.cfg, self.view().tls.tp, self.view().tls.wire),
            // And the bytes received there are the CRYPTO bytes that arrived, each level's from its first on.
            v_tls_fed(self.view()),
            // And the bytes sent there are the CRYPTO bytes of every datagram sent, at their own level.
            v_tls_sent(self.view()),
            // Both sides' transport parameters are those of the handshake (RFC 9001 §8.2).
            tp_told(self.view().v_conn_spec(), self.view().tls),
            // The alert TLS failed with is the code the connection closed with (RFC 9001 §4.8).
            v_tls_failed(self.view()),
            // The keys of a level that ended are gone (RFC 9001 §4.9.1, §4.9.2).
            v_keys_dropped(self.view()),
            // Higher packet numbers go with the same or newer keys, each phase's of TLS's secrets (RFC 9001 §5.5, §6.1, §6.4).
            v_keys_ordered(self.view()),
            // The Handshake and first 1-RTT keys are those of the handshake's own secrets (RFC 9001 §5.1).
            v_keys_tls(self.view()),
            // An open connection has installed every key TLS gave (RFC 9001 §4.1.4).
            crate::api_spec::qs_opens::keys_given(self.view()),
            // While the connection is open TLS has sent no alert, every level it left was read to its end, and the
            // connection took every byte TLS sent, and it is complete exactly when TLS is.
            self.view().v_conn_spec().v_phase_spec() is Open ==> v_tls_going(self.view()),
    ;

    /// The connection for the client Initial `d`, with TLS run on its CRYPTO data (RFC 9000 §7.2, §14.1).
    fn accept(
        cfg: &'a ServerConfig,
        d: &[u8],
        path: PathId,
        now: u64,
        r: &Rand,
        tp: &TransportParams,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (res: (Option<Self>, CapVec<AppEvent>))
        requires
            cfg.wf(),
            old(b).n() >= x_qs_accept(d@.len() as nat),
        ensures
            res.1.wf(),
            res.1.cap() <= qs_ev_cap(),
            match res.0 {
                Some(q) => q.wf() && q.view().tls.cfg == cfg@ && accepted_ok(
                    d@,
                    path,
                    now,
                    qs_rand(*r),
                    *tp,
                    Some(q.view()),
                    res.1@,
                ),
                None => accepted_ok(d@, path, now, qs_rand(*r), *tp, None, res.1@),
            },
            old(b).n() - final(b).n() <= x_qs_accept(d@.len() as nat),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_accept(d@.len()),
    ;

    /// A datagram routed to this connection: the pipeline, TLS, the refeed, the stash, h3 (T2's per-datagram step). `spare`:
    /// no datagram is kept for later, this one or one before it (RFC 9001 §5.7 leaves keeping it to us).
    /// Returned with h3's events: whether the pipeline ended an open connection (`told_marks::shut_said`).
    fn receive(&mut self, d: &[u8], path: PathId, now: u64, r: &Rand, spare: bool, Tracked(b): Tracked<&mut Budget>) -> (out:
        (CapVec<AppEvent>, bool))
        requires
            old(self).wf(),
            old(b).n() >= x_qs_bytes(d@.len() + qs_events(old(self).view()), old(self).mem_len()),
        ensures
            final(self).wf(),
            out.0.wf(),
            out.0.cap() <= qs_ev_cap(),
            receive_step(old(self).view(), d@, path, now, qs_rand(*r), final(self).view(), out.0@),
            crate::told_marks::shut_said(old(self).view().log, final(self).view().log, old(self).view().h3s.conn,
                final(self).view().h3s.conn, out.1),
            !spare ==> crate::api_spec::qs_step::stash_kept(old(self).view(), d@, path, now, qs_rand(*r), final(self).view(), out.0@),
            spare ==> final(self).view().stash is None,
            old(b).n() - final(b).n() <= x_qs_bytes(d@.len() + qs_events(old(self).view()), old(self).mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_receive(d@.len()),
    ;

    /// The next datagram, protected under the keys held: its path and bytes, by move.
    fn transmit(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: (Option<PathId>, CapVec<u8>))
        requires
            old(self).wf(),
            old(b).n() >= x_qs_bytes(MAX_DATAGRAM as nat, old(self).mem_len()),
        ensures
            final(self).wf(),
            r.1.wf(),
            transmit_step(old(self).view(), now, final(self).view(), r.0, r.1@),
            // A send leaves recovery's queue empty, if it was.
            !quic::conn::v_has_records(old(self).view().h3s.conn) ==> !quic::conn::v_has_records(final(self).view().h3s.conn),
            old(b).n() - final(b).n() <= x_qs_bytes(MAX_DATAGRAM as nat, old(self).mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_transmit(),
    ;

    fn on_timeout(&mut self, now: u64, rand: &[u8; RAND_LEN], ids: bool, Tracked(b): Tracked<&mut Budget>) -> (ev: CapVec<
        AppEvent,
    >)
        requires
            old(self).wf(),
            old(b).n() >= x_qs_bytes(qs_events(old(self).view()), old(self).mem_len()),
        ensures
            final(self).wf(),
            ev.wf(),
            ev.cap() <= qs_ev_cap(),
            timeout_step(old(self).view(), now, rand@, final(self).view(), ev@),
            old(b).n() - final(b).n() <= x_qs_bytes(qs_events(old(self).view()), old(self).mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_timeout(),
            // no draw for connection IDs: none is issued (RFC 9000 §5.1.1)
            !ids ==> final(self).view().h3s.conn.cids.issued_g == old(self).view().h3s.conn.cids.issued_g,
            // RFC 9000 §5.1.1: with a draw, an ID still short was refused a real repeat, or was short before a redraw not due.
            ids && final(self).view().h3s.conn.v_phase_spec() is Open ==> quic::api_spec::conn_paths::v_short_refused(old(self).view().h3s.conn, final(self).view().h3s.conn, rand@),
    ;

    /// One bounded step of backlog (D13): its events and its progress `(delivered, freed, streamed)`.
    fn pump_backlog(&mut self, now: u64, r: &Rand, Tracked(b): Tracked<&mut Budget>) -> (res: (
        CapVec<AppEvent>,
        Ghost<(nat, nat, nat)>,
    ))
        requires
            old(self).wf(),
            old(b).n() >= x_qs_pump(old(self).view(), old(self).mem_len()),
        ensures
            final(self).wf(),
            res.0.wf(),
            res.0.cap() <= qs_ev_cap(),
            pump_step(old(self).view(), now, qs_rand(*r), final(self).view(), res.0@, res.1@),
            old(b).n() - final(b).n() <= x_qs_pump(old(self).view(), old(self).mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_pump(),
    ;

    /// The response head and its first body piece (`H3ServerApi::send_response`); `fin` ends it.
    fn send_response(&mut self, id: u64, resp: &Response, fin: bool, Tracked(b): Tracked<&mut Budget>) -> (res: (
        Result<(), SendError>,
        CapVec<AppEvent>,
    ))
        requires
            old(self).wf(),
            old(b).n() >= x_qs_respond(resp@, old(self).mem_len()),
        ensures
            final(self).wf(),
            res.1.wf(),
            res.1.cap() == 0,
            respond_step(old(self).view(), id, resp@, fin, final(self).view(), res.1@, res.0),
            res.0 matches Err(e) ==> allowed_qs_send_err(old(self).view(), id, resp@, fin, e),
            old(b).n() - final(b).n() <= x_qs_respond(resp@, old(self).mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_respond(fields_size(resp_fields(resp@)) as nat + resp@.body.len()),
    ;

    /// More of a response's body (`H3ServerApi::send_body`): returns how many bytes were taken.
    fn send_body(&mut self, id: u64, data: &[u8], fin: bool, Tracked(b): Tracked<&mut Budget>) -> (res: (
        Result<usize, SendError>,
        CapVec<AppEvent>,
    ))
        requires
            old(self).wf(),
            old(b).n() >= x_qs_body(data@.len() as nat, old(self).mem_len()),
        ensures
            final(self).wf(),
            res.1.wf(),
            res.1.cap() == 0,
            send_body_step(old(self).view(), id, data@, fin, final(self).view(), res.1@, res.0),
            res.0 matches Err(e) ==> allowed_qs_body_err(old(self).view(), id, data@, e),
            old(b).n() - final(b).n() <= x_qs_body(data@.len() as nat, old(self).mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_body(data@.len()),
    ;

    /// GOAWAY (RFC 9114 §5.2), through `H3ServerApi::shutdown`: a started h3's client is told that no further request is
    /// accepted. Before h3 starts there is nothing to send it on.
    fn goaway(&mut self, Tracked(b): Tracked<&mut Budget>) -> (ev: CapVec<AppEvent>)
        requires
            old(self).wf(),
            old(b).n() >= x_qs_body(0, old(self).mem_len()),
        ensures
            final(self).wf(),
            ev.wf(),
            ev.cap() == 0,
            qs_goaway_step(old(self).view(), final(self).view(), ev@),
            old(self).view().h3s.started ==> qs_told(final(self).view()),
            old(b).n() - final(b).n() <= x_qs_body(0, old(self).mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_goaway(),
    ;

    /// The server's own end of the connection: CONNECTION_CLOSE with H3_NO_ERROR (RFC 9114 §5.2, §8.1).
    fn end(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_qs_body(0, old(self).mem_len()),
        ensures
            final(self).wf(),
            qs_end_step(old(self).view(), final(self).view(), now),
            old(b).n() - final(b).n() <= x_qs_body(0, old(self).mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_small(),
    ;

    /// The routing updates (RFC 9000 §5.1), by move.
    fn poll_cid_updates(&mut self, Tracked(b): Tracked<&mut Budget>) -> (out: CapVec<CidUpdate>)
        requires
            old(self).wf(),
            old(b).n() >= x_qs_bytes(
                old(self).view().v_conn_spec().v_updates_spec().len() * (MAX_CID_LEN as nat + 16),
                old(self).mem_len(),
            ),
        ensures
            final(self).wf(),
            out.wf(),
            qs_poll_cids_step(old(self).view(), final(self).view(), out@),
            old(b).n() - final(b).n() <= x_qs_bytes(
                old(self).view().v_conn_spec().v_updates_spec().len() * (MAX_CID_LEN as nat + 16),
                old(self).mem_len(),
            ),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_cids(),
    ;

    /// `on_reset_candidate` of a token the connection takes, with no stream event waiting: it drains, and HTTP/3 is not
    /// pumped, for it has nothing to hear (RFC 9000 §10.2.2). What the call asks for is small (`m_reset_quiet`).
    fn on_reset_quiet(&mut self, tail: &[u8; 16], path: PathId, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).view().h3s.conn.v_events_spec().len() == 0,
            old(self).view().v_conn_spec().v_phase_spec() is Open,
            old(self).view().v_conn_spec().v_reset_matches_on(tail@, path),
            old(b).n() >= x_qs_bytes(qs_events(old(self).view()) + B_PUMP as nat, old(self).mem_len()),
        ensures
            // it arms no timer that is due (RFC 9000 §10.2: the draining period lasts)
            now < u64::MAX && old(self).view().v_conn_spec().v_timers_later(now) ==> final(self).view().v_conn_spec().v_timers_later(now),
            // the key phase goes with its keys, or stays: no deadline of it is new
            final(self).view().kp is None || final(self).view().kp == old(self).view().kp,
            quic::conn::v_has_records(final(self).view().h3s.conn) == quic::conn::v_has_records(old(self).view().h3s.conn),
            final(self).wf(),
            final(self).view().v_conn_spec().v_phase_spec() is Draining,
            qs_ensures_on_reset_candidate(old(self).view(), final(self).view(), tail@, now, Seq::empty(), Seq::empty()),
            qs_reset_at(old(self).view(), tail@, path, now, final(self).view(), Seq::empty()),
            qs_reset_step(old(self).view(), tail@, now, final(self).view(), Seq::empty()),
            old(b).n() - final(b).n() <= x_qs_bytes(qs_events(old(self).view()) + B_PUMP as nat, old(self).mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_reset_quiet(),
    ;

    /// A stateless reset candidate's last 16 bytes (RFC 9000 §10.3.1).
    fn on_reset_candidate(&mut self, tail: &[u8; 16], path: PathId, now: u64, Tracked(b): Tracked<&mut Budget>) -> (ev: CapVec<
        AppEvent,
    >)
        requires
            old(self).wf(),
            old(b).n() >= x_qs_bytes(qs_events(old(self).view()) + B_PUMP as nat, old(self).mem_len()),
        ensures
            final(self).wf(),
            ev.wf(),
            ev.cap() <= qs_ev_cap(),
            qs_ensures_on_reset_candidate(old(self).view(), final(self).view(), tail@, now, Seq::empty(), ev@),
            qs_reset_at(old(self).view(), tail@, path, now, final(self).view(), ev@),
            qs_reset_step(old(self).view(), tail@, now, final(self).view(), ev@),
            old(b).n() - final(b).n() <= x_qs_bytes(qs_events(old(self).view()) + B_PUMP as nat, old(self).mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_reset(),
    ;

    /// Whether loss recovery has a record still to process.
    fn has_records(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= quic::api::cost::x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= quic::api::cost::x_conn(0),
            r == quic::conn::v_has_records(self.view().v_conn_spec()),
    ;

    /// One record of loss recovery's queue processed, in constant work: a caller empties the queue before it sends.
    fn count_record(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_qs_count(),
        ensures
            final(self).wf(),
            qs_count_step(old(self).view(), final(self).view()),
            quic::conn::v_rec_measure(old(self).view().v_conn_spec()) <= 2 * quic::api::recovery::MAX_RECORDS,
            quic::conn::v_has_records(old(self).view().v_conn_spec()) ==> quic::conn::v_rec_measure(
                final(self).view().v_conn_spec()) < quic::conn::v_rec_measure(old(self).view().v_conn_spec()),
            old(b).n() - final(b).n() <= x_qs_count(),
            Self::capped() ==> final(b).asked() + quic::api_spec::mem_ask::m_c_weight() * quic::conn::v_rec_measure(
                final(self).view().v_conn_spec()) <= old(b).asked() + quic::api_spec::mem_ask::m_c_weight()
                * quic::conn::v_rec_measure(old(self).view().v_conn_spec()),
    ;

    /// 9b4 D9: a Closed connection's live structures to its teardown slots, in O(1).
    fn retire(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_qs_call(old(self).mem_len()),
        ensures
            final(self).wf(),
            qs_retire_step(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_qs_call(old(self).mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked() + m_small(),
    ;

    /// What is left drops in O(1): nothing is backlogged, and the connection is `conn_droppable` (Closed, retired, its
    /// collections empty), so the drop frees only the fixed buffers (rule 7).
    fn drop_empty(self, Tracked(b): Tracked<&mut Budget>)
        requires
            self.wf(),
            !self.view().v_has_backlog_spec(),
            conn_droppable(self.view().v_conn_spec()),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked(),
    ;

    fn next_timeout(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            qs_next_timeout_kp(self.view(), r),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked(),
    ;

    /// Whether h3 has started, so that `goaway` can tell the client.
    fn h3_started(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == self.view().h3s.started,
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked(),
    ;

    /// Whether the connection is open: neither closing, draining nor closed. In O(1).
    fn is_open(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == (self.view().v_conn_spec().v_phase_spec() is Open),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked(),
    ;

    /// What tells whether a datagram was processed (RFC 9000 §10.3.1), read before and after it.
    fn taken_mark(&self, Tracked(b): Tracked<&mut Budget>) -> (r: quic::taken_mark::TakenMark)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == quic::taken_mark::taken_mark_of(self.view().v_conn_spec()),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked(),
    ;

    /// Whether `tail` is the token of a CID sent with on `path`: what `on_reset_candidate` drains an open connection for (RFC 9000 §10.3.1).
    fn reset_matches_on(&self, tail: &[u8; 16], path: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == self.view().v_conn_spec().v_reset_matches_on(tail@, path),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked(),
    ;

    /// Whether stream events wait for HTTP/3.
    fn events_waiting(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == (self.view().h3s.conn.v_events_spec().len() > 0),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked(),
    ;

    /// Whether a datagram is kept, to be taken up when its keys come (RFC 9001 §5.7): it may yet be processed.
    fn keeps_datagram(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == (self.view().stash is Some),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked(),
    ;

    /// N1 (UNITS-C): the connection reached Closed (RFC 9000 §10.2), in O(1).
    fn is_closed(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == (self.view().v_conn_spec().v_phase_spec() is Closed),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked(),
    ;

    /// N2 (UNITS-C): 1-RTT keys are live (the handshake count), in O(1).
    fn is_established(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == self.view().v_conn_spec().v_live(PacketKind::OneRtt),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked(),
    ;

    /// Path `q` is one of the connection's (RFC 9000 §9): a packet that opened came on it. In O(1).
    fn has_path(&self, q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == quic::api_spec::conn_paths::conn_paths(self.view().v_conn_spec()).contains(q),
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
    ;

    /// The connection's tokens with the paths they count on (`ConnApi::token_marks`, RFC 9000 §10.3.1).
    fn token_marks(&self, Tracked(b): Tracked<&mut Budget>) -> (r: quic::cid::TokenMarks)
        requires
            self.wf(),
            old(b).n() >= quic::api::conn::X_TAKES,
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= quic::api::conn::X_TAKES,
            forall|t: Seq<u8>, q: PathId| #[trigger] self.view().h3s.conn.v_reset_matches_on(t, q) <==> exists|i: int|
                0 <= i < 8 && #[trigger] quic::cid::marked_at(r@, i, t, q),
    ;

    /// Whether a datagram that came by path `q` and ends in `tail` is a Stateless Reset for this connection
    /// (`ConnApi::takes_reset`, RFC 9000 §10.3.1).
    fn takes_reset(&self, tail: &[u8; 16], q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= quic::api::conn::X_TAKES,
        ensures
            r == self.view().h3s.conn.v_reset_matches_on(tail@, q),
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= quic::api::conn::X_TAKES,
    ;

    /// The first connection ID the connection drew (RFC 9000 §5.1), the one its long headers carry: always one of its own.
    fn first_cid(&self, Tracked(b): Tracked<&mut Budget>) -> (r: [u8; 8])
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            self.view().h3s.conn.cids.issued_g.len() > 0 && r@ == self.view().h3s.conn.cids.issued_g[0],
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
    ;

    /// N3 (UNITS-C): `drop_empty`'s requires (nothing backlogged, `conn_droppable`), in O(1).
    fn is_droppable(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == (!self.view().v_has_backlog_spec() && conn_droppable(self.view().v_conn_spec())),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked(),
    ;

    /// Ruling QSG-G4: the connection's part is a budgeted getter (`H3ServerApi::has_backlog`).
    fn has_backlog(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == (self.view().v_has_backlog_spec() || h3s_req_due(self.view().h3s) || h3s_flush_due(self.view().h3s)),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked(),
    ;

    /// C34 (ruling COORD-R6): the held request of least stream ID, when one is due (`H3ServerApi::next_request`).
    fn next_request(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<(u64, &h3::head::SecRequest)>)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            (r is Some) == h3s_req_due(self.view().h3s),
            r matches Some(p) ==> self.view().h3s.held.contains_key(p.0) && self.view().h3s.held[p.0] == p.1@
                && p.1.wf(),
            r matches Some(p) ==> h3s_next_req(self.view().h3s, p.0),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
            Self::capped() ==> final(b).asked() <= old(b).asked(),
    ;
}

// =====================================================================================================================
// Satisfiability (design §7.3), relative to the connection's
// =====================================================================================================================

/// A connection's view around glue view `h` and handshake view `t`: no key held, TLS at Initial, nothing fed, no
/// stash, no TLS call and no packet logged.
pub open spec fn qs_around(h: SpecH3Server, t: SpecTls) -> SpecQuicServer {
    SpecQuicServer {
        h3s: h,
        tls: t,
        keys: seq![None, None, None],
        level: Level::Initial,
        init_end: 0,
        fed_i: 0,
        fed_h: 0,
        init_rx: h.conn,
        stash: None,
        log: sat_log(),
        kp: None,
        sec: None,
        failed_lh: 0,
    }
}

/// N8 (UNITS-C; teardown ends, rule 7): a Closed connection the shell has retired (`retire`), whose backlog it has
/// drained (`pump_backlog`) and whose CID updates it has polled since it closed (no update left, the reset tokens in
/// step: none once Closed, RFC 9000 §10.2) is droppable: `drop_empty`'s requires hold. `conn_inv` is `lemma_wf`'s.
pub proof fn lemma_drained_droppable(v: SpecQuicServer)
    requires
        qs_inv(v),
        quic::api::conn::conn_inv(v.v_conn_spec()),
        v.v_conn_spec().v_phase_spec() is Closed,
        v.v_conn_spec().v_closed_retired(),
        !v.v_has_backlog_spec(),
        v.v_conn_spec().v_updates_spec().len() == 0,
        v.v_conn_spec().v_tokens_in_sync(),
    ensures
        !v.v_has_backlog_spec(),
        conn_droppable(v.v_conn_spec()),
{
    let c = v.v_conn_spec();
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_closed_retired(c);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tokens_in_sync(c);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(c);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec(c);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_registered(c);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(c, PacketKind::OneRtt);
    let reg = c.cids.tokens_registered;
    if reg.len() > 0 {
        assert(reg.contains(reg[0]));
    }
}

/// The log of a connection no packet of which was taken.
pub open spec fn sat_log() -> Seq<TlsCall> {
    seq![TlsCall::Born { odcid: Seq::empty() }]
}

/// TLS, the log and the connection agree on completion (`qs_complete_ok`) and on the packets taken (none): what every
/// reachable state has. These views hold no key, so their connection is one that needs none (`qs_keyed::keyed`): a Closed one,
/// as `sat_QuicServerApi`'s may be, sends nothing more.
pub open spec fn sat_tls_ok(c: SpecConn, t: SpecTls) -> bool {
    &&& c.v_phase_spec() is Open ==> (c.v_live(PacketKind::OneRtt) <==> t.hs.phase is Complete)
    &&& !c.v_live(PacketKind::OneRtt)
    &&& crate::api_spec::qs_credit::app_done(c, t)
    &&& crate::api_spec::qs_link::taken_same(c, sat_log())
    &&& crate::api_spec::qs_keyed::sends(c) ==> !c.v_live(PacketKind::Initial) && !c.v_live(PacketKind::Handshake) && c.v_recv(PacketKind::Handshake).received_pns() == Set::<
        u64,
    >::empty()
    // No call of TLS is in the log, so it is at its start.
    &&& crate::api_spec::qs_tls::ran_ok(sat_log(), t)
    &&& forall|l: Level| #[trigger] crate::api_spec::qs_ate::rx_len(t, l) == 0
    &&& !(t.wire.out is Alert)
}

/// TLS at its start has neither completed nor failed.
#[verifier::spinoff_prover]
proof fn lemma_sat_unfinished(r: SpecQuicServer)
    requires
        r.log == sat_log(),
        crate::api_spec::qs_tls::ran_ok(sat_log(), r.tls),
    ensures
        !(r.tls.hs.phase is Complete),
        !(r.tls.hs.phase is Failed),
{
    crate::api_spec::qs_link::lemma_ran_done(r);
    reveal(crate::api_spec::qs_tls::ran_ok);
    assert(crate::api_spec::qs_tls::fold_ok(r.log, r.tls));
    reveal_with_fuel(crate::api_spec::qs_tls::tls_fold, 2);
}

/// HTTP/3 has not started, and need not have.
#[verifier::spinoff_prover]
proof fn lemma_sat_on(c: SpecConn, t: SpecTls)
    requires
        sat_tls_ok(c, t),
    ensures
        forall|v: SpecQuicServer| v.h3s.conn == c && !v.h3s.started && v.tls == t ==> #[trigger] h3_on(v),
{
    lemma_sat_unfinished(qs_around(h3s_around(c), t));
    reveal(h3_on);
}

/// No key of TLS's secrets is held.
#[verifier::spinoff_prover]
proof fn lemma_sat_held(keys: Seq<Option<SpecKeyPair>>, cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>)
    requires
        keys[1] is None,
        keys[2] is None,
    ensures
        crate::api_spec::qs_held::held_ok(sat_log(), keys, cfg, tp),
        !installed(sat_log(), Level::OneRtt),
{
    let none = Seq::<TlsCall>::empty();
    let e = TlsCall::Born { odcid: Seq::empty() };
    lemma_held_start(keys, cfg, tp);
    assert(none.push(e) =~= sat_log());
    crate::api_spec::qs_held::lemma_other_kept(none, e, keys, cfg, tp);
}

/// `lemma_wf`'s invariant holds of a view, wherever the connection meets the CRYPTO memory bound.
#[verifier::spinoff_prover]
pub proof fn sat_qs_inv(c: SpecConn, t: SpecTls) -> (r: SpecQuicServer)
    requires
        v_crypto_held_ok(c),
        sat_tls_ok(c, t),
        h3s_silent(c),
    ensures
        r == qs_around(h3s_around(c), t),
        qs_inv(r),
        // whatever else a view around `c` holds
        forall|v: SpecQuicServer|
            v.h3s.conn == c && v.keys == r.keys && v.kp == r.kp && v.log == r.log ==> #[trigger] crate::api_spec::qs_keyed::keyed(v),
        forall|v: SpecQuicServer| v.h3s.conn == c && !v.h3s.started && v.tls == t ==> #[trigger] h3_on(v),
        forall|v: SpecQuicServer| v.log == sat_log() ==> #[trigger] crate::api_spec::qs_ate::all_ate(v),
        forall|v: SpecQuicServer| v.log == r.log && v.tls == r.tls ==> #[trigger] crate::api_spec::qs_ate::all_waits(v),
        forall|v: SpecQuicServer| v.h3s.conn == c ==> #[trigger] crate::api_spec::qs_ate::all_queued(v),
{
    sat_h3s_fresh(c);
    lemma_sat_on(c, t);
    let r = qs_around(h3s_around(c), t);
    assert forall|v: SpecQuicServer| v.log == sat_log() implies #[trigger] crate::api_spec::qs_ate::all_ate(v) by {
        crate::api_spec::qs_ate::lemma_ate_born(v, Seq::empty());
    }
    assert forall|v: SpecQuicServer| v.log == r.log && v.tls == r.tls implies #[trigger] crate::api_spec::qs_ate::all_waits(v) by {
        crate::api_spec::qs_ate::lemma_waits_born(v, Seq::empty());
    }
    assert forall|v: SpecQuicServer| v.h3s.conn == c implies #[trigger] crate::api_spec::qs_ate::all_queued(v) by {
        crate::api_spec::qs_ate::lemma_queued_past(v);
    }
    lemma_sat_held(r.keys, r.tls.cfg, r.tls.tp);
    lemma_sat_unfinished(r);
    crate::api_spec::qs_acts::lemma_acts_born(r.tls.cfg, r.tls.tp, Seq::empty());
    reveal(crate::api_spec::qs_link::taken_same);
    reveal(installed);
    reveal(crate::api_spec::qs_gen::gen_ok);
    reveal(crate::api_spec::qs_kp::qs_slots_ok);
    reveal(crate::api_spec::qs_tls::done_told);
    assert(crate::api_spec::qs_tls::done_stays(c, crate::api_spec::qs_tls::answers(r.log))) by {
        reveal(crate::api_spec::qs_tls::done_stays);
        reveal_with_fuel(crate::api_spec::qs_tls::answers, 2);
        assert(crate::api_spec::qs_tls::answers(sat_log()) =~= Seq::empty());
    }
    reveal(crate::api_spec::qs_keyed::keyed);
    quic::api_spec::p4d_order::lemma_logged_none(c.v_out_log(), None);
    r
}

/// `accept`: refusing the datagram (no connection, no event) meets `accepted_ok` for a reason of `allowed_accept_err`, such as
/// fewer than 1200 bytes, and for no other.
pub proof fn sat_qs_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams)
    ensures
        accepted_ok(d, path, now, r, tp, None, Seq::empty()) <==> allowed_accept_err(d, tp, accept_keys(d)),
        d.len() == 1199 ==> accepted_ok(d, path, now, r, tp, None, Seq::empty()),
{
    reveal(accepted_ok);
    quic::api_spec::pipe_step::lemma_allowed_accept_err_rejects(d, tp, accept_keys(d));
}

/// `transmit` with nothing to send, wherever `poll_transmit` is.
pub proof fn sat_qs_transmit(c: SpecConn, c2: SpecConn, t: SpecTls, now: u64) -> (r: (SpecQuicServer, SpecQuicServer))
    requires
        conn_step_poll_transmit(c, c2, now, None),
        !quic::conn::v_has_records(c) ==> !quic::conn::v_has_records(c2),
        v_crypto_held_ok(c),
        sat_tls_ok(c, t),
        h3s_silent(c),
        v_crypto_held_ok(c2),
        sat_tls_ok(c2, t),
        h3s_silent(c2),
        // `conn_inv(c2)`'s conjuncts.
        quic::api_spec::p4d_pipe::pn_inv(c2),
        quic::api_spec::credit::credit_ok(c2),
        quic::rfc_conn::ids_logged(c2),
        quic::api_spec::conn_fed::trs_lawful(c2),
        quic::api_spec::p9c::closes_ok(c2),
        quic::conn::conn_ld_ok(c) && quic::conn::conn_ld_ok(c2),
        quic::api_spec::numbered::numbered(c),
        crate::api_spec::qs_view::tp_told(c2, t),
        // ... and what persistent congestion is judged by is what `conn_inv(c)` has (`qs_gone::lemma_timer_told`)
        quic::api::conn::conn_inv(c),
        quic::api::conn::conn_inv(c2),
        crate::api_spec::qs_ran::tp_logged(c, sat_log()),
        quic::api_spec::crypto_log::log_crypto(c2.v_out_log(), tls_out_of(t.wire, c2.v_tls_out().key)),
    ensures
        qs_inv(r.0) && qs_inv(r.1),
        transmit_step(r.0, now, r.1, None, Seq::empty()),
{
    let (h, h2) = sat_h3s_transmit(c, c2, now, None);
    let q = sat_qs_inv(c, t);
    let q2 = sat_qs_inv(c2, t);
    let q2 = SpecQuicServer { h3s: h2, ..q };
    assert(h3s_step_transmit(q.h3s, q2.h3s, now, None));
    assert(qs_poll_close(qs_updated(q, now, false), q, now));
    reveal(qs_tx_kp);
    assert(qs_tx_kp(q, now, q2, None, Seq::empty()));
    crate::api_spec::qs_sealed::lemma_tx_none(q, now, q2, Seq::empty());
    assert(crate::api_spec::qs_sealed::tx_turned(q, now, q2, false)) by {
        reveal(crate::api_spec::qs_sealed::tx_turned);
    }
    // `sat_tls_ok`'s.
    assert(crate::api_spec::qs_tls::ran_ok(q2.log, t));
    crate::api_spec::qs_credit::lemma_log_credit(q2);
    reveal(crate::api_spec::qs_link::taken_same);
    crate::api_spec::qs_sealed::lemma_tx_none(q, now, q2, Seq::empty());
    crate::api_spec::qs_gone::lemma_timer_told(q);
    assert(q2.v_conn_spec().v_out_log() == q.v_conn_spec().v_out_log());
    crate::api_spec::qs_ate::lemma_unsent_shown(q, q2);
    reveal(transmit_step);
    reveal(both_kept);
    (q, q2)
}

/// `sat_qs_on_timeout`'s streams: those the client allows are its log's.
#[verifier::spinoff_prover]
proof fn lemma_few_around(c: SpecConn, t: SpecTls, v: SpecQuicServer)
    requires
        crate::api_spec::qs_view::tp_told(c, t),
        sat_tls_ok(c, t),
        v.log == qs_around(h3s_around(c), t).log && v.tls == t,
        v.h3s.conn == c,
    ensures
        crate::api_spec::qs_credit::few_told(v),
{
    crate::api_spec::qs_credit::lemma_few_told(v);
}

/// `on_timeout`, wherever `Connection::on_timeout` is and its result cannot carry h3 yet.
pub proof fn sat_qs_on_timeout(c: SpecConn, c1: SpecConn, t: SpecTls, now: u64, rand: Seq<u8>) -> (r: (
    SpecQuicServer,
    SpecQuicServer,
))
    requires
        conn_step_on_timeout(c, c1, now, rand),
        h3s_conn_refl(c1),
        !h3s_can_start(c1),
        v_crypto_held_ok(c),
        sat_tls_ok(c, t),
        h3s_silent(c),
        v_crypto_held_ok(c1),
        sat_tls_ok(c1, t),
        h3s_silent(c1),
        quic::conn::conn_ld_ok(c) && quic::conn::conn_ld_ok(c1),
        crate::api_spec::qs_view::tp_told(c1, t),
        // ... and the loss detection timer reads what `conn_inv(c)` has (`qs_gone::lemma_timer_told`)
        c.v_phase_spec() is Open ==> quic::api::conn::conn_inv(c),
        crate::api_spec::qs_ran::tp_logged(c, sat_log()),
        // `conn_inv(c1)`'s, which `timeout_step` states.
        quic::api_spec::conn_fed::trs_lawful(c1),
    ensures
        qs_inv(r.0) && qs_inv(r.1),
        timeout_step(r.0, now, rand, r.1, Seq::empty()),
{
    let (h, h1) = sat_h3s_on_timeout(c, c1, now, rand);
    let q = sat_qs_inv(c, t);
    sat_qs_inv(c1, t);
    let q1 = SpecQuicServer { h3s: h1, ..q };
    lemma_few_around(c1, t, q1);
    crate::api_spec::qs_gone::lemma_timer_told(q);
    reveal(timeout_step);
    (q, q1)
}

/// `send_response` while earlier output waits: refused `Busy`, nothing moves.
pub proof fn sat_qs_send_response(c: SpecConn, t: SpecTls, id: u64, resp: SpecResponse, fin: bool) -> (r: SpecQuicServer)
    requires
        h3s_conn_refl(c),
        v_crypto_held_ok(c),
        sat_tls_ok(c, t),
        h3s_silent(c),
    ensures
        qs_inv(r),
        respond_step(r, id, resp, fin, r, Seq::empty(), Err(SendError::Busy)),
        allowed_qs_send_err(r, id, resp, fin, SendError::Busy),
{
    let h = sat_h3s_send_response(c, id, resp, fin);
    sat_qs_inv(c, t);
    let q = SpecQuicServer { h3s: h, ..qs_around(h3s_around(c), t) };
    reveal(respond_step);
    q
}

/// `send_body` while earlier output waits: refused `Busy`, nothing moves.
pub proof fn sat_qs_send_body(c: SpecConn, t: SpecTls, id: u64, data: Seq<u8>, fin: bool) -> (r: SpecQuicServer)
    requires
        h3s_conn_refl(c),
        v_crypto_held_ok(c),
        sat_tls_ok(c, t),
        h3s_silent(c),
    ensures
        qs_inv(r),
        send_body_step(r, id, data, fin, r, Seq::empty(), Err(SendError::Busy)),
        allowed_qs_body_err(r, id, data, SendError::Busy),
{
    let h = sat_h3s_send_body(c, id, data, fin);
    sat_qs_inv(c, t);
    let q = SpecQuicServer { h3s: h, ..qs_around(h3s_around(c), t) };
    reveal(send_body_step);
    q
}

/// `pump_backlog` on a connection with no backlog (not open, no teardown pending): nothing moves.
pub proof fn sat_qs_pump(c: SpecConn, t: SpecTls, now: u64, r: SpecRand) -> (q: SpecQuicServer)
    requires
        v_crypto_held_ok(c),
        sat_tls_ok(c, t),
        h3s_silent(c),
        quic::conn::conn_ld_ok(c),
        !(c.v_phase_spec() is Open),
        !c.v_td_pending(),
        !quic::conn::v_rec_backlog(c),
        crate::api_spec::qs_view::tp_told(c, t),
        quic::rfc_conn::conn_lawful(c),
        quic::api_spec::conn_fed::trs_lawful(c),
    ensures
        q == qs_around(h3s_around(c), t),
        qs_inv(q),
        pump_step(q, now, r, q, Seq::empty(), (0, 0, 1)),
{
    reveal(qs_left_kept);
    let q = sat_qs_inv(c, t);
    lemma_sat_unfinished(q);
    assert(crate::api_spec::qs_credit::few_told(q)) by {
        crate::api_spec::qs_credit::lemma_few_told(q);
    }
    crate::api_spec::qs_gone::lemma_timer_told(q);
    quic::api_spec::conn_on::lemma_on_refl(c);
    quic::api_spec::conn_fed::lemma_fed_kept(c, c, stash_path(q), 0);
    quic::api_spec::stamp::lemma_stamp_same(c, c, now);
    reveal(crate::api_spec::qs_link::taken_same);
    assert(crate::api_spec::qs_gone::gone_told(q)) by {
        reveal(crate::api_spec::qs_gone::gone_told);
    }
    reveal(pump_step);
    lemma_ext_refl(q.log);
    reveal(quic::api_spec::numbered::shut_kept);
    crate::api_spec::qs_acts::lemma_no_rx_refl(q.log);
    crate::qsg::kp::lemma_frames_refl(c);
    tls::rfc8446_run::lemma_fed_none(t, r.tls);
    crate::api_spec::qs_heard::lemma_by_refl(q.log, crate::api_spec::qs_heard::stashed(q), r.tls);
    assert(crate::api_spec::qs_acts::acts_ok(q.tls.cfg, q.tls.tp, q.log));
    assert(crate::api_spec::qs_late::late(q.tls.cfg, q.tls.tp, q.log, q.log)) by {
        reveal(crate::api_spec::qs_late::late);
    }
    quic::h3s_ans::lemma_talked_refl(q.h3s.emitted, q.h3s.heard);
    crate::api_spec::tls_broke::lemma_tls_told_on(q, q);
    assert(crate::api_spec::tls_broke::aside_told(q, q)) by {
        reveal(crate::api_spec::tls_broke::aside_told);
    }
    quic::h3s_once::lemma_once_same(q.h3s, q.h3s);
    crate::qsg::cuts::lemma_unsampled_refl(q.h3s.conn.ld);
    assert(pump_mid_kp(q, now, r, q, q, q, q, q));
    assert(pump_chals(q, now, r, q, q, q)) by {
        reveal(pump_refeed);
    }
    q
}

/// The walk's failures are at most the datagram's bytes.
#[verifier::spinoff_prover]
proof fn sat_qs_rx_fails(c: SpecConn, keys: Seq<Option<SpecKeyPair>>, nn: SpecKeyPair, d: Seq<u8>, now: u64) -> (f: nat)
    ensures
        f == rx_of_kp(c, keys, None, 0, nn, d, now).2,
        f <= d.len(),
{
    crate::qsg::kp::lemma_rx_moved(d, quic::pipeline::rx_keys(keys, quic::api_spec::pipe_step::opens_1rtt(c)), None, 0,
        quic::api_spec::pipe_step::largest3(c), nn, now, c.v_pto_spec());
    rx_of_kp(c, keys, None, 0, nn, d, now).2
}

/// `sat_qs_rx_kp`'s step in its parts.
#[verifier::spinoff_prover]
proof fn sat_qs_rx_parts(h0: SpecH3Server, h1: SpecH3Server, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    -> (r: (SpecKeyPair, Option<quic::api_spec::p4d::SpecKeyPhase>, nat, SpecConn, SpecConn))
    requires
        h3s_step_receive(h0, seq![None, None, None], d, path, now, rand, h1),
        !(h0.conn.v_phase_spec() is Open),
    ensures
        ({
            let keys = seq![None::<SpecKeyPair>, None, None];
            pipe_mid(pass_cx(h0.conn, keys, r.0, d, path, now, rand), h0.conn, quic::api_spec::pipe_step::rx_of(h0.conn, keys, d), None, 0, r.3, r.4, h1.conn, r.1, r.2)
        }),
        !(r.3.v_phase_spec() is Open),
{
    let keys = seq![None::<SpecKeyPair>, None, None];
    reveal(h3s_step_receive);
    reveal(pipe_receive_step);
    let (c0, c2) = (h0.conn, h1.conn);
    let rx = quic::api_spec::pipe_step::rx_of(c0, keys, d);
    let (nn0, kp0, f0) = choose|nn0: SpecKeyPair, kp0: Option<quic::api_spec::p4d::SpecKeyPhase>, f0: nat| #[trigger] pipe_receive_rx(
        pass_cx(c0, keys, nn0, d, path, now, rand), c0, rx, None, 0, c2, kp0, f0);
    let w0 = pass_cx(c0, keys, nn0, d, path, now, rand);
    let (m, c1) = choose|m: SpecConn, c1: SpecConn| #[trigger] pipe_mid(w0, c0, rx, None, 0, m, c1, c2, kp0, f0);
    crate::qsg::receive::lemma_dgram_phase(c0, m, path, d.len() as usize, rx.packets, rx.error, now, rand);
    (nn0, kp0, f0, m, c1)
}

/// `sat_qs_receive`'s key-phase walk, of a connection that had ended (no pass runs behind the first packet in error): with no key phase the pipeline's
/// step is the key phase's, its failures at most the datagram's bytes.
#[verifier::spinoff_prover]
proof fn sat_qs_rx_kp(h0: SpecH3Server, h1: SpecH3Server, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, nn: SpecKeyPair)
    -> (f: nat)
    requires
        h3s_step_receive(h0, seq![None, None, None], d, path, now, rand, h1),
        !(h0.conn.v_phase_spec() is Open),
        d.len() <= integ_limit(),
    ensures
        h3s_step_receive_kp(h0, seq![None, None, None], None, 0, nn, d, path, now, rand, h1, None, f),
        f <= d.len(),
{
    hide(quic::protect::rfc_open_datagram);
    let keys = seq![None::<SpecKeyPair>, None, None];
    lemma_rx_kp_none(h0.conn, keys, 0, nn, d, now);
    let f = sat_qs_rx_fails(h0.conn, keys, nn, d, now);
    let (c0, c2) = (h0.conn, h1.conn);
    let rx = quic::api_spec::pipe_step::rx_of(c0, keys, d);
    let (nn0, kp0, f0, m, c1) = sat_qs_rx_parts(h0, h1, d, path, now, rand);
    reveal(h3s_step_receive);
    let w0 = pass_cx(c0, keys, nn0, d, path, now, rand);
    reveal_with_fuel(quic::api_spec::passes::passes, 2);
    assert(c1 == m);
    let w = pass_cx(c0, keys, nn, d, path, now, rand);
    assert(pipe_mid(w, c0, rx, None, f, m, m, c2, None, f));
    assert(pipe_receive_rx(w, c0, rx, None, f, c2, None, f));
    reveal(h3s_step_receive_kp);
    f
}

/// `sat_qs_feed_none`'s S4 clause: a feed of no bytes stops nothing (its own lemma: together they ranged from 0.8M to 9M over the
/// seeds).
#[verifier::spinoff_prover]
proof fn sat_qs_feed_none_exact(s: SpecQuicServer, l: Level, r: SpecRand, max: nat)
    requires
        v_crypto_drained(s.v_conn_spec(), crate::glue::level_kind(l)),
    ensures
        crate::api_spec::tls_stop::feed_len(s, l, max) == 0,
        crate::api_spec::tls_stop::feed_exact(s, s, l, max, r.tls, true),
{
}

/// A feed of a level with nothing unread moves nothing.
proof fn sat_qs_feed_none(s: SpecQuicServer, l: Level, now: u64, r: SpecRand, max: nat)
    requires
        v_crypto_drained(s.v_conn_spec(), crate::glue::level_kind(l)),
        v_crypto_held_ok(s.v_conn_spec()),
    ensures
        crate::api_spec::tls_stop::feed_len(s, l, max) == 0,
        qs_ensures_feed(s, s, l, now, r, false, max, true, s, Seq::empty()),
{
    let c = s.v_conn_spec();
    sat_qs_feed_none_exact(s, l, r, max);
    crate::qsg::inv::lemma_kept_refl(c);
    crate::api_spec::qs_heard::lemma_by_refl(s.log, None, r.tls);
    assert(quic::conn::cids_kept(c, c));
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_read_same(c, c);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_hs_known_same(c, c);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tp_same(c, c);
    assert(v_crypto_read_bytes(c, crate::glue::level_kind(l), 0) =~= Seq::<u8>::empty());
}

/// `tls_step` with nothing to feed moves nothing.
proof fn sat_qs_tls_none(s: SpecQuicServer, now: u64, r: SpecRand, max: nat)
    requires
        v_crypto_held_ok(s.h3s.conn),
        v_loads_ok(s.h3s.conn),
        h3s_conn_refl(s.h3s.conn),
        s.level is Initial,
        !(s.h3s.conn.v_live(PacketKind::OneRtt) && s.h3s.conn.v_phase_spec() is Open),
        s.h3s.conn.v_phase_spec() is Open ==> v_crypto_drained(s.h3s.conn, PacketKind::Initial) && v_crypto_drained(s.h3s.conn, PacketKind::Handshake),
    ensures
        crate::api_spec::qs_ensures::qs_ensures_tls_step(s, s, now, r, max),
{
    crate::qsg::inv::lemma_kept_refl(s.h3s.conn);
    assert(quic::conn::cids_kept(s.h3s.conn, s.h3s.conn));
    crate::api_spec::qs_heard::lemma_by_refl(s.log, None, r.tls);
    tls::rfc8446_run::lemma_fed_none(s.tls, r.tls);
    if s.h3s.conn.v_phase_spec() is Open {
        sat_qs_feed_none(s, Level::Initial, now, r, max);
        sat_qs_feed_none(s, Level::Handshake, now, r, max);
        assert(crate::api_spec::qs_ensures::initial_fed(s, s, now, r, max));
    }
}

/// A datagram to a connection that ended adds no packet processed.
proof fn lemma_pipe_ended(c0: SpecConn, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, c1: SpecConn)
    requires
        pipe_receive_step(c0, seq![None, None, None], d, path, now, rand, c1),
        !(c0.v_phase_spec() is Open),
    ensures
        c1.rx_log == c0.rx_log,
{
    reveal(pipe_receive_step);
    reveal(quic::rfc_conn::conn_rx_logged);
}

/// `sat_qs_receive`'s state after: `sat_qs_inv`'s, but for the packets that failed to open, the stash and `init_rx` (split from it for
/// the rlimit).
#[verifier::spinoff_prover]
proof fn sat_qs_inv_after(c: SpecConn, t: SpecTls, f: nat, stash: Option<(Seq<u8>, PathId)>, init_rx: SpecConn)
    requires
        v_crypto_held_ok(c),
        sat_tls_ok(c, t),
        h3s_silent(c),
        f <= integ_limit(),
    ensures
        qs_inv(SpecQuicServer { failed_lh: f, stash, init_rx, ..qs_around(h3s_around(c), t) }),
{
    let v = sat_qs_inv(c, t);
    let w = SpecQuicServer { failed_lh: f, stash, init_rx, ..qs_around(h3s_around(c), t) };
    assert(crate::api_spec::qs_ate::all_waits(w));
    assert(crate::api_spec::qs_ate::all_ate(w));
    assert(crate::api_spec::qs_ate::all_queued(w));
}

/// `sat_qs_receive`'s composition: the pipeline's step, and nothing after it (split from it for the rlimit).
#[verifier::spinoff_prover]
proof fn sat_qs_receive_mid(old: SpecQuicServer, s1: SpecQuicServer, new: SpecQuicServer, c0: SpecConn, t: SpecTls, d: Seq<u8>,
    path: PathId, now: u64, r: SpecRand)
    requires
        old == qs_around(h3s_around(c0), t),
        s1 == (SpecQuicServer { h3s: s1.h3s, failed_lh: s1.failed_lh, ..old }),
        s1.failed_lh <= d.len() <= integ_limit(),
        new == (SpecQuicServer { stash: stash_after(old, s1, d, path), ..s1 }),
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh),
        h3s_step_pump(s1.h3s, s1.h3s, Seq::empty(), Seq::empty()),
        v_crypto_held_ok(s1.h3s.conn),
        v_loads_ok(s1.h3s.conn),
        h3s_conn_refl(s1.h3s.conn),
        !(s1.h3s.conn.v_live(PacketKind::OneRtt) && s1.h3s.conn.v_phase_spec() is Open),
        s1.h3s.conn.v_phase_spec() is Open ==> v_crypto_drained(s1.h3s.conn, PacketKind::Initial) && v_crypto_drained(s1.h3s.conn, PacketKind::Handshake),
        !h3s_can_start(s1.h3s.conn),
        c0.v_live(PacketKind::OneRtt) || !s1.h3s.conn.v_live(PacketKind::OneRtt),
        !(c0.v_phase_spec() is Open && s1.h3s.conn.v_phase_spec() is Closing),
        c0.v_phase_spec() is Open && s1.h3s.conn.v_phase_spec() is Draining ==> s1.h3s.conn.v_close_spec() is None,
        s1.h3s.conn.v_phase_spec() is Open ==> c0.v_phase_spec() is Open,
        !(c0.v_phase_spec() is Open),
        s1.h3s.conn.v_client_scid_spec() == c0.v_client_scid_spec(),
        s1.h3s.conn.rx_log == c0.rx_log,
        quic::api_spec::conn_rx::conn_rx_run(c0, s1.h3s.conn, Seq::empty()),
        c0.v_phase_spec() is Open ==> quic::api_spec::refusals::rec_tied(c0) && quic::api_spec::refusals::recs_plain(c0),
        c0.v_phase_spec() is Open ==> quic::api_spec::ld_frames::ld_idle(c0.ld, s1.h3s.conn.ld),
        s1.h3s.conn.v_phase_spec() is Open ==> !quic::api_spec::ld_marks::renewed(s1.h3s.conn.ld, c0.ld.steps.len() as int),
        qs_inv(old),
        new.v_one_rtt_forgotten(),
        s1.h3s.conn.v_phase_spec() is Open ==> quic::api_spec::refusals::rec_tied(s1.h3s.conn),
    ensures
        receive_mid_kp(old, d, path, now, r, new, Seq::empty(), s1, s1, s1, s1, s1),
{
    let c1 = s1.h3s.conn;
    sat_qs_tls_none(s1, now, r, feed_max(d));
    assert(qs_aead_close(s1, s1, now));
    crate::qsg::inv::lemma_done_same(c1, c1);
    quic::api_spec::conn_rx::lemma_rx_run_refl(c1);
    lemma_ext_refl(old.log);
    crate::api_spec::qs_acts::lemma_no_rx_refl(old.log);
    assert(crate::api_spec::qs_link::rx_pkts(c0) == crate::api_spec::qs_acts::got_pkts(old.log)) by {
        reveal(crate::api_spec::qs_link::taken_same);
    }
    crate::qsg::logrx::lemma_logged_refl(old, s1, d);
    crate::api_spec::qs_drops::lemma_placed_none(old, d, path, now, r.conn, s1);
    quic::api_spec::ld_frames::lemma_idle_refl(c1.ld);
    quic::api_spec::conn_fed::lemma_fed_kept(c1, c1, None, 0);
    crate::qsg::kp::lemma_frames_refl(c1);
    quic::api_spec::conn_on::lemma_on_refl(c1);
    crate::api_spec::tls_broke::lemma_tls_told_on(s1, s1);
}

/// `receive_step` of that composition: TLS, the log and h3 stand.
#[verifier::spinoff_prover]
proof fn sat_qs_receive_ends(old: SpecQuicServer, s1: SpecQuicServer, new: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64,
    r: SpecRand)
    requires
        receive_mid_kp(old, d, path, now, r, new, Seq::empty(), s1, s1, s1, s1, s1),
        !(old.v_conn_spec().v_phase_spec() is Open),
        qs_inv(old),
        qs_inv(new),
        new.tls == old.tls,
        new.log == old.log,
        crate::api_spec::qs_tls::ran_ok(old.log, old.tls),
        crate::api_spec::tls_broke::unbroken(new),
        crate::api_spec::qs_credit::few_told(new),
        crate::api_spec::qs_view::peer_told(new.h3s.conn, new.tls),
        crate::api_spec::qs_gone::gone_told(new),
        crate::api_spec::qs_gone::timer_told(old),
        quic::conn::conn_ld_ok(old.h3s.conn) && quic::conn::conn_ld_ok(new.h3s.conn),
        quic::api_spec::conn_fed::trs_lawful(old.v_conn_spec()),
        quic::api_spec::conn_fed::trs_lawful(new.v_conn_spec()),
        new.v_conn_spec().v_phase_spec() is Open ==> quic::api_spec::conn_fed::hs_validated(new.v_conn_spec()),
    ensures
        receive_step(old, d, path, now, r, new, Seq::empty()),
{
    hide(receive_mid_kp);
    assert(crate::api_spec::qs_late::fed_then_app(old.log, new.log)) by {
        reveal(crate::api_spec::qs_late::fed_then_app);
    }
    tls::rfc8446_run::lemma_fed_none(old.tls, r.tls);
    crate::api_spec::qs_heard::lemma_by_refl(old.log, Some(d), r.tls);
    reveal(crate::api_spec::qs_link::taken_same);
    reveal(receive_step);
}

/// `sat_qs_receive`'s states: before, after the pipeline's step, and with the stash (split from it for the rlimit).
#[verifier::spinoff_prover]
proof fn sat_qs_receive_states(c0: SpecConn, c1: SpecConn, t: SpecTls, d: Seq<u8>, path: PathId, now: u64, r: SpecRand) -> (res: (
    SpecQuicServer,
    SpecQuicServer,
    SpecQuicServer,
))
    requires
        pipe_receive_step(c0, seq![None, None, None], d, path, now, r.conn, c1),
        !(c0.v_phase_spec() is Open),
        !(c0.v_phase_spec() is Open),
        v_crypto_held_ok(c0),
        sat_tls_ok(c0, t),
        h3s_silent(c0),
        v_crypto_held_ok(c1),
        sat_tls_ok(c1, t),
        h3s_silent(c1),
        !h3s_can_start(c1),
        h3s_conn_refl(c1),
        d.len() <= integ_limit(),
        quic::api_spec::conn_fed::trs_lawful(c0),
        quic::api_spec::conn_fed::trs_lawful(c1),
    ensures
        ({
            let (old, s1, new) = res;
            &&& old == qs_around(h3s_around(c0), t)
            &&& s1 == (SpecQuicServer { h3s: h3s_around(c1), failed_lh: s1.failed_lh, ..old })
            &&& s1.failed_lh <= d.len()
            &&& new == (SpecQuicServer { stash: stash_after(old, s1, d, path), ..s1 })
            &&& qs_inv(old)
            &&& qs_inv(new)
            &&& h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh)
            &&& h3s_step_pump(s1.h3s, s1.h3s, Seq::empty(), Seq::empty())
        }),
{
    let (h0, h1) = sat_h3s_receive(c0, seq![None, None, None], d, path, now, r.conn, c1);
    sat_h3s_pump(c1);
    let old = sat_qs_inv(c0, t);
    let f = sat_qs_rx_kp(h0, h1, d, path, now, r.conn, qs_nn(old));
    let s1 = SpecQuicServer { h3s: h1, failed_lh: f, ..old };
    let new = SpecQuicServer { stash: stash_after(old, s1, d, path), ..s1 };
    sat_qs_inv_after(c1, t, f, new.stash, c0);
    assert(new == SpecQuicServer { failed_lh: f, stash: new.stash, init_rx: c0, ..qs_around(h3s_around(c1), t) });
    (old, s1, new)
}

/// What the client allows us in it is what the log says.
#[verifier::spinoff_prover]
proof fn sat_qs_receive_told(s1: SpecQuicServer, new: SpecQuicServer, t: SpecTls, c1: SpecConn)
    requires
        s1.h3s == h3s_around(c1),
        s1.tls == t,
        s1.log == qs_around(h3s_around(c1), t).log,
        new == (SpecQuicServer { stash: new.stash, ..s1 }),
        qs_inv(new),
        sat_tls_ok(c1, t),
        crate::api_spec::qs_view::tp_told(c1, t),
    ensures
        crate::api_spec::qs_credit::few_told(new),
{
    crate::api_spec::qs_credit::lemma_few_told(new);
}

/// `receive`, wherever the pipeline's relation is met under no key, of a connection that had ended.
#[verifier::spinoff_prover]
pub proof fn sat_qs_receive(c0: SpecConn, c1: SpecConn, t: SpecTls, d: Seq<u8>, path: PathId, now: u64, r: SpecRand) -> (res: (
    SpecQuicServer,
    SpecQuicServer,
))
    requires
        pipe_receive_step(c0, seq![None, None, None], d, path, now, r.conn, c1),
        !(c0.v_phase_spec() is Open),
        v_crypto_held_ok(c0),
        sat_tls_ok(c0, t),
        h3s_silent(c0),
        v_crypto_held_ok(c1),
        crate::api_spec::qs_view::peer_told(c1, t),
        sat_tls_ok(c1, t),
        h3s_silent(c1),
        v_loads_ok(c1),
        c0.v_phase_spec() is Open ==> quic::api::conn::conn_inv(c0),
        crate::api_spec::qs_view::tp_told(c0, t),
        crate::api_spec::qs_ran::tp_logged(c0, sat_log()),
        quic::conn::conn_ld_ok(c0) && quic::conn::conn_ld_ok(c1),
        c0.v_live(PacketKind::OneRtt) || !c1.v_live(PacketKind::OneRtt),
        // `ConnApi::lemma_wf`'s of an open connection: its records of packet numbers are its logs'
        c0.v_phase_spec() is Open ==> quic::api_spec::refusals::rec_tied(c0) && quic::api_spec::refusals::recs_plain(c0),
        // it holds no ACK frame, so loss recovery took no step
        c0.v_phase_spec() is Open ==> quic::api_spec::ld_frames::ld_idle(c0.ld, c1.ld),
        c1.v_phase_spec() is Open ==> !quic::api_spec::ld_marks::renewed(c1.ld, c0.ld.steps.len() as int),
        // ... and which spaces are gone is as `conn_inv(c1)` has it (`qs_gone::lemma_gone`)
        c1.v_phase_spec() is Open ==> crate::api_spec::qs_gone::gone_by(c1.ld, sat_log(), t.hs.phase),
        // no packet of the datagram closes it: the log has none
        !(c0.v_phase_spec() is Open && c1.v_phase_spec() is Closing),
        // nor is one processed
        c1.rx_log == c0.rx_log,
        // nor a frame for a stream
        quic::api_spec::conn_rx::conn_rx_run(c0, c1, Seq::empty()),
        !(c1.v_live(PacketKind::OneRtt) && c1.v_phase_spec() is Open),
        // settle's h3 pump starts nothing (QSG-G8 names the pump step; this witness keeps h3 unstarted)
        !h3s_can_start(c1),
        h3s_conn_refl(c1),
        d.len() <= integ_limit(),
        // TLS is handed every unread byte (S4, `feed_stop`), so a step at which nothing moves has none
        c1.v_phase_spec() is Open ==> v_crypto_drained(c1, PacketKind::Initial) && v_crypto_drained(c1, PacketKind::Handshake),
        crate::api_spec::tls_broke::unbroken(qs_around(h3s_around(c1), t)),
        crate::api_spec::qs_view::tp_told(c1, t),
        quic::api_spec::conn_fed::trs_lawful(c0),
        quic::api_spec::conn_fed::trs_lawful(c1),
    ensures
        qs_inv(res.0) && qs_inv(res.1),
        receive_step(res.0, d, path, now, r, res.1, Seq::empty()),
{
    let (old, s1, new) = sat_qs_receive_states(c0, c1, t, d, path, now, r);
    crate::qsg::receive::lemma_pipe_phase(c0, seq![None, None, None], d, path, now, r.conn, c1);
    sat_qs_receive_mid(old, s1, new, c0, t, d, path, now, r);
    crate::unbroken::lemma_unbroken_same(qs_around(h3s_around(c1), t), new);
    sat_qs_receive_told(s1, new, t, c1);
    assert(crate::api_spec::qs_gone::gone_told(new)) by {
        reveal(crate::api_spec::qs_gone::gone_told);
    }
    crate::api_spec::qs_gone::lemma_timer_told(old);
    sat_qs_receive_ends(old, s1, new, d, path, now, r);
    (old, new)
}

/// `poll_cid_updates`, wherever the connection's is.
pub proof fn sat_qs_poll_cid_updates(c: SpecConn, c2: SpecConn, t: SpecTls, out: Seq<CidUpdate>) -> (r: (
    SpecQuicServer,
    SpecQuicServer,
))
    requires
        conn_step_poll_cid_updates(c, c2, Seq::empty(), out),
        v_crypto_held_ok(c),
        sat_tls_ok(c, t),
        h3s_silent(c),
        v_crypto_held_ok(c2),
        sat_tls_ok(c2, t),
        h3s_silent(c2),
        v_drained_kept(c2, c),
        quic::rfc_tokens::registered_told(c2),
    ensures
        qs_inv(r.0) && qs_inv(r.1),
        qs_poll_cids_step(r.0, r.1, out),
{
    let q = sat_qs_inv(c, t);
    (q, sat_qs_forward(c, c2, t))
}

/// The views around `c` and around `c1`, to which a pump with nothing to say brings it (split from `sat_qs_on_reset_candidate` for the
/// rlimit).
#[verifier::spinoff_prover]
proof fn sat_qs_pumped(c: SpecConn, c1: SpecConn, t: SpecTls) -> (r: (SpecQuicServer, SpecQuicServer))
    requires
        h3s_conn_refl(c1),
        !h3s_can_start(c1),
        v_crypto_held_ok(c),
        sat_tls_ok(c, t),
        h3s_silent(c),
        v_crypto_held_ok(c1),
        sat_tls_ok(c1, t),
        h3s_silent(c1),
    ensures
        r.0 == qs_around(h3s_around(c), t),
        r.1 == (SpecQuicServer { h3s: r.1.h3s, ..r.0 }),
        r.1.h3s.conn == c1,
        h3s_conn_only(r.0.h3s, r.1.h3s),
        h3s_step_pump(r.1.h3s, r.1.h3s, Seq::empty(), Seq::empty()),
        qs_inv(r.0),
        qs_inv(r.1),
        !r.1.h3s.started ==> h3_on(r.1),
{
    let q = sat_qs_inv(c, t);
    let q1 = sat_qs_inv(c1, t);
    let m = sat_h3s_pump(c1);
    (q, SpecQuicServer { h3s: m, ..q })
}

/// `on_reset_candidate`, wherever the connection's is and its result cannot carry h3 yet.
#[verifier::spinoff_prover]
pub proof fn sat_qs_on_reset_candidate(c: SpecConn, c1: SpecConn, t: SpecTls, tail: Seq<u8>, path: PathId, now: u64) -> (r: (
    SpecQuicServer,
    SpecQuicServer,
))
    requires
        conn_step_on_reset_candidate(c, c1, tail, now),
        conn_reset_at(c, c1, tail, path),
        h3s_conn_refl(c1),
        !h3s_can_start(c1),
        v_crypto_held_ok(c),
        sat_tls_ok(c, t),
        h3s_silent(c),
        v_crypto_held_ok(c1),
        sat_tls_ok(c1, t),
        h3s_silent(c1),
        c.v_phase_spec() is Open ==> quic::api::conn::conn_inv(c),
        crate::api_spec::qs_view::tp_told(c, t),
        crate::api_spec::qs_ran::tp_logged(c, sat_log()),
        quic::conn::conn_ld_ok(c) && quic::conn::conn_ld_ok(c1),
        crate::api_spec::qs_view::tp_told(c1, t),
    ensures
        qs_inv(r.0) && qs_inv(r.1),
        qs_ensures_on_reset_candidate(r.0, r.1, tail, now, Seq::empty(), Seq::empty()),
        qs_reset_step(r.0, tail, now, r.1, Seq::empty()),
        qs_reset_at(r.0, tail, path, now, r.1, Seq::empty()),
{
    hide(qs_inv);
    reveal(qs_left_kept);
    let (q, q1) = sat_qs_pumped(c, c1, t);
    let m = q1.h3s;
    assert(conn_step_on_reset_candidate(q.h3s.conn, m.conn, tail, now) && conn_reset_at(q.h3s.conn, m.conn, tail, path) && h3s_conn_only(q.h3s, m) && h3s_step_pump(
        m,
        q1.h3s,
        Seq::empty(),
        Seq::empty(),
    ));
    assert(crate::api_spec::qs_credit::few_told(q1)) by {
        reveal(sat_tls_ok);
        crate::api_spec::qs_credit::lemma_few_told(q1);
    }
    assert(qs_complete_ok(q)) by { reveal(qs_inv); }
    crate::api_spec::qs_gone::lemma_timer_told(q);
    reveal(qs_reset_step);
    quic::h3s_once::lemma_once_same(q.h3s, m);
    crate::talked::lemma_quiet_pump(q.h3s, m, m, Seq::empty());
    assert(qs_reset_at(q, tail, path, now, q1, Seq::empty()));
    (q, q1)
}

/// `qs_inv` reads of h3's glue only what is named here, and not `init_rx` (split from `sat_qs_forward` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_inv_by_conn(v: SpecQuicServer, w: SpecQuicServer)
    requires
        qs_inv(v),
        w == (SpecQuicServer { h3s: w.h3s, init_rx: w.init_rx, ..v }),
        w.h3s.conn == v.h3s.conn,
        w.h3s.h3 == v.h3s.h3,
        h3s_inv(w.h3s),
    ensures
        qs_inv(w),
{
    reveal(crate::api_spec::qs_ate::all_ate);
    reveal(crate::api_spec::qs_ate::all_waits);
    reveal(crate::api_spec::qs_ate::all_queued);
    assert forall|l: Level| v.h3s.conn.v_phase_spec() is Open implies #[trigger] crate::api_spec::qs_ate::waits_ok(w, l) by {
        assert(crate::api_spec::qs_ate::waits_ok(v, l));
    }
    reveal(crate::api_spec::qs_keyed::keyed);
}

/// The view around `c` with only its connection moved, to `c2`: `lemma_wf`'s invariant holds of it too.
#[verifier::spinoff_prover]
proof fn sat_qs_forward(c: SpecConn, c2: SpecConn, t: SpecTls) -> (r: SpecQuicServer)
    requires
        v_crypto_held_ok(c),
        sat_tls_ok(c, t),
        v_crypto_held_ok(c2),
        sat_tls_ok(c2, t),
        h3s_silent(c),
        h3s_silent(c2),
    ensures
        r.h3s.conn == c2,
        h3s_conn_only(h3s_around(c), r.h3s),
        qs_h3s_only(qs_around(h3s_around(c), t), r),
        qs_inv(r),
        h3_on(r),
{
    let q = sat_qs_inv(c, t);
    let q2 = sat_qs_inv(c2, t);
    let r = SpecQuicServer { h3s: sat_h3s_forward(c, c2), ..q };
    lemma_inv_by_conn(q2, r);
    r
}

/// `retire` on a connection that is not Closed, or already retired: nothing moves.
pub proof fn sat_qs_retire(c: SpecConn, t: SpecTls) -> (r: SpecQuicServer)
    requires
        v_crypto_held_ok(c),
        sat_tls_ok(c, t),
        h3s_silent(c),
        c.v_phase_spec() is Closed ==> c.v_closed_retired() && !c.v_td_pending(),
    ensures
        r == qs_around(h3s_around(c), t),
        qs_inv(r),
        qs_retire_step(r, r),
{
    quic::api_spec::conn_on::lemma_on_refl(c);
    quic::api_spec::conn_fed::lemma_fed_kept(c, c, None, 0);
    sat_qs_inv(c, t)
}

/// `goaway` before h3 starts: nothing moves.
pub proof fn sat_qs_goaway(c: SpecConn, t: SpecTls) -> (r: SpecQuicServer)
    requires
        v_crypto_held_ok(c),
        sat_tls_ok(c, t),
        h3s_silent(c),
    ensures
        r == qs_around(h3s_around(c), t),
        qs_inv(r),
        qs_goaway_step(r, r, Seq::empty()),
{
    let _ = sat_h3s_shutdown(c);
    quic::api_spec::conn_vocab::trans::lemma_keeps_later_refl(c);
    sat_qs_inv(c, t)
}

/// `end`, wherever the connection's close is.
pub proof fn sat_qs_end(c: SpecConn, c1: SpecConn, t: SpecTls, now: u64) -> (r: (SpecQuicServer, SpecQuicServer))
    requires
        v_crypto_held_ok(c),
        sat_tls_ok(c, t),
        v_crypto_held_ok(c1),
        sat_tls_ok(c1, t),
        conn_step_close(c, c1, H3_NO_ERROR, true, Seq::empty(), now),
        h3s_silent(c),
        h3s_silent(c1),
        c.v_phase_spec() is Open ==> quic::api::conn::conn_inv(c),
        crate::api_spec::qs_view::tp_told(c, t),
        crate::api_spec::qs_ran::tp_logged(c, sat_log()),
        quic::conn::conn_ld_ok(c) && quic::conn::conn_ld_ok(c1),
    ensures
        qs_inv(r.0) && qs_inv(r.1),
        qs_end_step(r.0, r.1, now),
{
    let q = sat_qs_inv(c, t);
    lemma_sat_unfinished(q);
    crate::api_spec::qs_credit::lemma_on_told(q);
    crate::api_spec::qs_gone::lemma_timer_told(q);
    (q, sat_qs_forward(c, c1, t))
}

/// `QuicServerApi` is satisfiable relative to `ConnApi` (§7.3): `lemma_wf`'s invariant holds of a view, `accept` by
/// refusal of a datagram it may refuse, and every other method by the lemmas above, each from its connection step; `next_timeout` wherever
/// `ConnApi::next_timeout` is (its ensures is the connection's), `has_backlog` wherever `H3ServerApi::has_backlog` is
/// (its ensures is the view's backlog, the connection's part through the glue's getter),
/// `drop_empty` always (it ensures only its cost). Assembled here for a quiet connection `c` (not open, nothing torn
/// down) and one connection step per method: `cr` after the datagram `d`, `cp` after a transmit with nothing to send,
/// `ct` after a timeout, `cu` after its CID updates `out`, `cx` after the reset candidate `tail`, `ce` after its close.
#[allow(non_snake_case)]
pub proof fn sat_QuicServerApi(
    c: SpecConn,
    cr: SpecConn,
    cp: SpecConn,
    ct: SpecConn,
    cu: SpecConn,
    cx: SpecConn,
    ce: SpecConn,
    t: SpecTls,
    d: Seq<u8>,
    path: PathId,
    out: Seq<CidUpdate>,
    tail: Seq<u8>,
    now: u64,
    rnd: SpecRand,
    tp: TransportParams,
    id: u64,
    resp: SpecResponse,
    data: Seq<u8>,
    fin: bool,
)
    requires
        // sat_qs_receive's datagram bound (RFC 9001 section 6.6 integrity limit)
        d.len() <= integ_limit(),
        v_crypto_held_ok(c),
        sat_tls_ok(c, t),
        h3s_silent(c),
        h3s_conn_refl(c),
        !(c.v_phase_spec() is Open),
        !c.v_td_pending(),
        !quic::conn::v_rec_backlog(c),
        c.v_phase_spec() is Closed ==> c.v_closed_retired(),
        pipe_receive_step(c, seq![None, None, None], d, path, now, rnd.conn, cr),
        v_crypto_held_ok(cr),
        sat_tls_ok(cr, t),
        h3s_silent(cr),
        v_loads_ok(cr),
        c.v_live(PacketKind::OneRtt) || !cr.v_live(PacketKind::OneRtt),
        !h3s_can_start(cr),
        h3s_conn_refl(cr),
        conn_step_poll_transmit(c, cp, now, None),
        !quic::conn::v_has_records(c) ==> !quic::conn::v_has_records(cp),
        quic::api::conn::conn_inv(c),
        quic::api::conn::conn_inv(cp),
        v_crypto_held_ok(cp),
        quic::api_spec::p4d_pipe::pn_inv(cp),
        quic::api_spec::credit::credit_ok(cp),
        quic::rfc_conn::ids_logged(cp),
        quic::api_spec::conn_fed::trs_lawful(cp),
        quic::api_spec::p9c::closes_ok(cp),
        quic::api_spec::numbered::numbered(c),
        crate::api_spec::qs_view::tp_told(cp, t),
        crate::api_spec::qs_view::tp_told(c, t),
        quic::rfc_conn::conn_lawful(c),
        quic::rfc_conn::conn_lawful(cr),
        crate::api_spec::qs_view::tp_told(cr, t),
        crate::api_spec::qs_view::tp_told(ct, t),
        crate::api_spec::qs_view::tp_told(cx, t),
        quic::api_spec::crypto_log::log_crypto(cp.v_out_log(), tls_out_of(t.wire, cp.v_tls_out().key)),
        sat_tls_ok(cp, t),
        h3s_silent(cp),
        conn_step_on_timeout(c, ct, now, rnd.conn),
        h3s_conn_refl(ct),
        !h3s_can_start(ct),
        v_crypto_held_ok(ct),
        sat_tls_ok(ct, t),
        h3s_silent(ct),
        conn_step_poll_cid_updates(c, cu, Seq::empty(), out),
        v_crypto_held_ok(cu),
        sat_tls_ok(cu, t),
        h3s_silent(cu),
        v_drained_kept(cu, c),
        quic::rfc_tokens::registered_told(cu),
        conn_step_on_reset_candidate(c, cx, tail, now),
        conn_reset_at(c, cx, tail, path),
        h3s_conn_refl(cx),
        !h3s_can_start(cx),
        v_crypto_held_ok(cx),
        sat_tls_ok(cx, t),
        conn_step_close(c, ce, H3_NO_ERROR, true, Seq::empty(), now),
        v_crypto_held_ok(ce),
        sat_tls_ok(ce, t),
        h3s_silent(cx),
        h3s_silent(ce),
        // `conn_inv`'s, of the connection each call leaves
        quic::conn::conn_ld_ok(c) && quic::conn::conn_ld_ok(cr) && quic::conn::conn_ld_ok(cp) && quic::conn::conn_ld_ok(ct),
        quic::conn::conn_ld_ok(cx) && quic::conn::conn_ld_ok(ce),
        quic::api_spec::conn_fed::trs_lawful(c),
        quic::api_spec::conn_fed::trs_lawful(cr),
        quic::api_spec::conn_fed::trs_lawful(ct),
    ensures
        qs_inv(qs_around(h3s_around(c), t)),
        allowed_accept_err(d, tp, accept_keys(d)) ==> accepted_ok(d, path, now, rnd, tp, None, Seq::empty()),
        exists|a: SpecQuicServer, b: SpecQuicServer| #[trigger]
            receive_step(a, d, path, now, rnd, b, Seq::empty()) && qs_inv(a) && qs_inv(b),
        exists|a: SpecQuicServer, b: SpecQuicServer| #[trigger]
            transmit_step(a, now, b, None, Seq::empty()) && qs_inv(a) && qs_inv(b),
        exists|a: SpecQuicServer, b: SpecQuicServer| #[trigger]
            timeout_step(a, now, rnd.conn, b, Seq::empty()) && qs_inv(a) && qs_inv(b),
        pump_step(qs_around(h3s_around(c), t), now, rnd, qs_around(h3s_around(c), t), Seq::empty(), (0, 0, 1)),
        exists|a: SpecQuicServer| #[trigger]
            respond_step(a, id, resp, fin, a, Seq::empty(), Err(SendError::Busy)) && qs_inv(a)
                && allowed_qs_send_err(a, id, resp, fin, SendError::Busy),
        exists|a: SpecQuicServer| #[trigger]
            send_body_step(a, id, data, fin, a, Seq::empty(), Err(SendError::Busy)) && qs_inv(a)
                && allowed_qs_body_err(a, id, data, SendError::Busy),
        exists|a: SpecQuicServer, b: SpecQuicServer| #[trigger]
            qs_poll_cids_step(a, b, out) && qs_inv(a) && qs_inv(b),
        exists|a: SpecQuicServer, b: SpecQuicServer| #[trigger]
            qs_reset_step(a, tail, now, b, Seq::empty()) && qs_reset_at(a, tail, path, now, b, Seq::empty()) && qs_inv(a) && qs_inv(b)
                && qs_ensures_on_reset_candidate(a, b, tail, now, Seq::empty(), Seq::empty()),
        qs_retire_step(qs_around(h3s_around(c), t), qs_around(h3s_around(c), t)),
        qs_goaway_step(qs_around(h3s_around(c), t), qs_around(h3s_around(c), t), Seq::empty()),
        exists|a: SpecQuicServer, b: SpecQuicServer| #[trigger] qs_end_step(a, b, now) && qs_inv(a) && qs_inv(b),
{
    sat_qs_inv(c, t);
    sat_qs_accept(d, path, now, rnd, tp);
    assert(!(cr.v_phase_spec() is Open)) by {
        reveal(pipe_receive_step);
    }
    assert(quic::api_spec::conn_rx::conn_rx_run(c, cr, Seq::empty())) by {
        reveal(quic::api_spec::conn_rx::conn_rx_run);
    }
    assert(cr.rx_log == c.rx_log) by {
        lemma_pipe_ended(c, d, path, now, rnd.conn, cr);
    }
    lemma_sat_on(cr, t);
    assert(h3_on(qs_around(h3s_around(cr), t)));
    assert(crate::api_spec::tls_broke::unbroken(qs_around(h3s_around(cr), t))) by {
        reveal(crate::api_spec::qs_link::taken_same);
    }
    lemma_sat_unfinished(qs_around(h3s_around(cr), t));
    let _ = sat_qs_receive(c, cr, t, d, path, now, rnd);
    let _ = sat_qs_transmit(c, cp, t, now);
    let _ = sat_qs_on_timeout(c, ct, t, now, rnd.conn);
    sat_qs_pump(c, t, now, rnd);
    let _ = sat_qs_send_response(c, t, id, resp, fin);
    let _ = sat_qs_send_body(c, t, id, data, fin);
    let _ = sat_qs_poll_cid_updates(c, cu, t, out);
    let _ = sat_qs_on_reset_candidate(c, cx, t, tail, path, now);
    sat_qs_retire(c, t);
    let _ = sat_qs_goaway(c, t);
    let _ = sat_qs_end(c, ce, t, now);
}

} // verus!
