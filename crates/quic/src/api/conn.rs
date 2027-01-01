//! `ConnApi`: one QUIC connection (RFC 9000, RFC 9001's packet side; design §9.4, §9.10). Its view is `SpecConn`
//! (api_spec/conn_view.rs) and each method's ensures is Task 19's step relation `conn_step_<op>` (api_spec/
//! conn_step.rs: today's `Connection::<op>_ensures` over the view, with the op's frame), plus `wf` and its cost.
//! Methods are those of today's `Connection` that the glue (`pipeline`, `h3_server`, quictls, the shell) calls, with
//! their signatures and requires (less `wf`/`settled`), so that `impl ConnApi for Connection` (fill QC-*, Task 24) is
//! the existing code. Outputs that today append to a `&mut Vec` are returned by move in an exact `CapVec` (§9.1).
// A plain build erases spec code, so imports only the specs use go unused there.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::cost::*;
use crate::mem::exact_copy;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_api::next_timeout_ok;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::*;
use crate::api_spec::conn_step::*;
use crate::api_spec::conn_record::*;
use crate::api_spec::conn_view::*;
#[allow(unused_imports)]
use crate::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::trans::{v_crypto_room};
use crate::codes::MAX_CID_LEN;
#[cfg(verus_keep_ghost)]
use crate::handshake::local_tp_ok;
use wire::varint::VARINT_MAX;
use crate::conn::RAND_LEN;
use crate::datagram::{OutDatagram, PathId, PlainPacket, SpecOutDatagram, SpecPlain};
#[cfg(verus_keep_ghost)]
use crate::datagram::plain_wf;
#[cfg(verus_keep_ghost)]
use crate::conn::{conn_peer_inv, conn_rec_kept, has_short, v_has_records, v_rec_backlog, v_rec_measure};
use crate::lifecycle::Phase;
use crate::path::PathState;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::protect::{error_view, plains_view};
#[cfg(verus_keep_ghost)]
use crate::crypto_count::plains_load;
use crate::recv_stream::StreamEvent;
use crate::route::CidUpdate;
#[cfg(verus_keep_ghost)]
use crate::streams::write_ok;
use crate::tp::TransportParams;
#[cfg(verus_keep_ghost)]
use crate::tp::{peer_tp_wf, server_tp_wf};
use byteq::budget::Budget;
use byteq::capvec::{CapVec, SlotType};
#[cfg(verus_keep_ghost)]
use crate::cid::{LocalCids, PeerCids};
#[cfg(verus_keep_ghost)]
use crate::conn::HsDone;
#[cfg(verus_keep_ghost)]
use crate::crypto_stream::CryptoStream;
#[cfg(verus_keep_ghost)]
use crate::ack_track::RecvPns;
#[cfg(verus_keep_ghost)]
use crate::handshake::from_first;
#[cfg(verus_keep_ghost)]
use crate::lifecycle::{IdleTimer, Lifecycle};
#[cfg(verus_keep_ghost)]
use crate::api_spec::p10a::hs_deadline;
#[cfg(verus_keep_ghost)]
use crate::path::Paths;
#[cfg(verus_keep_ghost)]
use crate::datagram::SpecOutPacket;
#[cfg(verus_keep_ghost)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::send_stream::SendStream;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_view::SpecPns;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::sat::*;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::{rec_init, sat_v1};
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_run::{sat_d2, sat_d3, sat_gone, sat_ld0, sat_ld1, sat_ld2, sat_ld3, sat_ldb, sat_ldg};
#[cfg(verus_keep_ghost)]
use crate::frame::Frame;
#[cfg(verus_keep_ghost)]
use crate::streams::{ev_pushed, Streams};

verus! {

/// What `takes_reset` costs at most: one token compared with each of a connection's `PEER_CID_CAP`.
pub const X_TAKES: u64 = 0x200;

impl SlotType for StreamEvent {

}

impl SlotType for CidUpdate {

}

/// What `wf` implies of the view (§9.1 `lemma_wf`): the facts today's `Connection` getters derive from `wf` (`crypto_end`,
/// `client_scid_len`, `local_params`, `peer_uni_limit`), stated over the view.
pub open spec fn conn_inv(v: SpecConn) -> bool {
    &&& forall|k: PacketKind|
        #[trigger] v.v_crypto_base_spec(k) <= v.v_crypto_contiguous_spec(k) <= v.v_crypto_end_spec(k)
    &&& forall|k: PacketKind, p: nat| #[trigger] v.v_crypto_received(k, p) ==> p < v.v_crypto_end_spec(k)
    &&& forall|k: PacketKind| #[trigger]
        v.v_crypto_end_spec(k) > 0 ==> v.v_crypto_received(k, (v.v_crypto_end_spec(k) - 1) as nat)
    &&& v.v_client_scid_spec().len() <= MAX_CID_LEN
    &&& server_tp_wf(v.hs.local_tp@)
    &&& local_tp_ok(v.hs.local_tp@)
    &&& v.v_live(PacketKind::OneRtt) && v.v_phase_spec() is Open ==> v.streams.streams is Some
    // QS-4b (QS4-R3): the view's streams are well formed, so the G1 bound (`lemma_v_peer_open_le_limit`) and the
    // request-stream lemma (`lemma_request_stream_in_room`) apply to any view `ConnApi::wf` gives.
    &&& conn_peer_inv(v)
    // H34F-R15 (rule 7): the event queue's proved bound (`EV_CAP`, reserved once at `accept`).
    &&& v.streams.events.len() <= crate::streams::EV_CAP
    // UNITS-C N4: the queued payloads' bytes (what h3 is fed besides one unit an event) are within `EV_DATA_CAP`.
    &&& crate::streams::ev_bytes(v.streams.events) <= crate::streams::EV_DATA_CAP as nat
    // UNITS-C N5: the CID updates held between polls are within their reservation.
    &&& v.v_updates_spec().len() <= crate::conn::CID_UPDATES_CAP
    // N9 (SCT-R10): the log's `Add`s are the unpolled original DCID's and the issued CIDs a poll has not taken.
    &&& crate::conn::v_cids_inv(v)
    // N9: the ghost record of the IDs issued is the connection's own (`conn_cids_ok`), also while an update waits for a poll.
    &&& v.cids.local_cids.issued() == v.cids.issued_g
    // RFC 9000 §5.1.1: the client holds no more of our connection IDs than it allows.
    &&& crate::api_spec::ids_held::ids_allowed(v.cids.local_cids, v.hs.peer_tp)
    // RFC 9000 §9.5: while anything may be sent, an ID of the client's that a path was given and that is not retired is still
    // held by one (but for the current one).
    &&& v.v_phase_spec() !is Closed ==> crate::api_spec::p10a::held_but_current(v.paths.paths, v.cids.peer_cids.entries(),
        v.cids.peer_cids.current_spec(), v.cids.peer_cids.received_cids())
    // ... each packet sent went under one its path was given, and the paths that held one are joined by the client's reuse of ours.
    &&& crate::api_spec::p10a::ids_logged(v.paths.paths, v.cids.peer_cids.received_cids(), v.v_phase_spec() is Closed, v.out_log)
    // QS-G (QSG-G1): the CRYPTO and level facts the TLS glue reads (Connection's `lemma_dead_drained`,
    // `lemma_held_facts`, `lemma_complete_known`): a discarded or unopened level holds no unread byte, 1-RTT's
    // completion discarded Initial and Handshake (RFC 9001 §4.9), the held positions are bounded (absolutely, CMEM-R2b) and are the level's
    // whole load while it is open, and a completed open connection knows the peer's parameters and has its streams.
    &&& forall|k: PacketKind| !v.v_live(k) ==> #[trigger] v_crypto_drained(v, k)
    &&& v.v_live(PacketKind::OneRtt) ==> !v.v_live(PacketKind::Initial) && !v.v_live(PacketKind::Handshake)
    // RFC 9001 §4.9.1: the first Handshake packet processed discarded the Initial space.
    &&& v.v_live(PacketKind::Initial) ==> v.v_recv(PacketKind::Handshake).received_pns() == Set::<u64>::empty()
    &&& !v.v_live(PacketKind::Initial) ==> v.v_crypto_base_spec(PacketKind::Initial) == v.v_crypto_end_spec(
        PacketKind::Initial,
    )
    &&& forall|k: PacketKind|
        v.v_crypto_contiguous_spec(k) - v.v_crypto_base_spec(k) <= #[trigger] v.v_crypto_held(k) <= v.v_crypto_contiguous_spec(k)
            - v.v_crypto_base_spec(k) + crate::crypto_stream::MAX_CRYPTO_BUFFER
    &&& forall|k: PacketKind| #[trigger] v.v_crypto_held(k) <= crate::crypto_stream::MAX_CRYPTO_HELD
    &&& forall|k: PacketKind| #[trigger] v.v_crypto_held(k) <= v.v_crypto_load(k)
    &&& forall|k: PacketKind|
        v.v_phase_spec() is Open && (k is OneRtt || v.v_live(k)) ==> #[trigger] v.v_crypto_load(k) == v.v_crypto_held(k)
    &&& v.v_phase_spec() is Open && v.v_live(PacketKind::OneRtt) ==> v.v_peer_tp_known_spec() && v.v_streams_known_spec()
    // RFC 9001 §4.9.2: only the handshake's completion discards the Handshake space of an open connection.
    &&& v.v_phase_spec() is Open && !v.v_live(PacketKind::Handshake) ==> v.v_live(PacketKind::OneRtt)
    // QS-G (G10): the receive work left is within its cap (`Connection::lemma_rx_measure`).
    &&& v.v_rx_measure() <= crate::conn::rx_cap()
    // §8.2.2 (ruling CONN-IF2-R4): on every path, no more PATH_RESPONSE datagrams than datagrams received.
    &&& crate::api_spec::p6::resp_ratio_ok(v)
    // §8.1, §8.2: every path's history is within three times what it received, and each event of it allowed.
    &&& crate::api_spec::conn_fed::trs_lawful(v)
    // §8.1, §14.2: a validated path has no amplification limit left (api_spec/road.rs).
    &&& crate::api_spec::road::road_ok(v)
    &&& v.v_phase_spec() is Open ==> crate::api_spec::conn_fed::hs_validated(v)
    // §9.3.2, §9.5: a path that has proved nothing never keeps a connection ID that the handshake's path had (api_spec/home_ids.rs).
    &&& crate::api_spec::home_ids::home_ok(v)
    // §9.5: over every datagram ever sent, one peer CID to two addresses only on the peer's own reuse.
    &&& crate::api_spec::cid_hist::cid_reuse_ok(v)
    // RFC 9000 §12.3, RFC 9001 §6.6: each packet sent has its own number, below its space's cap.
    &&& crate::api_spec::p4d_pipe::pn_inv(v)
    // RFC 9000 A.3: a packet number is decoded against the highest one processed.
    &&& crate::api_spec::pipe_step::largest_ok(v)
    // RFC 9000 §13.2: an ACK of what a space remembers fits a datagram (api_spec/ack_due.rs).
    &&& v.spaces.recv_i.wf() && v.spaces.recv_h.wf() && v.spaces.recv_1.wf()
    // The CRYPTO receive streams are well formed, so `CryptoStream::lemma_read_arrived` applies: what `crypto_read` hands
    // over is what arrived (RFC 9000 §19.6).
    &&& forall|k: PacketKind| (#[trigger] v.v_crx_spec(k)).wf()
    // RFC 9001 §4, §4.9: over every datagram ever sent, TLS's bytes only at the level TLS wrote them.
    &&& crate::api_spec::crypto_log::log_crypto(v.out_log, v.tls_out)
    // ... and what TLS wrote at the Handshake level is what that level's CRYPTO stream holds.
    &&& v.tls_out.h == v.crypto.ctx_h.all_written()
    &&& crate::api_spec::crypto_log::crypto_below(v.out_log, v.crypto.ctx_h.sent_end_spec() as nat)
    // RFC 9001 §4.1.2: no HANDSHAKE_DONE before the handshake is complete.
    &&& crate::api_spec::crypto_log::log_done(v.out_log, v.live.complete)
    // RFC 9000 §12.3: over every datagram ever sent, each space's packet numbers only rise.
    &&& forall|k: PacketKind| #[trigger] crate::conn::pns_ok(crate::conn::log_pns(v.out_log, k), v.v_sent(k).next_pn_spec())
    // RFC 9001 §5.3, §6.6: over every datagram ever sent, each key below 1-RTT within the AEAD's confidentiality limit.
    &&& crate::conn::hs_sealed_ok(v.out_log)
    // RFC 9001 §4.9.1: the first Handshake packet processed ended the Initial space.
    &&& crate::api_spec::crypto_log::initial_ended(v)
    &&& crate::api_spec::crypto_log::spaces_kept(v)
    // RFC 9000 §8.1: and it validated the handshake's path.
    &&& crate::api_spec::crypto_log::hs_proved(v)
    // RFC 9000 §10.2: a closing connection that has not sent its close owes it; RFC 9001 §6.6: and it sends a bounded number.
    &&& crate::api_spec::p9c::closes_ok(v)
    // RFC 9002 §6, §7: every step loss recovery ever took is one the RFC allows, and they led to the state it is in.
    &&& crate::conn::conn_ld_ok(v)
    // RFC 9001 §6.1: every number an ACK frame named is by a packet processed (api_spec/ld_told.rs).
    &&& crate::api_spec::ld_told::named_told(v)
    // RFC 9000 §12.3: over every datagram ever sent, each space's packet numbers from 0 on, without a gap.
    &&& crate::api_spec::numbered::numbered(v)
    // RFC 9000 §8.1: only the Handshake packet that closed a connection may have left the handshake's path not validated.
    &&& crate::api_spec::held::hs_logged(v)
    &&& v.paths.paths.wf() && v.paths.paths.has(v.hs.hs_path)

    // RFC 9001 §6.1: and while it is open every ACK frame of a 1-RTT packet processed is among them (api_spec/ld_acked.rs).
    &&& crate::api_spec::ld_acked::acks_named(v)
    // RFC 9000 §13.3: a HANDSHAKE_DONE that counts as sent is in a packet in flight, or acknowledged (api_spec/conn_held.rs).
    &&& crate::api_spec::conn_held::held(v)
    // ... and so is every piece of CRYPTO or STREAM data that counts as in flight (api_spec/conn_flown.rs).
    &&& crate::api_spec::conn_flown::flown(v)
    // ... and every byte of the handshake's CRYPTO data that counts as acknowledged was in a packet acknowledged (api_spec/conn_crypt.rs).
    &&& crate::api_spec::conn_crypt::conn_crypt(v)
    &&& crate::api_spec::conn_crypt::ctx_sound(v)
    // RFC 9000 §9: no other path than the handshake's until the handshake is complete.
    &&& crate::api_spec::held::one_path(v)
    // RFC 9002 A.1: an estimator and a controller only for the slot of a path held.
    &&& crate::api_spec::held::rec_paths(v)
    // RFC 9002 §6.2.1: the probe timeout is at least the granularity, so a period of it from `now` ends later.
    &&& v.v_pto_spec() > 0
    // RFC 9002 §7.7: the burst limit never stops an Open connection with nothing in flight.
    &&& v.v_burst_live()
    // RFC 9000 §10.2: an ended connection has nothing left to free exactly when no pump has work on it.
    &&& crate::conn::conn_left_ok(v)
    // RFC 9000 §2.2, §3.5: the events held are the streams' own, each once: a STOP_SENDING's only where it reset the stream.
    &&& v.streams.streams matches Some(s) ==> crate::streams::ev_match(s, crate::recv_stream::event_views(v.streams.events))
    // RFC 9000 §4, §13.1: the next frame is judged by the packets received and sent (rfc_conn.rs).
    &&& crate::rfc_conn::conn_tied(v)
    // RFC 9000 §10.3.1: an ID of the client's counts as used only once a datagram went under it (rfc_resets.rs).
    &&& crate::rfc_resets::used_sent(v)
    // RFC 9000 §5.1.2, §7.2: a path sends under an ID the client gave, and while the connection is open under one not retired.
    &&& crate::rfc_dcids::dcids_theirs(v)
}

/// A connection that sent a HANDSHAKE_DONE frame is past its handshake (RFC 9001 §4.1.2).
pub proof fn lemma_done_live(v: SpecConn, i: int, a: int, j: int)
    requires
        conn_inv(v),
        0 <= i < v.v_out_log().len(),
        0 <= a < v.v_out_log()[i].packets.len(),
        0 <= j < v.v_out_log()[i].packets[a].frames.len(),
        v.v_out_log()[i].packets[a].frames[j] is HandshakeDone,
    ensures
        v.v_live(PacketKind::OneRtt),
{
    crate::api_spec::refusals::lemma_done_fields(v);
    crate::api_spec::crypto_log::lemma_done_said(v.out_log, v.live.complete, i, a, j);
}

/// D13's backlog at the connection: a stream with bytes or its FIN left to deliver while open, a non-empty teardown
/// slot, or (D18, CONN-IF ruling QC6A2-R10) acknowledged or lost records or teardown nodes the recovery pump has left.
/// `backlog_step` lowers the progress measure `v_rx_measure() + v_rec_measure()` while it holds
/// (`conn_step_backlog_step`). A free fn over the view, so callers' relations can name it without the trait (S8
/// finding 2).
pub open spec fn conn_has_backlog(v: SpecConn) -> bool {
    ||| v.v_phase_spec() is Open && v.v_stream_backlog()
    ||| v.v_td_pending()
    ||| v_rec_backlog(v)
}

/// A connection whose drop frees nothing larger than a constant (rule 7: frees are charged where values are dropped):
/// Closed, retired (`retire`, `crypto_drop`: no stream, store or send context holds anything), and every teardown slot
/// empty (`backlog_step`), and what the connection's other collections hold is empty too (T24C-R3: the unpolled stream
/// events, CID updates and registered reset tokens and the 1-RTT receive ranges), so the drop
/// frees nothing that grows with the connection's history.
pub open spec fn conn_droppable(v: SpecConn) -> bool {
    &&& v.v_phase_spec() is Closed
    &&& v.v_closed_retired()
    &&& !v.v_td_pending()
    &&& v.v_events_spec().len() == 0
    &&& v.v_updates_spec().len() == 0
    &&& v.v_registered().len() == 0
    &&& v.v_recv(PacketKind::OneRtt).range_count() == 0
    // N8 (C33): no recovery work left, so no 1-RTT record outside the teardown's freed nodes (rule 7).
    &&& !v_rec_backlog(v)
}

/// `crypto_drop` writes none of these (from its body: `crx_i`, `crx_h`, `crx_1` each `retire`d, nothing else).
pub open spec fn frame_crypto_drop(old: SpecConn, new: SpecConn) -> bool {
    &&& new.now == old.now
    &&& new.hs == old.hs
    &&& new.paths == old.paths
    &&& new.lc == old.lc
    &&& new.spaces == old.spaces
    &&& new.live == old.live
    &&& new.crypto.ctx_i == old.crypto.ctx_i
    &&& new.crypto.ctx_h == old.crypto.ctx_h
    &&& new.streams == old.streams
    &&& new.cids == old.cids
    &&& new.out_log == old.out_log
    &&& new.rx_log == old.rx_log
    &&& new.polled == old.polled
    &&& new.tls_out == old.tls_out
}

/// `Connection::crypto_drop`'s postcondition over the view (today's ensures, transcribed by the vocabulary's names;
/// Connection has no `crypto_drop_ensures` for tools/sc_conn_view.py to read), less `wf`, `settled` and the cost; plus
/// its frame. A connection no longer open drops every level's unread in-order CRYPTO bytes (RFC 8446 §6.2: TLS is fed
/// nothing after a close); the ends and the received history stay (RFC 9001 §4.1.3).
pub open spec fn conn_step_crypto_drop(old: SpecConn, new: SpecConn) -> bool {
    &&& new.v_rx_measure() <= old.v_rx_measure()
    &&& new.v_out_log() == old.v_out_log()
    &&& new.v_phase_spec() == old.v_phase_spec()
    &&& new.v_close_spec() == old.v_close_spec()
    &&& new.v_closes() == old.v_closes()
    &&& forall|k: PacketKind| #[trigger] new.v_live(k) == old.v_live(k)
    &&& forall|k: PacketKind| #[trigger] new.v_crypto_end_spec(k) == old.v_crypto_end_spec(k)
    &&& forall|k: PacketKind, p: nat| #[trigger] new.v_crypto_received(k, p) == old.v_crypto_received(k, p)
    &&& new.v_crypto_kept(old)
    &&& forall|k: PacketKind| #[trigger] v_crypto_drained(new, k)
    &&& forall|k: PacketKind| #[trigger] new.v_crypto_held(k) == 0
    &&& frame_crypto_drop(old, new)
    &&& new.redraw_at == old.redraw_at
    &&& new.hs.peer_tp == old.hs.peer_tp
    &&& new.live.complete == old.live.complete
    // QS-G: the recovery is kept as by every other op that does not send (`rs` is in no frame).
    &&& conn_rec_kept(old, new)
    &&& crate::conn::conn_rec_same(old, new)
    // RFC 9000 §10: a silent end has its ground, and an ended connection has no more left to free.
    &&& crate::conn::conn_rx_ended(old, new)
}

/// The bytes `stream_write` attempts: all of `len`, or the stream's room if less (today's `Connection::stream_write`).
pub open spec fn stream_write_len(v: SpecConn, id: u64, len: nat) -> nat {
    if len > v.v_send_room_spec(id) {
        if v.v_send_room_spec(id) >= 0 {
            v.v_send_room_spec(id) as nat
        } else {
            0
        }
    } else {
        len
    }
}

/// Stream `id` takes a write of `n` bytes: an open sending part not finished and within the varint range, or our next
/// unidirectional stream within the peer's limit (`Streams::write`'s success condition).
pub open spec fn stream_writable(v: SpecConn, id: u64, n: nat) -> bool {
    match v.streams.streams {
        Some(s) => match s.tx_part(id) {
            Some(p) => write_ok(p, n),
            None => s.uni_openable(id) && n <= VARINT_MAX,
        },
        None => false,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.5
//# An endpoint MUST NOT send data on a stream at or beyond the final
//# size.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.11
//# An endpoint MUST NOT open more streams than permitted by the current
//# stream limit set by its peer.
/// `stream_write`'s refusals, an application-API error (nothing is sent, nothing closes): the connection has no
/// streams (the handshake is not complete, or it is closed), or the stream takes no write: not a sending stream we may
/// write, finished (§4.5), or a new one beyond the peer's limit (§19.11).
pub open spec fn allowed_stream_write_err(streams_live: bool, writable: bool) -> bool {
    ||| !streams_live  // rfc-quantity: streams_live: whether the connection has streams: none before the handshake completes (RFC 9001 §4.1.1: application data only in 1-RTT) or once closed (RFC 9000 §10.2), ConnApi::stream_write passes `streams is Some`
    ||| !writable  // rfc-quantity: writable: Streams::write's success condition (stream_writable): an open sending part below its final size (RFC 9000 §4.5) or our next unidirectional stream within the peer's limit (RFC 9000 §4.6, §19.11)
}

/// Rule 5's non-vacuity witness: a live connection whose stream takes the write may not refuse it.
pub proof fn lemma_allowed_stream_write_err_rejects()
    ensures
        !allowed_stream_write_err(true, true),
{
}

/// What `poll_cid_updates` hands over at most: the queued updates and one token update per peer CID slot each way.
pub open spec fn cid_poll_bound(v: SpecConn) -> nat {
    v.v_updates_spec().len() + 2 * crate::cid::PEER_CID_CAP as nat
}

pub trait ConnApi: Sized {
    spec fn view(&self) -> SpecConn;

    spec fn wf(&self) -> bool;

    spec fn mem_len(&self) -> nat;

    /// The bytes the streams that a datagram may still open can ask for: once for all its passes.
    spec fn mem_due(&self) -> nat;

    /// Whether the implementation has proved the caps `m_c_*` of the bytes its calls ask for. The clauses
    /// below hold under it, so they say nothing of an implementation where it is false.
    spec fn capped() -> bool;

    /// The sizes rustc gives the types are all that the caps rest on (`mem_ask::sizes_ok` checks them before start-up).
    proof fn lemma_capped()
        ensures
            crate::api_spec::mem_ask::sized() ==> Self::capped(),
    ;

    /// What callers may use of `wf` (§9.1): the view's invariants and the memory bound (T7).
    proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            conn_inv(self.view()),
            self.mem_len() <= conn_mem_cap(),
    ;

    /// T7: until the peer's transport parameters are known, the streams' share of the memory cap is free.
    proof fn lemma_mem_early(&self)
        requires
            self.wf(),
            !self.view().v_peer_tp_known_spec(),
        ensures
            self.mem_len() + crate::streams::STREAMS_MEM_CAP <= conn_mem_cap(),
    ;

    /// A connection for this client's first Initial (`first`, from a datagram of `datagram_len` bytes on `path`).
    /// Nothing is processed or counted: the caller next hands the whole datagram to `on_datagram`. After a Retry the
    /// original_destination_connection_id its token names arrives in `local_tp`, and retry_source_connection_id is
    /// `first`'s DCID (RFC 9000 §7.3; `conn_accept_tp`; §9.11, fill SH-9).
    fn accept(
        first: &PlainPacket,
        datagram_len: usize,
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        local_tp: &TransportParams,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: Option<Self>)
        requires
            plain_wf(first@),
            old(b).n() >= x_conn(datagram_len as nat),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_c_accept(datagram_len as nat),
            match r {
                Some(c) => c.wf() && conn_step_accept(
                    first@,
                    datagram_len,
                    path,
                    now,
                    rand@,
                    *local_tp,
                    Some(c.view()),
                ),
                None => conn_step_accept(first@, datagram_len, path, now, rand@, *local_tp, None),
            },
            // N9 (SCT-R10, conn/cid_log.rs).
            r matches Some(c) ==> crate::conn::conn_accept_cids(first@, rand@, c.view()),
            // Open: its first datagram's packets are processed like any other's.
            r matches Some(c) ==> c.view().v_phase_spec() is Open,
            old(b).n() - final(b).n() <= x_conn(datagram_len as nat),
    ;

    /// A datagram of `datagram_len` bytes on `path`, its decrypted packets in order, and the connection error that
    /// stopped it with its packet's header (RFC 9000 §12.2: the rest of the datagram is processed).
    fn on_datagram(
        &mut self,
        path: PathId,
        datagram_len: usize,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
            old(b).n() >= x_conn(plains_load(plains_view(packets@))),
            // FLOOR-R3: room for the packets' CRYPTO bytes, so a refusal is past RFC 9000 §7.5's floor.
            v_crypto_room(old(self).view(), crate::crypto_count::plains_crypto(plains_view(packets@))),
        ensures
            sized() && Self::capped() ==> final(b).asked() + final(self).mem_due() <= old(b).asked() + m_c_datagram(plains_load(plains_view(packets@))),
            final(self).wf(),
            conn_step_on_datagram(
                old(self).view(),
                final(self).view(),
                path,
                datagram_len,
                plains_view(packets@),
                error_view(error),
                now,
                rand@,
            ),
            // C8 (docs/design/rfcq-verus.md): a close has an RFC reason.
            crate::conn::conn_close_refused(old(self).view(), final(self).view(), plains_view(packets@), crate::conn::error_code(error)),
            // What a further pass over this datagram starts from; behind a 1-RTT packet, its last, there is none.
            has_short(plains_view(packets@)) || !(final(self).view().v_phase_spec() is Open) || mid_dgram(final(self).view(), path, now),
            old(b).n() - final(b).n() <= x_conn(plains_load(plains_view(packets@))),
    ;

    //= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
    //# The receiver of coalesced QUIC packets MUST
    //# individually process each QUIC packet and separately acknowledge
    //# them, as if they were received as the payload of different UDP
    //# datagrams.
    /// `on_datagram` for packets of the same datagram behind one in error that did not end the connection (`api_spec::passes`): the
    /// datagram is not counted again, its time and random input are those of its first pass.
    fn on_more(
        &mut self,
        path: PathId,
        datagram_len: usize,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            mid_dgram(old(self).view(), path, now),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
            old(b).n() >= x_conn(plains_load(plains_view(packets@))),
            v_crypto_room(old(self).view(), crate::crypto_count::plains_crypto(plains_view(packets@))),
        ensures
            sized() && Self::capped() ==> final(b).asked() + final(self).mem_due() <= old(b).asked() + old(self).mem_due() + m_c_load() * plains_load(plains_view(packets@))
                + crate::ask::m_cid() + crate::ask::m_new_path(),
            final(self).wf(),
            conn_step_pass(old(self).view(), final(self).view(), path, datagram_len, plains_view(packets@), error_view(error), now, rand@, false),
            // What a further pass over this datagram starts from; behind a 1-RTT packet, its last, there is none.
            has_short(plains_view(packets@)) || !(final(self).view().v_phase_spec() is Open) || mid_dgram(final(self).view(), path, now),
            old(b).n() - final(b).n() <= x_conn(plains_load(plains_view(packets@))),
    ;

    /// The next datagram to send, if any (at most `MAX_DATAGRAM` bytes produced).
    fn poll_transmit(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: Option<OutDatagram>)
        requires
            old(self).wf(),
            old(b).n() >= x_conn(crate::datagram::MAX_DATAGRAM as nat),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_c_transmit(),
            final(self).wf(),
            conn_step_poll_transmit(
                old(self).view(),
                final(self).view(),
                now,
                match r {
                    Some(d) => Some(d@),
                    None => None,
                },
            ),
            old(b).n() - final(b).n() <= x_conn(crate::datagram::MAX_DATAGRAM as nat),
            // A send leaves recovery's queue empty, if it was.
            !v_has_records(old(self).view()) ==> !v_has_records(final(self).view()),
            r matches Some(d) ==> d@.packets.len() <= 3,
    ;

    /// When `on_timeout` next has work: no later than every deadline it and `poll_transmit` act on (RFC 9000 §10.1,
    /// §10.2, §8.2.4; RFC 9002 §6.2), and later than any `now` all timers are later than.
    fn next_timeout(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            Self::capped() ==> final(b).asked() <= old(b).asked(),
            next_timeout_ok(self.view(), r),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn on_timeout(&mut self, now: u64, rand: &[u8; RAND_LEN], ids: bool, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_conn(0),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_c_timeout(),
            final(self).wf(),
            conn_step_on_timeout(old(self).view(), final(self).view(), now, rand@),
            old(b).n() - final(b).n() <= x_conn(0),
            // no draw for connection IDs: none is issued (RFC 9000 §5.1.1)
            !ids ==> final(self).view().cids.issued_g == old(self).view().cids.issued_g,
            // RFC 9000 §5.1.1: with a draw, an ID still short was refused a real repeat, or was short before a redraw not due.
            ids && final(self).view().v_phase_spec() is Open ==> crate::api_spec::conn_paths::v_short_refused(old(self).view(), final(self).view(), rand@),
    ;

    /// Moves `min(max, unread)` of `level`'s in-order CRYPTO bytes into the empty `out`, an exact buffer for them;
    /// nothing once the connection is no longer open.
    fn crypto_read(&mut self, level: PacketKind, max: u64, out: &mut CapVec<u8>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(out).wf(),
            old(out)@.len() == 0,
            old(out).cap() >= v_crypto_read_len(old(self).view(), level, max),
            old(b).n() >= x_conn(v_crypto_read_len(old(self).view(), level, max)),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_c_crypto_read(v_crypto_read_len(old(self).view(), level, max)),
            final(self).wf(),
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            conn_step_crypto_read(old(self).view(), final(self).view(), level, max, old(out)@, final(out)@),
            old(b).n() - final(b).n() <= x_conn(v_crypto_read_len(old(self).view(), level, max)),
    ;

    /// TLS's handshake bytes for `level` (Initial or Handshake: no 1-RTT CRYPTO is sent).
    fn crypto_write(&mut self, level: PacketKind, data: &[u8], Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !(level is OneRtt),
            // TLS's bytes fit their queue; the caller holds the bound (`TlsApi::on_crypto`).
            data@.len() <= old(self).view().v_tls_left_spec(),
            old(b).n() >= x_conn(data@.len()),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_c_crypto_write(data@.len()),
            final(self).wf(),
            conn_step_crypto_write(old(self).view(), final(self).view(), level, data@),
            old(b).n() - final(b).n() <= x_conn(data@.len()),
    ;

    /// A connection no longer open drops its unread CRYPTO bytes (`conn_step_crypto_drop`).
    fn crypto_drop(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !(old(self).view().v_phase_spec() is Open),
            old(b).n() >= x_conn(0),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_c_small(),
            final(self).wf(),
            conn_step_crypto_drop(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// The client's transport parameters, as TLS delivered them (RFC 9000 §7.3, §7.4).
    fn on_peer_params(&mut self, tp: &TransportParams, first: Option<u64>, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            first matches Some(c) ==> c <= VARINT_MAX,
            old(self).wf(),
            peer_tp_wf(tp@),
            old(b).n() >= x_conn(0),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_c_params(),
            final(self).wf(),
            conn_step_on_peer_params(old(self).view(), final(self).view(), *tp, first, now),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// TLS completed with `alpn` (RFC 9001 §4.1.1, RFC 9114 §3.1).
    fn on_handshake_complete(
        &mut self,
        alpn: &[u8],
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            old(b).n() >= x_conn(alpn@.len()),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_c_complete(),
            final(self).wf(),
            conn_step_on_handshake_complete(old(self).view(), final(self).view(), alpn@, now, rand@),
            old(b).n() - final(b).n() <= x_conn(alpn@.len()),
    ;

    /// TLS failed with `alert` (RFC 9001 §4.8: CRYPTO_ERROR 0x0100 + alert).
    fn on_tls_alert(&mut self, alert: u8, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_conn(0),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_c_close(0),
            final(self).wf(),
            conn_step_on_tls_alert(old(self).view(), final(self).view(), alert, now),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// Writes up to the stream's room of `data` (and `fin`) on stream `id`.
    fn stream_write(&mut self, id: u64, data: &[u8], fin: bool, Tracked(b): Tracked<&mut Budget>) -> (r: Result<
        usize,
        (),
    >)
        requires
            old(self).wf(),
            old(b).n() >= x_conn(data@.len()),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_c_write(data@.len()),
            final(self).wf(),
            conn_step_stream_write(old(self).view(), final(self).view(), id, data@, fin, r),
            r is Err ==> allowed_stream_write_err(
                old(self).view().streams.streams is Some,
                stream_writable(old(self).view(), id, stream_write_len(old(self).view(), id, data@.len())),
            ),
            old(b).n() - final(b).n() <= x_conn(data@.len()),
    ;

    fn stream_reset(&mut self, id: u64, code: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            code <= VARINT_MAX,
            old(b).n() >= x_conn(0),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_c_small(),
            final(self).wf(),
            conn_step_stream_reset(old(self).view(), final(self).view(), id, code),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// H34-R1: the application is done with peer stream `id`; only now may the transport remove it and credit its
    /// slot (MAX_STREAMS, RFC 9000 §4.6). A no-op unless `id` is an open, unreleased peer stream (O(log n)).
    fn stream_release(&mut self, id: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_conn(0),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_c_small(),
            final(self).wf(),
            conn_step_stream_release(old(self).view(), final(self).view(), id),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn stream_stop_sending(&mut self, id: u64, code: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            code <= VARINT_MAX,
            old(b).n() >= x_conn(0),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_c_small(),
            final(self).wf(),
            conn_step_stream_stop_sending(old(self).view(), final(self).view(), id, code),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// The stream events queued, by move.
    fn poll_stream_events(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<StreamEvent>)
        requires
            old(self).wf(),
            old(b).n() >= x_conn(old(self).view().v_events_spec().len()),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_c_events(),
            final(self).wf(),
            r.wf(),
            conn_step_poll_stream_events(old(self).view(), final(self).view(), Seq::empty(), r@),
            old(b).n() - final(b).n() <= x_conn(old(self).view().v_events_spec().len()),
    ;

    /// The routing updates queued, then the reset token changes since the last poll, by move.
    fn poll_cid_updates(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<CidUpdate>)
        requires
            old(self).wf(),
            old(b).n() >= x_conn(cid_poll_bound(old(self).view())),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_c_cids(),
            final(self).wf(),
            r.wf(),
            r@.len() <= cid_poll_bound(old(self).view()),
            conn_step_poll_cid_updates(old(self).view(), final(self).view(), Seq::empty(), r@),
            old(b).n() - final(b).n() <= x_conn(cid_poll_bound(old(self).view())),
    ;

    /// A datagram that matched no connection ended in `tail`, which may be this connection's peer's stateless reset
    /// token (RFC 9000 §10.3.1).
    fn on_reset_candidate(&mut self, tail: &[u8; 16], path: PathId, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_conn(0),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_c_small(),
            final(self).wf(),
            conn_step_on_reset_candidate(old(self).view(), final(self).view(), tail@, now),
            conn_reset_at(old(self).view(), final(self).view(), tail@, path),
            // loss recovery is not touched
            crate::conn::v_has_records(final(self).view()) == crate::conn::v_has_records(old(self).view()),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// The application closes the connection (RFC 9000 §10.2): the close triple is `conn_step_close`'s.
    fn close(&mut self, code: u64, app: bool, reason: &[u8], now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            code <= VARINT_MAX,
            old(b).n() >= x_conn(0),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_c_close(reason@.len()),
            final(self).wf(),
            conn_step_close(old(self).view(), final(self).view(), code, app, reason@, now),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// D13: whether `backlog_step` has work.
    fn has_backlog(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == conn_has_backlog(self.view()),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// Whether loss recovery has a record, or a discarded space's node, still to process.
    fn has_records(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == v_has_records(self.view()),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// One record of loss recovery's queue processed: what `backlog_step` does of it, and nothing else. The weight never
    /// exceeds `2 * MAX_RECORDS`, and what a step asks for is paid by what the weight falls (`m_c_weight`).
    fn count_record(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_bstep(),
        ensures
            sized() && Self::capped() ==> final(b).asked() + m_c_weight() * v_rec_measure(final(self).view()) <= old(b).asked()
                + m_c_weight() * v_rec_measure(old(self).view()),
            final(self).wf(),
            conn_step_counted(old(self).view(), final(self).view()),
            v_rec_measure(old(self).view()) <= 2 * crate::api::recovery::MAX_RECORDS,
            // each call with a record to process is one step nearer the queue's end
            v_has_records(old(self).view()) ==> v_rec_measure(final(self).view()) < v_rec_measure(old(self).view()),
            old(b).n() - final(b).n() <= x_bstep(),
    ;

    /// D13: one bounded step of the stream backlog and the teardown slots (`B_PUMP` units of each share).
    fn backlog_step(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_bstep(),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_c_backlog(),
            final(self).wf(),
            conn_step_backlog_step(old(self).view(), final(self).view()),
            // What the pump closes after it, it closes at this time (RFC 9000 §10.2).
            final(self).view().now == crate::api_spec::ld_run::clamped(now, old(self).view().now),
            old(b).n() - final(b).n() <= x_bstep(),
    ;

    /// A Closed connection's Initial and Handshake spaces are discarded (RFC 9000 §10.2): their send contexts and
    /// stores move to their teardown slots in one bounded call (today's `Connection::discard_closed`). A no-op unless
    /// Closed.
    fn retire(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_conn(0),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_c_small(),
            final(self).wf(),
            conn_step_discard_closed(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// Everything a retired Closed connection still has to free, freed (docs/rca/2026-12-29-closed-drained-one-entry-a-pump.md): no teardown is left, so only
    /// its records can keep it from being droppable.
    fn free_closed(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !(old(self).view().v_phase_spec() is Open),
            old(self).view().v_phase_spec() is Closed,
            old(self).view().v_closed_retired(),
            old(b).n() >= x_free_closed(),
        ensures
            final(b).asked() <= old(b).asked(),
            final(self).wf(),
            conn_step_free_teardown(old(self).view(), final(self).view()),
            !final(self).view().v_td_pending(),
            final(self).view().v_closed_retired(),
            // Nothing sent or received, no CID issued or owed (`Connection::free_closed_b`).
            crate::conn::conn_cids_by(old(self).view(), final(self).view(), Seq::empty()),
            crate::conn::conn_owed_kept(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_free_closed(),
    ;

    /// Drops a connection that holds nothing to free beyond its fixed buffers, in constant time.
    fn drop_empty(self, Tracked(b): Tracked<&mut Budget>)
        requires
            self.wf(),
            conn_droppable(self.view()),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    // The getters (S8 [S8-4]): today's, each ensuring its value over the view.
    /// UNITS-C N3: whether `drop_empty`'s requires (`conn_droppable`) holds, in O(1).
    fn is_droppable(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == conn_droppable(self.view()),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn largest_pn(&self, k: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == self.view().v_recv(k).largest_spec(),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn phase(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Phase)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == self.view().v_phase_spec(),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// Whether stream events wait for HTTP/3.
    fn events_waiting(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == (self.view().v_events_spec().len() > 0),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// Whether `tail` is the token of a CID sent with on `path`: what `on_reset_candidate` drains an open connection for (RFC 9000 §10.3.1).
    fn reset_matches_on(&self, tail: &[u8; 16], path: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == self.view().v_reset_matches_on(tail@, path),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// What tells whether a datagram was processed (`taken_mark`), read before and after it.
    fn taken_mark(&self, Tracked(b): Tracked<&mut Budget>) -> (r: crate::taken_mark::TakenMark)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == crate::taken_mark::taken_mark_of(self.view()),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn is_closed(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == (self.view().v_phase_spec() is Closed),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn is_live(&self, k: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == self.view().v_live(k),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn handshake_complete(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == self.view().v_live(PacketKind::OneRtt),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn now(&self, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == self.view().v_now_spec(),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn crypto_end(&self, k: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == self.view().v_crypto_end_spec(k),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn crypto_base(&self, k: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == self.view().v_crypto_base_spec(k),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// The unread in-order CRYPTO bytes of `level`.
    fn crypto_unread(&self, level: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == self.view().v_crypto_contiguous_spec(level) - self.view().v_crypto_base_spec(level),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn client_scid_len(&self, Tracked(b): Tracked<&mut Budget>) -> (r: usize)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == self.view().v_client_scid_spec().len(),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// The first connection ID the connection drew (RFC 9000 §5.1), the one its long headers carry: always one of its own.
    fn first_cid(&self, Tracked(b): Tracked<&mut Budget>) -> (r: [u8; 8])
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            self.view().cids.issued_g.len() > 0 && r@ == self.view().cids.issued_g[0],
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn local_params(&self, Tracked(b): Tracked<&mut Budget>) -> (r: &TransportParams)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            *r == self.view().hs.local_tp,
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// The peer's limit on our unidirectional streams, once the streams exist (RFC 9000 §4.6).
    fn peer_uni_limit(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == match self.view().streams.streams {
                Some(s) => Some(s.ids_spec().local_uni_limit_spec()),
                None => None,
            },
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// Stream `id` is open for receiving and no byte of it was handed over (RFC 9114 §4.1: the application learns of such a
    /// stream only from this).
    fn stream_unread(&self, id: u64, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == (self.view().streams.streams matches Some(s) && s.part_unread(id)),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// Our sending part of stream `id` is there and was reset, by us or by the peer's STOP_SENDING (RFC 9000 §3.1, §3.5).
    fn stream_was_reset(&self, id: u64, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == (self.view().streams.streams matches Some(s) && s.part_reset(id)),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// Path `q`'s validation state, if `q` is one of the connection's paths (RFC 9000 §8.2, §9).
    fn path_state(&self, q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: Option<PathState>)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == if self.view().v_has_path(q) {
                Some(self.view().paths.paths.state_spec(q))
            } else {
                None
            },
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// The tokens `takes_reset` compares, each with the paths it counts on (`cid::marks_say`): the shell indexes them by address.
    fn token_marks(&self, Tracked(b): Tracked<&mut Budget>) -> (r: crate::cid::TokenMarks)
        requires
            self.wf(),
            old(b).n() >= X_TAKES,
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= X_TAKES,
            forall|t: Seq<u8>, q: PathId| #[trigger] self.view().v_reset_matches_on(t, q) <==> exists|i: int|
                0 <= i < 8 && #[trigger] crate::cid::marked_at(r@, i, t, q),
    ;

    /// Whether a datagram that came by path `q` and ends in `tail` is a Stateless Reset for this connection: `tail` is the
    /// reset token of an ID it sent with on that path (RFC 9000 §10.3.1). The shell asks before it gives a datagram to a
    /// connection by its token.
    fn takes_reset(&self, tail: &[u8; 16], q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= X_TAKES,
        ensures
            final(b).asked() <= old(b).asked(),
            r == self.view().v_reset_matches_on(tail@, q),
            old(b).n() - final(b).n() <= X_TAKES,
    ;

    /// Some teardown slot holds something.
    fn teardown_pending(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == self.view().v_td_pending(),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// A stream has bytes or its FIN left to deliver.
    fn has_stream_backlog(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == self.view().v_stream_backlog(),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// How many more bytes `stream_write` accepts on stream `id`: a lookup and a read, so that the caller can ask it of
    /// every stream it has bytes for in one call.
    fn stream_room(&self, id: u64, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf(),
            old(b).n() >= c_conn_room(),
        ensures
            final(b).asked() <= old(b).asked(),
            r as int == self.view().v_send_room_spec(id),
            old(b).n() - final(b).n() <= c_conn_room(),
    ;
}

/// The packet the `accept` witness starts from: a client Initial with an 8-byte DCID, no SCID, no frames.
pub open spec fn sat_first(dcid: Seq<u8>) -> SpecPlain {
    SpecPlain {
        kind: PacketKind::Initial,
        dcid,
        scid: Seq::empty(),
        token: Seq::empty(),
        pn: 0,
        frames: Seq::empty(),
    }
}

/// A `rand` argument the exec methods can be given: `RAND_LEN` bytes.
pub open spec fn sat_rand() -> Seq<u8> {
    Seq::new(RAND_LEN as nat, |_i: int| 0u8)
}

/// What `sat_ConnApi`'s view `z` meets: `conn_inv`, and for each method one input and one result meeting its ensures
/// under its requires, the result's view meeting `conn_inv` (every ensures has `wf`). Each call may tick nothing, so
/// every cost clause holds with no work; the getters, `has_backlog` and `next_timeout` return their spec values;
/// `drop_empty` is witnessed on `zc`, `z` Closed.
pub open spec fn conn_sat(z: SpecConn, zc: SpecConn, tp: TransportParams, tp_peer: TransportParams) -> bool {
    &&& conn_inv(z)
    &&& conn_inv(zc)
    &&& plain_wf(sat_first(z.v_odcid_spec()))
    // `z` is not Open: it is no connection just accepted (`conn_sat_open_trace` has one), so `accept`'s refusal here.
    &&& conn_step_accept(sat_first(z.v_odcid_spec()), 0, 0, 0, sat_rand(), tp, None)
    // on_datagram: no packet on a path the connection does not have.
    &&& conn_step_on_datagram(z, z, 1, 0, Seq::empty(), None, 0, sat_rand())
    // on_more: a further pass with nothing in it.
    &&& conn_step_pass(z, z, 1, 0, Seq::empty(), None, 0, sat_rand(), false)
    &&& conn_step_poll_transmit(z, z, 0, None)
    &&& next_timeout_ok(z, z.lc.lc.deadline_spec())
    &&& conn_step_on_timeout(z, z, 0, sat_rand())
    &&& 0 >= v_crypto_read_len(z, PacketKind::Initial, 0)
    &&& conn_step_crypto_read(z, z, PacketKind::Initial, 0, Seq::empty(), Seq::empty())
    &&& conn_step_crypto_write(z, z, PacketKind::Initial, Seq::empty())
    &&& !(z.v_phase_spec() is Open)
    &&& conn_step_crypto_drop(z, z)
    &&& conn_step_free_teardown(z, z)
    &&& peer_tp_wf(tp_peer@)
    &&& conn_step_on_peer_params(z, z, tp_peer, None, 0)
    &&& conn_step_on_handshake_complete(z, z, Seq::empty(), 0, sat_rand())
    &&& conn_step_on_tls_alert(z, z, 0, 0)
    &&& conn_step_stream_write(z, z, 0, Seq::empty(), false, Err(()))
    &&& conn_step_stream_reset(z, z, 0, 0)
    &&& conn_step_stream_stop_sending(z, z, 0, 0)
    &&& conn_step_stream_release(z, z, 0)
    &&& conn_step_poll_stream_events(z, z, Seq::empty(), Seq::empty())
    &&& cid_poll_bound(z) >= 0
    &&& conn_step_poll_cid_updates(z, z, Seq::empty(), Seq::empty())
    &&& conn_step_on_reset_candidate(z, z, Seq::new(16, |_i: int| 0u8), 0)
    &&& conn_step_close(z, z, 0, false, Seq::empty(), 0)
    &&& conn_step_backlog_step(z, z)
    &&& conn_step_counted(z, z)
    &&& conn_step_discard_closed(z, z)
    &&& conn_droppable(zc)
}

/// `ConnApi`'s satisfiability witness (§7.3). An exec fn, because the view's components (`Lifecycle`, `Paths`,
/// `CryptoStream`, ...) are built by their own constructors, whose ensures are the only way to know their values; it is
/// never called; it is compiled only with `verus_keep_ghost` (Verus, and the shipped build, which dumps its MIR). Every constructor it
/// calls is total and terminating, so its ensures is reached: the view it returns exists. It holds no
/// `[T; 0]` local (scripts/ct-zarr.py reads the shipped dump).
#[cfg(verus_keep_ghost)]
pub fn sat_ConnApi() -> (r: (Ghost<SpecConn>, Ghost<SpecConn>, TransportParams, TransportParams))
    ensures
        conn_sat(r.0@, r.1@, r.2, r.3),
{
    let paths = Paths::new(0);
    let mut lc = Lifecycle::new();
    let reason: Vec<u8> = Vec::new();
    lc.enter_closing(0, 1, false, 0, reason.as_slice());
    let mut lc_closed = Lifecycle::new();
    lc_closed.close_silently();
    let idle = IdleTimer::new(0);
    let recv_i = RecvPns::new(PacketKind::Initial);
    let recv_h = RecvPns::new(PacketKind::Handshake);
    let recv_1 = RecvPns::new(PacketKind::OneRtt);
    let crx_i = CryptoStream::new();
    let crx_h = CryptoStream::new();
    let crx_1 = CryptoStream::new();
    let ctx_i = SendStream::new(wire::varint::VARINT_MAX);
    let ctx_h = SendStream::new(wire::varint::VARINT_MAX);
    let (local_cids, _t, _w) = LocalCids::new([0u8; 8], [0u8; 16].as_slice());
    proof {
        let x = sat_rand().subrange(0, 8);
        assert(local_cids.ever_spec()[0].0@ =~= x);
        assert(sat_rand().subrange(24 * 0int, 24 * 0int + 8) =~= x);
        assert(crate::cid::ever_has_cid(local_cids.ever_spec(), x));
        assert(crate::cid::draw_refused(local_cids, sat_rand(), 4));
    }
    let scid_v: Vec<u8> = Vec::new();
    let scid = scid_v.as_slice();
    let peer_cids = PeerCids::new(scid);
    let dcid = [0u8; 8];
    let ids = match from_first(PacketKind::Initial, &dcid, scid, [0u8; 8]) {
        Some(h) => h,
        None => vstd::pervasive::unreached(),
    };
    let tp = TransportParams {
        original_destination_connection_id: Some(Vec::new()),
        max_idle_timeout: 0,
        stateless_reset_token: Some([0u8; 16]),
        max_udp_payload_size: 1200,
        initial_max_data: 0,
        initial_max_stream_data_bidi_local: 0,
        initial_max_stream_data_bidi_remote: 0,
        initial_max_stream_data_uni: 0,
        initial_max_streams_bidi: 0,
        initial_max_streams_uni: 3,
        ack_delay_exponent: 3,
        max_ack_delay: 25,
        disable_active_migration: true,
        active_connection_id_limit: 2,
        initial_source_connection_id: Some(Vec::new()),
        retry_source_connection_id: Some(exact_copy(&dcid)),
    };
    let tp_peer = TransportParams {
        original_destination_connection_id: None,
        max_idle_timeout: 0,
        stateless_reset_token: None,
        max_udp_payload_size: 1200,
        initial_max_data: 0,
        initial_max_stream_data_bidi_local: 0,
        initial_max_stream_data_bidi_remote: 0,
        initial_max_stream_data_uni: 0,
        initial_max_streams_bidi: 0,
        initial_max_streams_uni: 3,
        ack_delay_exponent: 3,
        max_ack_delay: 25,
        disable_active_migration: true,
        active_connection_id_limit: 2,
        initial_source_connection_id: None,
        retry_source_connection_id: None,
    };
    let ghost z = SpecConn {
        now: 0,
        hs: SpecHs { hs_path: 0, ids, local_tp: tp, peer_tp: None, hs_done: HsDone::No, hs_dl: hs_deadline(0) },
        paths: SpecPaths { paths, chal_used: 0, spin: false },
        lc: SpecLifecycle { lc, idle },
        spaces: SpecSpaces {
            recv_i,
            recv_h,
            recv_1,
            sent_i: SpecPns { next_pn: 0, largest_acked: None },
            sent_h: SpecPns { next_pn: 0, largest_acked: None },
            sent_1: SpecPns { next_pn: 0, largest_acked: None },
        },
        live: SpecLive { live_i: true, live_h: true, complete: false },
        crypto: SpecCrypto { crx_i, crx_h, crx_1, ctx_i, ctx_h, tls_left: crate::send_stream::CRYPTO_SEND_CAP as nat },
        streams: SpecStreams { streams: None, dead: None, events: Seq::empty() },
        cids: SpecCids {
            local_cids,
            peer_cids,
            cid_updates: Seq::empty(),
            tokens_registered: Seq::empty(),
            issued_g: local_cids.issued(),
            add_mark: 1,
            od_add: Seq::empty(),
            routed_g: Set::empty(),
            dirty_g: 1,
        },
        out_log: Seq::empty(),
        rx_log: Seq::empty(),
        polled: Seq::empty(),
        tls_out: crate::api_spec::crypto_log::SpecTlsOut::none(local_cids.reset_key_spec()),
        rs: Some(rec_init(0)),
        ld: sat_ld0(),
        redraw_at: u64::MAX,
    };
    let ghost zc = SpecConn {
        lc: SpecLifecycle { lc: lc_closed, idle },
        live: SpecLive { live_i: false, live_h: false, complete: false },
        rs: Some(sat_gone(1, 1)),
        ld: sat_ldg(),
        ..z
    };
    proof {
        local_cids.lemma_wf();
        crx_i.lemma_wf();
        crx_h.lemma_wf();
        crx_1.lemma_wf();
        crate::ring::lemma_local_windows_ok(0, 0, 0, 0);
        assert(1u64 << 14 == 0x4000u64) by (bit_vector);
        assert(1u64 << 60 == 0x1000_0000_0000_0000u64) by (bit_vector);
        assert(local_tp_ok(tp@));
        assert(peer_tp_wf(tp_peer@));
        crate::api_spec::refusals::lemma_plain(recv_i);
        crate::api_spec::refusals::lemma_plain(recv_h);
        crate::api_spec::refusals::lemma_plain(recv_1);
        crate::api_spec::refusals::lemma_recs_plain(z);
        crate::rfc_given::lemma_floor_zero(peer_cids);
        lemma_sat_conn(z, zc, tp, tp_peer);
    }
    (Ghost(z), Ghost(zc), tp, tp_peer)
}


/// The ALPN `on_handshake_complete` accepts (RFC 9114 §3.1: `h3`), and one it refuses (`h2`).
pub open spec fn sat_h3() -> Seq<u8> {
    seq![0x68u8, 0x33u8]
}

pub open spec fn sat_h2() -> Seq<u8> {
    seq![0x68u8, 0x32u8]
}

/// The datagram `poll_transmit`'s witness sends: an Initial packet with a PING, padded to 1200 bytes (RFC 9000 §14.1).
pub open spec fn sat_ping() -> SpecOutDatagram {
    SpecOutDatagram {
        path: 0,
        packets: seq![
            SpecOutPacket {
                kind: PacketKind::Initial,
                dcid: Seq::empty(),
                scid: Seq::new(8, |_i: int| 0u8),
                pn: 0,
                pn_len: 4,
                frames: seq![SpecFrame::Ping],
                padding: 1161,
                spin: false,
            },
        ],
    }
}

/// SAT-OPEN: the views of `sat_ConnApi_open`'s trace, each the one before it after one `ConnApi` op:
/// - `zp`, the connection `accept` builds (Open, no parameters, no streams);
/// - `zq`, `on_peer_params` accepted the client's parameters, which install the stream table;
/// - `zd`, a datagram of 400 bytes that holds no packet for us, so 1200 may go (RFC 9000 §8.1);
/// - `zy`, `poll_transmit` sent one datagram, an Initial packet with a PING padded to 1200 bytes (`sat_ping`), which the
///   recovery holds in flight; `zx`, `zq` closed for a non-h3 ALPN;
/// - `zo`, `on_handshake_complete` with ALPN `h3` (complete, 1-RTT live): the Initial space is discarded, its record's
///   node left for the recovery pump;
/// - `zs`, a datagram `pkt` on path 0 whose STREAM frame opened peer stream 0;
/// - `zr`, stream 0 released; `ze`, its events polled; `zb`, one backlog step (the pump's record, the stream's
///   delivery if any); `zw`, an empty write on stream 0 (flushed); `zt`, stream 0 reset; `zu`, STOP_SENDING on it;
/// - from `zu`, the application's close `zc` and a TLS alert's close `za`.
pub struct SatOpen {
    pub zp: SpecConn,
    pub zq: SpecConn,
    pub zo: SpecConn,
    pub zd: SpecConn,
    pub zy: SpecConn,
    pub zx: SpecConn,
    pub zs: SpecConn,
    pub zr: SpecConn,
    pub ze: SpecConn,
    pub zb: SpecConn,
    pub zw: SpecConn,
    pub zt: SpecConn,
    pub zu: SpecConn,
    pub zc: SpecConn,
    pub za: SpecConn,
    pub tp: TransportParams,
    pub tp_peer: TransportParams,
    pub pkt: SpecPlain,
}

/// The trace's states are the ones each clause below needs (SAT-OPEN: an Open-state witness must not be vacuous
/// there): the steps before completion run Open and incomplete, the steps after it Open with the 1-RTT space live, the
/// closes reach Closing, stream 0 is an open peer stream not yet released before `stream_release` and released after,
/// and the recovery has a backlog for `backlog_step`.
#[verifier::opaque]
pub open spec fn conn_sat_open_evidence(w: SatOpen) -> bool {
    &&& w.zp.v_phase_spec() is Open && !w.zp.v_live(PacketKind::OneRtt) && !w.zp.v_peer_tp_known_spec()
    &&& w.zq.v_phase_spec() is Open && !w.zq.v_live(PacketKind::OneRtt) && w.zq.v_peer_tp_known_spec()
        && w.zq.v_streams_known_spec()
    &&& w.zo.v_phase_spec() is Open && w.zo.v_live(PacketKind::OneRtt)
    &&& w.zs.v_phase_spec() is Open && w.zs.v_live(PacketKind::OneRtt)
    &&& w.zr.v_phase_spec() is Open && w.ze.v_phase_spec() is Open && w.zb.v_phase_spec() is Open
    &&& w.zw.v_phase_spec() is Open && w.zt.v_phase_spec() is Open
    &&& w.zu.v_phase_spec() is Open && w.zu.v_live(PacketKind::OneRtt)
    &&& w.zx.v_phase_spec() is Closing && w.zc.v_phase_spec() is Closing && w.za.v_phase_spec() is Closing
    &&& w.zs.streams.streams matches Some(s) && s.rx_live(0) && !s.is_released(0)
    &&& w.zr.streams.streams matches Some(s) && s.is_released(0)
    &&& conn_has_backlog(w.ze) && v_rec_backlog(w.ze)
    // `is_droppable` (N3) returns false on an Open view: `conn_droppable` needs Closed.
    &&& !conn_droppable(w.ze)
}

/// Every view of the trace meets `conn_inv` (each op's ensures has `wf`).
#[verifier::opaque]
pub open spec fn conn_sat_open_inv(w: SatOpen) -> bool {
    &&& conn_inv(w.zp)
    &&& conn_inv(w.zq)
    &&& conn_inv(w.zo)
    &&& conn_inv(w.zd)
    &&& conn_inv(w.zy)
    &&& conn_inv(w.zx)
    &&& conn_inv(w.zs)
    &&& conn_inv(w.zr)
    &&& conn_inv(w.ze)
    &&& conn_inv(w.zb)
    &&& conn_inv(w.zw)
    &&& conn_inv(w.zt)
    &&& conn_inv(w.zu)
    &&& conn_inv(w.zc)
    &&& conn_inv(w.za)
}

/// The trace's steps, each under its op's requires: the ops that change an Open connection, on their Ok paths and
/// their closes.
#[verifier::opaque]
pub open spec fn conn_sat_open_trace(w: SatOpen) -> bool {
    &&& plain_wf(sat_first(w.zp.v_odcid_spec()))
    &&& conn_step_accept(sat_first(w.zp.v_odcid_spec()), 1200, 0, 0, sat_rand(), w.tp, Some(w.zp))
    &&& peer_tp_wf(w.tp_peer@)
    &&& conn_step_on_peer_params(w.zp, w.zq, w.tp_peer, None, 0)
    &&& conn_step_on_handshake_complete(w.zy, w.zo, sat_h3(), 0, sat_rand())
    &&& conn_step_on_handshake_complete(w.zq, w.zx, sat_h2(), 0, sat_rand())
    &&& plain_wf(w.pkt)
    &&& conn_step_on_datagram(w.zq, w.zd, 0, 400, Seq::empty(), None, 0, sat_rand())
    &&& conn_step_poll_transmit(w.zd, w.zy, 0, Some(sat_ping()))
    // Nothing more goes until the client sends again (RFC 9000 §8.1).
    &&& conn_step_poll_transmit(w.zo, w.zo, 0, None)
    &&& conn_step_on_datagram(w.zo, w.zs, 0, 1200, seq![w.pkt], None, 0, sat_rand())
    &&& conn_step_stream_release(w.zs, w.zr, 0)
    &&& conn_step_poll_stream_events(w.zr, w.ze, Seq::empty(), w.zr.v_events_spec())
    &&& conn_step_backlog_step(w.ze, w.zb)
    // no record left: the step changes nothing
    &&& conn_step_counted(SpecConn { rs: None, ..w.zu }, SpecConn { rs: None, ..w.zu })
    &&& conn_step_stream_write(w.zb, w.zw, 0, Seq::empty(), false, Ok(0))
    &&& conn_step_stream_reset(w.zw, w.zt, 0, 0)
    &&& conn_step_stream_stop_sending(w.zt, w.zu, 0, 0)
    &&& conn_step_close(w.zu, w.zc, 0x100, true, Seq::empty(), 0)
    &&& conn_step_on_tls_alert(w.zu, w.za, 0x28, 0)
}

/// The ops whose witness at an Open, complete connection `z` leaves it as it is, under their requires.
#[verifier::opaque]
pub open spec fn conn_sat_open_at(z: SpecConn, tp_peer: TransportParams) -> bool {
    &&& conn_step_on_datagram(z, z, 1, 0, Seq::empty(), None, 0, sat_rand())
    &&& conn_step_pass(z, z, 1, 0, Seq::empty(), None, 0, sat_rand(), false)
    // The ACK owed for the datagram's packet, if one fits (`sat_ConnApi_open`).
    &&& next_timeout_ok(z, z.v_ack_term(PacketKind::OneRtt))
    &&& conn_step_on_timeout(z, z, 0, sat_rand())
    &&& 0 >= v_crypto_read_len(z, PacketKind::Initial, 0)
    &&& conn_step_crypto_read(z, z, PacketKind::Initial, 0, Seq::empty(), Seq::empty())
    &&& conn_step_crypto_write(z, z, PacketKind::Initial, Seq::empty())
    &&& conn_step_on_peer_params(z, z, tp_peer, None, 0)
    &&& conn_step_on_handshake_complete(z, z, sat_h3(), 0, sat_rand())
    &&& conn_step_poll_cid_updates(z, z, Seq::empty(), Seq::empty())
    &&& conn_step_on_reset_candidate(z, z, Seq::new(16, |_i: int| 0u8), 0)
    &&& conn_step_discard_closed(z, z)
}

/// What `sat_ConnApi_open`'s trace meets: every `ConnApi` op's relation from an Open state (SAT-OPEN; `conn_sat` has
/// them at a Closing one, where every Open-state clause is vacuous). Exempt: `crypto_drop` (its requires excludes
/// Open) and `drop_empty` (its requires, `conn_droppable`, is Closed); `conn_sat` witnesses both. The getters,
/// `has_backlog` and `next_timeout` return their spec values, and each call may tick nothing, as in `conn_sat`.
pub open spec fn conn_sat_open(w: SatOpen) -> bool {
    &&& conn_sat_open_evidence(w)
    &&& conn_sat_open_inv(w)
    &&& conn_sat_open_trace(w)
    // `zu` with no redraw armed: the ops that leave a view as it is, `on_timeout` among them, take one with nothing due.
    &&& conn_sat_open_at(SpecConn { redraw_at: u64::MAX, ..w.zu }, w.tp_peer)
}

/// `sat_ConnApi_open`'s stream ops (split from it for the rlimit): the streams `on_peer_params` installs from `tp` and
/// `tp_peer`, then the trace's STREAM frame, release, poll, delivery, flush, reset and STOP_SENDING.
#[cfg(verus_keep_ghost)]
fn sat_open_streams_run(tp: &TransportParams, tp_peer: &TransportParams) -> (r: Ghost<SatOpenParts>)
    requires
        local_tp_ok(tp@),
        peer_tp_wf(tp_peer@),
        tp.initial_max_data == 1024,
        tp.initial_max_stream_data_bidi_local == 0,
        tp.initial_max_stream_data_bidi_remote == 1024,
        tp.initial_max_stream_data_uni == 0,
        tp.initial_max_streams_bidi == 1,
        tp.initial_max_streams_uni == 3,
        tp_peer.initial_max_data == 0,
        tp_peer.initial_max_stream_data_bidi_local == 0,
        tp_peer.initial_max_stream_data_bidi_remote == 0,
        tp_peer.initial_max_stream_data_uni == 0,
        tp_peer.initial_max_streams_bidi == 0,
        tp_peer.initial_max_streams_uni == 3,
    ensures
        sat_open_streams_of(*tp, r@),
        crate::streams::grants_from(r@.s0.grants_spec(), tp_peer@),
{
    proof {
        crate::handshake::lemma_local_tp_streams(tp@);
    }
    // The streams `on_peer_params` installs, then the trace's stream ops.
    let mut s = Streams::new(tp, tp_peer);
    let ghost s0 = s;
    proof {
        crate::rfc_close::lemma_tied_new(tp@, s0);
    }
    let mut data: Vec<u8> = Vec::new();
    data.push(7u8);
    proof {
        assert(data@ =~= seq![7u8]);
    }
    let f = Frame::Stream { stream_id: 0, offset: 0, data, fin: false };
    let mut ev: Vec<StreamEvent> = Vec::new();
    let ghost ev0 = ev@;
    let (fr, Ghost(_cf)) = s.on_frame(&f, &mut ev);
    let ghost s1 = s;
    proof {
        crate::streams::lemma_wf_tops(s0);
        crate::streams::lemma_wf_recv(s0);
        assert(ev0 =~= Seq::<StreamEvent>::empty());
        lemma_sat_open_frame(s0, s1, f@, ev0, ev@, fr);
    }
    s.release(0);
    let ghost s2 = s;
    // H34F-R15: the events polled, their credit returned.
    s.on_polled_all(&ev);
    let ghost se = s;
    let mut evb: Vec<StreamEvent> = Vec::new();
    let ghost evb0 = evb@;
    if s.stream_backlog() {
        let Ghost(_cd) = s.deliver_some(crate::conn::B_PUMP, &mut evb);
    } else {
        proof {
            assert(ev_pushed(evb0, evb@) =~= Seq::<crate::recv_stream::SpecStreamEvent>::empty());
            assert(crate::recv_stream::event_views(evb0) + ev_pushed(evb0, evb@) =~= crate::recv_stream::event_views(
                evb@,
            ));
            crate::streams::lemma_peer_step_refl(s, ev_pushed(evb0, evb@));
            crate::streams::lemma_ev_load_none(evb0);
            crate::streams::lemma_hist_refl(s, ISet::empty());
            crate::streams::lemma_turn_idle(s);
        }
    }
    let ghost s3 = s;
    s.flush(0);
    let ghost s4 = s;
    s.reset(0, 0);
    let ghost s5 = s;
    s.stop_sending(0, 0);
    let ghost s6 = s;
    proof {
        lemma_sat_ev_caps(s0, s1, s2, se, s3, ev0, ev@, evb0, evb@);
    }
    let ghost p = SatOpenParts { s0, s1, s2, se, s3, s4, s5, s6, ev1: ev@, evb: evb@ };
    Ghost(p)
}

/// The bytes of the Open witness's path: 400 received, 1200 sent, 1200 received.
proof fn lemma_sat_budget()
    ensures
        ({
            let t1 = seq![crate::amp::AmpEv::Recv(400)];
            let t2 = seq![crate::amp::AmpEv::Recv(400), crate::amp::AmpEv::Sent(1200)];
            let t3 = seq![crate::amp::AmpEv::Recv(400), crate::amp::AmpEv::Sent(1200), crate::amp::AmpEv::Recv(1200)];
            &&& crate::amp::recv_sum(t1) == 400 && crate::amp::sent_sum(t1) == 0 && !crate::amp::validated_in(t1)
            &&& crate::amp::recv_sum(t2) == 400 && crate::amp::sent_sum(t2) == 1200 && !crate::amp::validated_in(t2)
            &&& crate::amp::recv_sum(t3) == 1600 && crate::amp::sent_sum(t3) == 1200 && !crate::amp::validated_in(t3)
        }),
{
    let t1 = seq![crate::amp::AmpEv::Recv(400)];
    let t2 = seq![crate::amp::AmpEv::Recv(400), crate::amp::AmpEv::Sent(1200)];
    let t3 = seq![crate::amp::AmpEv::Recv(400), crate::amp::AmpEv::Sent(1200), crate::amp::AmpEv::Recv(1200)];
    assert(t1.drop_last() =~= Seq::<crate::amp::AmpEv>::empty());
    assert(t2.drop_last() =~= t1);
    assert(t3.drop_last() =~= t2);
    reveal_with_fuel(crate::amp::recv_sum, 2);
    reveal_with_fuel(crate::amp::sent_sum, 2);
    reveal_with_fuel(crate::amp::validated_in, 2);
    assert(t1.last() == crate::amp::AmpEv::Recv(400));
    assert(!crate::amp::validated_in(t1));
    assert(!crate::amp::validated_in(t2));
    assert(t2.last() is Sent && t3.last() == crate::amp::AmpEv::Recv(1200));
    assert(crate::amp::recv_sum(t1) == 400 && crate::amp::sent_sum(t1) == 0);
    assert(crate::amp::recv_sum(t2) == 400 && crate::amp::sent_sum(t2) == 1200);
    assert(crate::amp::recv_sum(t3) == 1600 && crate::amp::sent_sum(t3) == 1200);
}

/// What `sat_open_lcs` says of one of the closing states of `sat_ConnApi_open`.
#[cfg(verus_keep_ghost)]
spec fn sat_closing(l: Lifecycle, app: bool, code: u64) -> bool {
    &&& sat_unsent(l) && l.phase_spec() is Closing && l.deadline_spec() == Some(3_072_000u64)
    &&& l.close_spec() == Some((app, code, Seq::<u8>::empty()))
}

/// The three closing states of `sat_ConnApi_open`, each for three PTOs of 1,024,000: a fn of its own for the rlimit.
#[cfg(verus_keep_ghost)]
fn sat_open_closing() -> (r: (Lifecycle, Lifecycle, Lifecycle))
    ensures
        sat_closing(r.0, false, 0x178),
        sat_closing(r.1, true, 0x100),
        sat_closing(r.2, false, 0x128),
{
    let reason: Vec<u8> = Vec::new();
    proof {
        assert(reason@.take(0) =~= Seq::<u8>::empty());
    }
    let mut lx = Lifecycle::new();
    lx.enter_closing(0, 1_024_000, false, 0x178, reason.as_slice());
    let mut lcl = Lifecycle::new();
    lcl.enter_closing(0, 1_024_000, true, 0x100, reason.as_slice());
    let mut la = Lifecycle::new();
    la.enter_closing(0, 1_024_000, false, 0x128, reason.as_slice());
    (lx, lcl, la)
}

/// `ConnApi`'s Open witness (SAT-OPEN; §7.3, as `sat_ConnApi`): the trace `SatOpen` names, built by the components'
/// own constructors and ops, whose ensures are the only way to know their values. Never called; compiled only with
/// `verus_keep_ghost`. Every call in it is total and terminating, so its ensures is reached. It holds no `[T; 0]`
/// local (scripts/ct-zarr.py).
// Its own prover: in the module's shared context the generated views put it over the limit.
#[cfg(verus_keep_ghost)]
#[verifier::spinoff_prover]
pub fn sat_ConnApi_open(Tracked(bud): Tracked<&mut byteq::budget::Budget>) -> (r: Ghost<SatOpen>)
    requires
        old(bud).n() >= crate::ack_track::c_rp_add(),
    ensures
        conn_sat_open(r@),
{
    let mut paths = Paths::new(0);
    let ghost pa = paths;
    proof {
        assert(paths.ids()[0] == 0u64);
        lemma_sat_budget();
    }
    paths.on_recv(0, 400);
    proof {
        assert(paths.path(0).amp_trace =~= seq![crate::amp::AmpEv::Recv(400)]);
        Paths::lemma_budget_open(&paths, 0);
    }
    let ghost pd = paths;
    paths.on_sent(0, 1200);
    proof {
        assert(paths.path(0).amp_trace =~= seq![crate::amp::AmpEv::Recv(400), crate::amp::AmpEv::Sent(1200)]);
        assert(paths.ids()[0] == 0u64);
    }
    let spent = paths.budget(0);
    assert(spent == 0);
    let ghost py = paths;
    paths.on_recv(0, 1200);
    proof {
        assert(paths.path(0).amp_trace =~= seq![crate::amp::AmpEv::Recv(400), crate::amp::AmpEv::Sent(1200), crate::amp::AmpEv::Recv(1200)]);
        Paths::lemma_budget_open(&paths, 0);
    }
    let lc = Lifecycle::new();
    let (lx, lcl, la) = sat_open_closing();
    let idle = IdleTimer::new(0);
    let recv_i = RecvPns::new(PacketKind::Initial);
    let recv_h = RecvPns::new(PacketKind::Handshake);
    let recv_1 = RecvPns::new(PacketKind::OneRtt);
    let crx_i = CryptoStream::new();
    let crx_h = CryptoStream::new();
    let crx_1 = CryptoStream::new();
    let ctx_i = SendStream::new(wire::varint::VARINT_MAX);
    let ctx_h = SendStream::new(wire::varint::VARINT_MAX);
    let (local_cids, _t, _w) = LocalCids::new([0u8; 8], [0u8; 16].as_slice());
    proof {
        let x = sat_rand().subrange(0, 8);
        assert(local_cids.ever_spec()[0].0@ =~= x);
        assert(sat_rand().subrange(24 * 0int, 24 * 0int + 8) =~= x);
        assert(crate::cid::ever_has_cid(local_cids.ever_spec(), x));
        assert(crate::cid::draw_refused(local_cids, sat_rand(), 4));
    }
    let scid_v: Vec<u8> = Vec::new();
    let scid = scid_v.as_slice();
    let peer_cids = PeerCids::new(scid);
    let dcid = [0u8; 8];
    let ids = match from_first(PacketKind::Initial, &dcid, scid, [0u8; 8]) {
        Some(h) => h,
        None => vstd::pervasive::unreached(),
    };
    let tp = TransportParams {
        original_destination_connection_id: Some(Vec::new()),
        max_idle_timeout: 0,
        stateless_reset_token: Some([0u8; 16]),
        max_udp_payload_size: 1200,
        initial_max_data: 1024,
        initial_max_stream_data_bidi_local: 0,
        initial_max_stream_data_bidi_remote: 1024,
        initial_max_stream_data_uni: 0,
        initial_max_streams_bidi: 1,
        initial_max_streams_uni: 3,
        ack_delay_exponent: 3,
        max_ack_delay: 25,
        disable_active_migration: true,
        active_connection_id_limit: 2,
        initial_source_connection_id: Some(exact_copy(&dcid)),
        retry_source_connection_id: Some(exact_copy(&dcid)),
    };
    let tp_peer = TransportParams {
        original_destination_connection_id: None,
        max_idle_timeout: 0,
        stateless_reset_token: None,
        max_udp_payload_size: 1200,
        initial_max_data: 0,
        initial_max_stream_data_bidi_local: 0,
        initial_max_stream_data_bidi_remote: 0,
        initial_max_stream_data_uni: 0,
        initial_max_streams_bidi: 0,
        initial_max_streams_uni: 3,
        ack_delay_exponent: 3,
        max_ack_delay: 25,
        disable_active_migration: true,
        active_connection_id_limit: 2,
        initial_source_connection_id: Some(Vec::new()),
        retry_source_connection_id: None,
    };
    proof {
        crate::ring::lemma_local_windows_ok(1024, 0, 1024, 0);
        assert(1u64 << 14 == 0x4000u64) by (bit_vector);
        assert(1u64 << 60 == 0x1000_0000_0000_0000u64) by (bit_vector);
        assert(local_tp_ok(tp@));
        crate::handshake::lemma_local_tp_streams(tp@);
        assert(peer_tp_wf(tp_peer@));
    }
    let Ghost(p) = sat_open_streams_run(&tp, &tp_peer);
    let ghost (s0, s1, s2, se, s3, s4, s5, s6, ev1, evb) = (p.s0, p.s1, p.s2, p.se, p.s3, p.s4, p.s5, p.s6, p.ev1, p.evb);
    let ghost zp = SpecConn {
        now: 0,
        hs: SpecHs { hs_path: 0, ids, local_tp: tp, peer_tp: None, hs_done: HsDone::No, hs_dl: hs_deadline(0) },
        paths: SpecPaths { paths: pa, chal_used: 0, spin: false },
        lc: SpecLifecycle { lc, idle },
        spaces: SpecSpaces {
            recv_i,
            recv_h,
            recv_1,
            sent_i: SpecPns { next_pn: 0, largest_acked: None },
            sent_h: SpecPns { next_pn: 0, largest_acked: None },
            sent_1: SpecPns { next_pn: 0, largest_acked: None },
        },
        live: SpecLive { live_i: true, live_h: true, complete: false },
        crypto: SpecCrypto { crx_i, crx_h, crx_1, ctx_i, ctx_h, tls_left: crate::send_stream::CRYPTO_SEND_CAP as nat },
        streams: SpecStreams { streams: None, dead: None, events: Seq::empty() },
        cids: SpecCids {
            local_cids,
            peer_cids,
            cid_updates: Seq::empty(),
            tokens_registered: Seq::empty(),
            issued_g: local_cids.issued(),
            add_mark: 1,
            od_add: Seq::empty(),
            routed_g: Set::empty(),
            dirty_g: 1,
        },
        out_log: Seq::empty(),
        rx_log: Seq::empty(),
        polled: Seq::empty(),
        tls_out: crate::api_spec::crypto_log::SpecTlsOut::none(local_cids.reset_key_spec()),
        rs: Some(rec_init(0)),
        ld: sat_ld0(),
        redraw_at: u64::MAX,
    };
    let ghost zq = SpecConn {
        hs: SpecHs { peer_tp: Some(tp_peer), ..zp.hs },
        streams: SpecStreams { streams: Some(s0), ..zp.streams },
        ..zp
    };
    let ghost zx = SpecConn { lc: SpecLifecycle { lc: lx, ..zq.lc }, redraw_at: zq.now, ..zq };
    let ghost zd = SpecConn { paths: SpecPaths { paths: pd, ..zq.paths }, ..zq };
    let ghost zy = SpecConn {
        paths: SpecPaths { paths: py, ..zq.paths },
        spaces: SpecSpaces { sent_i: SpecPns { next_pn: 1, largest_acked: None }, ..zq.spaces },
        rs: Some(sat_v1()),
        ld: sat_ld1(),
        out_log: seq![sat_ping()],
        lc: SpecLifecycle { idle: IdleTimer { last: zq.now, eliciting_since_rx: true }, ..zq.lc },
        ..zq
    };
    let ghost zo = SpecConn {
        live: SpecLive { live_i: false, live_h: false, complete: true },
        hs: SpecHs { hs_done: HsDone::Pending, ..zy.hs },
        rs: Some(sat_d2()),
        ld: sat_ld2(),
        redraw_at: zy.now,
        ..zy
    };
    let ghost pkt = SpecPlain {
        kind: PacketKind::OneRtt,
        dcid: Seq::new(8, |_i: int| 0u8),
        scid: Seq::empty(),
        token: Seq::empty(),
        pn: 0,
        frames: seq![sat_frame()],
    };
    // The datagram's packet is taken: its number recorded, its frame the stream's, a new burst allowance.
    let mut rx1 = RecvPns::new(PacketKind::OneRtt);
    proof {
        rx1.lemma_wf();
        recv_1.lemma_wf();
    }
    // A STREAM frame elicits an ACK (RFC 9000 §13.2): the packet is owed one.
    rx1.on_packet_b(0, true, 0, Tracked(bud));
    let ghost zs = SpecConn {
        paths: SpecPaths { paths, ..zo.paths },
        spaces: SpecSpaces { recv_1: rx1, ..zo.spaces },
        ld: sat_ldb(),
        lc: SpecLifecycle { idle: IdleTimer { last: zo.now, eliciting_since_rx: false }, ..zo.lc },
        streams: SpecStreams { streams: Some(s1), dead: None, events: ev1 },
        rx_log: zo.rx_log.push(crate::api_spec::conn_view::RxPkt { path: 0, now: 0, sent: zo.out_log.len(), p: pkt }),
        redraw_at: zo.now,
        ..zo
    };
    let ghost zr = SpecConn { streams: SpecStreams { streams: Some(s2), ..zs.streams }, ..zs };
    let ghost ze = SpecConn { streams: SpecStreams { streams: Some(se), events: Seq::empty(), ..zr.streams }, ..zr };
    let ghost zb = SpecConn {
        streams: SpecStreams { streams: Some(s3), events: evb, ..ze.streams },
        rs: Some(sat_d3()),
        ld: sat_ld3(),
        ..ze
    };
    let ghost zw = SpecConn { streams: SpecStreams { streams: Some(s4), ..zb.streams }, ..zb };
    let ghost zt = SpecConn { streams: SpecStreams { streams: Some(s5), ..zw.streams }, ..zw };
    let ghost zu = SpecConn { streams: SpecStreams { streams: Some(s6), ..zt.streams }, ..zt };
    let ghost zc = SpecConn { lc: SpecLifecycle { lc: lcl, ..zu.lc }, ..zu };
    let ghost za = SpecConn { lc: SpecLifecycle { lc: la, ..zu.lc }, ..zu };
    let ghost w = SatOpen { zp, zq, zo, zd, zy, zx, zs, zr, ze, zb, zw, zt, zu, zc, za, tp, tp_peer, pkt };
    proof {
        local_cids.lemma_wf();
        crx_i.lemma_wf();
        crx_h.lemma_wf();
        crx_1.lemma_wf();
        crate::api::recovery::sat_RecoveryApi();
        assert(local_cids.active_spec()[0].1@ =~= pkt.dcid);
        rx1.lemma_wf();
        assert(rx1.noted(recv_1, 0, 0, true)) by {
            reveal(crate::ack_track::RecvPns::noted);
        }
        assert(sat_owed(rx1)) by {
            reveal(crate::ack_track::RecvPns::noted);
            reveal(sat_owed);
        }
        crate::api_spec::refusals::lemma_plain(recv_i);
        crate::api_spec::refusals::lemma_plain(recv_h);
        crate::api_spec::refusals::lemma_plain(recv_1);
        crate::api_spec::refusals::lemma_plain(rx1);
        crate::api_spec::refusals::lemma_recs_plain(zp);
        assert(crate::rfc_conn::conn_cids_fresh(zp)) by {
            assert(tp@.initial_source_connection_id->0 =~= local_cids.issued()[0]);
        }
        assert(crate::rfc_conn::levels_fresh(crate::conn::rxq_of(zp)));
        assert(pkt.dcid =~= zo.hs.ids@.odcid);
        assert(local_cids.issued()[0] =~= pkt.dcid);
        assert(local_cids.issued()[0] =~= sat_ping().packets[0].scid);
        assert(tp@.initial_source_connection_id->0 =~= local_cids.issued()[0]);
        assert(sat_open_zp(w));
        assert(sat_open_views(w, p));
        assert(sat_open_streams(w, p));
        crate::api_spec::ld_run::lemma_sat_ld();
        assert(sat_open_lcs(w));
        assert(sat_open_base(w, p));
        lemma_sat_open(w, p);
    }
    Ghost(w)
}

} // verus!
