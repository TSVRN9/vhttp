//! `H3ServerApi` (SC-1b, design §7.1, §9.6, controller's call): the frozen contract of the h3-over-QUIC glue, today's
//! `quic::h3_server::H3Server`, to be implemented generically as `H3ServerG<C: ConnApi, H: H3Api>` (fills H3-4, H3-6,
//! QT-7). It is stated over the view `SpecH3Server` (api_spec/h3s_view.rs). Each method ensures its step relation:
//! - the glue's own (`h3s_step_*`, api_spec/h3s_compose.rs): `on_datagram`, `pump`, `transmit`, `on_timeout`,
//!   `send_response`, `shutdown`, and the pipeline's `receive`/`refeed`;
//! - for the connection calls the TLS glue makes (`QuicServerApi` reaches the connection only through this trait),
//!   the connection's step (`conn_step_*`, api_spec/conn_step.rs) with `h3s_conn_only`: nothing but the connection
//!   moves.
//!
//! `one_response` is `h3s_step_send_response`'s (an accepted response is exactly one `StreamWrite` of it), and its
//! refusal carries the acceptance clause `allowed_h3s_send_err` (rule 5); the
//! `pending` capacity is a `wf` clause (`lemma_wf`). Named fills, not stated here (S19's split; each a strengthening
//! §7.5 allows): P6's close triple at `pump` (`close_spec == Some((true, code, []))`; `SpecH3` records no code), and
//! 9b4 D12's `B_PUMP` bound on what `flush` moves per call (no view field counts flushed bytes; the cost bounds below
//! carry `B_PUMP`).
//!
//! The satisfiability witnesses (§7.3) are relative to the connection's: each `sat_h3s_*` takes as premises the
//! `conn_step_*` instances (and the reflexivity of `keeps_later`/`crypto_kept`, closed in conn_vocab.rs) that
//! `ConnApi`'s witness (Task 20) supplies, and builds the glue's views on top.
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::*;
use vstd::prelude::*;

use crate::aead::KeyPair;
use crate::api_spec::conn_step::*;
use crate::api_spec::conn_record::*;
#[cfg(verus_keep_ghost)]
use crate::api::cost::x_free_closed;
use crate::api_spec::conn_view::SpecConn;
#[allow(unused_imports)]
use crate::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::trans::{lemma_keeps_later_crypto_kept, lemma_keeps_later_live_drained, lemma_keeps_later_refl, v_crypto_room};
use crate::api_spec::h3s_compose::*;
use crate::api_spec::h3s_ensures::*;
use crate::api_spec::h3s_view::{SpecH3Server, SpecPending};
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_view::h3s_pending_bytes;
use crate::codes::MAX_CID_LEN;
use crate::conn::{B_PUMP, RAND_LEN};
#[allow(unused_imports)]
use crate::conn::*;
use crate::datagram::{OutDatagram, PathId, PlainPacket, SpecOutDatagram, SpecPlain, MAX_DATAGRAM};
use crate::h3s_event::AppEvent;
use crate::lifecycle::Phase;
use crate::payload::PacketKind;
use crate::recv_stream::SpecStreamEvent;
use crate::route::CidUpdate;
use crate::streams::MAX_LOCAL_STREAMS;
use crate::tp::TransportParams;
use byteq::budget::Budget;
use byteq::capvec::{CapVec, SlotType};
use h3::api_spec::h3_view::SpecH3;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use h3::req_head::rfc_request_head;
use h3::codes::H3_GENERAL_PROTOCOL_ERROR;
use h3::limits::MIN_PEER_UNI_STREAMS;
use h3::message::{Response, SpecResponse};
#[cfg(verus_keep_ghost)]
use h3::message::SpecRequest;
use h3::head::SecRequest;
use h3::uni::SeenUni;
use wire::varint::VARINT_MAX;
// Spec fns: erased from a plain (non-Verus) build, so imported only where ghost code is kept.
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_api::next_timeout_ok;
#[cfg(verus_keep_ghost)]
use crate::api::conn::{conn_droppable, conn_has_backlog, conn_inv, conn_step_crypto_drop};
#[cfg(verus_keep_ghost)]
use h3::api::{h3_ctrl_ok, h3_droppable, h3_load_ok, h3_step_drain};
#[cfg(verus_keep_ghost)]
use crate::api_spec::pipe_step::accept_datagram_step;
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_rr::{pq_call, pq_has};
#[cfg(verus_keep_ghost)]
use crate::h3s_rxall::{h3s_rx_ok, rx_left};
#[cfg(verus_keep_ghost)]
use crate::h3s_tx::{tx_done, tx_match};
#[cfg(verus_keep_ghost)]
use crate::crypto_count::plains_load;
#[cfg(verus_keep_ghost)]
use crate::datagram::plain_wf;
#[cfg(verus_keep_ghost)]
use crate::protect::plains_view;
#[cfg(verus_keep_ghost)]
use crate::recv_stream::event_views;
// H34F-R14: moved beside `ev_pushed` (conn's `on_datagram` bounds its events by it); re-exported for the glue.
#[cfg(verus_keep_ghost)]
pub use crate::streams::h3s_events_load;
#[cfg(verus_keep_ghost)]
use crate::tp::peer_tp_wf;
#[cfg(verus_keep_ghost)]
use h3::api::{allowed_h3_body_err, allowed_h3_response_err, cost_log2, h3_fresh};
#[cfg(verus_keep_ghost)]
use h3::conn::{fields_size, resp_fields};

verus! {

/// `send_response`'s and `send_body`'s refusals (CUTOVER: moved here from the deleted `quic::h3_server`).
#[cfg_attr(feature = "test-support", derive(Clone, Copy, Debug, PartialEq, Eq))]
pub enum SendError {
    /// Earlier output is still waiting for send-buffer room; h3 was not called.
    Busy,
    /// h3 refused the response (a stream it can't answer, or an invalid response).
    Rejected,
}

/// N6: one pump hands the application at most `7 * EV_CAP` events: it allocates exactly that many slots
/// (`h3s_drive::pump_core`, `CapVec::new(7 * m)` with `m <= EV_CAP` held stream events, each yielding at most 7).
pub open spec fn h3s_pump_ev_cap() -> nat {
    7 * crate::streams::EV_CAP as nat
}

// `CapVec<AppEvent>`'s `SlotType` is `h3s_event`'s; `CapVec<CidUpdate>`'s is `api::conn`'s.

/// 9b4 D12 / 9b3 N3: the response queue's capacity, a `wf` clause. One entry per stream (ruling H34-R3, keyed by id on
/// `byteq::avl`, served round-robin from a cursor, O(log n) per step): at most one per bidirectional stream the peer
/// may open (`MAX_LOCAL_STREAMS`, entries within the streams the transport still holds, H34-R1) plus our control
/// stream's (`MAX_LOCAL_STREAMS + 1`), with headroom. Removal is by stream id (H34-R2). Our control stream's entry holds its preamble and at most two GOAWAY frames
/// (H34-R4: at most two `shutdown` calls reach h3, RFC 9114 §5.2's two-phase GOAWAY; later calls are no-ops on h3).
pub const H3S_PENDING_CAP: u64 = MAX_LOCAL_STREAMS + 4;

/// The most the glue's pending queue holds, in bytes (ruling CIFH-R2):
/// what `h3_server_compose::lemma_h3s_mem_parts` charges to the glue's queue, whatever response size the
/// application brings. `send_response` takes a response of at most `H3S_PIECE_CAP` and `send_body` at most
/// `H3S_BODY_CHUNK` bytes a call; the rest of this is h3's own small answers and control-stream writes.
pub const H3S_PENDING_BYTES: u64 = 0xF_C580;

/// The most a response (its encoded head and first piece) the glue accepts at once may be; the 0xCB00 bytes above it are for our own small answers.
pub const H3S_PIECE_CAP: u64 = 0xF_0000;

/// The most body bytes one `send_body` call takes (quiche's `send_body` and quinn's `write` return how many bytes
/// they took).
pub const H3S_BODY_CHUNK: u64 = 0x1_0000;

/// What callers may use of `wf`: the pending queue within its capacity, in entries and in bytes.
pub open spec fn h3s_inv(v: SpecH3Server) -> bool {
    &&& h3s_core(v)
    // What a call left queued waits for a reason: the client's credit, or an event not yet fed.
    &&& crate::api_spec::h3s_view::pend_live(v.conn, v.pending)
}

/// The part of `h3s_inv` that holds inside a call too.
pub open spec fn h3s_core(v: SpecH3Server) -> bool {
    &&& v.pending.len() <= H3S_PENDING_CAP
    &&& h3s_pending_bytes(v.pending) <= H3S_PENDING_BYTES
    &&& h3s_held_ok(v)
    &&& h3s_asked(v)
}

/// While h3 is open, a request held for the application is the one its stream's bytes carry (RFC 9114 §4.1), on a
/// stream nothing was written on yet.
#[verifier::opaque]
pub open spec fn h3s_asked(v: SpecH3Server) -> bool {
    forall|id: u64| #[trigger] v.held.contains_key(id) && !v.h3.v_closed() ==> h3s_answers(v, id)
}

/// An accepted response's request is the one its stream's bytes carry (`h3s_asked`).
pub proof fn lemma_h3s_answers(v: SpecH3Server, id: u64)
    requires
        h3s_asked(v),
        h3s_held_ok(v),
        !v.h3.v_closed(),
        v.h3.v_req_answerable(id),
    ensures
        h3s_answers(v, id),
{
    reveal(h3s_asked);
    reveal(h3s_held_at);
    assert(v.held.contains_key(id));
}

/// C34 (ruling COORD-R6): every request h3 lets the application answer (h3 open) has its head held for
/// `next_request`; and a held head is of a request h3 still lets it answer, unless h3 has closed (so h3's own request
/// count bounds the held heads). There is no third state: a request the application answered is one h3 no longer lets
/// it answer (its response head went out, or `send_response` refused it and the glue cancelled it, RFC 9114 §4.1.1),
/// so no request is ever owed a response nobody will send (ruling REJ-R1). `ex`: the stream whose h3 call the
/// glue is still applying (`pump` between h3's call and its outputs).
#[verifier::opaque]
pub open spec fn h3s_held_at(h: SpecH3, held: Map<u64, SpecRequest>, ex: Option<u64>) -> bool {
    &&& forall|id: u64|
        #[trigger] h.v_req_answerable(id) && !h.v_closed() && ex != Some(id) ==> held.contains_key(id)
    &&& forall|id: u64| #[trigger] held.contains_key(id) ==> h.v_req_answerable(id) || h.v_closed()
    // The request the application is given is the one its stream's bytes carry (RFC 9114 §4.1).
    &&& forall|id: u64| #[trigger] held.contains_key(id) && !h.v_closed() ==> rfc_request_head(h.v_req_hist(id).0) == Some(
        held[id],
    )
}

/// What holds of the glue between calls, for whoever carries it over a run: no request is lost between h3 and the
/// application (C34, `h3s_held_at` with no call in progress), every byte h3 emitted is written or still queued
/// (`h3s_bytes_ok`), h3 read each stream's bytes in order (`h3s_rx_ok`) and heard those (`h3s_heard_ok`), h3 is closed only under a connection that is
/// closing (`h3s_shut_ok`), and our control stream has RFC 9114's form (`h3_ctrl_ok`), with at most two GOAWAY frames,
/// each naming a request past the ones h3 answers (`h3s_tops::tops_ok`); before it starts, h3 has taken and said nothing. A stream's
/// RESET_STREAM is the last the connection sent of it (`h3s_resets::resets_ok`).
pub open spec fn h3s_held_ok(v: SpecH3Server) -> bool {
    &&& h3s_held_at(v.h3, v.held, None)
    &&& h3s_bytes_ok(v)
    &&& h3s_rx_ok(v)
    &&& crate::h3s_heard::h3s_heard_ok(v)
    // The connection still holds every stream whose request waits for the application.
    &&& crate::h3s_once::h3s_roomed(v)
    &&& h3s_shut_ok(v)
    &&& h3_ctrl_ok(v.h3)
    &&& v.h3.v_goaways().len() <= 2
    &&& crate::h3s_tops::tops_ok(v.h3, v.emitted, v.heard)
    // No request stream is left silent: h3 still owes it an answer, or our sending part of it was reset.
    &&& crate::h3s_quits::h3s_quits_ok(v)
    // RFC 9000 §4.6: a request stream read to its end, with no more to write there, is let go of.
    &&& crate::h3s_over::h3s_left_ok(v)
    // RFC 9114 §6.2, RFC 9204 §4.2: no unidirectional stream it heard is in error, or h3 is closed.
    &&& h3::api_spec::h3_refused::h3_seen_ok(v.h3)
    // RFC 9114 §7.2.4.1: the limit kept of the client is what its SETTINGS say.
    &&& h3::api_spec::h3_limit::h3_lim_ok(v.h3)
    &&& crate::h3s_fed::uni_said(v.h3, v.heard)
    &&& !v.started ==> h3_fresh(v.h3)
    &&& crate::h3s_resets::resets_ok(v.conn)
    // RFC 9114 §4.1, §4.1.1: each stream we reset, we had a reason to.
    &&& crate::h3s_why::h3s_why(v.conn, crate::h3s_why::grounds(v.h3, v.refused))
    // RFC 9114 §4.1.1: nothing was written on a request stream reset with H3_REQUEST_REJECTED.
    &&& crate::h3s_rejects::rejects_held(v.conn, v.emitted)
    // RFC 9114 §6.2.1: a STOP_SENDING for our control stream closed h3, or its event is held for it.
    &&& crate::h3s_relall::stop_waits(v.conn, v.h3, Seq::empty())
}

/// h3 closes only with the connection (RFC 9114 §8: an HTTP/3 connection error closes the QUIC connection), so an open
/// connection's requests are never forgotten.
pub open spec fn h3s_shut_ok(v: SpecH3Server) -> bool {
    v.h3.v_closed() ==> !(v.conn.v_phase_spec() is Open)
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# A server
//# sends zero or more interim HTTP responses on the same stream as the
//# request, followed by a single final HTTP response, as detailed below.
/// The bytes of every stream: what the transport was given to send is a prefix of what h3 emitted, the rest is queued
/// (unless the stream was reset), and a FIN goes only after all of it, on a request stream; the end of a response not given in
/// parts (`parts`) is written or queued too.
#[verifier::opaque]
pub open spec fn h3s_bytes_ok(v: SpecH3Server) -> bool {
    forall|x: u64| #[trigger] h3s_bytes_on(v, x)
}

/// `h3s_bytes_ok` of stream `x`. An open connection without streams has nothing emitted.
pub open spec fn h3s_bytes_on(v: SpecH3Server, x: u64) -> bool {
    // Once h3 runs, output waits only for a request's stream and our control stream.
    &&& v.started && pq_has(v.pending, x) ==> x == 3 || x % 4 == 0
    &&& match v.conn.streams.streams {
        Some(s) => {
            &&& tx_match(s, v.pending, v.v_emitted(x), x)
            &&& s.fin_sent(x) ==> x % 4 == 0 && !pq_has(v.pending, x) && v.v_emitted(x).len() > 0
            &&& x % 4 == 0 ==> tx_done(s, v.pending, v.em(), x)
        },
        None => v.conn.v_phase_spec() is Open ==> v.v_emitted(x).len() == 0 && (x % 4 == 0 ==> !pq_has(v.pending, x)),
    }
}

/// C34: a held request the application can answer now (`next_request` returns one): the connection open, h3 not
/// closed, and no earlier request's output waiting (else `send_response` refuses `Busy`).
pub open spec fn h3s_req_due(v: SpecH3Server) -> bool {
    &&& v.conn.v_phase_spec() is Open
    &&& !v.h3.v_closed()
    &&& v.v_idle_spec()
    &&& v.held.dom().len() > 0
}

/// Response bytes the glue holds can go on to the connection now: it is open, and the send queue of a stream they are for
/// has room, or only the end of the stream is left. One call moves at most `B_PUMP` bytes (`flush`), so it can leave such
/// bytes behind, and no datagram need come to move them.
#[verifier::opaque]
pub open spec fn h3s_flush_due(v: SpecH3Server) -> bool {
    &&& v.conn.v_phase_spec() is Open
    &&& exists|i: int| 0 <= i < v.pending.len() && entry_goes(v.conn, #[trigger] v.pending[i])
}

/// A write of stream `id` can go on, whatever the writes of other streams can do.
#[verifier::opaque]
pub open spec fn h3s_write_due(v: SpecH3Server, id: u64) -> bool {
    exists|i: int| 0 <= i < v.pending.len() && (#[trigger] v.pending[i]).id == id && entry_goes(v.conn, v.pending[i])
}

/// Where nothing is due of an open connection, no stream's write is.
pub proof fn lemma_none_due(v: SpecH3Server, id: u64)
    requires
        v.conn.v_phase_spec() is Open,
        !h3s_flush_due(v),
    ensures
        !h3s_write_due(v, id),
{
    reveal(h3s_flush_due);
    reveal(h3s_write_due);
}

/// The connection takes something of `e`.
pub open spec fn entry_goes(c: SpecConn, e: SpecPending) -> bool {
    c.v_send_room_spec(e.id) > 0 || e.off >= e.data.len()
}

/// The order the application answers in: a request is due (so no earlier output waits: `send_response` won't be
/// `Busy`), and `id` is the least held stream ID. While output waits no request is next, so none is answered past the
/// one that waits; `send_response` refused `Busy` keeps every held head (`h3s_step_send_response`).
pub open spec fn h3s_next_req(v: SpecH3Server, id: u64) -> bool {
    &&& h3s_req_due(v)
    &&& v.held.contains_key(id)
    &&& forall|k: u64| #[trigger] v.held.contains_key(k) ==> id <= k
}

/// A response the glue cannot hold at once: its head (at most `fields_size + 2` bytes encoded) and first piece, with
/// the frame headers, over `H3S_PIECE_CAP`.
pub open spec fn h3s_resp_over(r: SpecResponse) -> bool {
    fields_size(resp_fields(r)) + 2 + r.body.len() + 32 > H3S_PIECE_CAP
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.2.2
//# An implementation that
//# has received this parameter SHOULD NOT send an HTTP message header
//# that exceeds the indicated size, as the peer will likely refuse to
//# process it.
/// Why a response is refused, whatever the state of its stream: it is over what we hold, it is no response to such a request
/// (`valid_response_f`), or its header section is over the client's limit.
#[verifier::opaque]
pub open spec fn refusal_ok(limit: Option<u64>, f: crate::api_spec::h3s_view::SpecRefusal) -> bool {
    ||| h3s_resp_over(f.resp)
    ||| h3::api::h3_resp_too_long(f.resp)
    ||| !h3::message::valid_response_f(f.resp, false, f.fin)
    ||| f.req.method == h3::conn::lit_head_method() && !h3::message::valid_response_f(f.resp, true, f.fin)
    ||| !h3::conn::fits_peer(limit, fields_size(resp_fields(f.resp)))
}

/// The bytes `send_body` takes of a `d`-byte piece: all of it, up to `H3S_BODY_CHUNK`.
pub open spec fn h3s_body_taken(d: nat) -> nat {
    if d <= H3S_BODY_CHUNK {
        d
    } else {
        H3S_BODY_CHUNK as nat
    }
}

/// The view `accept` starts from around the accepted connection: h3 fresh and not started, nothing pending or reset,
/// no write history (today's `H3Server::new`).
pub open spec fn h3s_fresh(v: SpecH3Server) -> bool {
    &&& h3_fresh(v.h3)
    &&& !v.started
    &&& v.pending.len() == 0
    &&& v.refused == Map::<u64, crate::api_spec::h3s_view::SpecRefusal>::empty()
    &&& forall|j: u64| #[trigger] v.v_heard(j) == Seq::<u8>::empty()
    &&& forall|j: u64| #[trigger] v.v_emitted(j) == Seq::<u8>::empty() && v.v_written(j) == Seq::<u8>::empty()
    &&& v.parts == Set::<u64>::empty()
}

/// The error packet's view, as `on_datagram` reads it.
pub open spec fn h3s_err_view(e: Option<(u64, PlainPacket)>) -> Option<(u64, SpecPlain)> {
    match e {
        Some((c, h)) => Some((c, h@)),
        None => None,
    }
}

pub open spec fn h3s_out_view(r: Option<OutDatagram>) -> Option<SpecOutDatagram> {
    match r {
        Some(d) => Some(d@),
        None => None,
    }
}

/// The events the connection holds for h3 (fed at the next `pump`), as a load.
pub open spec fn h3s_pending_events(v: SpecH3Server) -> nat {
    h3s_events_load(event_views(v.conn.v_events_spec()))
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2
//# Therefore, the transport parameters sent by both clients
//# and servers MUST allow the peer to create at least three
//# unidirectional streams.
//= https://www.rfc-editor.org/rfc/rfc9114#section-8.1
//# H3_GENERAL_PROTOCOL_ERROR (0x0101):  Peer violated protocol
//# requirements in a way that does not match a more specific error
//# code or endpoint declines to use the more specific error code.
/// When `pump` may refuse to start h3 and close the connection instead: only while the peer allows fewer than three
/// of our unidirectional streams (RFC 9114 §6.2), and with H3_GENERAL_PROTOCOL_ERROR (§8.1: a peer violation with no
/// more specific code).
pub open spec fn allowed_h3s_start_err(limit: u64, code: u64) -> bool {
    &&& limit < MIN_PEER_UNI_STREAMS  // rfc-quantity: limit: the peer's initial_max_streams_uni, which RFC 9114 §6.2 requires to allow three
    &&& code == H3_GENERAL_PROTOCOL_ERROR  // rfc-quantity: code: the close code, H3_GENERAL_PROTOCOL_ERROR for a peer violation (RFC 9114 §8.1)
}

/// `allowed_h3s_start_err` is not vacuous: a peer that allows three unidirectional streams is not refused.
pub proof fn lemma_allowed_h3s_start_err_rejects()
    ensures
        !allowed_h3s_start_err(MIN_PEER_UNI_STREAMS, H3_GENERAL_PROTOCOL_ERROR),
{
}

/// The peer's limit on our unidirectional streams, as `ConnApi::peer_uni_limit` reads it (None before the streams).
pub open spec fn h3s_peer_uni(c: SpecConn) -> Option<u64> {
    match c.streams.streams {
        Some(s) => Some(s.ids_spec().local_uni_limit_spec()),
        None => None,
    }
}

/// The connection can hold h3's streams: Open, its stream table made from the peer's transport parameters. That is when
/// our flight is built (RFC 9114 §7.2.4.2: SETTINGS wait for no data of the peer's), not when the handshake completes;
/// what h3 writes waits in the streams until 1-RTT packets can be sent (docs/design/half-rtt.md). A peer that allows too
/// few streams is refused only then, so the handshake completes and the close carries h3's code (RFC 9000 §10.2.3).
pub open spec fn h3s_can_start(c: SpecConn) -> bool {
    c.v_phase_spec() is Open && (h3s_peer_uni(c) matches Some(l) && (l >= MIN_PEER_UNI_STREAMS || c.v_live(
        PacketKind::OneRtt,
    )))
}

/// The call gives a connection that completed its handshake no stream table: it had one (RFC 9000 §7.4, `conn_inv`).
pub open spec fn table_stood(a: SpecConn, b: SpecConn) -> bool {
    b.v_phase_spec() is Open && b.v_live(PacketKind::OneRtt) && b.streams.streams is Some ==> a.streams.streams is Some
}

/// No stream event waits for h3 that did not wait before: where none was held, none is.
pub open spec fn events_drained(a: SpecConn, b: SpecConn) -> bool {
    a.v_events_spec().len() == 0 ==> b.v_events_spec().len() == 0
}

/// `pump`'s start (ruling H34F6-R2), both ways: h3 starts once the connection can hold its streams (`h3s_can_start`) and
/// the peer allows our three unidirectional streams; and a pump that leaves h3 unstarted moves the
/// connection's lifecycle only by the start gate's close (`allowed_h3s_start_err`, an application close), of a client that by its
/// transport parameters and the frames received allows too few (`few_uni`), once the handshake is complete.
pub open spec fn h3s_start_ok(old: SpecH3Server, new: SpecH3Server) -> bool {
    &&& (!old.started && old.conn.v_phase_spec() is Open && (h3s_peer_uni(old.conn) matches Some(l) && l
        >= MIN_PEER_UNI_STREAMS)) ==> new.started
    // No open connection whose handshake completed waits with h3 unstarted: what it receives would be read by nobody.
    &&& !new.started && new.conn.v_phase_spec() is Open && new.conn.v_live(PacketKind::OneRtt) ==> new.conn.streams.streams is None
    &&& !new.started ==> ((new.conn.v_phase_spec() == old.conn.v_phase_spec() && new.conn.v_close_spec()
        == old.conn.v_close_spec()) || (old.conn.v_phase_spec() is Open && (h3s_peer_uni(old.conn) matches Some(l)
        && allowed_h3s_start_err(l, H3_GENERAL_PROTOCOL_ERROR)) && new.conn.v_phase_spec() is Closing
        && new.conn.v_close_spec() == Some((true, H3_GENERAL_PROTOCOL_ERROR, Seq::<u8>::empty()))
        && crate::api_spec::credit::few_uni(new.conn) && new.conn.v_live(PacketKind::OneRtt)))
    // Once the handshake is complete it is the one or the other.
    &&& !new.started && old.conn.v_phase_spec() is Open && h3s_peer_uni(old.conn) is Some && old.conn.v_live(PacketKind::OneRtt)
        ==> !(new.conn.v_phase_spec() is Open)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.1
//# Senders MUST NOT send data in excess of either limit.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# A server
//# sends zero or more interim HTTP responses on the same stream as the
//# request, followed by a single final HTTP response, as detailed below.
/// When the glue's `send_response` may refuse (rule 5): `Busy` only while earlier output still waits for send room
/// (our own limit: one queue of writes, drained as flow control allows, §4.1); `Rejected` only where h3 may refuse
/// (`allowed_h3_response_err`), or where the response (head and first piece) is over what the glue holds at once
/// (`h3s_resp_over`: the same flow-control limit, §4.1, the unsent bytes held until credit arrives; the application
/// sends the rest with `send_body`).
pub open spec fn allowed_h3s_send_err(v: SpecH3Server, id: u64, r: SpecResponse, fin: bool, e: SendError) -> bool {
    match e {
        SendError::Busy => !v.v_idle_spec(),  // rfc-quantity: v.v_idle_spec(): whether no earlier output is queued awaiting send credit, the queue holding only writes the streams' flow control did not admit yet (RFC 9000 §4.1)
        SendError::Rejected => allowed_h3_response_err(v.h3, id, r, fin) || h3s_resp_over(r),
    }
}

/// `allowed_h3s_send_err` is not vacuous: with nothing waiting, `Busy` is refused; and where h3 accepts the response
/// and it fits, `Rejected` is.
proof fn lemma_allowed_h3s_send_err_rejects(v: SpecH3Server, id: u64, r: SpecResponse, fin: bool)
    requires
        v.v_idle_spec(),
    ensures
        !allowed_h3s_send_err(v, id, r, fin, SendError::Busy),
{
}

/// ... and `Rejected` is not allowed for an empty 200 that h3 accepts (h3's own witness, `h3s_resp_over` false).
pub proof fn lemma_allowed_h3s_send_err_rejected_rejects(v: SpecH3Server, id: u64, fin: bool)
    requires
        !v.h3.v_closed(),
        v.h3.v_req_answerable(id),
        !v.h3.v_req_state(id)->0.is_head,
        v.h3.v_peer_max_field_section() is None,
    ensures
        !allowed_h3s_send_err(
            v,
            id,
            SpecResponse { status: 200, headers: Seq::empty(), body: Seq::empty() },
            fin,
            SendError::Rejected,
        ),
{
    let r = SpecResponse { status: 200, headers: Seq::empty(), body: Seq::empty() };
    h3::api::lemma_allowed_h3_response_err_rejects(v.h3, id, fin);
    reveal_with_fuel(fields_size, 2);
    assert(resp_fields(r).drop_last() =~= Seq::<(Seq<u8>, Seq<u8>)>::empty());
    assert(resp_fields(r).len() == 1);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.1
//# Senders MUST NOT send data in excess of either limit.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# A server
//# sends zero or more interim HTTP responses on the same stream as the
//# request, followed by a single final HTTP response, as detailed below.
/// When the glue's `send_body` may refuse (rule 5): `Busy` as `allowed_h3s_send_err`; `Rejected` only where h3 may
/// refuse the piece it takes (`allowed_h3_body_err` on the first `h3s_body_taken` bytes of `d`).
pub open spec fn allowed_h3s_body_err(v: SpecH3Server, id: u64, d: Seq<u8>, e: SendError) -> bool {
    match e {
        SendError::Busy => !v.v_idle_spec(),  // rfc-quantity: v.v_idle_spec(): whether no earlier output is queued awaiting send credit, the queue holding only writes the streams' flow control did not admit yet (RFC 9000 §4.1)
        SendError::Rejected => allowed_h3_body_err(v.h3, id, d.take(h3s_body_taken(d.len()) as int)),
    }
}

/// `allowed_h3s_body_err` is not vacuous: with nothing waiting `Busy` is refused, and where the response's body is open
/// on an open connection an empty piece is not `Rejected`.
pub proof fn lemma_allowed_h3s_body_err_rejects(v: SpecH3Server, id: u64)
    requires
        v.v_idle_spec(),
        !v.h3.v_closed(),
        v.h3.v_req_body_open(id),
    ensures
        !allowed_h3s_body_err(v, id, Seq::empty(), SendError::Busy),
        !allowed_h3s_body_err(v, id, Seq::empty(), SendError::Rejected),
{
    h3::api::lemma_allowed_h3_body_err_rejects(v.h3, id);
    assert(Seq::<u8>::empty().take(0) =~= Seq::<u8>::empty());
}

/// Cost constants (§7.5: set with headroom, at most quictls's and at least h3's and tls's; a fill may lower one,
/// never raise it without a ruling): per byte, per call, per tree level.
/// Raised by Task 23 under the coordinator's rulings (b)/(c) of 2026-12-03 (RCA C23): each must cover what one glue call makes of the connection's and h3's calls
/// (`h3_server_compose::lemma_h3s_cost_covers`).
pub closed spec fn c_h3s_byte() -> nat {
    0x10_0000
}

pub closed spec fn c_h3s_unit() -> nat {
    0x80_0000
}

pub closed spec fn c_h3s_level() -> nat {
    0x1000
}

/// The memory one glue holds at most, its connection and h3 included (T7; at most quictls's `mem_qs`). Raised by Task 23 under the coordinator's rulings (b)/(c) of 2026-12-03 (RCA C23):
/// the connection's and h3's caps and the glue's own (`h3_server_compose::lemma_h3s_mem_parts`). Raised with
/// `conn_mem_cap` by F-QREC (ruling R5, 2026-12-03: recovery's derived `rec_mem_cap`).
/// Raised by REQ2 (ruling REQ2-R2, C34) by the held request heads' cap (`h3s_held::held_max`, 3_904_700 bytes):
/// 0x104_0000 + 0x60_0000. Lowered with the peer's unidirectional streams (100 to 8, `MAX_LOCAL_UNI`) and the parts' headroom.
/// Raised by 0x700 with `conn_mem_cap` (2026-12-27).
pub closed spec fn mem_h3s() -> nat {
    0xce_0700
}

/// The constants' values, for the layers that compose them (Task 23's cost and memory sums).
pub proof fn lemma_h3s_cost_values()
    ensures
        c_h3s_byte() == 0x10_0000,
        c_h3s_unit() == 0x80_0000,
        c_h3s_level() == 0x1000,
        mem_h3s() == 0xce_0700,
{
}

pub open spec fn x_h3s_call(n: nat) -> nat {
    c_h3s_unit() + c_h3s_level() * (cost_log2(n) + 1)
}

/// `d` bytes taken or produced, on a state of size `n`.
pub open spec fn x_h3s_bytes(d: nat, n: nat) -> nat {
    c_h3s_byte() * (d + 1) + x_h3s_call(n)
}

/// `pump`: each held event to h3 (its bytes, and a call on the stream tables), then `flush` moves at most `B_PUMP`
/// response bytes (9b4 D12).
pub open spec fn x_h3s_pump(load: nat, n: nat) -> nat {
    c_h3s_byte() * (load + B_PUMP as nat + 1) + (load + 1) * x_h3s_call(n)
}

/// `accept`: the datagram, and the connection's buffers reserved at full size (§6.6).
pub open spec fn x_h3s_accept(d: nat) -> nat {
    x_h3s_bytes(d, 0) + mem_h3s()
}

pub trait H3ServerApi: Sized {
    spec fn view(&self) -> SpecH3Server;

    spec fn wf(&self) -> bool;

    spec fn mem_len(&self) -> nat;

    /// `ConnApi::capped` of the connection inside: the caps `m_h3s_*` below hold under it.
    spec fn capped() -> bool;

    /// The sizes rustc gives the types are all that the caps rest on (`mem_ask::sizes_ok` checks them before start-up).
    proof fn lemma_capped()
        ensures
            crate::api_spec::mem_ask::sized() ==> Self::capped(),
    ;

    /// What callers may use of `wf`: the glue's invariant, the connection's (`ConnApi::lemma_wf`'s `conn_inv`, ruling
    /// QSG-G1: the TLS glue reads it), and the memory bound.
    proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            h3s_inv(self.view()),
            conn_inv(self.view().conn),
            h3_load_ok(self.view().h3),
            self.mem_len() <= mem_h3s(),
    ;

    /// T7: `ConnApi::lemma_mem_early`, of the glue's cap.
    proof fn lemma_mem_early(&self)
        requires
            self.wf(),
            !self.view().conn.v_peer_tp_known_spec(),
        ensures
            self.mem_len() + crate::streams::STREAMS_MEM_CAP <= mem_h3s(),
    ;

    // ---- construction and the pipeline -------------------------------------------------------------------------

    /// `pipeline::accept_datagram` under `keys`, then the glue around the connection (`H3Server::new`).
    fn accept(
        d: &[u8],
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        tp: &TransportParams,
        keys: &[Option<KeyPair>; 3],
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: Option<Self>)
        requires
            old(b).n() >= x_h3s_accept(d@.len() as nat),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_accept(d@.len()),
            r matches Some(s) ==> s.wf() && h3s_fresh(s.view()) && accept_datagram_step(
                d@,
                path,
                now,
                rand@,
                *tp,
                keys.deep_view(),
                Some(s.view().conn),
            ),
            r is None ==> accept_datagram_step(d@, path, now, rand@, *tp, keys.deep_view(), None),
            old(b).n() - final(b).n() <= x_h3s_accept(d@.len() as nat),
    ;

    /// `pipeline::receive` on the connection: the datagram opened under `keys`, to `on_datagram`, its reset tail to
    /// `on_reset_candidate`; h3 is fed at the next `pump`.
    fn receive(
        &mut self,
        d: &[u8],
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        keys: &[Option<KeyPair>; 3],
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            // FLOOR-R3: room for a datagram's CRYPTO bytes (`v_crypto_held_ok` gives it).
            v_crypto_room(old(self).view().conn, crate::aead::MAX_UDP_PAYLOAD as nat),
            old(b).n() >= x_h3s_bytes(d@.len() as nat, old(self).mem_len()),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_receive(d@.len()),
            final(self).wf(),
            h3s_step_receive(old(self).view(), keys.deep_view(), d@, path, now, rand@, final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(d@.len() as nat, old(self).mem_len()),
    ;

    /// `pipeline::refeed_one_rtt`: the datagram's 1-RTT packet again, under the keys the handshake just installed.
    fn refeed(
        &mut self,
        d: &[u8],
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        keys: &[Option<KeyPair>; 3],
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            // FLOOR-R3: room for a datagram's CRYPTO bytes (`v_crypto_held_ok` gives it).
            v_crypto_room(old(self).view().conn, crate::aead::MAX_UDP_PAYLOAD as nat),
            old(b).n() >= x_h3s_bytes(d@.len() as nat, old(self).mem_len()),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_receive(d@.len()),
            final(self).wf(),
            h3s_step_refeed(old(self).view(), keys.deep_view(), d@, path, now, rand@, final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(d@.len() as nat, old(self).mem_len()),
    ;

    // ---- the glue's own calls ------------------------------------------------------------------------------------

    /// `Connection::on_datagram` on the opened packets, then `pump`.
    fn on_datagram(
        &mut self,
        path: PathId,
        datagram_len: usize,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: CapVec<AppEvent>)
        requires
            old(self).wf(),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
            v_crypto_room(old(self).view().conn, crate::crypto_count::plains_crypto(plains_view(packets@))),
            old(b).n() >= x_h3s_bytes(plains_load(plains_view(packets@)), old(self).mem_len()) + x_h3s_pump(
                h3s_pending_events(old(self).view()) + plains_load(plains_view(packets@)),
                old(self).mem_len(),
            ),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_datagram(plains_load(plains_view(packets@))),
            final(self).wf(),
            r.wf(),
            r@.len() <= h3s_pump_ev_cap(),
            r.cap() <= h3s_pump_ev_cap(),
            h3s_step_on_datagram(
                old(self).view(),
                final(self).view(),
                path,
                datagram_len,
                plains_view(packets@),
                h3s_err_view(error),
                now,
                rand@,
                Seq::empty(),
                r@,
            ),
            // Ruling H34F6-R1: the queue changes by order-keeping operations, then one round-robin flush (`api_spec::h3s_rr`).
            pq_call(old(self).view().pending, final(self).view().pending),
            // Ruling H34F6-R2, at the state after the connection's step (the pump's start).
            exists|m: SpecH3Server|
                #[trigger] conn_step_on_datagram(
                    old(self).view().conn,
                    m.conn,
                    path,
                    datagram_len,
                    plains_view(packets@),
                    h3s_err_view(error),
                    now,
                    rand@,
                ) && h3s_conn_only(old(self).view(), m) && h3s_start_ok(m, final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(plains_load(plains_view(packets@)), old(self).mem_len())
                + x_h3s_pump(
                h3s_pending_events(old(self).view()) + plains_load(plains_view(packets@)),
                old(self).mem_len(),
            ),
    ;

    /// Starts h3 once the connection can carry it, feeds it every held stream event, applies its outputs, flushes.
    fn pump(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<AppEvent>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_pump(h3s_pending_events(old(self).view()), old(self).mem_len()),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_pump(),
            final(self).wf(),
            r.wf(),
            r@.len() <= h3s_pump_ev_cap(),
            r.cap() <= h3s_pump_ev_cap(),
            h3s_step_pump(old(self).view(), final(self).view(), Seq::empty(), r@),
            // Ruling H34F6-R1: the queue changes by order-keeping operations, then one round-robin flush (`api_spec::h3s_rr`).
            pq_call(old(self).view().pending, final(self).view().pending),
            // Ruling H34F6-R2: h3 starts when it can, and only the start gate closes before it starts.
            h3s_start_ok(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_pump(h3s_pending_events(old(self).view()), old(self).mem_len()),
    ;

    /// `Connection::poll_transmit`: the next datagram, unprotected (`QuicServerApi` protects it under its keys).
    fn transmit(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: Option<OutDatagram>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_bytes(MAX_DATAGRAM as nat, old(self).mem_len()),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_transmit(),
            final(self).wf(),
            h3s_step_transmit(old(self).view(), final(self).view(), now, h3s_out_view(r)),
            old(b).n() - final(b).n() <= x_h3s_bytes(MAX_DATAGRAM as nat, old(self).mem_len()),
            // At most one packet a number space (RFC 9000 §12.2 lets a datagram hold several).
            r matches Some(d) ==> d@.packets.len() <= 3,
    ;

    /// `Connection::on_timeout`, then `pump`.
    fn on_timeout(&mut self, now: u64, rand: &[u8; RAND_LEN], Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<
        AppEvent,
    >)
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_call(old(self).mem_len()) + x_h3s_pump(
                h3s_pending_events(old(self).view()),
                old(self).mem_len(),
            ),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_timeout(),
            final(self).wf(),
            r.wf(),
            r@.len() <= h3s_pump_ev_cap(),
            r.cap() <= h3s_pump_ev_cap(),
            h3s_step_on_timeout(old(self).view(), final(self).view(), now, rand@, Seq::empty(), r@),
            // Ruling H34F6-R1: the queue changes by order-keeping operations, then one round-robin flush (`api_spec::h3s_rr`).
            pq_call(old(self).view().pending, final(self).view().pending),
            // Ruling H34F6-R2, at the state after the connection's timers (the pump's start).
            exists|m: SpecH3Server|
                #[trigger] conn_step_on_timeout(old(self).view().conn, m.conn, now, rand@) && h3s_conn_only(
                    old(self).view(),
                    m,
                ) && h3s_start_ok(m, final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_call(old(self).mem_len()) + x_h3s_pump(
                h3s_pending_events(old(self).view()),
                old(self).mem_len(),
            ),
    ;

    /// The response head to request stream `id` and `resp.body` as the first piece of its body (refused `Busy` while
    /// earlier output waits; `Rejected` also for a response over `H3S_PIECE_CAP`), then a flush. With `fin` the
    /// response is complete; without it `send_body` continues it (ruling H34-R5).
    fn send_response(&mut self, id: u64, resp: &Response, fin: bool, Tracked(b): Tracked<&mut Budget>) -> (r: (
        Result<(), SendError>,
        CapVec<AppEvent>,
    ))
        requires
            old(self).wf(),
            old(b).n() >= h3::api::x_h3_send_response(resp@, old(self).mem_len()) + x_h3s_pump(
                0,
                old(self).mem_len(),
            ),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_respond(h3::conn::fields_size(h3::conn::resp_fields(resp@)) as nat + resp@.body.len()),
            final(self).wf(),
            r.1.wf(),
            r.1.cap() == 0,
            h3s_step_send_response(old(self).view(), final(self).view(), id, resp@, fin, Seq::empty(), r.1@, r.0),
            r.0 matches Err(e) ==> allowed_h3s_send_err(old(self).view(), id, resp@, fin, e),
            // Ruling H34F6-R1: the queue changes by order-keeping operations, then one round-robin flush (`api_spec::h3s_rr`),
            // or not at all (`Busy`).
            final(self).view().pending == old(self).view().pending || pq_call(old(self).view().pending, final(self).view().pending),
            old(b).n() - final(b).n() <= h3::api::x_h3_send_response(resp@, old(self).mem_len()) + x_h3s_pump(
                0,
                old(self).mem_len(),
            ),
    ;

    /// More of request stream `id`'s response body: the first `h3s_body_taken(data.len())` bytes of `data` (refused
    /// `Busy` while earlier output waits), then a flush; returns how many were taken, FIN going with them only if
    /// they are all of `data` (quiche's `send_body`, quinn's `write`; ruling H34-R5).
    fn send_body(&mut self, id: u64, data: &[u8], fin: bool, Tracked(b): Tracked<&mut Budget>) -> (r: (
        Result<usize, SendError>,
        CapVec<AppEvent>,
    ))
        requires
            old(self).wf(),
            old(b).n() >= h3::api::x_h3_send_body(h3s_body_taken(data@.len() as nat), old(self).mem_len())
                + x_h3s_pump(0, old(self).mem_len()),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_body(data@.len() as nat),
            final(self).wf(),
            r.1.wf(),
            r.1.cap() == 0,
            h3s_step_send_body(old(self).view(), final(self).view(), id, data@, fin, Seq::empty(), r.1@, r.0),
            r.0 matches Err(e) ==> allowed_h3s_body_err(old(self).view(), id, data@, e),
            // Ruling H34F6-R1: the queue changes by order-keeping operations, then one round-robin flush (`api_spec::h3s_rr`),
            // or not at all (`Busy`).
            final(self).view().pending == old(self).view().pending || pq_call(old(self).view().pending, final(self).view().pending),
            old(b).n() - final(b).n() <= h3::api::x_h3_send_body(h3s_body_taken(data@.len() as nat), old(self).mem_len())
                + x_h3s_pump(0, old(self).mem_len()),
    ;

    /// h3's GOAWAY (RFC 9114 §5.2), applied and flushed.
    fn shutdown(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<AppEvent>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_pump(0, old(self).mem_len()),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_shutdown(),
            final(self).wf(),
            r.wf(),
            r.cap() == 0,
            h3s_step_shutdown(old(self).view(), final(self).view(), Seq::empty(), r@),
            // Ruling H34F6-R1: the queue changes by order-keeping operations, then one round-robin flush (`api_spec::h3s_rr`).
            pq_call(old(self).view().pending, final(self).view().pending),
            old(b).n() - final(b).n() <= x_h3s_pump(0, old(self).mem_len()),
    ;

    // ---- the connection calls the TLS glue makes: the connection's step, nothing else moves ----------------------

    fn crypto_read(&mut self, level: PacketKind, max: u64, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<u8>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_bytes(v_crypto_read_len(old(self).view().conn, level, max), old(self).mem_len()),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_crypto_read(v_crypto_read_len(old(self).view().conn, level, max)),
            final(self).wf(),
            r.wf(),
            conn_step_crypto_read(old(self).view().conn, final(self).view().conn, level, max, Seq::empty(), r@),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(
                v_crypto_read_len(old(self).view().conn, level, max),
                old(self).mem_len(),
            ),
    ;

    fn crypto_write(&mut self, level: PacketKind, data: &[u8], Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !(level is OneRtt),
            // TLS's bytes fit their queue; the caller holds the bound (`TlsApi::on_crypto`).
            data@.len() <= old(self).view().conn.v_tls_left_spec(),
            old(b).n() >= x_h3s_bytes(data@.len() as nat, old(self).mem_len()),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_crypto_write(data@.len() as nat),
            final(self).wf(),
            conn_step_crypto_write(old(self).view().conn, final(self).view().conn, level, data@),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(data@.len() as nat, old(self).mem_len()),
    ;

    fn on_peer_params(&mut self, tp: &TransportParams, first: Option<u64>, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            first matches Some(c) ==> c <= VARINT_MAX,
            old(self).wf(),
            peer_tp_wf(tp@),
            old(b).n() >= x_h3s_call(old(self).mem_len()),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_params(),
            final(self).wf(),
            conn_step_on_peer_params(old(self).view().conn, final(self).view().conn, *tp, first, now),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_call(old(self).mem_len()),
    ;

    fn on_handshake_complete(
        &mut self,
        alpn: &[u8],
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_bytes(alpn@.len() as nat, old(self).mem_len()),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_complete(),
            final(self).wf(),
            conn_step_on_handshake_complete(old(self).view().conn, final(self).view().conn, alpn@, now, rand@),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(alpn@.len() as nat, old(self).mem_len()),
    ;

    fn on_tls_alert(&mut self, alert: u8, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_call(old(self).mem_len()),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_close(0),
            final(self).wf(),
            conn_step_on_tls_alert(old(self).view().conn, final(self).view().conn, alert, now),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_call(old(self).mem_len()),
    ;

    /// The connection's routing updates, by move (9b4 Q26).
    fn poll_cid_updates(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<CidUpdate>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_bytes(
                old(self).view().conn.v_updates_spec().len() * (MAX_CID_LEN as nat + 16),
                old(self).mem_len(),
            ),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_cids(),
            final(self).wf(),
            r.wf(),
            conn_step_poll_cid_updates(old(self).view().conn, final(self).view().conn, Seq::empty(), r@),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(
                old(self).view().conn.v_updates_spec().len() * (MAX_CID_LEN as nat + 16),
                old(self).mem_len(),
            ),
    ;

    fn close(&mut self, code: u64, app: bool, reason: &[u8], now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            code <= VARINT_MAX,
            old(b).n() >= x_h3s_bytes(reason@.len() as nat, old(self).mem_len()),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_close(reason@.len() as nat),
            final(self).wf(),
            conn_step_close(old(self).view().conn, final(self).view().conn, code, app, reason@, now),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(reason@.len() as nat, old(self).mem_len()),
    ;

    /// A stateless reset candidate's last 16 bytes (RFC 9000 §10.3.1).
    fn on_reset_candidate(&mut self, tail: &[u8; 16], path: PathId, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_call(old(self).mem_len()),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_small(),
            final(self).wf(),
            conn_step_on_reset_candidate(old(self).view().conn, final(self).view().conn, tail@, now),
            conn_reset_at(old(self).view().conn, final(self).view().conn, tail@, path),
            crate::conn::v_has_records(final(self).view().conn) == crate::conn::v_has_records(old(self).view().conn),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_call(old(self).mem_len()),
    ;

    /// One bounded step of the connection's backlog (9b2 D13).
    fn backlog_step(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_bytes(B_PUMP as nat, old(self).mem_len()),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_backlog(),
            final(self).wf(),
            conn_step_backlog_step(old(self).view().conn, final(self).view().conn),
            final(self).view().conn.now == crate::api_spec::ld_run::clamped(now, old(self).view().conn.now),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(B_PUMP as nat, old(self).mem_len()),
    ;

    /// Whether loss recovery has a record still to process.
    fn has_records(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= crate::api::cost::x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= crate::api::cost::x_conn(0),
            r == crate::conn::v_has_records(self.view().conn),
    ;

    /// One record of loss recovery's queue processed, and nothing of what was received.
    fn count_record(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= crate::api::cost::x_bstep(),
        ensures
            sized() && Self::capped() ==> final(b).asked() + m_c_weight() * crate::conn::v_rec_measure(final(self).view().conn) <= old(b).asked()
                + m_c_weight() * crate::conn::v_rec_measure(old(self).view().conn),
            final(self).wf(),
            conn_step_counted(old(self).view().conn, final(self).view().conn),
            crate::conn::v_rec_measure(old(self).view().conn) <= 2 * crate::api::recovery::MAX_RECORDS,
            crate::conn::v_has_records(old(self).view().conn) ==> crate::conn::v_rec_measure(final(self).view().conn)
                < crate::conn::v_rec_measure(old(self).view().conn),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= crate::api::cost::x_bstep(),
    ;

    /// A closed connection's live structures to its teardown slots (9b4 D9).
    fn discard_closed(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_bytes(B_PUMP as nat, old(self).mem_len()),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_small(),
            final(self).wf(),
            conn_step_discard_closed(old(self).view().conn, final(self).view().conn),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(B_PUMP as nat, old(self).mem_len()),
    ;

    /// A retired Closed connection's teardown freed whole (`ConnApi::free_closed`).
    fn free_closed(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).view().conn.v_phase_spec() is Closed,
            old(self).view().conn.v_closed_retired(),
            old(b).n() >= x_free_closed(),
        ensures
            final(b).asked() <= old(b).asked(),
            final(self).wf(),
            conn_step_free_teardown(old(self).view().conn, final(self).view().conn),
            !final(self).view().conn.v_td_pending(),
            final(self).view().conn.v_closed_retired(),
            crate::conn::conn_cids_by(old(self).view().conn, final(self).view().conn, Seq::empty()),
            crate::conn::conn_owed_kept(old(self).view().conn, final(self).view().conn),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_free_closed(),
    ;

    /// A closed connection's CRYPTO bytes dropped (`Connection::crypto_drop`).
    fn crypto_drop(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !(old(self).view().conn.v_phase_spec() is Open),
            old(b).n() >= x_h3s_bytes(B_PUMP as nat, old(self).mem_len()),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_small(),
            final(self).wf(),
            h3s_crypto_drop_ok(old(self).view().conn, final(self).view().conn),
            // Ruling QSG-G5: the connection's whole step, its frame (the recovery untouched) included.
            conn_step_crypto_drop(old(self).view().conn, final(self).view().conn),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(B_PUMP as nat, old(self).mem_len()),
    ;

    /// D13: whether the connection's `backlog_step` has work (`ConnApi::has_backlog`; ruling QSG-G4), or a held
    /// request is due (`h3s_req_due`, C34: the application takes it with `next_request`), or bytes held can go on to the
    /// connection (`h3s_flush_due`: `pump` moves them).
    fn has_backlog(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == (conn_has_backlog(self.view().conn) || h3s_req_due(self.view()) || h3s_flush_due(self.view())),
    ;

    /// C34 (ruling COORD-R6): the held request of least stream ID, when one is due (`h3s_req_due`), as quiche's
    /// `poll` and hyper's `accept` hand the application one request at a time; the application answers it with
    /// `send_response`.
    fn next_request(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<(u64, &SecRequest)>)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            (r is Some) == h3s_req_due(self.view()),
            r matches Some(p) ==> self.view().held.contains_key(p.0) && self.view().held[p.0] == p.1@ && p.1.wf(),
            r matches Some(p) ==> h3s_next_req(self.view(), p.0),
    ;

    /// h3's teardown once the connection has left Open (ruling QSG-R3; docs/rca/2026-12-29-closed-drained-one-entry-a-pump.md): h3 closed and every tracked
    /// stream dropped (`H3Api::drain_all`, a constant number of them), nothing else moved.
    fn drain_h3(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !(old(self).view().conn.v_phase_spec() is Open),
            old(b).n() >= x_h3s_call(old(self).mem_len()),
        ensures
            sized() && Self::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_small(),
            final(self).wf(),
            h3_step_drain(old(self).view().h3, final(self).view().h3),
            h3_droppable(final(self).view().h3),
            final(self).view() == (SpecH3Server { h3: final(self).view().h3, ..old(self).view() }),
            old(b).n() - final(b).n() <= x_h3s_call(old(self).mem_len()),
    ;

    /// Whether h3 tracks no stream (`H3Api::is_droppable`; ruling QSG-R3).
    fn h3_droppable(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == h3_droppable(self.view().h3),
    ;

    /// Drops a glue whose connection holds nothing to free beyond its fixed buffers (`conn_droppable`) and whose h3
    /// tracks no stream (`h3_droppable`, ruling QSG-R3), in constant time (rule 7; ruling QSG-G6): the queue's entries
    /// are at most `H3S_PENDING_CAP` and `H3S_PENDING_BYTES`.
    fn drop_empty(self, Tracked(b): Tracked<&mut Budget>)
        requires
            self.wf(),
            conn_droppable(self.view().conn),
            h3_droppable(self.view().h3),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
    ;

    // ---- the connection's getters (each O(log n): a `Budget`, ruling H34-R7, as `next_timeout`) ----------------------------------------------

    /// Whether h3 has started (our control stream and SETTINGS are out): before it, `shutdown` has nothing to tell.
    fn h3_started(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == self.view().started,
    ;

    fn events_waiting(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == (self.view().conn.v_events_spec().len() > 0),
    ;

    fn reset_matches_on(&self, tail: &[u8; 16], path: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == self.view().conn.v_reset_matches_on(tail@, path),
    ;

    fn taken_mark(&self, Tracked(b): Tracked<&mut Budget>) -> (r: crate::taken_mark::TakenMark)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == crate::taken_mark::taken_mark_of(self.view().conn),
    ;

    fn phase(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Phase)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == self.view().conn.v_phase_spec(),
    ;

    /// Path `q` is one of the connection's (RFC 9000 §9): a packet that opened came on it.
    fn has_path(&self, q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == self.view().conn.v_has_path(q),
    ;

    /// The connection's tokens with the paths they count on (`ConnApi::token_marks`).
    fn token_marks(&self, Tracked(b): Tracked<&mut Budget>) -> (r: crate::cid::TokenMarks)
        requires
            self.wf(),
            old(b).n() >= crate::api::conn::X_TAKES,
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= crate::api::conn::X_TAKES,
            forall|t: Seq<u8>, q: PathId| #[trigger] self.view().conn.v_reset_matches_on(t, q) <==> exists|i: int|
                0 <= i < 8 && #[trigger] crate::cid::marked_at(r@, i, t, q),
    ;

    /// Whether `tail` is a Stateless Reset for the connection on path `q` (`ConnApi::takes_reset`).
    fn takes_reset(&self, tail: &[u8; 16], q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= crate::api::conn::X_TAKES,
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= crate::api::conn::X_TAKES,
            r == self.view().conn.v_reset_matches_on(tail@, q),
    ;

    fn is_live(&self, k: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == self.view().conn.v_live(k),
    ;

    fn crypto_unread(&self, level: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == self.view().conn.v_crypto_contiguous_spec(level) - self.view().conn.v_crypto_base_spec(level),
    ;

    fn crypto_end(&self, k: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == self.view().conn.v_crypto_end_spec(k),
            self.view().conn.v_crypto_base_spec(k) <= r,
            r > 0 ==> self.view().conn.v_crypto_received(k, (r - 1) as nat),
            self.view().conn.v_crypto_base_spec(k) <= self.view().conn.v_crypto_contiguous_spec(k) <= r,
            forall|p: nat| #[trigger] self.view().conn.v_crypto_received(k, p) ==> p < r,
    ;

    fn client_scid_len(&self, Tracked(b): Tracked<&mut Budget>) -> (r: usize)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == self.view().conn.v_client_scid_spec().len(),
            r <= MAX_CID_LEN,
    ;

    /// The first connection ID the connection drew (RFC 9000 §5.1), the one its long headers carry: always one of its own.
    fn first_cid(&self, Tracked(b): Tracked<&mut Budget>) -> (r: [u8; 8])
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            self.view().conn.cids.issued_g.len() > 0 && r@ == self.view().conn.cids.issued_g[0],
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
    ;

    /// The connection's own transport parameters (`ConnApi::local_params`), which TLS carries (RFC 9000 §7.4,
    /// ruling QSG-R9).
    fn local_params(&self, Tracked(b): Tracked<&mut Budget>) -> (r: &TransportParams)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            *r == self.view().conn.hs.local_tp,
    ;

    fn has_stream_backlog(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == self.view().conn.v_stream_backlog(),
    ;

    /// UNITS-C N3: `drop_empty`'s `conn_droppable`, decided in O(1).
    fn conn_droppable(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == conn_droppable(self.view().conn),
    ;

    fn teardown_pending(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
            r == self.view().conn.v_td_pending(),
    ;

    /// Nothing is waiting, so `send_response` won't be `Busy`.
    fn can_send(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.view().v_idle_spec(),
    ;

    fn next_timeout(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            old(b).n() >= x_h3s_call(self.mem_len()),
        ensures
            Self::capped() ==> final(b).asked() <= old(b).asked(),
            next_timeout_ok(self.view().conn, r),
            old(b).n() - final(b).n() <= x_h3s_call(self.mem_len()),
    ;
}

/// `Connection::crypto_drop`'s ensures over the view, less `wf`, `settled` and the cost (the op is not among S19's
/// generated `conn_step_*`; its per-domain frame is fill QC-*'s, as for theirs).
pub open spec fn h3s_crypto_drop_ok(old: SpecConn, new: SpecConn) -> bool {
    &&& new.v_rx_measure() <= old.v_rx_measure()
    &&& new.v_out_log() == old.v_out_log()
    &&& new.v_phase_spec() == old.v_phase_spec()
    &&& new.v_close_spec() == old.v_close_spec()
    &&& forall|k: PacketKind| #[trigger] new.v_live(k) == old.v_live(k)
    &&& forall|k: PacketKind| #[trigger] new.v_crypto_end_spec(k) == old.v_crypto_end_spec(k)
    &&& forall|k: PacketKind, p: nat| #[trigger] new.v_crypto_received(k, p) == old.v_crypto_received(k, p)
    &&& new.v_crypto_kept(old)
    &&& forall|k: PacketKind| #[trigger] v_crypto_drained(new, k)
    &&& forall|k: PacketKind| #[trigger] new.v_crypto_held(k) == 0
}

// =====================================================================================================================
// Satisfiability (design §7.3), relative to the connection's
// =====================================================================================================================

/// The reflexivity of the connection's closed "nothing moved" relations (true of every view; the lemma belongs in
/// conn_vocab.rs, where their bodies are visible).
pub open spec fn h3s_conn_refl(c: SpecConn) -> bool {
    c.v_keeps_later(c) && c.v_crypto_kept(c)
}

/// The glue's fields at `accept` (h3 fresh and not started, nothing pending, no write history), around an arbitrary
/// connection; `h3s_around` puts a real one in.
pub open spec fn h3s_base() -> SpecH3Server {
    SpecH3Server {
        conn: arbitrary(),
        h3: SpecH3 {
            closed: false,
            ctrl: Seq::empty(),
            goaways: Seq::empty(),
            highest: None,
            peer_fs: None,
            rstate: Map::empty(),
            rhist: Map::empty(),
            buffered: Map::empty(),
            uset: Set::empty(),
            uhist: Map::empty(),
            seen: SeenUni { control: false, encoder: false, decoder: false },
        },
        started: false,
        pending: Seq::empty(),
        refused: Map::empty(),
        heard: |j: u64| Seq::<u8>::empty(),
        emitted: |j: u64| Seq::<u8>::empty(),
        written: |j: u64| Seq::<u8>::empty(),
        parts: Set::empty(),
        held: Map::empty(),
    }
}

/// Connection `c` was given nothing to send on a stream yet, and none of its stream events was read (as `accept` leaves
/// it), and the RESET_STREAM frames it sent are as every connection's (`h3s_resets::resets_ok`).
pub open spec fn h3s_silent(c: SpecConn) -> bool {
    &&& c.streams.streams matches Some(s) ==> {
        &&& forall|x: u64| (#[trigger] s.wrote(x)).len() == 0 && !s.fin_sent(x)
        &&& forall|x: u64| (#[trigger] s.rx_spec(x)).events.len() == rx_left(c, Seq::empty(), x)
        &&& !s.send_reset(3)
    }
    &&& crate::h3s_resets::resets_ok(c)
    &&& crate::h3s_why::h3s_why(c, crate::h3s_why::Grounds { gs: Seq::empty(), tight: false, refused: Set::empty(), rejected: ISet::full() })
}

/// A glue view around connection `c`: h3 fresh, not started, nothing pending.
pub open spec fn h3s_around(c: SpecConn) -> SpecH3Server {
    SpecH3Server { conn: c, ..h3s_base() }
}

/// `accept`'s and `lemma_wf`'s: a fresh view exists around every connection that sent nothing, and meets `h3s_inv`.
pub proof fn sat_h3s_fresh(c: SpecConn) -> (r: SpecH3Server)
    requires
        h3s_silent(c),
    ensures
        r == h3s_around(c),
        h3s_fresh(r),
        h3s_inv(r),
        h3_droppable(r.h3),
        h3_load_ok(r.h3),
{
    assert(h3s_around(c).h3.rstate.dom() =~= Set::<u64>::empty());
    reveal(h3_ctrl_ok);
    reveal(h3s_held_at);
    let v = h3s_around(c);
    crate::h3s_tops::lemma_tops_init(v.h3, v.emitted, v.heard);
    crate::h3s_fed::lemma_uni_init(v.h3, v.heard);
    h3::api_spec::h3_refused::lemma_seen_fresh(v.h3);
    h3::api_spec::h3_limit::lemma_lim_fresh(v.h3);
    assert(crate::h3s_why::grounds(v.h3, v.refused).refused =~= Set::<u64>::empty());
    assert(!h3::api_spec::h3_refused::tight(None));
    reveal(h3s_asked);
    lemma_sat_bytes(h3s_around(c));
    crate::h3s_live::lemma_live_ctrl(c, h3s_around(c).pending);
    crate::h3s_rxall::lemma_rx_unread(h3s_around(c));
    crate::h3s_over::lemma_left_unread(h3s_around(c));
    crate::h3s_heard::lemma_heard_unread(h3s_around(c));
    crate::h3s_quits::lemma_quits_view_init(h3s_around(c));
    crate::h3s_rejects::lemma_rejects_none_yet(c, h3s_around(c).emitted);
    crate::h3s_once::lemma_roomed_none(h3s_around(c));
    h3s_around(c)
}

/// The witnesses' views, with nothing emitted and at most empty entries on no request stream queued, meet
/// `h3s_bytes_ok`.
proof fn lemma_sat_bytes(v: SpecH3Server)
    requires
        h3s_silent(v.conn),
        !v.started,
        forall|x: u64| (#[trigger] v.v_emitted(x)).len() == 0,
        forall|i: int| 0 <= i < v.pending.len() ==> (#[trigger] v.pending[i]).id % 4 != 0 && v.pending[i].data.len() == 0
            && v.pending[i].off == 0,
    ensures
        h3s_bytes_ok(v),
{
    reveal(h3s_bytes_ok);
    assert forall|x: u64| #[trigger] h3s_bytes_on(v, x) by {
        assert(v.v_emitted(x) =~= Seq::<u8>::empty());
        if let Some(s) = v.conn.streams.streams {
            assert(s.wrote(x) =~= Seq::<u8>::empty());
            assert forall|i: int| 0 <= i < v.pending.len() implies crate::h3s_tx::tx_entry(
                s,
                v.v_emitted((#[trigger] v.pending[i]).id),
                v.pending[i],
            ) by {
                let e = v.pending[i];
                assert(s.wrote(e.id) + e.data.skip(0) =~= Seq::<u8>::empty());
                assert(v.v_emitted(e.id) =~= Seq::<u8>::empty());
            }
        }
    }
}

/// Every forwarded connection call (`crypto_read` .. `crypto_drop`): the fresh glue with only the connection moved, and
/// nothing given to it to send, meets `h3s_conn_only` and `h3s_inv`, so each is met wherever its `conn_step_*` is.
pub proof fn sat_h3s_forward(c: SpecConn, c2: SpecConn) -> (r: SpecH3Server)
    requires
        h3s_silent(c2),
    ensures
        h3s_conn_only(h3s_around(c), r),
        r.conn == c2,
        h3s_inv(r),
{
    reveal(h3s_asked);
    sat_h3s_fresh(c2);
    SpecH3Server { conn: c2, ..h3s_around(c) }
}

/// `transmit`, wherever `poll_transmit` is met.
pub proof fn sat_h3s_transmit(c: SpecConn, c2: SpecConn, now: u64, d: Option<SpecOutDatagram>) -> (r: (
    SpecH3Server,
    SpecH3Server,
))
    requires
        conn_step_poll_transmit(c, c2, now, d),
        !crate::conn::v_has_records(c) ==> !crate::conn::v_has_records(c2),
        h3s_silent(c),
        h3s_silent(c2),
    ensures
        r == (h3s_around(c), h3s_around(c2)),
        h3s_inv(r.0) && h3s_inv(r.1),
        h3s_step_transmit(r.0, r.1, now, d),
{
    sat_h3s_fresh(c);
    sat_h3s_fresh(c2);
    crate::h3_server_compose::lemma_h3s_composes_transmit(h3s_around(c), h3s_around(c2), now, d);
    (h3s_around(c), h3s_around(c2))
}

/// `receive`, wherever the pipeline's relation is met.
pub proof fn sat_h3s_receive(
    c: SpecConn,
    keys: Seq<Option<crate::aead::SpecKeyPair>>,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    c2: SpecConn,
) -> (r: (SpecH3Server, SpecH3Server))
    requires
        crate::api_spec::pipe_step::pipe_receive_step(c, keys, d, path, now, rand, c2),
        h3s_silent(c),
        h3s_silent(c2),
    ensures
        r == (h3s_around(c), h3s_around(c2)),
        h3s_inv(r.0) && h3s_inv(r.1),
        h3s_step_receive(r.0, keys, d, path, now, rand, r.1),
{
    reveal(h3s_step_receive);
    sat_h3s_fresh(c);
    sat_h3s_fresh(c2);
    (h3s_around(c), h3s_around(c2))
}

/// `refeed`, wherever the pipeline's refeed relation is met.
pub proof fn sat_h3s_refeed(
    c: SpecConn,
    keys: Seq<Option<crate::aead::SpecKeyPair>>,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    c2: SpecConn,
) -> (r: (SpecH3Server, SpecH3Server))
    requires
        crate::api_spec::pipe_step::refeed_step(c, keys, d, path, now, rand, c2),
        h3s_silent(c),
        h3s_silent(c2),
    ensures
        r == (h3s_around(c), h3s_around(c2)),
        h3s_inv(r.0) && h3s_inv(r.1),
        h3s_step_refeed(r.0, keys, d, path, now, rand, r.1),
{
    reveal(h3s_step_refeed);
    sat_h3s_fresh(c);
    sat_h3s_fresh(c2);
    (h3s_around(c), h3s_around(c2))
}

/// `pump` before h3 starts on a connection that cannot carry it yet: nothing moves, no event.
pub proof fn sat_h3s_pump(c: SpecConn) -> (r: SpecH3Server)
    requires
        h3s_conn_refl(c),
        h3s_silent(c),
        !h3s_can_start(c),
    ensures
        r == h3s_around(c),
        h3s_inv(r),
        h3s_step_pump(r, r, Seq::empty(), Seq::empty()),
{
    broadcast use crate::api_spec::ld_run::group_ld_grew;

    crate::api_spec::conn_rx::lemma_rx_run_refl(c);
    crate::api_spec::conn_rx::lemma_turned_refl(c);
    reveal(h3s_step_pump);
    reveal(crate::api_spec::h3s_ensures::h3s_talked);
    reveal(h3s_pump_emits);
    reveal(conn_rec_kept);
    reveal(crate::api_spec::h3s_closes::h3s_pump_closes);
    sat_h3s_fresh(c);
    crate::h3s_once::lemma_once_same(h3s_around(c), h3s_around(c));
    h3s_around(c)
}

/// `pump` of a draining connection with no event waiting: nothing moves (RFC 9000 §10.2.2).
pub proof fn lemma_pump_idle(m: SpecH3Server)
    requires
        m.conn.v_phase_spec() is Draining,
        m.conn.v_events_spec().len() == 0,
    ensures
        h3s_step_pump(m, m, Seq::empty(), Seq::empty()),
{
    crate::api_spec::conn_vocab::trans::lemma_keeps_later_refl(m.conn);
    crate::api_spec::conn_vocab::trans::lemma_crypto_kept_same(m.conn);
    broadcast use crate::api_spec::ld_run::group_ld_grew;

    crate::api_spec::conn_rx::lemma_rx_run_refl(m.conn);
    crate::api_spec::conn_rx::lemma_turned_refl(m.conn);
    reveal(h3s_step_pump);
    reveal(crate::api_spec::h3s_ensures::h3s_talked);
    reveal(h3s_pump_emits);
    reveal(conn_rec_kept);
    reveal(crate::api_spec::h3s_closes::h3s_pump_closes);
    crate::h3s_once::lemma_once_same(m, m);
    let evs = event_views(m.conn.v_events_spec());
    assert(evs =~= Seq::<SpecStreamEvent>::empty());
    reveal(crate::api_spec::h3s_closes::h3s_run);
    reveal(crate::api_spec::h3s_ensures::h3s_fed_em);
    reveal(crate::api_spec::h3s_closes::h3s_pump_closes);
    reveal(crate::api_spec::h3s_closes::h3s_held_on);
    reveal(crate::api_spec::h3s_closes::h3s_cut);
    assert(crate::api_spec::h3s_ensures::h3s_fed_em(m.h3, m.emitted, evs, m.h3, m.emitted));
    if m.started {
        assert(crate::api_spec::h3s_closes::h3s_run_by(m.h3, evs, m.h3, m.conn, m.conn, seq![m.h3], Seq::empty()));
        assert(crate::api_spec::h3s_closes::h3s_run(m.h3, evs, m.h3, m.conn, m.conn));
        assert(crate::api_spec::h3s_closes::h3s_pump_from(m, m.h3));
    }
}

/// `on_datagram`, wherever `Connection::on_datagram` is met and its result cannot carry h3 yet.
pub proof fn sat_h3s_on_datagram(
    c: SpecConn,
    c1: SpecConn,
    path: PathId,
    datagram_len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
) -> (r: (SpecH3Server, SpecH3Server))
    requires
        conn_step_on_datagram(c, c1, path, datagram_len, packets, error, now, rand),
        h3s_conn_refl(c1),
        h3s_silent(c),
        h3s_silent(c1),
        !h3s_can_start(c1),
    ensures
        r == (h3s_around(c), h3s_around(c1)),
        h3s_inv(r.0) && h3s_inv(r.1),
        h3s_step_on_datagram(r.0, r.1, path, datagram_len, packets, error, now, rand, Seq::empty(), Seq::empty()),
{
    let v = h3s_around(c);
    let m = h3s_around(c1);
    sat_h3s_fresh(c);
    sat_h3s_pump(c1);
    assert(h3s_on_datagram_mid(v, m, m, path, datagram_len, packets, error, now, rand, Seq::empty(), Seq::empty()));
    reveal(h3s_step_on_datagram);
    (v, m)
}

/// `on_timeout`, wherever `Connection::on_timeout` is met and its result cannot carry h3 yet.
pub proof fn sat_h3s_on_timeout(c: SpecConn, c1: SpecConn, now: u64, rand: Seq<u8>) -> (r: (SpecH3Server, SpecH3Server))
    requires
        conn_step_on_timeout(c, c1, now, rand),
        h3s_conn_refl(c1),
        h3s_silent(c),
        h3s_silent(c1),
        !h3s_can_start(c1),
    ensures
        r == (h3s_around(c), h3s_around(c1)),
        h3s_inv(r.0) && h3s_inv(r.1),
        h3s_step_on_timeout(r.0, r.1, now, rand, Seq::empty(), Seq::empty()),
{
    let v = h3s_around(c);
    let m = h3s_around(c1);
    sat_h3s_fresh(c);
    sat_h3s_pump(c1);
    reveal(h3s_step_on_timeout);
    assert(conn_step_on_timeout(v.conn, m.conn, now, rand) && h3s_conn_only(v, m) && h3s_step_pump(
        m,
        m,
        Seq::empty(),
        Seq::empty(),
    ));
    (v, m)
}

/// `send_response` while earlier output waits: refused `Busy`, nothing moves.
pub proof fn sat_h3s_send_response(c: SpecConn, id: u64, resp: SpecResponse, fin: bool) -> (r: SpecH3Server)
    requires
        h3s_conn_refl(c),
        h3s_silent(c),
    ensures
        h3_load_ok(r.h3),
        r.conn == c,
        !r.started,
        h3s_inv(r),
        h3s_step_send_response(r, r, id, resp, fin, Seq::empty(), Seq::empty(), Err(SendError::Busy)),
        allowed_h3s_send_err(r, id, resp, fin, SendError::Busy),
{
    crate::api_spec::conn_rx::lemma_rx_run_refl(c);
    crate::api_spec::conn_rx::lemma_still_refl(c);
    crate::api_spec::conn_rx::lemma_turned_refl(c);
    crate::api_spec::conn_on::lemma_on_refl(c);
    crate::api_spec::conn_fed::lemma_fed_kept(c, c, None, 0);
    reveal(h3s_step_send_response);
    crate::conn::lemma_rec_kept_refl(c);
    let p = SpecPending { id: 1, data: Seq::empty(), off: 0, fin: false };
    sat_h3s_fresh(c);
    reveal(h3s_held_at);
    reveal(h3s_asked);
    let r = SpecH3Server { pending: seq![p], ..h3s_around(c) };
    assert(r.pending.drop_last() =~= Seq::<SpecPending>::empty());
    reveal_with_fuel(h3s_pending_bytes, 2);
    assert(h3s_pending_bytes(Seq::<SpecPending>::empty()) == 0);
    lemma_sat_bytes(r);
    assert(r.pending[0].id != 3);
    assert(crate::api_spec::h3s_view::pend_live(r.conn, r.pending)) by {
        reveal(crate::api_spec::h3s_view::pend_live);
    }
    crate::h3s_rxall::lemma_rx_unread(r);
    crate::h3s_over::lemma_left_unread(r);
    crate::h3s_heard::lemma_heard_unread(r);
    crate::h3s_quits::lemma_quits_view_init(r);
    crate::h3s_rejects::lemma_rejects_none_yet(c, r.emitted);
    crate::h3s_once::lemma_roomed_none(r);
    r
}

/// `send_body` while earlier output waits: refused `Busy`, nothing moves.
pub proof fn sat_h3s_send_body(c: SpecConn, id: u64, data: Seq<u8>, fin: bool) -> (r: SpecH3Server)
    requires
        h3s_conn_refl(c),
        h3s_silent(c),
    ensures
        h3_load_ok(r.h3),
        r.conn == c,
        !r.started,
        h3s_inv(r),
        h3s_step_send_body(r, r, id, data, fin, Seq::empty(), Seq::empty(), Err(SendError::Busy)),
        allowed_h3s_body_err(r, id, data, SendError::Busy),
{
    crate::api_spec::conn_rx::lemma_rx_run_refl(c);
    crate::api_spec::conn_rx::lemma_turned_refl(c);
    crate::api_spec::conn_on::lemma_on_refl(c);
    crate::api_spec::conn_fed::lemma_fed_kept(c, c, None, 0);
    reveal(h3s_step_send_body);
    reveal(conn_rec_kept);
    crate::conn::lemma_rec_kept_refl(c);
    let p = SpecPending { id: 1, data: Seq::empty(), off: 0, fin: false };
    sat_h3s_fresh(c);
    reveal(h3s_held_at);
    reveal(h3s_asked);
    let r = SpecH3Server { pending: seq![p], ..h3s_around(c) };
    assert(r.pending.drop_last() =~= Seq::<SpecPending>::empty());
    reveal_with_fuel(h3s_pending_bytes, 2);
    assert(h3s_pending_bytes(Seq::<SpecPending>::empty()) == 0);
    crate::h3s_once::lemma_once_same(r, r);
    lemma_sat_bytes(r);
    assert(r.pending[0].id != 3);
    assert(crate::api_spec::h3s_view::pend_live(r.conn, r.pending)) by {
        reveal(crate::api_spec::h3s_view::pend_live);
    }
    crate::h3s_rxall::lemma_rx_unread(r);
    crate::h3s_over::lemma_left_unread(r);
    crate::h3s_heard::lemma_heard_unread(r);
    crate::h3s_quits::lemma_quits_view_init(r);
    crate::h3s_rejects::lemma_rejects_none_yet(c, r.emitted);
    crate::h3s_once::lemma_roomed_none(r);
    r
}

/// `shutdown` before h3 starts: nothing moves.
pub proof fn sat_h3s_shutdown(c: SpecConn) -> (r: SpecH3Server)
    requires
        h3s_silent(c),
    ensures
        r == h3s_around(c),
        h3s_inv(r),
        h3s_step_shutdown(r, r, Seq::empty(), Seq::empty()),
{
    crate::api_spec::conn_rx::lemma_rx_run_refl(c);
    crate::api_spec::conn_rx::lemma_turned_refl(c);
    crate::api_spec::conn_on::lemma_on_refl(c);
    crate::api_spec::conn_fed::lemma_fed_kept(c, c, None, 0);
    reveal(h3s_step_shutdown);
    reveal(conn_rec_kept);
    crate::conn::lemma_rec_kept_refl(c);
    lemma_keeps_later_refl(c);
    lemma_keeps_later_crypto_kept(c, c);
    lemma_keeps_later_live_drained(c, c);
    sat_h3s_fresh(c);
    h3s_around(c)
}

/// `H3ServerApi` is satisfiable relative to `ConnApi` (§7.3): `accept` by no connection (always) or by a fresh glue
/// around an accepted one; every other method by the lemmas above, each from its connection step. Assembled here for
/// one connection step per method; `ConnApi`'s witness (Task 20) supplies the premises.
#[allow(non_snake_case)]
pub proof fn sat_H3ServerApi(
    c: SpecConn,
    cp: SpecConn,
    ct: SpecConn,
    now: u64,
    rand: Seq<u8>,
    resp: SpecResponse,
    cd: SpecConn,
    path: PathId,
    datagram_len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    cr: SpecConn,
    keys: Seq<Option<crate::aead::SpecKeyPair>>,
    d: Seq<u8>,
)
    requires
        h3s_conn_refl(c),
        h3s_silent(c),
        h3s_silent(cp),
        h3s_silent(ct),
        conn_step_poll_transmit(c, cp, now, None),
        !crate::conn::v_has_records(c) ==> !crate::conn::v_has_records(cp),
        conn_step_on_timeout(c, ct, now, rand),
        h3s_conn_refl(ct),
        !h3s_can_start(c),
        !h3s_can_start(ct),
    ensures
        h3s_fresh(h3s_around(c)) && h3s_inv(h3s_around(c)),
        h3s_step_pump(h3s_around(c), h3s_around(c), Seq::empty(), Seq::empty()),
        h3s_step_transmit(h3s_around(c), h3s_around(cp), now, None),
        h3s_step_on_timeout(
            h3s_around(c),
            h3s_around(ct),
            now,
            rand,
            Seq::empty(),
            Seq::empty(),
        ),
        h3s_step_shutdown(h3s_around(c), h3s_around(c), Seq::empty(), Seq::empty()),
        // `on_datagram` and `refeed`, wherever the connection's relation is met.
        conn_step_on_datagram(c, cd, path, datagram_len, packets, error, now, rand) && h3s_conn_refl(cd) && h3s_silent(cd) && !h3s_can_start(cd) ==> h3s_step_on_datagram(
            h3s_around(c), h3s_around(cd), path, datagram_len, packets, error, now, rand, Seq::empty(), Seq::empty(),
        ),
        crate::api_spec::pipe_step::refeed_step(c, keys, d, path, now, rand, cr) && h3s_silent(cr) ==> h3s_step_refeed(
            h3s_around(c), keys, d, path, now, rand, h3s_around(cr),
        ),
{
    if conn_step_on_datagram(c, cd, path, datagram_len, packets, error, now, rand) && h3s_conn_refl(cd) && h3s_silent(cd) && !h3s_can_start(cd) {
        let _ = sat_h3s_on_datagram(c, cd, path, datagram_len, packets, error, now, rand);
    }
    if crate::api_spec::pipe_step::refeed_step(c, keys, d, path, now, rand, cr) && h3s_silent(cr) {
        let _ = sat_h3s_refeed(c, keys, d, path, now, rand, cr);
    }
    sat_h3s_fresh(c);
    sat_h3s_pump(c);
    sat_h3s_transmit(c, cp, now, None);
    sat_h3s_on_timeout(c, ct, now, rand);
    sat_h3s_shutdown(c);
}

} // verus!
