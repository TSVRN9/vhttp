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
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_api::next_timeout_ok;
use crate::api_spec::conn_step::*;
use crate::api_spec::conn_view::*;
#[allow(unused_imports)]
use crate::api_spec::conn_vocab::*;
use crate::codes::MAX_CID_LEN;
#[cfg(verus_keep_ghost)]
use crate::handshake::local_tp_ok;
use wire::varint::VARINT_MAX;
use crate::conn::RAND_LEN;
use crate::datagram::{OutDatagram, PathId, PlainPacket, SpecOutDatagram, SpecPlain};
#[cfg(verus_keep_ghost)]
use crate::datagram::plain_wf;
#[cfg(verus_keep_ghost)]
use crate::conn::{conn_peer_inv, v_rec_backlog};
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
use crate::path::Paths;
#[cfg(verus_keep_ghost)]
use crate::recovery::Recovery;
#[cfg(verus_keep_ghost)]
use crate::send_stream::SendStream;
#[cfg(verus_keep_ghost)]
use crate::sent::SentPackets;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::sat::*;

verus! {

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
/// events, CID updates and registered reset tokens, the 1-RTT sent records and the 1-RTT receive ranges), so the drop
/// frees nothing that grows with the connection's history.
pub open spec fn conn_droppable(v: SpecConn) -> bool {
    &&& v.v_phase_spec() is Closed
    &&& v.v_closed_retired()
    &&& !v.v_td_pending()
    &&& v.v_events_spec().len() == 0
    &&& v.v_updates_spec().len() == 0
    &&& v.v_registered().len() == 0
    &&& v.v_sent(PacketKind::OneRtt).inflight_spec().len() == 0
    &&& v.v_recv(PacketKind::OneRtt).range_count() == 0
}

/// `crypto_drop` writes none of these (from its body: `crx_i`, `crx_h`, `crx_1` each `retire`d, nothing else).
pub open spec fn frame_crypto_drop(old: SpecConn, new: SpecConn) -> bool {
    &&& new.now == old.now
    &&& new.hs == old.hs
    &&& new.paths == old.paths
    &&& new.lc == old.lc
    &&& new.rec == old.rec
    &&& new.spaces == old.spaces
    &&& new.live == old.live
    &&& new.crypto.ctx_i == old.crypto.ctx_i
    &&& new.crypto.ctx_h == old.crypto.ctx_h
    &&& new.streams == old.streams
    &&& new.cids == old.cids
    &&& new.out_log == old.out_log
    &&& new.polled == old.polled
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
    &&& forall|k: PacketKind| #[trigger] new.v_live(k) == old.v_live(k)
    &&& forall|k: PacketKind| #[trigger] new.v_crypto_end_spec(k) == old.v_crypto_end_spec(k)
    &&& forall|k: PacketKind, p: nat| #[trigger] new.v_crypto_received(k, p) == old.v_crypto_received(k, p)
    &&& new.v_crypto_kept(old)
    &&& forall|k: PacketKind| #[trigger] v_crypto_drained(new, k)
    &&& forall|k: PacketKind| #[trigger] new.v_crypto_held(k) == 0
    &&& frame_crypto_drop(old, new)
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

    /// What callers may use of `wf` (§9.1): the view's invariants and the memory bound (T7).
    proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            conn_inv(self.view()),
            self.mem_len() <= conn_mem_cap(),
    ;

    /// A connection for this client's first Initial (`first`, from a datagram of `datagram_len` bytes on `path`).
    /// Nothing is processed or counted: the caller next hands the whole datagram to `on_datagram`. A Retry's
    /// parameters (RFC 9000 §7.3: original_destination_connection_id, retry_source_connection_id) arrive in `local_tp`
    /// (§9.11, fill SH-9).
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
        ensures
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
            old(b).n() - final(b).n() <= x_conn(plains_load(plains_view(packets@))),
    ;

    /// The next datagram to send, if any (at most `MAX_DATAGRAM` bytes produced).
    fn poll_transmit(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: Option<OutDatagram>)
        requires
            old(self).wf(),
            old(b).n() >= x_conn(crate::datagram::MAX_DATAGRAM as nat),
        ensures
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
    ;

    /// When `on_timeout` next has work: no later than every deadline it and `poll_transmit` act on (RFC 9000 §10.1,
    /// §10.2, §8.2.4; RFC 9002 §6.2), and later than any `now` all timers are later than.
    fn next_timeout(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            next_timeout_ok(self.view(), r),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn on_timeout(&mut self, now: u64, rand: &[u8; RAND_LEN], Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(self).wf(),
            conn_step_on_timeout(old(self).view(), final(self).view(), now, rand@),
            old(b).n() - final(b).n() <= x_conn(0),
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
            old(b).n() >= x_conn(data@.len()),
        ensures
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
            final(self).wf(),
            conn_step_crypto_drop(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// The client's transport parameters, as TLS delivered them (RFC 9000 §7.3, §7.4).
    fn on_peer_params(&mut self, tp: &TransportParams, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            peer_tp_wf(tp@),
            old(b).n() >= x_conn(0),
        ensures
            final(self).wf(),
            conn_step_on_peer_params(old(self).view(), final(self).view(), *tp, now),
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
            final(self).wf(),
            r.wf(),
            conn_step_poll_stream_events(old(self).view(), final(self).view(), Seq::empty(), r@),
            old(b).n() - final(b).n() <= x_conn(old(self).view().v_events_spec().len()),
    ;

    /// The routing updates queued, then the reset-token changes since the last poll, by move.
    fn poll_cid_updates(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<CidUpdate>)
        requires
            old(self).wf(),
            old(b).n() >= x_conn(cid_poll_bound(old(self).view())),
        ensures
            final(self).wf(),
            r.wf(),
            r@.len() <= cid_poll_bound(old(self).view()),
            conn_step_poll_cid_updates(old(self).view(), final(self).view(), Seq::empty(), r@),
            old(b).n() - final(b).n() <= x_conn(cid_poll_bound(old(self).view())),
    ;

    /// A datagram that matched no connection ended in `tail`, which may be this connection's peer's stateless reset
    /// token (RFC 9000 §10.3.1).
    fn on_reset_candidate(&mut self, tail: &[u8; 16], now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(self).wf(),
            conn_step_on_reset_candidate(old(self).view(), final(self).view(), tail@, now),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// The application closes the connection (RFC 9000 §10.2): the close triple is `conn_step_close`'s.
    fn close(&mut self, code: u64, app: bool, reason: &[u8], now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            code <= VARINT_MAX,
            old(b).n() >= x_conn(0),
        ensures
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
            r == conn_has_backlog(self.view()),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// D13: one bounded step of the stream backlog and the teardown slots (`B_PUMP` units of each share).
    fn backlog_step(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(self).wf(),
            conn_step_backlog_step(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// A Closed connection's Initial and Handshake spaces are discarded (RFC 9000 §10.2): their send contexts and
    /// stores move to their teardown slots in one bounded call (today's `Connection::discard_closed`). A no-op unless
    /// Closed.
    fn retire(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(self).wf(),
            conn_step_discard_closed(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// Drops a connection that holds nothing to free beyond its fixed buffers, in constant time.
    fn drop_empty(self, Tracked(b): Tracked<&mut Budget>)
        requires
            self.wf(),
            conn_droppable(self.view()),
            old(b).n() >= x_conn(0),
        ensures
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    // The getters (S8 [S8-4]): today's, each ensuring its value over the view.
    fn largest_pn(&self, k: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            r == self.view().v_recv(k).largest_spec(),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn phase(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Phase)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            r == self.view().v_phase_spec(),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn is_closed(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            r == (self.view().v_phase_spec() is Closed),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn is_live(&self, k: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            r == self.view().v_live(k),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn handshake_complete(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            r == self.view().v_live(PacketKind::OneRtt),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn now(&self, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            r == self.view().v_now_spec(),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn crypto_end(&self, k: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            r == self.view().v_crypto_end_spec(k),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn crypto_base(&self, k: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            r == self.view().v_crypto_base_spec(k),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// The unread in-order CRYPTO bytes of `level`.
    fn crypto_unread(&self, level: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            r == self.view().v_crypto_contiguous_spec(level) - self.view().v_crypto_base_spec(level),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn client_scid_len(&self, Tracked(b): Tracked<&mut Budget>) -> (r: usize)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            r == self.view().v_client_scid_spec().len(),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    fn local_params(&self, Tracked(b): Tracked<&mut Budget>) -> (r: &TransportParams)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            *r == self.view().hs.local_tp,
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// The peer's limit on our unidirectional streams, once the streams exist (RFC 9000 §4.6).
    fn peer_uni_limit(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            r == match self.view().streams.streams {
                Some(s) => Some(s.ids_spec().local_uni_limit_spec()),
                None => None,
            },
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// Path `q`'s validation state, if `q` is one of the connection's paths (RFC 9000 §8.2, §9).
    fn path_state(&self, q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: Option<PathState>)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            r == if self.view().v_has_path(q) {
                Some(self.view().paths.paths.state_spec(q))
            } else {
                None
            },
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// Some teardown slot holds something.
    fn teardown_pending(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            r == self.view().v_td_pending(),
            old(b).n() - final(b).n() <= x_conn(0),
    ;

    /// A stream has bytes or its FIN left to deliver.
    fn has_stream_backlog(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            r == self.view().v_stream_backlog(),
            old(b).n() - final(b).n() <= x_conn(0),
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
    // accept: a client Initial accepted into `z`.
    &&& plain_wf(sat_first(z.v_odcid_spec()))
    &&& conn_step_accept(sat_first(z.v_odcid_spec()), 1200, 0, 0, sat_rand(), tp, Some(z))
    // on_datagram: no packet on a path the connection does not have.
    &&& conn_step_on_datagram(z, z, 1, 0, Seq::empty(), None, 0, sat_rand())
    &&& conn_step_poll_transmit(z, z, 0, None)
    &&& next_timeout_ok(z, z.lc.lc.deadline_spec())
    &&& conn_step_on_timeout(z, z, 0, sat_rand())
    &&& 0 >= v_crypto_read_len(z, PacketKind::Initial, 0)
    &&& conn_step_crypto_read(z, z, PacketKind::Initial, 0, Seq::empty(), Seq::empty())
    &&& conn_step_crypto_write(z, z, PacketKind::Initial, Seq::empty())
    &&& !(z.v_phase_spec() is Open)
    &&& conn_step_crypto_drop(z, z)
    &&& peer_tp_wf(tp_peer@)
    &&& conn_step_on_peer_params(z, z, tp_peer, 0)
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
    let rec = Recovery::new();
    let recv_i = RecvPns::new(PacketKind::Initial);
    let recv_h = RecvPns::new(PacketKind::Handshake);
    let recv_1 = RecvPns::new(PacketKind::OneRtt);
    let sent_i = SentPackets::new();
    let sent_h = SentPackets::new();
    let sent_1 = SentPackets::new();
    let crx_i = CryptoStream::new();
    let crx_h = CryptoStream::new();
    let crx_1 = CryptoStream::new();
    let ctx_i = SendStream::new(0);
    let ctx_h = SendStream::new(0);
    let local_cids = LocalCids::new([0u8; 8], [0u8; 16]);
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
    };
    let ghost z = SpecConn {
        now: 0,
        hs: SpecHs { hs_path: 0, ids, local_tp: tp, peer_tp: None, hs_done: HsDone::No },
        paths: SpecPaths { paths, chal_used: 0, spin: false },
        lc: SpecLifecycle { lc, idle },
        rec,
        spaces: SpecSpaces {
            recv_i,
            recv_h,
            recv_1,
            sent_i,
            sent_h,
            sent_1,
            probe_i: false,
            probe_h: false,
            probe_1: false,
        },
        live: SpecLive { live_i: false, live_h: false, complete: false },
        crypto: SpecCrypto { crx_i, crx_h, crx_1, ctx_i, ctx_h },
        streams: SpecStreams { streams: None, dead: None, events: Seq::empty() },
        cids: SpecCids {
            local_cids,
            peer_cids,
            cid_updates: Seq::empty(),
            tokens_registered: Seq::empty(),
        },
        out_log: Seq::empty(),
        polled: Seq::empty(),
        rs: None,
    };
    let ghost zc = SpecConn { lc: SpecLifecycle { lc: lc_closed, idle }, ..z };
    proof {
        crx_i.lemma_wf();
        crx_h.lemma_wf();
        crx_1.lemma_wf();
        crate::ring::lemma_local_windows_ok(0, 0, 0, 0);
        assert(1u64 << 14 == 0x4000u64) by (bit_vector);
        assert(1u64 << 60 == 0x1000_0000_0000_0000u64) by (bit_vector);
        assert(local_tp_ok(tp@));
        assert(peer_tp_wf(tp_peer@));
        lemma_sat_conn(z, zc, tp, tp_peer);
    }
    (Ghost(z), Ghost(zc), tp, tp_peer)
}

} // verus!
