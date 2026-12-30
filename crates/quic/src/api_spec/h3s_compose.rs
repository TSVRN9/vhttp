//! `H3ServerApi`'s step relations (design §9.6, §9.10, controller's call): each composes the connection's step
//! (`conn_step_*`, pipe_step.rs) with the glue's own ensures (h3s_ensures.rs, today's `H3Server` text), with the
//! frame: what the op does not name is unchanged. Composed relations are opaque (spike S8, finding 4).
use vstd::prelude::*;

use super::conn_step::*;
#[allow(unused_imports)]
use crate::conn::*;
use super::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use super::h3s_closes::h3s_pump_closes;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::h3s_once::h3s_once;
use super::h3s_ensures::*;
#[allow(unused_imports)]
use h3::api_spec::h3_view::SpecH3;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use h3::api_spec::h3_vocab::v_frame;
use super::h3s_view::{SpecH3Server, SpecRefusal};
use super::pipe_step::*;
use crate::aead::SpecKeyPair;
use crate::datagram::{PathId, SpecOutDatagram, SpecPlain};
use crate::h3_server_api::SendError;
use crate::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::h3_server_api::{events_drained, h3s_body_taken, table_stood};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::h3s_event::app_grew;
#[allow(unused_imports)]
use super::conn_vocab::*;
use h3::conn::SpecOutput;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::conn::{body_piece_outs, goaway_id, writes_on};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::frame::spec_frame_bytes;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use wire::varint::spec_varint;
use h3::message::SpecResponse;
#[allow(unused_imports)]
use h3::codes::{FRAME_GOAWAY, H3_REQUEST_CANCELLED};

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use super::conn_paths::conn_paths_kept;
#[cfg(verus_keep_ghost)]
use super::conn_rx::{conn_rx_run, conn_turned};
verus! {

/// Only the connection moved: h3, the pending queue, the write history and the reset ID set are as they were. Every
/// connection call `H3ServerApi` forwards for the TLS glue (`crypto_read`, `crypto_write`, `on_peer_params`,
/// `on_handshake_complete`, `on_tls_alert`, `poll_cid_updates`, `close`) is `conn_step_<op>(old.conn, new.conn, ..)`
/// with this frame.
pub open spec fn h3s_conn_only(old: SpecH3Server, new: SpecH3Server) -> bool {
    new == (SpecH3Server { conn: new.conn, ..old })
}

/// `pump`: H3Server's ensures, the closes h3's errors make, and no response is refused in it.
#[verifier::opaque]
pub open spec fn h3s_step_pump(old: SpecH3Server, new: SpecH3Server, a0: Seq<AppEvent>, a1: Seq<AppEvent>) -> bool {
    &&& new.parts == old.parts
    &&& h3s_ensures_pump(old, new, a0, a1)
    &&& new.refused == old.refused
    // N7 (COORD-R3): the connection's paths kept.
    &&& conn_paths_kept(old.conn, new.conn)
    // RFC 9000 §9.3: nor is another taken for the one sent on.
    &&& new.conn.paths == old.conn.paths
    // Nor does it arm or clear the redraw of a connection ID, or move what makes one owed.
    &&& new.conn.redraw_at == old.conn.redraw_at
    &&& new.conn.hs.peer_tp == old.conn.hs.peer_tp
    &&& new.conn.live.complete == old.conn.live.complete
    // What h3 emitted, exactly.
    &&& h3s_pump_emits(old, new)
    // S3 (RFC 9114 §8): an HTTP/3 or QPACK connection error h3 reports closes with exactly its code, and nothing else
    // the pump does closes but the start gate.
    &&& h3s_pump_closes(old, new)
    // RFC 9114 §4.1: a request the application was given, answered or refused, never comes back.
    &&& h3s_once(old, new)
}

/// An application call on stream `id`, for the rest of h3: every other stream's state and history kept, `id`'s history
/// too, our control stream, and h3 neither closed nor reopened, with no GOAWAY sent.
pub open spec fn h3s_app_call(h0: SpecH3, h1: SpecH3, id: u64) -> bool {
    &&& v_frame(h0, h1, Some(id))
    &&& h1.v_req_hist(id) == h0.v_req_hist(id)
    &&& h1.v_closed() == h0.v_closed()
    &&& h1.v_ctrl_bytes() == h0.v_ctrl_bytes()
    &&& h1.v_goaways() == h0.v_goaways()
}

/// `on_datagram`: the connection's step on the packets, then `pump` from there.
pub open spec fn h3s_on_datagram_mid(
    old: SpecH3Server,
    m: SpecH3Server,
    new: SpecH3Server,
    path: PathId,
    datagram_len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
    a0: Seq<AppEvent>,
    a1: Seq<AppEvent>,
) -> bool {
    &&& conn_step_on_datagram(old.conn, m.conn, path, datagram_len, packets, error, now, rand)
    &&& h3s_conn_only(old, m)
    &&& h3s_step_pump(m, new, a0, a1)
}

#[verifier::opaque]
pub open spec fn h3s_step_on_datagram(
    old: SpecH3Server,
    new: SpecH3Server,
    path: PathId,
    datagram_len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
    a0: Seq<AppEvent>,
    a1: Seq<AppEvent>,
) -> bool {
    &&& h3s_ensures_on_datagram(old, new, path, datagram_len, packets, error, now, rand, a0, a1)
    &&& exists|m: SpecH3Server| #[trigger]
        h3s_on_datagram_mid(old, m, new, path, datagram_len, packets, error, now, rand, a0, a1)
}

/// `on_timeout`: the connection's timers, then `pump`.
#[verifier::opaque]
pub open spec fn h3s_step_on_timeout(
    old: SpecH3Server,
    new: SpecH3Server,
    now: u64,
    rand: Seq<u8>,
    a0: Seq<AppEvent>,
    a1: Seq<AppEvent>,
) -> bool {
    &&& h3s_ensures_on_timeout(old, new, now, rand, a0, a1)
    &&& exists|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.conn, m.conn, now, rand) && h3s_conn_only(old, m)
        && h3s_step_pump(m, new, a0, a1)
}

/// `transmit`: the connection's `poll_transmit` (protection is `QuicServerApi`'s, under its keys); nothing else moves.
#[verifier::opaque]
pub open spec fn h3s_step_transmit(old: SpecH3Server, new: SpecH3Server, now: u64, r: Option<SpecOutDatagram>) -> bool {
    &&& conn_step_poll_transmit(old.conn, new.conn, now, r)
    &&& h3s_conn_only(old, new)
    // A send leaves recovery's queue empty, if it was.
    &&& !crate::conn::v_has_records(old.conn) ==> !crate::conn::v_has_records(new.conn)
    // RFC 9114 §4.1.1: a request rejected was answered nothing.
    &&& r matches Some(d) ==> crate::h3s_rejects::packets_unsaid(new.emitted, d.packets)
}

/// `send_response`: H3Server's ensures, and more.
#[verifier::opaque]
pub open spec fn h3s_step_send_response(
    old: SpecH3Server,
    new: SpecH3Server,
    id: u64,
    resp: SpecResponse,
    fin: bool,
    a0: Seq<AppEvent>,
    a1: Seq<AppEvent>,
    r: Result<(), SendError>,
) -> bool {
    // A response given in parts (`send_body` goes on) is on record.
    &&& new.parts == if r is Ok && !fin { old.parts.insert(id) } else { old.parts }
    &&& h3s_ensures_send_response(old, new, id, resp, fin, a0, a1, r)
    // A request is cancelled for a refused response only here.
    &&& new.refused == if r == Err::<(), SendError>(SendError::Rejected) && !old.h3.v_closed() && old.h3.v_req_answerable(id) {
        old.refused.insert(id, SpecRefusal { req: old.held[id], resp, fin })
    } else {
        old.refused
    }
    // Nothing reaches h3 from the peer.
    &&& new.heard == old.heard
    // An accepted response answers the request the stream's bytes carry, and is the first thing written on it.
    &&& r is Ok ==> h3s_answers(old, id) && old.h3.v_req_answerable(id)
    // So does a refused one, if the request could still be answered.
    &&& r == Err::<(), SendError>(SendError::Rejected) && !old.h3.v_closed() && old.h3.v_req_answerable(id) ==> h3s_answers(old, id)
    // C34 (ruling COORD-R6): a response not refused `Busy` answers the request: its held head goes, and h3 no longer
    // lets it be answered (ruling REJ-R1: nothing is left owed).
    &&& r != Err::<(), SendError>(SendError::Busy) ==> new.held == old.held.remove(id) && (!new.h3.v_req_answerable(id)
        || new.h3.v_closed())
    &&& r == Err::<(), SendError>(SendError::Busy) ==> new.held == old.held
    // ruling REJ-R1: a refused response to a request h3 let the application answer cancels the
    // request (RFC 9114 §4.1.1): the transport resets the stream and stops its receiving part, H3_REQUEST_CANCELLED.
    &&& r == Err::<(), SendError>(SendError::Rejected) && !old.h3.v_closed() && old.h3.v_req_answerable(id)
        ==> h3s_cancel_conn(old.conn, new.conn, id)
    // N7 (COORD-R3): the connection's paths kept.
    &&& conn_paths_kept(old.conn, new.conn)
    // The call closes nothing and ends no close.
    &&& new.conn.lc == old.conn.lc
    &&& new.conn.redraw_at == old.conn.redraw_at
    &&& new.conn.hs.peer_tp == old.conn.hs.peer_tp
    &&& new.conn.live.complete == old.conn.live.complete
    // Every event of the streams was fed to h3 before, and still is.
    &&& events_drained(old.conn, new.conn)
    &&& table_stood(old.conn, new.conn)
    // No timer moves to a time `on_timeout` has passed (`shell::wake`).
    &&& new.conn.v_keeps_later(old.conn)
    // A GOAWAY sent stays sent.
    &&& h3s_h3_called(old.h3, new.h3)
    // The other requests stay as they were.
    &&& h3s_app_call(old.h3, new.h3, id)
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.1
//# When a server abandons a response after partial processing, it SHOULD abort its response stream with the error
//# code H3_REQUEST_CANCELLED.
/// ruling REJ-R1: the connection steps of a cancelled request on stream `id` (RFC 9114 §4.1.1,
/// "abruptly terminating any directions of a stream that are still open"): our sending part reset and the peer's
/// stopped, both with H3_REQUEST_CANCELLED, then the stream released if h3 let go of it. Ruling RSF-R1: the reset step
/// leaves RESET_STREAM with H3_REQUEST_CANCELLED pending for `id` unless its sending part was already reset or finished
/// (`conn_reset_queued`), and the stop step a STOP_SENDING with it while data may still arrive (`conn_stop_queued`).
pub open spec fn h3s_cancel_mid(c0: SpecConn, ca: SpecConn, cb: SpecConn, c1: SpecConn, id: u64) -> bool {
    &&& conn_step_stream_reset(c0, ca, id, H3_REQUEST_CANCELLED)
    &&& conn_step_stream_stop_sending(ca, cb, id, H3_REQUEST_CANCELLED)
    &&& (c1 == cb || conn_step_stream_release(cb, c1, id))
}

/// Ruling RSF-R2: at the end state `c1` the cancelled stream still has its RESET_STREAM (the code and the final size)
/// and its STOP_SENDING pending, as `conn_reset_queued` (from `c0`) and `conn_stop_queued` (from `ca`, the state the
/// stop step began in) say, whether or not `id` was released: stop and release keep every pending frame.
pub open spec fn h3s_cancel_conn(c0: SpecConn, c1: SpecConn, id: u64) -> bool {
    exists|ca: SpecConn, cb: SpecConn|
        #[trigger] h3s_cancel_mid(c0, ca, cb, c1, id) && conn_reset_queued(c0, c1, id, H3_REQUEST_CANCELLED)
            && conn_stop_queued(ca, c1, id, H3_REQUEST_CANCELLED)
}

/// `h3s_cancel_conn`'s end-state clauses follow from the steps: `conn_step_stream_stop_sending` keeps `reset_pending`
/// and `conn_step_stream_release` (`release_step`) every pending frame (ruling RSF-R2).
pub proof fn lemma_cancel_pending(c0: SpecConn, ca: SpecConn, cb: SpecConn, c1: SpecConn, id: u64)
    requires
        h3s_cancel_mid(c0, ca, cb, c1, id),
    ensures
        conn_reset_queued(c0, c1, id, H3_REQUEST_CANCELLED),
        conn_stop_queued(ca, c1, id, H3_REQUEST_CANCELLED),
        h3s_cancel_conn(c0, c1, id),
{
    if c1 != cb {
        match (cb.streams.streams, c1.streams.streams) {
            (Some(sb), Some(s1)) => {
                assert(conn_release_step(cb, c1, id));
                assert forall|j: u64| #[trigger] s1.reset_pending(j) == sb.reset_pending(j) by {}
                assert forall|j: u64| #[trigger] s1.stop_pending(j) == sb.stop_pending(j) by {}
            },
            _ => {},
        }
    }
}

/// `a` is the output of the first `n` bytes of `data` as one body piece, FIN with the last.
pub open spec fn h3s_body_piece(a: Seq<SpecOutput>, id: u64, data: Seq<u8>, fin: bool, n: usize) -> bool {
    body_piece_outs(a, id, data.take(n as int), fin && n == data.len())
}

/// `send_body` (ruling H34-R5, as quiche's `send_body` and quinn's `write`): at most `H3S_BODY_CHUNK` bytes of `data`
/// are taken, and their count returned; h3 is given those bytes, with FIN only if they are all of `data` (`fin`); a
/// refusal logs nothing. Refused `Busy` (h3 not called) while earlier output waits, as `send_response`. Hand-written:
/// the old `H3Server` has no `send_body`, so no generated stand-in exists.
#[verifier::opaque]
pub open spec fn h3s_step_send_body(
    old: SpecH3Server,
    new: SpecH3Server,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    a0: Seq<AppEvent>,
    a1: Seq<AppEvent>,
    r: Result<usize, SendError>,
) -> bool {
    &&& parts_kept(old.parts, new.parts, id)
    &&& new.v_conn_spec().v_out_log() == old.v_conn_spec().v_out_log()
    &&& new.v_started_spec() == old.v_started_spec()
    &&& app_grew(a0, a1)
    &&& r is Err && r->Err_0 == SendError::Busy ==> new.v_h3_spec() == old.v_h3_spec()
        && new.v_conn_spec() == old.v_conn_spec() && !old.v_idle_spec()
    &&& old.v_idle_spec() == !(r is Err && r->Err_0 == SendError::Busy)
    // h3's piece is what was logged: the bytes taken, FIN with the last; a refusal logs nothing.
    &&& r is Ok ==> r->Ok_0 == h3s_body_taken(data.len()) && exists|a: Seq<SpecOutput>|
        #[trigger] h3s_body_piece(a, id, data, fin, r->Ok_0)
            && forall|j: u64| #[trigger] new.v_emitted(j) == old.v_emitted(j) + writes_on(a, j)
    &&& r is Err ==> forall|j: u64| #[trigger] new.v_emitted(j) == old.v_emitted(j)
    // No stream event is left where none waited.
    &&& events_drained(old.conn, new.conn)
    &&& table_stood(old.conn, new.conn)
    &&& crate::conn::conn_rec_kept(old.v_conn_spec(), new.v_conn_spec())
    &&& new.v_conn_spec().v_crypto_kept(old.v_conn_spec())
    &&& v_drained_kept(new.v_conn_spec(), old.v_conn_spec())
    // N9 (SCT-R10): no connection call it makes touches the CIDs.
    &&& new.v_conn_spec().cids == old.v_conn_spec().cids
    // The handshake deadline stays accept's.
    &&& new.v_conn_spec().hs.hs_dl == old.v_conn_spec().hs.hs_dl
    // No datagram goes out here, and our transport parameters are accept's (`quic::conn::tokens_kept`).
    &&& crate::conn::sent_same(old.v_conn_spec(), new.v_conn_spec())
    // The peer's transport parameters stay, and the stream table goes only when the connection leaves Open.
    &&& new.v_conn_spec().hs.peer_tp == old.v_conn_spec().hs.peer_tp
    &&& crate::api_spec::crypto_log::hs_same(old.v_conn_spec(), new.v_conn_spec())
    &&& conn_no_revival(old.v_conn_spec(), new.v_conn_spec())
    &&& crate::conn::conn_rx_ended(old.v_conn_spec(), new.v_conn_spec())
    // Master clause A1: no frame received, and what was read of each stream is still read (api_spec/conn_rx.rs).
    &&& conn_rx_run(old.v_conn_spec(), new.v_conn_spec(), Seq::empty())
    // E6: what waits to be read is no further from it (api_spec/conn_rx.rs).
    &&& conn_turned(old.v_conn_spec(), new.v_conn_spec())
    &&& new.refused == old.refused
    // No send completes the handshake (RFC 9001 §4.1.2).
    &&& new.conn.v_live(crate::payload::PacketKind::OneRtt) == old.conn.v_live(crate::payload::PacketKind::OneRtt)
    // Nothing reaches h3 from the peer.
    &&& new.heard == old.heard
    // N7 (COORD-R3): the connection's paths kept.
    &&& conn_paths_kept(old.conn, new.conn)
    // The call closes nothing and ends no close.
    &&& new.conn.lc == old.conn.lc
    &&& new.conn.redraw_at == old.conn.redraw_at
    &&& new.conn.hs.peer_tp == old.conn.hs.peer_tp
    &&& new.conn.live.complete == old.conn.live.complete
    // A GOAWAY sent stays sent.
    &&& h3s_h3_called(old.h3, new.h3)
    // Every request waiting for the application still waits, and the other streams stay as they were.
    &&& new.held == old.held
    &&& h3s_app_call(old.h3, new.h3, id)
    // No request comes back to the application.
    &&& h3s_once(old, new)
    // The histories go on, and nothing is sent (api_spec/conn_on.rs).
    &&& crate::api_spec::conn_on::conn_on(old.v_conn_spec(), new.v_conn_spec())
    &&& new.v_conn_spec().paths.paths == old.v_conn_spec().paths.paths
    // No event waits for h3 that did not before.
    &&& crate::api_spec::conn_rx::no_events(old.v_conn_spec(), new.v_conn_spec())
    // RFC 9002: loss recovery takes no step.
    &&& crate::conn::conn_rec_same(old.v_conn_spec(), new.v_conn_spec())
    // Nothing is received (api_spec/conn_fed.rs).
    &&& crate::api_spec::conn_fed::conn_fed(old.v_conn_spec(), new.v_conn_spec(), None, 0)
    &&& new.v_conn_spec().now == old.v_conn_spec().now
}

/// Only stream `id` may have joined those whose response is given in parts.
pub open spec fn parts_kept(p0: Set<u64>, p1: Set<u64>, id: u64) -> bool {
    p1 == p0 || p1 == p0.insert(id)
}

/// The GOAWAY frame naming request `id` (RFC 9114 §7.2.6).
pub open spec fn h3s_goaway_bytes(id: u64) -> Seq<u8> {
    spec_frame_bytes(FRAME_GOAWAY, spec_varint(id))
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
//# Endpoints initiate the graceful shutdown of an HTTP/3 connection by sending a GOAWAY frame.
/// `shutdown`: h3's GOAWAY, owed to our control stream (stream 3) and as much of the queue as fits written. Once it
/// returns, a started h3 has told the client (`h3s_h3_told`); the first time, by one GOAWAY frame naming the ID one past
/// the highest accepted request, appended to the control stream's bytes. The connection moves as for `send_body`.
#[verifier::opaque]
pub open spec fn h3s_step_shutdown(old: SpecH3Server, new: SpecH3Server, a0: Seq<AppEvent>, a1: Seq<AppEvent>) -> bool {
    &&& new.parts == old.parts
    &&& h3s_ensures_shutdown(old, new, a0, a1)
    &&& new.refused == old.refused
    // Nothing reaches h3 from the peer.
    &&& new.heard == old.heard
    &&& new.held == old.held
    &&& new.h3.v_closed() == old.h3.v_closed()
    &&& new.h3.v_highest_accepted() == old.h3.v_highest_accepted()
    &&& h3s_h3_called(old.h3, new.h3)
    // A GOAWAY touches no request.
    &&& v_frame(old.h3, new.h3, None)
    &&& new.started ==> h3s_h3_told(new.h3)
    // What h3 wrote on our control stream was emitted there, nothing else.
    &&& h3s_own_kept(old, new)
    &&& old.started && !h3s_h3_told(old.h3) ==> {
        let id = goaway_id(old.h3.v_highest_accepted(), Seq::empty());
        &&& new.h3.v_goaways() == seq![id as u64]
        &&& new.v_emitted(3) == old.v_emitted(3) + h3s_goaway_bytes(id as u64)
    }
    &&& old.v_emitted(3).is_prefix_of(new.v_emitted(3))
    // Nothing is written on any other stream.
    &&& forall|j: u64| j != 3 ==> #[trigger] new.v_emitted(j) == old.v_emitted(j)
    // The connection's frame.
    &&& new.conn.v_keeps_later(old.conn)
    &&& events_drained(old.conn, new.conn)
    &&& table_stood(old.conn, new.conn)
    &&& new.conn.v_crypto_kept(old.conn)
    &&& v_drained_kept(new.conn, old.conn)
    &&& new.conn.cids == old.conn.cids
    &&& new.conn.hs.hs_dl == old.conn.hs.hs_dl
    // No datagram goes out here, and our transport parameters are accept's (`quic::conn::tokens_kept`).
    &&& crate::conn::sent_same(old.conn, new.conn)
    &&& new.conn.hs.peer_tp == old.conn.hs.peer_tp
    &&& crate::api_spec::crypto_log::hs_same(old.conn, new.conn)
    &&& conn_no_revival(old.conn, new.conn)
    &&& crate::conn::conn_rx_ended(old.conn, new.conn)
    // Master clause A1: no frame received, and what was read of each stream is still read (api_spec/conn_rx.rs).
    &&& conn_rx_run(old.conn, new.conn, Seq::empty())
    // E6: what waits to be read is no further from it (api_spec/conn_rx.rs).
    &&& conn_turned(old.conn, new.conn)
    &&& conn_paths_kept(old.conn, new.conn)
    // The call closes nothing and ends no close.
    &&& new.conn.lc == old.conn.lc
    &&& new.conn.redraw_at == old.conn.redraw_at
    &&& new.conn.hs.peer_tp == old.conn.hs.peer_tp
    &&& new.conn.live.complete == old.conn.live.complete
}

/// `pipeline::receive` on the connection (the first half of `QuicServerApi::receive`): only the connection moves.
#[verifier::opaque]
pub open spec fn h3s_step_receive(
    old: SpecH3Server,
    keys: Seq<Option<SpecKeyPair>>,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    new: SpecH3Server,
) -> bool {
    &&& pipe_receive_step(old.conn, keys, d, path, now, rand, new.conn)
    &&& h3s_conn_only(old, new)
}

/// `pipeline::refeed_one_rtt` on the connection: only the connection moves.
#[verifier::opaque]
pub open spec fn h3s_step_refeed(
    old: SpecH3Server,
    keys: Seq<Option<SpecKeyPair>>,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    new: SpecH3Server,
) -> bool {
    &&& refeed_step(old.conn, keys, d, path, now, rand, new.conn)
    &&& h3s_conn_only(old, new)
}

/// The connection's view, for callers that only name the glue's.
pub open spec fn h3s_conn(s: SpecH3Server) -> SpecConn {
    s.conn
}

} // verus!
