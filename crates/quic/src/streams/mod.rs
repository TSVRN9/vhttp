//! A connection's streams (RFC 9000 §2–4). Each frame naming a stream is checked against the
//! stream's type and our limits, opens peer streams implicitly (§3.2), and goes to that stream's
//! receiving or sending part. Connection receive credit counts each stream's final size, or else
//! its high-water mark, exactly once (§4.5). On the way out, `poll_frames` emits resets, stops,
//! credit updates and STREAM chunks within a byte budget and every flow control limit
//! (§4.1); the application writes, resets and stops streams through `write`, `reset` and
//! `stop_sending`. Sans-IO.
//!
//! Caller obligations (Phase 3d; stated here, not proven by this module):
//! - **Frames polled are frames sent.** Report every frame `poll_frames` returns to
//!   `on_frame_acked` or `on_frame_lost` once its packet is acknowledged or declared lost; one
//!   that is never transmitted is reported lost at once. For STREAM pieces this is proved, not
//!   only stated: `poll_frames` ensures each stream's `tx_flight` gains exactly the pieces it returns
//!   (`tx_gained`), `on_frame_acked`/`on_frame_lost` require the piece in flight unless the part was
//!   reset (`piece_in_flight`), and `Connection::wf`'s `pieces_ok` ties them (9b2 D10 (b)).
//! - **`start()` first.** Call `H3Conn::start` before delivering the first `StreamEvent` or
//!   calling `send_response`, so SETTINGS opens stream 3 (RFC 9114 §6.2.1, §7.2.4.2).
//! - **Every event, in order.** Pass each `StreamEvent` to `H3Conn` in the order pushed
//!   (`Data` to `on_stream_data`, `Reset` to `on_stream_reset`), so `H3Conn` has forgotten a
//!   stream by the time MAX_STREAMS re-credits it (2b obligation 1).
//! - **Abort signal.** When a `Reset` reaches a request stream whose response already went
//!   out (`send_open` false), `H3Conn` outputs nothing; tell the application that any
//!   `RequestBody` stream for that request was aborted (2b obligation 4). Every `Reset` is
//!   delivered, also after a local `stop_sending`.
//! - **Forward every `StopSending`** to `H3Conn::on_stop_sending`, on every stream (stream 3
//!   gets H3_CLOSED_CRITICAL_STREAM).
//! - `Output::ResetStream` goes to `reset`, `Output::StopSending` to `stop_sending`, and
//!   `Output::StreamWrite` to `write`.
//! - **Send-range memory is proved:** a sending part's acked, lost and in-flight sets hold at most
//!   `⌊W/256⌋ + 4` nodes, `W` its bytes buffered (`SendStream::wf` from piece edges, 9b2 D10 (d),
//!   (f)), so at most `4096 + 4·103` nodes per connection under `MAX_SEND_BUFFER`. The
//!   `MAX_SEND_RANGES` gate in `SendStream::poll_data` only throttles new data.
//! - **Flush points:** `write` never flushes; under `FLOOR` (256) bytes unsent, new bytes wait for
//!   `flush(id)` (`Connection::stream_write` flushes every write it takes whole).
//! - **Loop on `poll_data`, not `next_off`.** `next_off()` returning `Some` does not mean
//!   `poll_data` sends anything (stream or connection credit may be 0); a
//!   `while next_off().is_some()` loop spins forever on a blocked stream.
//!
//! Enforced here since Phase 3d (former caller obligations):
//! - **Our own uni streams:** at most `OPEN_UNI` (1), in `StreamIds::wf`; `write` refuses a
//!   second (`uni_openable`).
//! - **Write backpressure:** Σ send-queue reservations (`max(128, 6·peak)` per non-empty queue,
//!   which bounds its buffers) ≤ `MAX_SEND_BUFFER` (1 MiB) is in `wf`; `write` fails, changing
//!   nothing, beyond `send_room(id)`.
//! - **Receive window pinned (3d D8):** every mutator keeps the connection window at
//!   `initial_max_data`, and `lemma_wf` bounds receive memory (ring positions) by the window plus
//!   two pages per stream (9b2 D11).
#[cfg(verus_keep_ghost)]
use crate::ask::{node_bytes, slot_bytes};
use vstd::prelude::*;
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use crate::api_spec::grants::{ends_sum, granted, lemma_ends_insert, is_grant, lemma_grants_none, rfc_max_data, rfc_max_stream_data, rfc_max_streams};
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_held::Claim;
use crate::codes::*;
#[cfg(verus_keep_ghost)]
use crate::conn::{framed, says};
use crate::flow::*;
use crate::frame::*;
// `PacketKind` and `frame_permitted` appear only in contracts, which a plain `cargo build` erases.
#[allow(unused_imports)]
use crate::payload::*;
use crate::idq::*;
use byteq::budget::{tick, Budget};
use crate::recv_stream::*;
// Used only in contracts and ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use crate::ring::*;
#[allow(unused_imports)]
use crate::reassembly::*;
use crate::send_stream::*;
use crate::stream_id::*;
use crate::tp::*;
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use wire::varint::*;

mod acked;
mod count;
// QS-4's stream-count relation and lemmas (`peer_step`, `lemma_peer_room`), for conn and the h3 glue.
#[allow(unused_imports)]
pub use count::*;
mod dead;
mod emap;
// STREAM flow control and final size, both ways (`Streams::theorem_stream_fc`); spec and proof items only.
mod fc;
#[allow(unused_imports)]
pub use fc::*;
mod hist;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
pub use hist::*;
mod told;
// RFC 9000 §13.3: what counts as sent; spec and proof items only.
#[allow(unused_imports)]
pub use told::*;
mod told_use;
mod tidy;
#[cfg(verus_keep_ghost)]
mod over;
mod spent;
#[cfg(verus_keep_ghost)]
pub use told_use::*;
#[cfg(verus_keep_ghost)]
pub use over::*;
pub use tidy::*;
mod took;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
pub use took::*;
// The map's cost constants, for conn's budgets; spec items, which a plain `cargo build` erases.
#[allow(unused_imports)]
pub use emap::*;
mod map;
mod mem;
mod pend;
// ruling POLLC-R1: the pending index's cost constant (`c_ixu`), with the map's.
#[allow(unused_imports)]
pub use pend::*;
// T7: the entry map's byte bound, for conn's memory sum.
pub use mem::{STREAMS_MEM_CAP, ENTRY_NODE_BYTES};
mod poll;
// The poll chain's cost constants (`c_poll_it`, `c_poll`, for conn's transmit budget).
#[allow(unused_imports)]
pub use poll::*;
mod recv;
mod release;
mod turns;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
pub use turns::*;
mod take;
mod evq;
// `c_release`, for conn's budgets.
#[allow(unused_imports)]
pub use release::*;
pub use take::*;
pub use evq::*;
mod send;
mod test_support;

verus! {

/// One open stream. A client bidirectional stream has both parts, a client unidirectional
/// stream only a receiving part, and one of ours only a sending part.
struct Entry {
    id: u64,
    recv: Option<RecvStream>,
    send: Option<SendStream>,
    /// The id is in `Streams::q` (9b2 D13): set when bytes or the FIN are left to deliver, cleared
    /// only by `deliver_some` as it pops the id.
    queued: bool,
    /// H34-R1: the application released this peer stream (`Streams::release`); `gc` removes a peer stream only then.
    released: bool,
}

/// The bytes of a node of the entry map; `api_spec::mem_ask::sized` caps it.
pub closed spec fn entry_node() -> nat {
    crate::avl::node_bytes::<Entry>()
}

pub fn x_entry_node() -> (r: usize)
    ensures
        r == entry_node(),
{
    crate::avl::x_node_bytes::<Entry>()
}

/// What an acknowledged or lost frame asks of the allocator at most: the entry's two swaps (three index sets each) and three
/// nodes of its sending part's ranges. An entry that goes asks for nothing: the trees keep their boxes.
pub open spec fn frame_ask() -> nat {
    6 * crate::avl::node_bytes::<()>() + 3 * crate::avl::node_bytes::<u64>()
}

/// The most bidirectional streams we let the peer have open (our `initial_max_streams_bidi`). The map's height bound
/// (`emap::lemma_map_ht`, through `max_entries()`) fails to verify if this grows past it: raise `map_ht()` with it.
pub const MAX_LOCAL_STREAMS: u64 = 100;

/// The most unidirectional streams we let the peer have open (our `initial_max_streams_uni`): HTTP/3 needs 3 (RFC 9114
/// section 6.2), the rest are room for extension streams. Every one is memory a peer can take, so no more are offered.
pub const MAX_LOCAL_UNI: u64 = 8;

/// The most peer streams of one type (`bidi` or not) open at once.
pub open spec fn local_streams_max(bidi: bool) -> u64 {
    if bidi {
        MAX_LOCAL_STREAMS
    } else {
        MAX_LOCAL_UNI
    }
}

// One 1 MiB send budget per connection, shared by every stream (one response can starve others).
/// The most bytes all send buffers of a connection hold together.
pub const MAX_SEND_BUFFER: u64 = 1 << 20;

/// The transport parameters `Streams` reads, in range.
pub open spec fn stream_tp_ok(p: SpecTp) -> bool {
    &&& p.initial_max_data <= VARINT_MAX
    &&& p.initial_max_stream_data_bidi_local <= VARINT_MAX
    &&& p.initial_max_stream_data_bidi_remote <= VARINT_MAX
    &&& p.initial_max_stream_data_uni <= VARINT_MAX
    &&& p.initial_max_streams_bidi <= MAX_STREAMS_LIMIT
    &&& p.initial_max_streams_uni <= MAX_STREAMS_LIMIT
}

/// Our own transport parameters satisfy `stream_tp_ok`.
pub proof fn lemma_server_tp_stream_ok(p: SpecTp)
    requires
        server_tp_wf(p),
    ensures
        stream_tp_ok(p),
{
}

/// The frames `Streams::on_frame` takes: types 0x04, 0x05 and 0x08–0x17.
pub open spec fn is_stream_layer_frame(f: SpecFrame) -> bool {
    ||| f is ResetStream
    ||| f is StopSending
    ||| f is Stream
    ||| f is MaxData
    ||| f is MaxStreamData
    ||| f is MaxStreams
    ||| f is DataBlocked
    ||| f is StreamDataBlocked
    ||| f is StreamsBlocked
}

/// The stream named by one of the five stream frames.
pub open spec fn frame_stream_id(f: SpecFrame) -> Option<u64> {
    match f {
        SpecFrame::Stream { stream_id, .. } => Some(stream_id),
        SpecFrame::ResetStream { stream_id, .. } => Some(stream_id),
        SpecFrame::StopSending { stream_id, .. } => Some(stream_id),
        SpecFrame::MaxStreamData { stream_id, .. } => Some(stream_id),
        SpecFrame::StreamDataBlocked { stream_id, .. } => Some(stream_id),
        _ => None,
    }
}

/// The receiving-part input a STREAM or RESET_STREAM frame carries.
pub open spec fn frame_recv_in(f: SpecFrame) -> Option<SpecRecvIn> {
    match f {
        SpecFrame::Stream { offset, data, fin, .. } => Some(
            SpecRecvIn::Data { off: offset as nat, data, fin },
        ),
        SpecFrame::ResetStream { error_code, final_size, .. } => Some(
            SpecRecvIn::Reset { code: error_code, final_size: final_size as nat },
        ),
        _ => None,
    }
}

// The direction, creation and limit table, checked before anything else. With k the type of
// the frame's stream (Table 1), the first matching row wins:
//
//   k                    | frame                                     | result
//   ---------------------+-------------------------------------------+--------------------
//   server bidi          | any of the five stream frames             | STREAM_STATE_ERROR
//   server uni           | STREAM, RESET_STREAM, STREAM_DATA_BLOCKED | STREAM_STATE_ERROR
//   client uni           | MAX_STREAM_DATA, STOP_SENDING             | STREAM_STATE_ERROR
//   server uni, unopened | MAX_STREAM_DATA, STOP_SENDING             | STREAM_STATE_ERROR
//   client bidi/uni      | ID at or past the limit we sent           | STREAM_LIMIT_ERROR
//   otherwise            |                                           | none
//
// We never open a bidirectional stream, so a server-bidi ID is always "a locally initiated
// stream that has not yet been created" (§19.5, §19.8, §19.10); the RFC names no code for
// RESET_STREAM or STREAM_DATA_BLOCKED there, and we use the same one. Server uni streams are
// send-only for us (§19.4, §19.8, §19.13), client uni streams receive-only (§19.5, §19.10).
// The limit is §4.6 and §19.11.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.4
//# An endpoint that receives a RESET_STREAM frame for a send-only stream
//# MUST terminate the connection with error STREAM_STATE_ERROR.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.5
//# Receiving a STOP_SENDING frame for a
//# locally initiated stream that has not yet been created MUST be
//# treated as a connection error of type STREAM_STATE_ERROR.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.5
//# An
//# endpoint that receives a STOP_SENDING frame for a receive-only stream
//# MUST terminate the connection with error STREAM_STATE_ERROR.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.8
//# An endpoint MUST terminate the connection with error
//# STREAM_STATE_ERROR if it receives a STREAM frame for a locally
//# initiated stream that has not yet been created, or for a send-only
//# stream.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.10
//# Receiving a MAX_STREAM_DATA frame for a locally
//# initiated stream that has not yet been created MUST be treated as a
//# connection error of type STREAM_STATE_ERROR.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.10
//# An endpoint that
//# receives a MAX_STREAM_DATA frame for a receive-only stream MUST
//# terminate the connection with error STREAM_STATE_ERROR.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.13
//# An endpoint that receives a STREAM_DATA_BLOCKED frame for a send-only
//# stream MUST terminate the connection with error STREAM_STATE_ERROR.
pub open spec fn rfc_stream_frame_check(ids: StreamIds, f: SpecFrame) -> Option<u64> {
    match frame_stream_id(f) {
        None => None,
        Some(id) => {
            let k = spec_stream_kind(id);
            let senders = f is Stream || f is ResetStream || f is StreamDataBlocked;
            let receivers = f is MaxStreamData || f is StopSending;
            if k is ServerBidi {
                Some(STREAM_STATE_ERROR)
            } else if k is ServerUni && senders {
                Some(STREAM_STATE_ERROR)
            } else if k is ClientUni && receivers {
                Some(STREAM_STATE_ERROR)
            } else if k is ServerUni && receivers && !ids.local_uni_created_spec(id) {
                Some(STREAM_STATE_ERROR)
            } else if (k is ClientBidi || k is ClientUni) && !peer_id_allowed(
                id,
                ids.peer_limit_spec(k is ClientBidi),
            ) {
                Some(STREAM_LIMIT_ERROR)
            } else {
                None
            }
        },
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.8
//# An endpoint MUST terminate the connection with error
//# STREAM_STATE_ERROR if it receives a STREAM frame for a locally
//# initiated stream that has not yet been created, or for a send-only
//# stream.
//= https://www.rfc-editor.org/rfc/rfc9000#section-4.6
//# Endpoints MUST NOT exceed the limit set by their peer.  An endpoint
//# that receives a frame with a stream ID exceeding the limit it has
//# sent MUST treat this as a connection error of type
//# STREAM_LIMIT_ERROR; see Section 11 for details on error handling.
/// `c` is the code the direction, creation and limit table above (`rfc_stream_frame_check`, each row cited there)
/// gives the stream frame `f`, under the stream IDs `ids` (what we opened, the limits we sent). A stricter refusal
/// than the table's fails `Streams::check`'s proof.
pub open spec fn stream_check_allowed_err(ids: StreamIds, f: SpecFrame, c: u64) -> bool {
    rfc_stream_frame_check(ids, f) == Some(c)  // rfc-quantity: c: the connection error code Streams::check returns, compared with the code the table gives (STREAM_STATE_ERROR, RFC 9000 §19.4-§19.13; STREAM_LIMIT_ERROR, RFC 9000 §4.6)
}

/// `stream_check_allowed_err` is not vacuous: no code is allowed for a frame on no stream.
proof fn lemma_stream_check_allowed_err_rejects(ids: StreamIds, f: SpecFrame, c: u64)
    requires
        frame_stream_id(f) is None,
    ensures
        !stream_check_allowed_err(ids, f, c),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.1
//# A receiver MUST close the connection with an error of type
//# FLOW_CONTROL_ERROR if the sender violates the advertised connection
//# or stream data limits; see Section 11 for details on error handling.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.9
//# An
//# endpoint MUST terminate a connection with an error of type
//# FLOW_CONTROL_ERROR if it receives more data than the maximum data
//# value that it has sent.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.10
//# An endpoint MUST terminate a
//# connection with an error of type FLOW_CONTROL_ERROR if it receives
//# more data than the largest maximum stream data that it has sent for
//# the affected stream.
//
// The 2^62-1 bound on a STREAM frame's end is enforced by 3b's parser (`frame_wf`, which
// `on_frame` requires), so it never reaches this table:
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.8
//# The largest offset
//# delivered on a stream -- the sum of the offset and data length --
//# cannot exceed 2^62-1, as it is not possible to provide flow control
//# credit for that data.  Receipt of a frame that exceeds this limit
//# MUST be treated as a connection error of type FRAME_ENCODING_ERROR or
//# FLOW_CONTROL_ERROR.
/// The result once the table passed: a STREAM or RESET_STREAM frame on a stream not removed
/// fails as its receiving part does (FINAL_SIZE_ERROR, then FLOW_CONTROL_ERROR for the stream),
/// then with FLOW_CONTROL_ERROR if it would take more connection credit than is left.
pub open spec fn rx_outcome(s: Streams, f: SpecFrame) -> Result<(), u64> {
    match (frame_stream_id(f), frame_recv_in(f)) {
        (Some(id), Some(i)) => if s.is_removed(id) {
            Ok(())
        } else {
            let s2 = rfc_recv(id, s.rx_window(id), s.rx_trace(id).push(i));
            match s2.err {
                Some(c) => Err(c),
                None => if counted(s2) - counted(s.rx_spec(id)) > s.conn_room() {
                    Err(FLOW_CONTROL_ERROR)
                } else {
                    Ok(())
                },
            }
        },
        _ => Ok(()),
    }
}

/// The receiving-part inputs a STREAM or RESET_STREAM frame gives: STREAM's data, then a delivery
/// of at most its length (9b2 D12: no frame hands over more bytes than it carries; `deliver_some`
/// hands over the rest); RESET_STREAM's reset.
pub open spec fn frame_recv_ins(f: SpecFrame) -> Seq<SpecRecvIn> {
    match f {
        SpecFrame::Stream { offset, data, fin, .. } => seq![
            SpecRecvIn::Data { off: offset as nat, data, fin },
            SpecRecvIn::Deliver { max: data.len() },
        ],
        SpecFrame::ResetStream { error_code, final_size, .. } => seq![
            SpecRecvIn::Reset { code: error_code, final_size: final_size as nat },
        ],
        _ => Seq::empty(),
    }
}

/// The receive trace of stream `j` after one frame: the frame's inputs appended, for its own
/// stream unless that stream was removed.
pub open spec fn rx_trace_after(s0: Streams, f: SpecFrame, r: Result<(), u64>, j: u64) -> Seq<
    SpecRecvIn,
> {
    if r is Ok && frame_stream_id(f) == Some(j) && frame_recv_in(f) is Some && !s0.is_removed(j) {
        s0.rx_trace(j) + frame_recv_ins(f)
    } else {
        s0.rx_trace(j)
    }
}

/// EVCAP-R2b: what a STOP_SENDING adds to its stream's receive trace: `PeerStop` when it freshly reset a peer
/// bidirectional stream's sending part, whose `StopSending` event then waits for the application on the receiving part.
pub open spec fn stop_ins(s0: Streams, s1: Streams, f: SpecFrame, j: u64) -> Seq<SpecRecvIn> {
    if f is StopSending && frame_stream_id(f) == Some(j) && j % 4 == 0 && s1.send_reset(j) && !s0.send_reset(j) {
        seq![SpecRecvIn::PeerStop]
    } else {
        Seq::empty()
    }
}

/// The events one successful frame pushes: the new receive events of its stream, or one
/// `StopSending` when the peer's STOP_SENDING freshly reset our sending part.
pub open spec fn frame_events(s0: Streams, s1: Streams, f: SpecFrame) -> Seq<SpecStreamEvent> {
    match f {
        SpecFrame::StopSending { stream_id, error_code } => if s1.send_reset(stream_id)
            && !s0.send_reset(stream_id) {
            seq![SpecStreamEvent::StopSending { id: stream_id, code: error_code }]
        } else {
            Seq::empty()
        },
        _ => match frame_stream_id(f) {
            Some(id) => s1.rx_spec(id).events.skip(s0.rx_spec(id).events.len() as int),
            None => Seq::empty(),
        },
    }
}

/// What `on_frame` guarantees besides `wf` and the latch.
pub open spec fn frame_post(
    s0: Streams,
    s1: Streams,
    f: SpecFrame,
    ev0: Seq<SpecStreamEvent>,
    ev1: Seq<SpecStreamEvent>,
    r: Result<(), u64>,
) -> bool {
    // Error classification: the table, then the stream's receiving part.
    &&& r == match rfc_stream_frame_check(s0.ids_spec(), f) {
        Some(c) => Err(c),
        None => rx_outcome(s0, f),
    }
    &&& post_rest(s0, s1, f, ev0, ev1, r)
}

/// §3.5: an accepted STOP_SENDING for a sending part in Ready, Send or Data Sent resets it with
/// `echo_code` of the peer's; one for a stream that is not there yet opens it, then resets it.
pub open spec fn stop_resets(s0: Streams, s1: Streams, f: SpecFrame, r: Result<(), u64>) -> bool {
    match f {
        SpecFrame::StopSending { stream_id, error_code } => r is Ok ==> match s0.tx_part(
            stream_id,
        ) {
            Some(p) => (p.state() is Ready || p.state() is Send || p.state() is DataSent)
                ==> s1.reset_code(stream_id) == Some(crate::send_stream::echo_code(error_code)),
            None => stream_id % 4 == 0 && !s0.ids_spec().peer_created_spec(stream_id) ==> s1.reset_code(stream_id) == Some(crate::send_stream::echo_code(error_code)),
        },
        _ => true,
    }
}

/// The open stream's sending part is unchanged when other streams open.
spec fn parts_kept(s0: Streams, s1: Streams) -> bool {
    &&& forall|j: u64| #[trigger] s0.tx_part(j) is Some ==> s1.tx_part(j) == s0.tx_part(j)
    &&& hist::tops_kept(s0, s1)
}

/// `frame_post` past the result.
pub open spec fn post_rest(
    s0: Streams,
    s1: Streams,
    f: SpecFrame,
    ev0: Seq<SpecStreamEvent>,
    ev1: Seq<SpecStreamEvent>,
    r: Result<(), u64>,
) -> bool {
    // Delegation: the new events are exactly the stream's machine outputs for its extended
    // trace, and no other stream's trace changes.
    &&& r is Err ==> ev1 == ev0
    &&& r is Ok ==> ev1 == ev0 + frame_events(s0, s1, f)
    &&& forall|j: u64| #[trigger] s1.rx_trace(j) == rx_trace_after(s0, f, r, j) + stop_ins(s0, s1, f, j)
    // Removal and reset records only grow, and only for the frame's stream.
    &&& forall|j: u64| #[trigger] s0.is_removed(j) ==> s1.is_removed(j)
    &&& forall|j: u64| #[trigger]
        s1.is_removed(j) && !s0.is_removed(j) ==> frame_stream_id(f) == Some(j)
    &&& forall|j: u64| #[trigger] s0.send_reset(j) ==> s1.send_reset(j)
    &&& forall|j: u64| #[trigger]
        s1.send_reset(j) && !s0.send_reset(j) ==> f is StopSending && frame_stream_id(f)
            == Some(j)
    &&& codes_kept(s0, s1)
    &&& stops_from(s0, s1, iset![f])
    &&& forall|j: u64| #[trigger] s1.reset_ours(j) ==> s0.reset_ours(j)
    &&& stop_resets(s0, s1, f, r)
    // D10 (b): no unreset stream's flight changes; a STOP_SENDING's stream is reset, a new one's flight empty.
    &&& tx_kept_but(s0, s1, None)
    // §4.1, §4.6: an accepted credit frame joins the record, and nothing else does.
    &&& ends_up(s0, s1)
    &&& s1.grants_spec() == if r is Ok { grants_after(s0.grants_spec(), f) } else { s0.grants_spec() }
    // E5: a closed peer stream is re-credited only as its entry is removed.
    &&& forall|b: bool| #[trigger]
        s1.peer_closed(b) == s0.peer_closed(b) || (s1.peer_closed(b) == s0.peer_closed(b) + 1
            && (frame_stream_id(f) matches Some(id) && (id % 4 == 0) == b && (id % 4 == 0 || id
            % 4 == 2) && s1.is_removed(id) && !s0.is_removed(id)))
}

// ---- Pieces in flight (D10 (b)) ----

/// A piece's key: CRYPTO `None`, STREAM its stream; and the piece `(start, end)`.
pub type PieceKey = (Option<u64>, (u64, u64));

/// Each stream id's reset flag and pieces in flight: what conn's `pieces_ok` reads of `Streams`.
pub type TxView = spec_fn(u64) -> (bool, Set<(u64, u64)>);

/// The key of a data frame whose end passes `VARINT_MAX`: no frame sent has one, so none is counted.
pub open spec fn bad_piece() -> (u64, u64) {
    (0, 0)
}

/// Bytes `[off, off + len)` as a piece, `bad_piece()` past `VARINT_MAX`.
pub open spec fn span(off: u64, len: nat) -> (u64, u64) {
    if off + len <= VARINT_MAX {
        (off, (off + len) as u64)
    } else {
        bad_piece()
    }
}

/// A frame's piece: CRYPTO and STREAM frames with data have one, keyed by their target.
pub open spec fn piece_of(f: SpecFrame) -> Option<PieceKey> {
    match f {
        SpecFrame::Crypto { offset, data } => if data.len() > 0 {
            Some((None, span(offset, data.len())))
        } else {
            None
        },
        SpecFrame::Stream { stream_id, offset, data, .. } => if data.len() > 0 {
            Some((Some(stream_id), span(offset, data.len())))
        } else {
            None
        },
        _ => None,
    }
}

pub open spec fn ms_of(k: Option<PieceKey>) -> Multiset<PieceKey> {
    match k {
        Some(k) => Multiset::singleton(k),
        None => Multiset::empty(),
    }
}

/// The pieces of `sf`, counted.
#[verifier::opaque]
pub open spec fn frame_pieces(sf: Seq<SpecFrame>) -> Multiset<PieceKey>
    decreases sf.len(),
{
    if sf.len() == 0 {
        Multiset::empty()
    } else {
        frame_pieces(sf.drop_last()).add(ms_of(piece_of(sf.last())))
    }
}

/// 1 if `p` is in `f`.
pub open spec fn ind(f: Set<(u64, u64)>, p: (u64, u64)) -> nat {
    if f.contains(p) {
        1
    } else {
        0
    }
}

/// `s1`'s pieces in flight are `s0`'s and, per stream, exactly `new`'s, each once and fresh; `new` holds no CRYPTO
/// or out-of-range piece (`poll_frames`, D10 (b)).
pub open spec fn tx_gained(s0: Streams, s1: Streams, new: Seq<SpecFrame>) -> bool {
    &&& forall|j: u64, q: (u64, u64)|
        q != bad_piece() ==> #[trigger] frame_pieces(new).count((Some(j), q)) + ind(s0.tx_flight(j), q) == ind(
            s1.tx_flight(j),
            q,
        )
    &&& forall|q: (u64, u64)| #[trigger] frame_pieces(new).count((None, q)) == 0
    &&& forall|k: Option<u64>| #[trigger] frame_pieces(new).count((k, bad_piece())) == 0
    &&& forall|j: u64| #[trigger] s1.let_go(j) == s0.let_go(j)
    &&& tops_moved(s0, s1, frame_set(new))
    &&& s1.tx_hist() == s0.tx_hist()
}

/// A STREAM frame with data whose part `s` has not let go: its piece is in flight there, and in range (D10 (b)).
pub open spec fn piece_in_flight(s: Streams, f: SpecFrame) -> bool {
    match f {
        SpecFrame::Stream { stream_id, offset, data, .. } => data.len() > 0 && !s.let_go(stream_id) ==> offset
            + data.len() <= VARINT_MAX && s.tx_flight(stream_id).contains((offset, (offset + data.len()) as u64)),
        _ => true,
    }
}

/// That piece left the flight from `s0` to `s1`.
pub open spec fn piece_removed(s0: Streams, s1: Streams, f: SpecFrame) -> bool {
    match f {
        SpecFrame::Stream { stream_id, offset, data, .. } => data.len() > 0 && !s1.let_go(stream_id) ==> !s0.let_go(stream_id)
            && s1.tx_flight(stream_id) == s0.tx_flight(stream_id).remove((offset, (offset + data.len()) as u64)),
        _ => true,
    }
}

/// The stream whose piece frame `f` carries, if it is a STREAM frame with data.
pub open spec fn piece_stream(f: SpecFrame) -> Option<u64> {
    match piece_of(f) {
        Some((Some(id), _)) => Some(id),
        _ => None,
    }
}

/// Every stream other than `j` that `s1` has not let go has `s0`'s flight, and `s0` had not either (D10 (b); re-review F2).
pub open spec fn tx_kept_but(s0: Streams, s1: Streams, j: Option<u64>) -> bool {
    forall|id: u64| Some(id) != j && !#[trigger] s1.let_go(id) ==> s1.tx_out(id) == s0.tx_out(id)
}

#[verifier::spinoff_prover]
pub proof fn lemma_frame_pieces_push(sf: Seq<SpecFrame>, f: SpecFrame)
    ensures
        frame_pieces(sf.push(f)) == frame_pieces(sf).add(ms_of(piece_of(f))),
{
    reveal(frame_pieces);
    assert(sf.push(f).drop_last() =~= sf);
}

#[verifier::spinoff_prover]
pub proof fn lemma_frame_pieces_add(a: Seq<SpecFrame>, b: Seq<SpecFrame>)
    ensures
        frame_pieces(a + b) == frame_pieces(a).add(frame_pieces(b)),
    decreases b.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(frame_pieces);
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(frame_pieces(a).add(frame_pieces(b)) =~= frame_pieces(a));
    } else {
        lemma_frame_pieces_add(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(frame_pieces(a + b) =~= frame_pieces(a).add(frame_pieces(b)));
    }
}

/// No frame of `sf` has a piece.
#[verifier::spinoff_prover]
pub proof fn lemma_frame_pieces_none(sf: Seq<SpecFrame>)
    requires
        forall|i: int| 0 <= i < sf.len() ==> piece_of(#[trigger] sf[i]) is None,
    ensures
        frame_pieces(sf) == Multiset::<PieceKey>::empty(),
    decreases sf.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(frame_pieces);
    if sf.len() > 0 {
        let p = sf.drop_last();
        assert forall|i: int| 0 <= i < p.len() implies piece_of(#[trigger] p[i]) is None by {
            assert(p[i] == sf[i]);
        }
        lemma_frame_pieces_none(p);
        assert(piece_of(sf[sf.len() - 1]) is None);
        assert(frame_pieces(sf) =~= Multiset::<PieceKey>::empty());
    }
}

/// `f1` is `f0` with `new`'s pieces, all of stream `id`, each fresh and once; none out of range.
spec fn gained(f0: Set<(u64, u64)>, f1: Set<(u64, u64)>, new: Seq<SpecFrame>, id: u64) -> bool {
    &&& forall|q: (u64, u64)|
        q != bad_piece() ==> #[trigger] frame_pieces(new).count((Some(id), q)) + ind(f0, q) == ind(f1, q)
    &&& forall|k: Option<u64>, q: (u64, u64)| k != Some(id) ==> #[trigger] frame_pieces(new).count((k, q)) == 0
    &&& forall|k: Option<u64>| #[trigger] frame_pieces(new).count((k, bad_piece())) == 0
}

#[verifier::spinoff_prover]
proof fn lemma_gained_empty(f: Set<(u64, u64)>, id: u64)
    ensures
        gained(f, f, Seq::empty(), id),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(frame_pieces);
}

/// One STREAM frame of stream `id` that `poll_data` returned: its piece, if it has data, joined flight fresh.
#[verifier::spinoff_prover]
proof fn lemma_gained_one(f0: Set<(u64, u64)>, f1: Set<(u64, u64)>, g: SpecFrame, id: u64)
    requires
        g matches SpecFrame::Stream { stream_id, offset, data, .. } && stream_id == id && offset + data.len()
            <= VARINT_MAX && (data.len() == 0 ==> f1 == f0) && (data.len() > 0 ==> f1 == f0.insert(
            (offset, (offset + data.len()) as u64),
        ) && !f0.contains((offset, (offset + data.len()) as u64))),
    ensures
        gained(f0, f1, seq![g], id),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    lemma_frame_pieces_push(Seq::empty(), g);
    reveal(frame_pieces);
    assert(seq![g] =~= Seq::<SpecFrame>::empty().push(g));
    assert(frame_pieces(Seq::<SpecFrame>::empty()) == Multiset::<PieceKey>::empty());
    if let SpecFrame::Stream { offset, data, .. } = g {
        if data.len() > 0 {
            assert(offset < (offset + data.len()) as u64);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_gained_trans(
    f0: Set<(u64, u64)>,
    f1: Set<(u64, u64)>,
    f2: Set<(u64, u64)>,
    a: Seq<SpecFrame>,
    b: Seq<SpecFrame>,
    id: u64,
)
    requires
        gained(f0, f1, a, id),
        gained(f1, f2, b, id),
    ensures
        gained(f0, f2, a + b, id),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    lemma_frame_pieces_add(a, b);
    assert forall|q: (u64, u64)| q != bad_piece() implies #[trigger] frame_pieces(a + b).count((Some(id), q)) + ind(
        f0,
        q,
    ) == ind(f2, q) by {
        assert(frame_pieces(a).count((Some(id), q)) + ind(f0, q) == ind(f1, q));
        assert(frame_pieces(b).count((Some(id), q)) + ind(f1, q) == ind(f2, q));
    }
    assert forall|k: Option<u64>, q: (u64, u64)| k != Some(id) implies #[trigger] frame_pieces(a + b).count((k, q))
        == 0 by {
        assert(frame_pieces(a).count((k, q)) == 0 && frame_pieces(b).count((k, q)) == 0);
    }
    assert forall|k: Option<u64>| #[trigger] frame_pieces(a + b).count((k, bad_piece())) == 0 by {
        assert(frame_pieces(a).count((k, bad_piece())) == 0 && frame_pieces(b).count((k, bad_piece())) == 0);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_tx_gained_trans(s0: Streams, s1: Streams, s2: Streams, a: Seq<SpecFrame>, b: Seq<SpecFrame>)
    requires
        tx_gained(s0, s1, a),
        tx_gained(s1, s2, b),
    ensures
        tx_gained(s0, s2, a + b),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    lemma_frame_set_add(a, b);
    assert forall|x: u64| #[trigger] s0.wrote(x).len() <= s1.wrote(x).len() by {
        lemma_same_writes(s0, s1, x);
    }
    assert forall|x: u64| #[trigger] s1.wrote(x).len() <= s2.wrote(x).len() by {
        lemma_same_writes(s1, s2, x);
    }
    lemma_moved_trans(s0, s1, s2, frame_set(a), frame_set(b), frame_set(a + b));
    lemma_frame_pieces_add(a, b);
    assert forall|j: u64, q: (u64, u64)| q != bad_piece() implies #[trigger] frame_pieces(a + b).count((Some(j), q))
        + ind(s0.tx_flight(j), q) == ind(s2.tx_flight(j), q) by {
        assert(frame_pieces(a).count((Some(j), q)) + ind(s0.tx_flight(j), q) == ind(s1.tx_flight(j), q));
        assert(frame_pieces(b).count((Some(j), q)) + ind(s1.tx_flight(j), q) == ind(s2.tx_flight(j), q));
    }
    assert forall|q: (u64, u64)| #[trigger] frame_pieces(a + b).count((None, q)) == 0 by {
        assert(frame_pieces(a).count((None, q)) == 0 && frame_pieces(b).count((None, q)) == 0);
    }
    assert forall|k: Option<u64>| #[trigger] frame_pieces(a + b).count((k, bad_piece())) == 0 by {
        assert(frame_pieces(a).count((k, bad_piece())) == 0 && frame_pieces(b).count((k, bad_piece())) == 0);
    }
}

/// Entry `i`'s sending part gained `new`'s pieces; every other entry as before.
#[verifier::spinoff_prover]
proof fn lemma_tx_gained_at(s1: Streams, s2: Streams, i: int, ne: Entry, new: Seq<SpecFrame>)
    requires
        s1.wf(),
        s2.wf(),
        0 <= i < s1.entries@.len(),
        ne.id == s1.entries@[i].id,
        s2.entries@ == s1.entries@.update(i, ne),
        s1.entries@[i].send is Some,
        ne.send is Some,
        gained(s1.entries@[i].send->0.flight_spec(), ne.send->0.flight_spec(), new, ne.id),
        s2.resets == s1.resets,
        (ne.send->0.state() is ResetRecvd) == (s1.entries@[i].send->0.state() is ResetRecvd),
        forall|f: SpecFrame| #[trigger] frame_set(new).contains(f) ==> (f matches SpecFrame::Stream { stream_id, .. } ==> stream_id == ne.id),
        top_moved(frame_set(new), ne.id, s1.entries@[i].send->0.sent_end_spec(), ne.send->0.sent_end_spec()),
        s2.tx_hist() == s1.tx_hist(),
    ensures
        tx_gained(s1, s2, new),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    lemma_part_at(s1, i);
    lemma_part_at(s2, i);
    assert(s2.entries@[i] == ne);
    assert forall|j: u64, q: (u64, u64)| q != bad_piece() implies #[trigger] frame_pieces(new).count((Some(j), q))
        + ind(s1.tx_flight(j), q) == ind(s2.tx_flight(j), q) by {
        if j != ne.id {
            lemma_part_other(s1, s2, i, j);
            assert(frame_pieces(new).count((Some(j), q)) == 0);
        }
    }
    assert forall|q: (u64, u64)| #[trigger] frame_pieces(new).count((None, q)) == 0 by {
        assert(None::<u64> != Some(ne.id));
    }
    assert forall|j: u64| #[trigger] s2.let_go(j) == s1.let_go(j) by {
        if j != ne.id {
            lemma_part_other(s1, s2, i, j);
        }
    }
    lemma_moved_at(s1, s2, i, frame_set(new));
}

/// `c` extends `b`, which extends `a`: `c`'s frames past `a` are `b`'s past `a`, then `c`'s past `b`.
#[verifier::spinoff_prover]
proof fn lemma_skip_split(a: Seq<Frame>, b: Seq<Frame>, c: Seq<Frame>)
    requires
        a.len() <= b.len() <= c.len(),
        b.subrange(0, a.len() as int) == a,
        c.subrange(0, b.len() as int) == b,
    ensures
        frames_view(c.skip(a.len() as int)) == frames_view(b.skip(a.len() as int)) + frames_view(
            c.skip(b.len() as int),
        ),
        c.subrange(0, a.len() as int) == a,
{
    assert forall|k: int| 0 <= k < b.len() implies #[trigger] c[k] == b[k] by {
        assert(c.subrange(0, b.len() as int)[k] == c[k]);
    }
    assert(c.subrange(0, a.len() as int) =~= a);
    assert(frames_view(c.skip(a.len() as int)) =~= frames_view(b.skip(a.len() as int)) + frames_view(
        c.skip(b.len() as int),
    ));
}

/// `send_op`'s swap at entry `i` (ID `id`): the acked or lost piece left that part's flight; no other changed.
#[verifier::spinoff_prover]
proof fn lemma_send_op_flight(s0: Streams, s1: Streams, i: int, e0: Entry, ne: Entry, op: u8, off: u64, len: u64)
    requires
        s0.wf(),
        s1.wf(),
        0 <= i < s0.entries@.len(),
        e0 == s0.entries@[i],
        ne.id == e0.id,
        s1.entries@ == s0.entries@.update(i, ne),
        s1.resets == s0.resets,
        e0.send is None ==> ne.send is None,
        e0.send matches Some(p0) ==> ne.send matches Some(p1) && p1.reset_spec() == p0.reset_spec() && (!(p1.state() is ResetRecvd) ==> !(
        p0.state() is ResetRecvd) && p1.flight_spec() == if (op == 0 || op == 2) && len > 0 {
            p0.flight_spec().remove((off, (off + len) as u64))
        } else {
            p0.flight_spec()
        }),
    ensures
        (op == 0 || op == 2) && len > 0 && !s1.let_go(e0.id) ==> !s0.let_go(e0.id) && s1.tx_flight(e0.id) == s0.tx_flight(e0.id).remove(
            (off, (off + len) as u64),
        ),
        tx_kept_but(
            s0,
            s1,
            if (op == 0 || op == 2) && len > 0 {
                Some(e0.id)
            } else {
                None
            },
        ),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let id = e0.id;
    lemma_part_at(s0, i);
    lemma_part_at(s1, i);
    assert(s1.entries@[i] == ne);
    assert(entry_ok(e0, s0.rx_bidi, s0.rx_uni));
    if let Some(p0) = e0.send {
        p0.lemma_wf();
        assert(p0.reset_spec() is Some <==> is_reset(p0.state()));
    }
    assert forall|j: u64| j != id implies #[trigger] s1.tx_out(j) == s0.tx_out(j) by {
        lemma_part_other(s0, s1, i, j);
    }
}

/// A swap at entry `i`: its part's flight kept unless the part is now reset, every other entry kept.
#[verifier::spinoff_prover]
proof fn lemma_swap_flight(s0: Streams, s1: Streams, i: int, ne: Entry)
    requires
        s0.wf(),
        s1.wf(),
        0 <= i < s0.entries@.len(),
        ne.id == s0.entries@[i].id,
        s1.entries@ == s0.entries@.update(i, ne),
        forall|j: u64| #[trigger] s0.send_reset(j) ==> s1.send_reset(j),
        forall|j: u64| j != ne.id ==> #[trigger] s1.send_reset(j) == s0.send_reset(j),
        sflight(ne) == sflight(s0.entries@[i]),
    ensures
        tx_kept_but(s0, s1, None),
        stop_of(ne) == stop_of(s0.entries@[i]) ==> hist::tops_kept(s0, s1),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    lemma_part_at(s0, i);
    lemma_part_at(s1, i);
    if stop_of(ne) == stop_of(s0.entries@[i]) {
        hist::lemma_tops_swap(s0, s1, i);
    }
    assert(s1.entries@[i] == ne);
    assert forall|j: u64| !#[trigger] s1.let_go(j) implies s1.tx_out(j) == s0.tx_out(j) by {
        if j != ne.id {
            lemma_part_other(s0, s1, i, j);
        }
    }
}

/// An entry removed: no other part's most sent moves.
proof fn lemma_tops_gone(s0: Streams, s1: Streams, i: int)
    requires
        s0.wf(),
        0 <= i < s0.entries@.len(),
        s1.entries@ == s0.entries@.remove(i),
    ensures
        hist::tops_kept(s0, s1),
{
    assert forall|k: int| 0 <= k < s1.entries@.len() implies hist::top_from(s0, #[trigger] s1.entries@[k]) by {
        lemma_part_at(s0, if k < i { k } else { k + 1 });
    }
    hist::lemma_tops_entries(s0, s1);
}

/// An entry inserted for a stream not created yet, its part having sent nothing.
proof fn lemma_tops_push(s0: Streams, s1: Streams, r: int, e: Entry)
    requires
        s0.wf(),
        0 <= r <= s0.entries@.len(),
        s1.entries@ == s0.entries@.insert(r, e),
        e.send matches Some(p) ==> p.sent_end_spec() == 0,
        !created(s0.ids, e.id),
    ensures
        hist::tops_kept(s0, s1),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    reveal(wf_wrote);
    assert(s0.wrote(e.id) == Seq::<u8>::empty());
    if s0.tx_part(e.id) is Some {
        let k = choose|k: int| 0 <= k < s0.entries@.len() && (#[trigger] s0.entries@[k]).id == e.id;
        assert(created(s0.ids, s0.entries@[k].id));
    }
    assert forall|k: int| 0 <= k < s1.entries@.len() implies hist::top_from(s0, #[trigger] s1.entries@[k]) by {
        if k != r {
            lemma_part_at(s0, if k < r { k } else { k - 1 });
        }
    }
    hist::lemma_tops_entries(s0, s1);
}

/// An inserted entry whose part, if any, has nothing in flight: every flight as before.
#[verifier::spinoff_prover]
proof fn lemma_push_flight(s0: Streams, s1: Streams, r: int, e: Entry)
    requires
        s0.wf(),
        s1.wf(),
        0 <= r <= s0.entries@.len(),
        s1.entries@ == s0.entries@.insert(r, e),
        e.send matches Some(p) ==> p.flight_spec() == Set::<(u64, u64)>::empty() && p.sent_end_spec() == 0 && p.state() is Ready,
        s1.resets == s0.resets,
        !created(s0.ids, e.id),
    ensures
        forall|j: u64| #[trigger] s1.tx_out(j) == s0.tx_out(j),
        hist::tops_kept(s0, s1),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let a = s0.entries@;
    lemma_ins_idx(a, r, e);
    lemma_part_at(s1, r);
    assert(s1.entries@[r] == e);
    assert(!has_id(a, e.id)) by {
        if has_id(a, e.id) {
            let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == e.id;
            let kk = if k < r { k } else { k + 1 };
            assert(s1.entries@[kk] == a[k]);
        }
    }
    assert(!s0.resets@.contains_key(e.id));
    assert forall|j: u64| #[trigger] s1.tx_out(j) == s0.tx_out(j) by {
        if j != e.id && has_id(s1.entries@, j) {
            let k = choose|k: int| 0 <= k < s1.entries@.len() && (#[trigger] s1.entries@[k]).id == j;
            let kk = if k < r { k } else { k - 1 };
            assert(k != r);
            assert(s1.entries@[k] == a[kk]);
            lemma_part_at(s1, k);
            lemma_part_at(s0, kk);
        } else if j != e.id && has_id(a, j) {
            let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == j;
            let kk = if k < r { k } else { k + 1 };
            assert(s1.entries@[kk] == a[k]);
        }
    }
    lemma_tops_push(s0, s1, r, e);
}

/// Every flight and reset code as before: `tx_kept_but(.., None)`.
proof fn lemma_kept_of_flights(s0: Streams, s1: Streams)
    requires
        forall|j: u64| #[trigger] s1.tx_out(j) == s0.tx_out(j),
        forall|j: u64| #[trigger] s1.reset_rec(j) == s0.reset_rec(j),
    ensures
        tx_kept_but(s0, s1, None),
        forall|j: u64| #[trigger] s1.send_reset(j) == s0.send_reset(j),
{
    assert forall|j: u64| #[trigger] s1.send_reset(j) == s0.send_reset(j) by {
        assert(s1.reset_rec(j) == s0.reset_rec(j));
    }
}

/// `gc` removed entry `i`, terminal in both parts: no unreset stream's flight changed (a Data Recvd part's is empty).
#[verifier::spinoff_prover]
proof fn lemma_gc_flight(s0: Streams, s1: Streams, i: int)
    requires
        s0.wf(),
        s1.wf(),
        0 <= i < s0.entries@.len(),
        s1.entries@ == s0.entries@.remove(i),
        s1.resets == s0.resets,
        s0.entries@[i].send matches Some(p) ==> p.state() is DataRecvd || p.state() is ResetRecvd,
    ensures
        tx_kept_but(s0, s1, None),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let a = s0.entries@;
    let id = a[i].id;
    assert forall|j: u64| !#[trigger] s1.let_go(j) implies s1.tx_out(j) == s0.tx_out(j) by {
        if j == id {
            assert(!has_id(s1.entries@, id)) by {
                if has_id(s1.entries@, id) {
                    let k = choose|k: int| 0 <= k < s1.entries@.len() && (#[trigger] s1.entries@[k]).id == id;
                    if k < i {
                        assert(s1.entries@[k] == a[k]);
                    } else {
                        assert(s1.entries@[k] == a[k + 1]);
                    }
                }
            }
            lemma_part_at(s0, i);
            assert(entry_ok(a[i], s0.rx_bidi, s0.rx_uni));
            if let Some(p) = a[i].send {
                p.lemma_wf();
                p.lemma_flight_idle();
            }
        } else if has_id(s1.entries@, j) {
            let k = choose|k: int| 0 <= k < s1.entries@.len() && (#[trigger] s1.entries@[k]).id == j;
            lemma_part_at(s1, k);
            if k < i {
                assert(s1.entries@[k] == a[k]);
                lemma_part_at(s0, k);
            } else {
                assert(s1.entries@[k] == a[k + 1]);
                lemma_part_at(s0, k + 1);
            }
        } else if has_id(a, j) {
            let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == j;
            assert(k != i);
            if k < i {
                assert(s1.entries@[k] == a[k]);
            } else {
                assert(s1.entries@[k - 1] == a[k]);
            }
        }
    }
}

/// `gc` removed entry `i`, which owed no RESET_STREAM and no STOP_SENDING (RFC 9000 §3.1, §3.5: only an idle part is
/// removed): every stream's pending frames are as before (ruling RSF-R2).
#[verifier::spinoff_prover]
proof fn lemma_gc_pending(s0: Streams, s1: Streams, i: int)
    requires
        s0.wf(),
        s1.wf(),
        0 <= i < s0.entries@.len(),
        s1.entries@ == s0.entries@.remove(i),
        s0.entries@[i].send matches Some(p) ==> p.pending_reset_spec() is None,
        s0.entries@[i].recv matches Some(r) ==> r.pending_stop_spec() is None,
    ensures
        forall|j: u64| #[trigger] s1.reset_pending(j) == s0.reset_pending(j),
        forall|j: u64| #[trigger] s1.stop_pending(j) == s0.stop_pending(j),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let a = s0.entries@;
    let id = a[i].id;
    assert forall|j: u64| #[trigger] s1.reset_pending(j) == s0.reset_pending(j) && s1.stop_pending(j)
        == s0.stop_pending(j) by {
        if j == id {
            assert(!has_id(s1.entries@, id)) by {
                if has_id(s1.entries@, id) {
                    let k = choose|k: int| 0 <= k < s1.entries@.len() && (#[trigger] s1.entries@[k]).id == id;
                    if k < i {
                        assert(s1.entries@[k] == a[k]);
                    } else {
                        assert(s1.entries@[k] == a[k + 1]);
                    }
                }
            }
            lemma_part_at(s0, i);
            lemma_rx_part_at(s0, i);
        } else if has_id(s1.entries@, j) {
            let k = choose|k: int| 0 <= k < s1.entries@.len() && (#[trigger] s1.entries@[k]).id == j;
            lemma_part_at(s1, k);
            lemma_rx_part_at(s1, k);
            if k < i {
                assert(s1.entries@[k] == a[k]);
                lemma_part_at(s0, k);
                lemma_rx_part_at(s0, k);
            } else {
                assert(s1.entries@[k] == a[k + 1]);
                lemma_part_at(s0, k + 1);
                lemma_rx_part_at(s0, k + 1);
            }
        } else if has_id(a, j) {
            let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == j;
            assert(k != i);
            if k < i {
                assert(s1.entries@[k] == a[k]);
            } else {
                assert(s1.entries@[k - 1] == a[k]);
            }
        }
    }
    assert forall|j: u64| #[trigger] s1.stop_pending(j) == s0.stop_pending(j) by {
        assert(s1.reset_pending(j) == s0.reset_pending(j) && s1.stop_pending(j) == s0.stop_pending(j));
    }
}

/// Every flight as before, and no piece in `new`.
#[verifier::spinoff_prover]
proof fn lemma_tx_gained_same(s0: Streams, s1: Streams, new: Seq<SpecFrame>)
    requires
        forall|j: u64| #[trigger] s1.tx_out(j) == s0.tx_out(j),
        frame_pieces(new) == Multiset::<PieceKey>::empty(),
        forall|f: SpecFrame| #[trigger] frame_set(new).contains(f) ==> !(f is Stream),
        tops_kept(s0, s1),
        s1.tx_hist() == s0.tx_hist(),
    ensures
        tx_gained(s0, s1, new),
{
    reveal(tops_kept);
    broadcast use vstd::multiset::group_multiset_axioms;
    assert forall|j: u64, q: (u64, u64)| q != bad_piece() implies #[trigger] frame_pieces(new).count((Some(j), q))
        + ind(s0.tx_flight(j), q) == ind(s1.tx_flight(j), q) by {
        assert(s1.tx_out(j) == s0.tx_out(j));
    }
    assert forall|j: u64| #[trigger] s1.let_go(j) == s0.let_go(j) by {
        assert(s1.tx_out(j) == s0.tx_out(j));
    }
}

// ---- Sums over the entries ----

/// A node's weight in D13's measure: more than a queued id's term (one, EVCAP-R4; at most a window plus one before), so
/// a reset that queues its part's slot lowers the measure.
pub open spec fn kw() -> int {
    MAX_RECV_WINDOW as int + 2
}

/// A sending part's weight in D13's measure: `kw()` per node, those in its sets (`r`) twice, those in its slot (`t`)
/// once. Opaque: `lemma_wt` states what the sums need.
#[verifier::opaque]
spec fn wt(r: nat, t: nat) -> int {
    kw() * (2 * r + t)
}

/// `wt` grows with the weighted count `2r + t`, by at least `kw()` per unit; none for none.
proof fn lemma_wt(r1: nat, t1: nat, r2: nat, t2: nat)
    ensures
        wt(r1, t1) >= 0,
        r1 == 0 && t1 == 0 ==> wt(r1, t1) == 0,
        2 * r1 + t1 <= 2 * r2 + t2 ==> wt(r1, t1) <= wt(r2, t2),
        2 * r1 + t1 < 2 * r2 + t2 ==> wt(r1, t1) + kw() <= wt(r2, t2),
        2 * r1 + t1 <= 2058 ==> wt(r1, t1) <= 2058 * kw(),
{
    reveal(wt);
    let (a, b) = ((2 * r1 + t1) as int, (2 * r2 + t2) as int);
    assert(kw() * a >= 0) by (nonlinear_arith)
        requires
            a >= 0,
            kw() > 0,
    ;
    if a <= b {
        assert(kw() * a <= kw() * b) by (nonlinear_arith)
            requires
                a <= b,
                kw() > 0,
        ;
    }
    if a < b {
        assert(kw() * a + kw() <= kw() * b) by (nonlinear_arith)
            requires
                a + 1 <= b,
                kw() > 0,
        ;
    }
    if a <= 2058 {
        assert(kw() * a <= 2058 * kw()) by (nonlinear_arith)
            requires
                a <= 2058,
                kw() > 0,
        ;
    }
}

/// Per-entry quantities: 0 counted, 1 credited (retired less the bytes queued for the application, H34F-R15), 2 buffered, 3 physically buffered; 4 + k is 1
/// for a stream of type k; on the sending part, 8 bytes sent (`sent_end`), 9 its reservation (the
/// send queue's, `held_spec`, plus its teardown slot's window, `res_of(td_window())`, D10 (e)), 10 its
/// queue's buffers' capacity (`capacity_spec`), 11 its nodes, those in its sets weighing twice, each `kw()`
/// (D13's measure: a move to the slot halves them).
spec fn val(e: Entry, q: int) -> int {
    if 8 <= q <= 11 {
        match e.send {
            Some(p) => if q == 8 {
                p.sent_end_spec() as int
            } else if q == 9 {
                (p.held_spec() + res_of(p.td_window())) as int
            } else if q == 10 {
                p.capacity_spec() as int
            } else {
                wt(p.ranges_held(), p.td_nodes())
            },
            None => 0,
        }
    } else if q == 20 {
        // A sending part's nodes, unweighted: what `DeadStreams::units` sums.
        match e.send {
            Some(p) => (2 * p.ranges_held() + p.td_nodes()) as int,
            None => 0,
        }
    } else {
        val_rx(e, q)
    }
}

spec fn val_rx(e: Entry, q: int) -> int {
    if q == 0 {
        match e.recv {
            Some(r) => counted(r.rfc()) as int,
            None => 0,
        }
    } else if q == 1 {
        match e.recv {
            Some(r) => credited(r.rfc()) as int,
            None => 0,
        }
    } else if q == 2 {
        match e.recv {
            Some(r) => r.buffered_len_spec() as int,
            None => 0,
        }
    } else if q == 3 {
        match e.recv {
            Some(r) => r.buffered_phys() as int,
            None => 0,
        }
    } else if q == 12 {
        match e.recv {
            Some(r) => unpolled(r.rfc()) as int,
            None => 0,
        }
    } else if (e.id % 4) as int == q - 4 {
        1
    } else {
        0
    }
}

/// The selector counting peer streams of one direction.
spec fn kq(bidi: bool) -> int {
    if bidi {
        4
    } else {
        6
    }
}

spec fn sum(s: Seq<Entry>, q: int) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        sum(s.drop_last(), q) + val(s.last(), q)
    }
}

/// Where `a.insert(r, e)`'s entries sit: `e` at `r`, those of `a` below `r` in place, the rest one up.
proof fn lemma_ins_idx(a: Seq<Entry>, r: int, e: Entry)
    requires
        0 <= r <= a.len(),
    ensures
        a.insert(r, e).len() == a.len() + 1,
        a.insert(r, e)[r] == e,
        a.insert(r, e).remove(r) == a,
        forall|k: int| 0 <= k < r ==> #[trigger] a.insert(r, e)[k] == a[k],
        forall|k: int| r < k < a.len() + 1 ==> #[trigger] a.insert(r, e)[k] == a[k - 1],
        forall|k: int| 0 <= k < a.len() ==> a.insert(r, e)[if k < r { k } else { k + 1 }] == #[trigger] a[k],
{
    assert(a.insert(r, e).remove(r) =~= a);
}

proof fn lemma_sum_insert(s: Seq<Entry>, r: int, e: Entry, q: int)
    requires
        0 <= r <= s.len(),
    ensures
        sum(s.insert(r, e), q) == sum(s, q) + val(e, q),
{
    lemma_ins_idx(s, r, e);
    lemma_sum_remove(s.insert(r, e), r, q);
}

proof fn lemma_sum_update(s: Seq<Entry>, i: int, e: Entry, q: int)
    requires
        0 <= i < s.len(),
    ensures
        sum(s.update(i, e), q) == sum(s, q) - val(s[i], q) + val(e, q),
    decreases s.len(),
{
    let t = s.update(i, e);
    if i == s.len() - 1 {
        assert(t.drop_last() =~= s.drop_last());
    } else {
        assert(t.drop_last() =~= s.drop_last().update(i, e));
        lemma_sum_update(s.drop_last(), i, e, q);
    }
}

proof fn lemma_sum_remove(s: Seq<Entry>, i: int, q: int)
    requires
        0 <= i < s.len(),
    ensures
        sum(s.remove(i), q) == sum(s, q) - val(s[i], q),
    decreases s.len(),
{
    if i == s.len() - 1 {
        assert(s.remove(i) =~= s.drop_last());
    } else {
        assert(s.remove(i).drop_last() =~= s.drop_last().remove(i));
        assert(s.remove(i).last() == s.last());
        lemma_sum_remove(s.drop_last(), i, q);
    }
}

proof fn lemma_sum_take(s: Seq<Entry>, i: int, q: int)
    requires
        0 <= i < s.len(),
    ensures
        sum(s.take(i + 1), q) == sum(s.take(i), q) + val(s[i], q),
{
    assert(s.take(i + 1).drop_last() =~= s.take(i));
}

/// A prefix's buffered bytes are at most the whole's.
proof fn lemma_sum_prefix_le(s: Seq<Entry>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        sum(s.take(i), 9) <= sum(s, 9),
    decreases s.len() - i,
{
    if i == s.len() {
        assert(s.take(i) =~= s);
    } else {
        lemma_sum_take(s, i, 9);
        lemma_sum_prefix_le(s, i + 1);
    }
}

/// Each part's capacity within its reservation, summed.
proof fn lemma_sum_cap(s: Seq<Entry>)
    requires
        forall|k: int| 0 <= k < s.len() ==> 0 <= val(#[trigger] s[k], 10) <= val(s[k], 9),
    ensures
        0 <= sum(s, 10) <= sum(s, 9),
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        assert forall|k: int| 0 <= k < p.len() implies 0 <= val(#[trigger] p[k], 10) <= val(p[k], 9) by {
            assert(p[k] == s[k]);
        }
        lemma_sum_cap(p);
        assert(0 <= val(s[s.len() - 1], 10) <= val(s[s.len() - 1], 9));
    }
}

proof fn lemma_sum_buf_nonneg(s: Seq<Entry>)
    ensures
        sum(s, 9) >= 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_sum_buf_nonneg(s.drop_last());
    }
}

/// One sending part's buffered bytes are at most the whole's (`tx_held`).
proof fn lemma_sum_buf_le(s: Seq<Entry>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        0 <= val(s[i], 9) <= sum(s, 9),
{
    lemma_sum_prefix_le(s, i + 1);
    lemma_sum_take(s, i, 9);
    lemma_sum_buf_nonneg(s.take(i));
}

proof fn lemma_sum_w_nonneg(s: Seq<Entry>)
    ensures
        sum(s, 11) >= 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_sum_w_nonneg(s.drop_last());
        if let Some(q) = s.last().send {
            lemma_wt(q.ranges_held(), q.td_nodes(), 0, 0);
        }
    }
}

/// Dead entries' nodes, summed: none negative, and at most 2058 each.
proof fn lemma_sum_units(s: Seq<Entry>)
    requires
        forall|k: int| 0 <= k < s.len() ==> dead_ok(#[trigger] s[k]),
    ensures
        0 <= sum(s, 20) <= s.len() * 2058,
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        assert forall|k: int| 0 <= k < p.len() implies dead_ok(#[trigger] p[k]) by {
            assert(p[k] == s[k]);
        }
        lemma_sum_units(p);
        assert(dead_ok(s[s.len() - 1]));
        assert(s.len() * 2058 == p.len() * 2058 + 2058);
    }
}

/// Dead entries' weights, summed: at most 2058 nodes' worth each.
proof fn lemma_sum_w_le(s: Seq<Entry>)
    requires
        forall|k: int| 0 <= k < s.len() ==> dead_ok(#[trigger] s[k]),
    ensures
        sum(s, 11) <= s.len() * (2058 * kw()),
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        assert forall|k: int| 0 <= k < p.len() implies dead_ok(#[trigger] p[k]) by {
            assert(p[k] == s[k]);
        }
        lemma_sum_w_le(p);
        let e = s[s.len() - 1];
        assert(dead_ok(e));
        assert(s.last() == e);
        if let Some(q) = e.send {
            lemma_wt(q.ranges_held(), q.td_nodes(), 0, 0);
        }
        let m = p.len() as int;
        assert(m * (2058 * kw()) + 2058 * kw() == (m + 1) * (2058 * kw())) by (nonlinear_arith);
    }
}

proof fn lemma_sum_kind_nonneg(s: Seq<Entry>, q: int)
    requires
        4 <= q < 8,
    ensures
        sum(s, q) >= 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_sum_kind_nonneg(s.drop_last(), q);
    }
}

/// The per-entry bounds behind the connection-level ones.
spec fn terms_ok(e: Entry) -> bool {
    &&& 0 <= val(e, 2)
    &&& 0 <= val(e, 3) <= val(e, 2) + 2 * PAGE
    // H34F-R15: the bytes delivered and not yet polled still hold their credit, beside the buffered ones.
    &&& 0 <= val(e, 12)
    &&& val(e, 2) + val(e, 12) <= val(e, 0) - val(e, 1)
    &&& 0 <= val(e, 1) <= val(e, 0)
}

proof fn lemma_sum_bounds(s: Seq<Entry>)
    requires
        forall|k: int| 0 <= k < s.len() ==> terms_ok(#[trigger] s[k]),
    ensures
        0 <= sum(s, 2),
        0 <= sum(s, 3) <= sum(s, 2) + 2 * PAGE * s.len(),
        0 <= sum(s, 12),
        sum(s, 2) + sum(s, 12) <= sum(s, 0) - sum(s, 1),
        0 <= sum(s, 1) <= sum(s, 0),
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        assert forall|k: int| 0 <= k < p.len() implies terms_ok(#[trigger] p[k]) by {
            assert(p[k] == s[k]);
        }
        lemma_sum_bounds(p);
        assert(terms_ok(s[s.len() - 1]));
        assert(2 * PAGE * s.len() == 2 * PAGE * p.len() + 2 * PAGE) by (nonlinear_arith)
            requires
                s.len() == p.len() + 1,
        ;
    }
}

// ---- Entry invariants ----

/// Some entry is stream `id`.
spec fn has_id(s: Seq<Entry>, id: u64) -> bool {
    exists|k: int| 0 <= k < s.len() && (#[trigger] s[k]).id == id
}

/// One entry: its parts match its type, and its receiving part runs our window for that type.
spec fn entry_ok(e: Entry, rxb: u64, rxu: u64) -> bool {
    &&& e.id % 4 != 1
    &&& ((e.id % 4 == 0 || e.id % 4 == 2) <==> e.recv is Some)
    &&& ((e.id % 4 == 0 || e.id % 4 == 3) <==> e.send is Some)
    &&& e.recv matches Some(r) ==> r.wf() && r.id_spec() == e.id && r.window_spec() == (if e.id
        % 4 == 0 {
        rxb
    } else {
        rxu
    })
    &&& e.send matches Some(s) ==> s.wf()
    &&& e.recv matches Some(r) ==> spent_ok(r)
}

proof fn lemma_terms(e: Entry, rxb: u64, rxu: u64)
    requires
        entry_ok(e, rxb, rxu),
    ensures
        terms_ok(e),
{
    if let Some(r) = e.recv {
        r.lemma_wf();
        lemma_retired_le_counted(r.id_spec(), r.window_spec(), r.trace());
        lemma_recv_inv(r.id_spec(), r.window_spec(), r.trace());
        lemma_polled_split(r.id_spec(), r.rfc());
    }
}

/// A stream ID that was opened: by the peer, or by us.
spec fn created(ids: StreamIds, id: u64) -> bool {
    ids.peer_created_spec(id) || ids.local_uni_created_spec(id)
}

/// The per-entry invariants and the ID bookkeeping around them.
spec fn entries_ok(
    s: Seq<Entry>,
    ids: StreamIds,
    rxb: u64,
    rxu: u64,
    rtr: Map<u64, Seq<SpecRecvIn>>,
    removed: Set<u64>,
    resets: Map<u64, (u64, bool)>,
) -> bool {
    &&& forall|k: int| 0 <= k < s.len() ==> entry_ok(#[trigger] s[k], rxb, rxu)
    &&& forall|j: int, k: int|
        0 <= j < s.len() && 0 <= k < s.len() && j != k ==> (#[trigger] s[j]).id != (
        #[trigger] s[k]).id
    &&& forall|k: int| 0 <= k < s.len() ==> created(ids, (#[trigger] s[k]).id)
    &&& forall|k: int| 0 <= k < s.len() ==> !removed.contains((#[trigger] s[k]).id)
    // Each receiving part's trace is the recorded one.
    &&& forall|k: int|
        0 <= k < s.len() ==> ((#[trigger] s[k]).recv matches Some(r) ==> rtr.contains_key(s[k].id)
            && rtr[s[k].id] == r.trace())
    // §11.2 (finished in Task 6): a sending part is reset only by the peer's STOP_SENDING, with
    // its code.
    &&& forall|k: int|
        0 <= k < s.len() ==> ((#[trigger] s[k]).send matches Some(p) ==> (
        p.reset_spec() matches Some(c) ==> resets.contains_key(s[k].id) && resets[s[k].id].0 == c.0)
            && (resets.contains_key(s[k].id) ==> p.reset_spec() is Some))
}

/// A removed stream's receiving part: terminal, without error, every event taken by the application (EVCAP-R3), its
/// `StopSending` event too (EVCAP-R2b).
spec fn removed_ok(s: SpecRecv) -> bool {
    terminal(s.state) && s.err is None && s.taken == s.events.len() && !s.stop_ev
}

/// The recorded traces: one per peer stream opened, each removed stream's terminal, and every
/// other one live.
spec fn records_ok(
    s: Seq<Entry>,
    ids: StreamIds,
    rxb: u64,
    rxu: u64,
    rtr: Map<u64, Seq<SpecRecvIn>>,
    removed: Set<u64>,
    resets: Map<u64, (u64, bool)>,
) -> bool {
    &&& forall|id: u64| #[trigger] rtr.contains_key(id) == ids.peer_created_spec(id)
    &&& forall|id: u64| #[trigger]
        removed.contains(id) ==> rtr.contains_key(id) && removed_ok(
            rfc_recv(
                id,
                if id % 4 == 0 {
                    rxb
                } else {
                    rxu
                },
                rtr[id],
            ),
        )
    &&& forall|id: u64| #[trigger]
        rtr.contains_key(id) && !removed.contains(id) ==> has_id(s, id)
    &&& forall|id: u64| #[trigger] resets.contains_key(id) ==> created(ids, id)
}

// ---- The delivery queue (9b2 D13) ----

/// Entry `e`'s receiving part has bytes or the FIN left to deliver.
spec fn eready(e: Entry) -> bool {
    e.recv matches Some(r) && recv_ready(r.rfc())
}

/// Entry `e`'s sending part holds nodes in its teardown slot (D10 (e)): `deliver_some` reaps it.
spec fn etd(e: Entry) -> bool {
    e.send matches Some(p) && p.td_nodes() > 0
}

/// Entry `e0` became `ne` with the queue unchanged: the flag kept, and nothing newly to deliver or reap unless
/// already queued (a reset of a queued entry adds a slot to it).
spec fn qkeep(e0: Entry, ne: Entry) -> bool {
    &&& ne.queued == e0.queued
    &&& eready(ne) ==> eready(e0) || e0.queued
    &&& etd(ne) ==> etd(e0) || e0.queued
    &&& etd(e0) && !etd(ne) && e0.queued ==> ne.recv is Some
}

/// The queued entries.
spec fn qcount(s: Seq<Entry>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        qcount(s.drop_last()) + if s.last().queued {
            1nat
        } else {
            0nat
        }
    }
}

/// Some queued entry is stream `id`.
spec fn qd(s: Seq<Entry>, id: u64) -> bool {
    exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).id == id && s[i].queued
}

/// The queue holds each queued entry's id once, oldest first; a queued entry has a receiving part or a non-empty
/// teardown slot, and one with bytes or the FIN left to deliver, or with a non-empty slot, is queued (D13, D10 (e)).
/// Opaque: only the queue's lemmas read it.
#[verifier::opaque]
spec fn qinv(s: Seq<Entry>, qv: Seq<u64>) -> bool {
    &&& qv.no_duplicates()
    &&& qv.len() == qcount(s)
    &&& forall|k: int| 0 <= k < qv.len() ==> qd(s, #[trigger] qv[k])
    &&& forall|i: int| 0 <= i < s.len() ==> ((#[trigger] s[i]).queued ==> s[i].recv is Some || etd(s[i]))
    &&& forall|i: int| 0 <= i < s.len() ==> (eready(#[trigger] s[i]) ==> s[i].queued)
    &&& forall|i: int| 0 <= i < s.len() ==> (etd(#[trigger] s[i]) ==> s[i].queued)
}

/// The queue is well formed and `qinv` holds: one opaque conjunct of `Streams::wf`.
#[verifier::opaque]
spec fn queue_ok(s: Seq<Entry>, q: IdQueue) -> bool {
    q.wf() && qinv(s, q@)
}

proof fn lemma_queue_ok(s: Seq<Entry>, q: IdQueue)
    ensures
        queue_ok(s, q) == (q.wf() && qinv(s, q@)),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    reveal(queue_ok);
}

/// The ids of `s` are distinct.
spec fn ids_distinct(s: Seq<Entry>) -> bool {
    forall|j: int, k: int|
        0 <= j < s.len() && 0 <= k < s.len() && j != k ==> (#[trigger] s[j]).id != (#[trigger] s[k]).id
}

proof fn lemma_qcount_update(s: Seq<Entry>, i: int, e: Entry)
    requires
        0 <= i < s.len(),
    ensures
        qcount(s.update(i, e)) + (if s[i].queued {
            1nat
        } else {
            0nat
        }) == qcount(s) + (if e.queued {
            1nat
        } else {
            0nat
        }),
    decreases s.len(),
{
    let t = s.update(i, e);
    if i == s.len() - 1 {
        assert(t.drop_last() =~= s.drop_last());
    } else {
        assert(t.drop_last() =~= s.drop_last().update(i, e));
        lemma_qcount_update(s.drop_last(), i, e);
    }
}

proof fn lemma_qcount_remove(s: Seq<Entry>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        qcount(s.remove(i)) + (if s[i].queued {
            1nat
        } else {
            0nat
        }) == qcount(s),
    decreases s.len(),
{
    if i == s.len() - 1 {
        assert(s.remove(i) =~= s.drop_last());
    } else {
        assert(s.remove(i).drop_last() =~= s.drop_last().remove(i));
        assert(s.remove(i).last() == s.last());
        lemma_qcount_remove(s.drop_last(), i);
    }
}

/// At most every entry is queued, and fewer while one is not.
proof fn lemma_qcount_le(s: Seq<Entry>)
    ensures
        qcount(s) <= s.len(),
        forall|i: int| 0 <= i < s.len() && !(#[trigger] s[i]).queued ==> qcount(s) < s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        lemma_qcount_le(p);
        assert forall|i: int| 0 <= i < s.len() && !(#[trigger] s[i]).queued implies qcount(s) < s.len() by {
            if i < p.len() {
                assert(p[i] == s[i]);
            }
        }
    }
}

/// Entry `i` replaced by `ne` (same id), the queue going from `qv` to `qv2`: unchanged with the flag, `ne`'s id
/// appended as it becomes queued, or popped (re-appended while still queued).
proof fn lemma_qinv_set(s: Seq<Entry>, i: int, ne: Entry, qv: Seq<u64>, qv2: Seq<u64>)
    requires
        qinv(s, qv),
        0 <= i < s.len(),
        ids_distinct(s),
        ne.id == s[i].id,
        ne.queued ==> ne.recv is Some || etd(ne),
        eready(ne) ==> ne.queued,
        etd(ne) ==> ne.queued,
        ({
            ||| ne.queued == s[i].queued && qv2 == qv
            ||| !s[i].queued && ne.queued && qv2 == qv.push(ne.id)
            ||| qv.len() > 0 && qv[0] == ne.id && (if ne.queued {
                qv2 == qv.drop_first().push(ne.id)
            } else {
                qv2 == qv.drop_first()
            })
        }),
    ensures
        qinv(s.update(i, ne), qv2),
{
    reveal(qinv);
    let t = s.update(i, ne);
    lemma_qcount_update(s, i, ne);
    if qv.len() > 0 && qv[0] == ne.id && !(ne.queued == s[i].queued && qv2 == qv) && !(!s[i].queued && ne.queued
        && qv2 == qv.push(ne.id)) {
        // The popped id is entry `i`'s: the only entry with that id.
        assert(qd(s, qv[0]));
        let j = choose|j: int| 0 <= j < s.len() && (#[trigger] s[j]).id == qv[0] && s[j].queued;
        assert(j == i);
    }
    if !s[i].queued && ne.queued && qv2 == qv.push(ne.id) {
        assert forall|k: int| 0 <= k < qv.len() implies qv[k] != ne.id by {
            assert(qd(s, qv[k]));
            let j = choose|j: int| 0 <= j < s.len() && (#[trigger] s[j]).id == qv[k] && s[j].queued;
            assert(j != i);
        }
    }
    let rest = if qv.len() > 0 && qv[0] == ne.id && !(ne.queued == s[i].queued && qv2 == qv) && !(!s[i].queued
        && ne.queued && qv2 == qv.push(ne.id)) {
        qv.drop_first()
    } else {
        qv
    };
    assert forall|k: int| 0 <= k < qv2.len() implies qd(t, #[trigger] qv2[k]) by {
        if qv2[k] == ne.id {
            assert(t[i].id == ne.id);
        } else {
            let kk = if rest == qv { k } else { k + 1 };
            assert(qv2[k] == qv[kk]);
            assert(qd(s, qv[kk]));
            let j = choose|j: int| 0 <= j < s.len() && (#[trigger] s[j]).id == qv[kk] && s[j].queued;
            assert(j != i);
            assert(t[j] == s[j]);
        }
    }
    assert forall|k: int| 0 <= k < t.len() implies ((#[trigger] t[k]).queued ==> t[k].recv is Some || etd(t[k])) && (
    eready(t[k]) ==> t[k].queued) && (etd(t[k]) ==> t[k].queued) by {
        if k != i {
            assert(t[k] == s[k]);
        }
    }
}

/// Entry `i` removed while not queued.
proof fn lemma_qinv_remove(s: Seq<Entry>, i: int, qv: Seq<u64>)
    requires
        qinv(s, qv),
        0 <= i < s.len(),
        !s[i].queued,
    ensures
        qinv(s.remove(i), qv),
{
    reveal(qinv);
    let t = s.remove(i);
    lemma_qcount_remove(s, i);
    assert forall|k: int| 0 <= k < qv.len() implies qd(t, #[trigger] qv[k]) by {
        assert(qd(s, qv[k]));
        let j = choose|j: int| 0 <= j < s.len() && (#[trigger] s[j]).id == qv[k] && s[j].queued;
        assert(j != i);
        let jj = if j < i { j } else { j - 1 };
        assert(t[jj] == s[j]);
    }
    assert forall|k: int| 0 <= k < t.len() implies ((#[trigger] t[k]).queued ==> t[k].recv is Some || etd(t[k])) && (
    eready(t[k]) ==> t[k].queued) && (etd(t[k]) ==> t[k].queued) by {
        let kk = if k < i { k } else { k + 1 };
        assert(t[k] == s[kk]);
    }
}

/// An entry inserted unqueued with nothing to deliver.
proof fn lemma_qinv_insert(s: Seq<Entry>, r: int, e: Entry, qv: Seq<u64>)
    requires
        qinv(s, qv),
        0 <= r <= s.len(),
        !e.queued,
        !eready(e),
        !etd(e),
    ensures
        qinv(s.insert(r, e), qv),
{
    reveal(qinv);
    let t = s.insert(r, e);
    lemma_ins_idx(s, r, e);
    lemma_qcount_remove(t, r);
    assert forall|k: int| 0 <= k < qv.len() implies qd(t, #[trigger] qv[k]) by {
        assert(qd(s, qv[k]));
        let j = choose|j: int| 0 <= j < s.len() && (#[trigger] s[j]).id == qv[k] && s[j].queued;
        let jj = if j < r { j } else { j + 1 };
        assert(t[jj] == s[j]);
    }
    assert forall|k: int| 0 <= k < t.len() implies ((#[trigger] t[k]).queued ==> t[k].recv is Some || etd(t[k])) && (
    eready(t[k]) ==> t[k].queued) && (etd(t[k]) ==> t[k].queued) by {
        if k < r {
            assert(t[k] == s[k]);
        } else if k > r {
            assert(t[k] == s[k - 1]);
        }
    }
}

/// An empty queue over entries none of which is queued or has anything to deliver.
proof fn lemma_qinv_empty()
    ensures
        qinv(Seq::<Entry>::empty(), Seq::<u64>::empty()),
{
    reveal(qinv);
}

/// What `qinv` gives: the queue as long as the queued entries, each queued id a queued entry's, queued entries
/// with receiving parts.
proof fn lemma_qinv_facts(s: Seq<Entry>, qv: Seq<u64>)
    requires
        qinv(s, qv),
    ensures
        qv.len() == qcount(s),
        qv.no_duplicates(),
        forall|k: int| 0 <= k < qv.len() ==> qd(s, #[trigger] qv[k]),
        forall|i: int| 0 <= i < s.len() ==> ((#[trigger] s[i]).queued ==> s[i].recv is Some || etd(s[i])),
        forall|i: int| 0 <= i < s.len() ==> (eready(#[trigger] s[i]) ==> s[i].queued),
        forall|i: int| 0 <= i < s.len() ==> (etd(#[trigger] s[i]) ==> s[i].queued),
{
    reveal(qinv);
}

/// `f` at each entry's id, summed: the receiving parts' delivery weights (`rx_wt`, D13's measure, EVCAP-R4).
spec fn ew(f: spec_fn(u64) -> nat, a: Seq<Entry>) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        ew(f, a.drop_last()) + f(a.last().id)
    }
}

/// The same ids in the same places.
spec fn same_ids(a: Seq<Entry>, b: Seq<Entry>) -> bool {
    &&& b.len() == a.len()
    &&& forall|k: int| 0 <= k < a.len() ==> #[trigger] b[k].id == a[k].id
}

/// `ew` reads `f` only at the entries' ids, in place.
proof fn lemma_ew_ext(f: spec_fn(u64) -> nat, g: spec_fn(u64) -> nat, a: Seq<Entry>, b: Seq<Entry>)
    requires
        same_ids(a, b),
        forall|k: int| 0 <= k < a.len() ==> f(#[trigger] a[k].id) == g(a[k].id),
    ensures
        ew(f, a) == ew(g, b),
    decreases a.len(),
{
    if a.len() > 0 {
        let pa = a.drop_last();
        let pb = b.drop_last();
        assert forall|k: int| 0 <= k < pa.len() implies f(#[trigger] pa[k].id) == g(pa[k].id) by {
            assert(pa[k] == a[k]);
        }
        assert forall|k: int| 0 <= k < pa.len() implies #[trigger] pb[k].id == pa[k].id by {
            assert(pa[k] == a[k] && pb[k] == b[k]);
        }
        lemma_ew_ext(f, g, pa, pb);
        assert(a.last() == a[a.len() - 1] && b.last() == b[b.len() - 1]);
    }
}

/// `ew` with entry `i` at `f`'s value `v` instead of `f(a[i].id)`, the rest in place: the sum moves by the difference.
proof fn lemma_ew_one(f: spec_fn(u64) -> nat, g: spec_fn(u64) -> nat, a: Seq<Entry>, b: Seq<Entry>, i: int)
    requires
        same_ids(a, b),
        0 <= i < a.len(),
        forall|k: int| 0 <= k < a.len() && k != i ==> f(#[trigger] a[k].id) == g(a[k].id),
    ensures
        ew(g, b) + f(a[i].id) == ew(f, a) + g(a[i].id),
    decreases a.len(),
{
    let pa = a.drop_last();
    let pb = b.drop_last();
    assert forall|k: int| 0 <= k < pa.len() implies #[trigger] pb[k].id == pa[k].id by {
        assert(pa[k] == a[k] && pb[k] == b[k]);
    }
    assert(a.last() == a[a.len() - 1] && b.last() == b[b.len() - 1]);
    if i == a.len() - 1 {
        assert forall|k: int| 0 <= k < pa.len() implies f(#[trigger] pa[k].id) == g(pa[k].id) by {
            assert(pa[k] == a[k]);
        }
        lemma_ew_ext(f, g, pa, pb);
    } else {
        assert forall|k: int| 0 <= k < pa.len() && k != i implies f(#[trigger] pa[k].id) == g(pa[k].id) by {
            assert(pa[k] == a[k]);
        }
        assert(pa[i] == a[i]);
        lemma_ew_one(f, g, pa, pb, i);
    }
}

/// Entry `i` removed: `ew` loses its term.
proof fn lemma_ew_remove(f: spec_fn(u64) -> nat, a: Seq<Entry>, i: int)
    requires
        0 <= i < a.len(),
    ensures
        ew(f, a.remove(i)) + f(a[i].id) == ew(f, a),
    decreases a.len(),
{
    let p = a.drop_last();
    assert(a.last() == a[a.len() - 1]);
    if i == a.len() - 1 {
        assert(a.remove(i) =~= p);
    } else {
        lemma_ew_remove(f, p, i);
        assert(a.remove(i).drop_last() =~= p.remove(i));
        assert(a.remove(i).last() == a.last());
        assert(p[i] == a[i]);
    }
}

/// Every term at most `b`: the sum at most `len * b`.
proof fn lemma_ew_bound(f: spec_fn(u64) -> nat, a: Seq<Entry>, b: nat)
    requires
        forall|k: int| 0 <= k < a.len() ==> f(#[trigger] a[k].id) <= b,
    ensures
        ew(f, a) <= a.len() * b,
    decreases a.len(),
{
    if a.len() > 0 {
        let p = a.drop_last();
        assert forall|k: int| 0 <= k < p.len() implies f(#[trigger] p[k].id) <= b by {
            assert(p[k] == a[k]);
        }
        lemma_ew_bound(f, p, b);
        assert(f(a.last().id) <= b) by {
            assert(a.last() == a[a.len() - 1]);
        }
        assert((p.len() + 1) * b == p.len() * b + b) by (nonlinear_arith);
    }
}

/// One entry's removal (`Streams::gc`, 9b2 Task 10d item 5): the map removal (`c_rm`, avl's split, pop_min and join2
/// at most `map_ht()` high; scaffold QS-1), one unit, the receiving part's ring (`c_rempty`: terminal, so it holds no page) and the sending part's queue (`c_sfree`; its sets and slot
/// are empty then).
pub open spec fn c_gc() -> nat {
    c_rm() + 1 + c_rempty() + c_sfree()
}

/// The most `open_to` charges: an insert (`c_ins`) per stream it opens, at most `max_entries()`, and one spare (its
/// budget form's room for the last insert).
pub open spec fn c_open() -> nat {
    (max_entries() + 1) * c_open1()
}

/// One implicit open: the map insert and the parts built (`c_pnew`).
pub open spec fn c_open1() -> nat {
    c_ins() + c_pnew()
}

/// What a frame costs its receiving part (`feed_recv`, 9b2 Task 10d item 4): STREAM's insert (`on_data`) and the
/// delivery of at most its bytes (`deliver`); RESET_STREAM's ring free (`on_reset`).
pub open spec fn c_feed(f: SpecFrame) -> nat {
    match f {
        SpecFrame::Stream { data, .. } => (c_ri() + 1) * (data.len() + 2 * (PAGE as nat)) + NP_MAX as nat + c_rd() * (data.len()
            + data.len() / (PAGE as nat) + 2) + 1,
        SpecFrame::ResetStream { .. } => c_rfree(),
        _ => 0,
    }
}

/// A stream frame's cost at its entry (`Streams::deliver_at`): its receiving part's (`c_feed`), a STOP_SENDING's reset
/// (`c_sfree`), the entry's removal (`c_gc`), and the map's two swaps and the removal's read (`c_swap` each).
pub open spec fn c_srx_at(f: SpecFrame) -> nat {
    c_feed(f) + (if f is StopSending {
        c_sfree()
    } else {
        0
    }) + c_gc() + 3 * c_swap()
}

/// One stream-layer frame's cost (`Streams::on_frame`, 9b2 Task 10d items 4 and 5): the implicit opens (`c_open`), the
/// id lookup (`c_find`) and the cost at the entry (`c_srx_at`). The map is on `byteq::avl` (scaffold QS-1), so the
/// lookup and the opens are charged (Q20 closed).
pub open spec fn c_srx(f: SpecFrame) -> nat {
    c_open() + c_find() + c_srx_at(f)
}

/// `c_srx` but the implicit opens: the id lookup and the cost at the entry. The opens are paid from the peer's stream
/// credit (`Streams::open_debt`), so a datagram of many frames pays them once.
pub open spec fn c_sframe(f: SpecFrame) -> nat {
    c_find() + c_srx_at(f)
}

/// `deliver_some`'s map work: the id lookup, the head entry's two swaps and the removal's read, the removal, and two
/// units (the removal's and the delivery's).
pub open spec fn c_dmap() -> nat {
    c_find() + 3 * c_swap() + c_rm() + 2
}

/// Every sending part has the application streams' queue capacity, so `write_b`'s `write_cap` is a constant.
pub proof fn lemma_write_cap_le(s: Streams, id: u64)
    requires
        s.wf(),
    ensures
        write_cap(s, id) <= STREAM_SEND_CAP,
{
    s.entries.lemma_wf();
    if has_id(s.entries@, id) {
        let k = choose|k: int| 0 <= k < s.entries@.len() && (#[trigger] s.entries@[k]).id == id;
        assert(ent_ok(s.entries@[k]));
    }
}

/// What opening a stream builds besides its map node: the receiving part and, for a bidirectional stream, the sending
/// part. Neither allocates (`Ring::new` makes no slot vector, `SendStream::new` no queue: both come with the first
/// bytes, charged there), so each is one unit.
pub open spec fn c_pnew() -> nat {
    2
}

/// The map's cost constants as numbers, for conn's mirrors (`lemma_frame_unit`'s `c_gc` and `c_srx` bounds, `c_dsome`).
pub proof fn lemma_map_costs()
    ensures
        c_find() == 12,
        c_swap() == 1859,
        c_ins() == 473,
        c_rm() == 616,
        c_gc() == 878,
        c_open() == 53_200,
        c_open() + c_find() + 3 * c_swap() == 58_789,
        c_dmap() == 6207,
        c_ack_part() == 56_429,
{
    assert(c_find() == 12) by (compute_only);
    assert(c_swap() == 1859) by (compute_only);
    assert(c_ins() == 473) by (compute_only);
    assert(c_rm() == 616) by (compute_only);
    assert(c_gc() == 878) by (compute_only);
    assert(c_open() == 53_200) by (compute_only);
    assert(c_dmap() == 6207) by (compute_only);
    assert(c_ack_part() == 56_429) by (compute_only);
}

/// A STREAM frame's `c_srx` is within `26·d + 109,000`, `c_open()` = 96,900 of it (conn's `rx_cost::lemma_frame_unit`).
pub proof fn lemma_srx_stream(f: SpecFrame)
    requires
        f is Stream,
    ensures
        c_srx(f) <= 26 * f->Stream_data.len() + 109_000,
{
    lemma_map_costs();
    let d = f->Stream_data.len();
    let q = d / (PAGE as nat);
    assert(256 * q <= d) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(d as int, 256);
    }
    assert(c_feed(f) == 9 * (d + 512) + 258 + 16 * (d + q + 2) + 1);
}

/// The most entries: our peer streams of both directions and our own unidirectional ones.
pub open spec fn max_entries() -> nat {
    (MAX_LOCAL_STREAMS + MAX_LOCAL_UNI + MAX_OWN_UNI) as nat
}

/// The most `DeadStreams::units` can be: `max_entries()` entries of 2058 nodes each.
pub open spec fn dead_units_max() -> nat {
    max_entries() * 2059 + 1
}

/// `Streams::wf`'s scalar limits: the id allocator, both credits and the pinned receive windows.
#[verifier::opaque]
spec fn wf_limits(
    ids: StreamIds,
    conn_recv: RecvCredit,
    conn_send: SendCredit,
    rx_bidi: u64,
    rx_uni: u64,
    tx_uni: u64,
    rx_conn: u64,
) -> bool {
    &&& ids.wf()
    &&& conn_recv.wf()
    &&& conn_recv.cap_spec() == VARINT_MAX
    &&& conn_send.wf()
    &&& rx_bidi <= VARINT_MAX
    &&& rx_uni <= VARINT_MAX
    &&& crate::ring::window_ok(rx_bidi)
    &&& crate::ring::window_ok(rx_uni)
    &&& ids.peer_credit_spec(true).window_spec() <= MAX_LOCAL_STREAMS
    &&& ids.peer_credit_spec(false).window_spec() <= MAX_LOCAL_UNI
    &&& tx_uni <= VARINT_MAX
    &&& conn_recv.window_spec() == rx_conn
    &&& rx_conn <= crate::ring::LOCAL_MAX_DATA
}

/// `Streams::wf`'s flow control and stream counts: the sums over the entries against the credits.
#[verifier::opaque]
spec fn wf_flow(
    entries: Seq<Entry>,
    ids: StreamIds,
    conn_recv: RecvCredit,
    conn_send: SendCredit,
    conn_counted: u64,
    gone: nat,
    tx_gone: nat,
) -> bool {
    // What we sent, removed streams included, is what the peer's MAX_DATA was spent on.
    &&& conn_send.used_spec() == tx_gone + sum(entries, 8)
    // Connection flow control (§4.1, §4.5, §19.9).
    &&& conn_counted <= conn_recv.limit_spec()
    &&& conn_counted == gone + sum(entries, 0)
    &&& conn_recv.consumed_spec() == gone + sum(entries, 1)
    // Live peer streams + closed ones = opened ones, per direction.
    &&& sum(entries, 4) + ids.peer_credit_spec(true).consumed_spec() == ids.peer_opened_spec(true)
    &&& sum(entries, 6) + ids.peer_credit_spec(false).consumed_spec() == ids.peer_opened_spec(false)
}

/// `Streams::wf`'s send-buffer bound: the sending parts' reservations (`res_of(peak)` each) fit `MAX_SEND_BUFFER`. Its own part,
/// so that BQF can redefine the reservation.
#[verifier::opaque]
spec fn wf_send_buf(entries: Seq<Entry>) -> bool {
    sum(entries, 9) <= MAX_SEND_BUFFER as int
}

/// `Streams::wf`'s per-stream invariants: every entry well formed, and the records of removed and reset streams.
#[verifier::opaque]
spec fn wf_entries(
    entries: Seq<Entry>,
    ids: StreamIds,
    rx_bidi: u64,
    rx_uni: u64,
    rtr: Map<u64, Seq<SpecRecvIn>>,
    removed: Set<u64>,
    resets: Map<u64, (u64, bool)>,
) -> bool {
    &&& entries_ok(entries, ids, rx_bidi, rx_uni, rtr, removed, resets)
    &&& records_ok(entries, ids, rx_bidi, rx_uni, rtr, removed, resets)
}

/// What the application did to the sending parts, removed streams included: the streams whose FIN it wrote (`write` with
/// `fin`), and every byte it wrote on each stream, in order (master clause A: what our STREAM frames may carry).
pub struct TxHist {
    pub fins: Set<u64>,
    pub wrote: Map<u64, Seq<u8>>,
}

/// The bytes written on stream `id`, none if it was never written.
pub open spec fn wrote_at(h: TxHist, id: u64) -> Seq<u8> {
    if h.wrote.contains_key(id) {
        h.wrote[id]
    } else {
        Seq::empty()
    }
}

/// `data` written on stream `id`, with its FIN if `fin`.
pub open spec fn hist_write(h: TxHist, id: u64, data: Seq<u8>, fin: bool) -> TxHist {
    TxHist {
        fins: if fin {
            h.fins.insert(id)
        } else {
            h.fins
        },
        wrote: h.wrote.insert(id, wrote_at(h, id) + data),
    }
}

/// `h1` extends `h0` on stream `id` only.
spec fn hist_grown(h0: TxHist, h1: TxHist, id: u64) -> bool {
    &&& h0.fins.subset_of(h1.fins)
    &&& forall|x: u64| x != id ==> #[trigger] h1.fins.contains(x) == h0.fins.contains(x)
    &&& forall|x: u64| x != id ==> #[trigger] wrote_at(h1, x) == wrote_at(h0, x)
    &&& forall|x: u64| x != id ==> #[trigger] h1.wrote.contains_key(x) == h0.wrote.contains_key(x)
    &&& h0.wrote.contains_key(id) ==> h1.wrote.contains_key(id)
}

/// An entry's sending part has written what the history records for its stream, the FIN too unless it was reset.
spec fn wrote_ok(e: Entry, h: TxHist) -> bool {
    e.send matches Some(p) ==> p.all_written() == wrote_at(h, e.id) && (h.fins.contains(e.id) ==> fin_or_reset(p))
}

/// The part's FIN is written, or it was reset.
spec fn fin_or_reset(p: SendStream) -> bool {
    p.fin_written_spec() || p.reset_spec() is Some
}

/// `e1`'s sending part has written what `e0`'s had.
spec fn wrote_kept(e0: Entry, e1: Entry) -> bool {
    e1.send matches Some(p1) ==> (e0.send matches Some(p0) && p1.all_written() == p0.all_written() && (fin_or_reset(p0) ==> fin_or_reset(p1)))
}

/// `Streams::wf`: nothing was written on a stream not created yet, and our own streams' writes are recorded.
#[verifier::opaque]
spec fn wf_wrote(ids: StreamIds, h: TxHist) -> bool {
    &&& forall|x: u64| !created(ids, x) ==> #[trigger] wrote_at(h, x) == Seq::<u8>::empty()
    &&& forall|x: u64| #[trigger] h.fins.contains(x) ==> created(ids, x)
    // Our own stream is created by its first write.
    &&& forall|x: u64| #[trigger] ids.local_uni_created_spec(x) ==> h.wrote.contains_key(x)
}

/// More streams created, and writes only on created ones, keep `wf_wrote`.
proof fn lemma_wrote_ids(i0: StreamIds, i1: StreamIds, h: TxHist)
    requires
        wf_wrote(i0, h),
        forall|x: u64| #[trigger] created(i0, x) ==> created(i1, x),
        forall|x: u64| #[trigger] i1.local_uni_created_spec(x) ==> i0.local_uni_created_spec(x) || h.wrote.contains_key(x),
    ensures
        wf_wrote(i1, h),
{
    reveal(wf_wrote);
}

/// Our stream `id` created by its first write.
proof fn lemma_wrote_new(i0: StreamIds, i1: StreamIds, h0: TxHist, h1: TxHist, id: u64)
    requires
        i0.wf(),
        i1.wf(),
        wf_wrote(i0, h0),
        hist_grown(h0, h1, id),
        h1.wrote.contains_key(id),
        i1.local_uni_created_spec(id),
        i1.local_uni_spec().used_spec() == id / 4 + 1,
        i0.local_uni_spec().used_spec() == id / 4,
        forall|x: u64| #[trigger] created(i0, x) ==> created(i1, x),
    ensures
        wf_wrote(i1, h1),
{
    reveal(wf_wrote);
    i0.lemma_wf();
    i1.lemma_wf();
    assert forall|x: u64| #[trigger] i1.local_uni_created_spec(x) implies h1.wrote.contains_key(x) by {
        assert(x == id || i0.local_uni_created_spec(x));
    }
}

proof fn lemma_wrote_grown(i: StreamIds, h0: TxHist, h1: TxHist, id: u64)
    requires
        wf_wrote(i, h0),
        hist_grown(h0, h1, id),
        created(i, id),
    ensures
        wf_wrote(i, h1),
{
    reveal(wf_wrote);
}

proof fn lemma_wrote_none(i: StreamIds, h: TxHist, id: u64)
    requires
        wf_wrote(i, h),
        !created(i, id),
    ensures
        wrote_at(h, id) == Seq::<u8>::empty(),
        !h.fins.contains(id),
{
    reveal(wf_wrote);
}

/// Entry `i`'s sending part and the history.
proof fn lemma_wrote_part(a: Seq<Entry>, i: int, resets: Map<u64, (u64, bool)>, removed: Set<u64>, h: TxHist)
    requires
        wf_fins(a, resets, removed, h),
        0 <= i < a.len(),
    ensures
        wrote_ok(a[i], h),
        fin_of(a[i]) ==> h.fins.contains(a[i].id),
{
    reveal(wf_fins);
    assert(a[i] == a[i]);
}

/// Stream `id`'s sending part has an end recorded (QS-4b): our FIN written, or a reset (ours, or the peer's
/// STOP_SENDING, whose `StopSending` event went to the caller, which need not know the stream yet).
spec fn ended_rec(fins: Set<u64>, resets: Map<u64, (u64, bool)>, id: u64) -> bool {
    fins.contains(id) || resets.contains_key(id)
}

/// The entry's sending part has its FIN written.
spec fn fin_of(e: Entry) -> bool {
    e.send matches Some(p) && p.fin_written_spec()
}

/// `Streams::wf`'s send-side history (QS-4b): a FIN written is recorded, and a removed peer bidirectional stream's
/// sending part ended through a recorded cause (its FIN written or a reset), RFC 9000 §3.1: a sending part reaches a
/// terminal state ("Data Recvd", "Reset Recvd") only after the FIN or a RESET_STREAM.
#[verifier::opaque]
spec fn wf_fins(entries: Seq<Entry>, resets: Map<u64, (u64, bool)>, removed: Set<u64>, h: TxHist) -> bool {
    let fins = h.fins;
    &&& forall|k: int| 0 <= k < entries.len() ==> wrote_ok(#[trigger] entries[k], h)
    &&& forall|k: int| 0 <= k < entries.len() && fin_of(#[trigger] entries[k]) ==> fins.contains(entries[k].id)
    &&& forall|x: u64| #[trigger] removed.contains(x) && x % 4 == 0 ==> ended_rec(fins, resets, x)
    &&& own_ended(entries, resets, h)
}

/// A stream of ours that was written and has no entry any more ended through a recorded cause (RFC 9000 §3.1).
spec fn own_ended(entries: Seq<Entry>, resets: Map<u64, (u64, bool)>, h: TxHist) -> bool {
    forall|x: u64| x % 4 == 3 && #[trigger] h.wrote.contains_key(x) && !has_id(entries, x) ==> ended_rec(h.fins, resets, x)
}

/// `Streams::wf`'s release record (H34-R1): an entry whose flag is set has its id in `released`, and every removed
/// stream was released (`gc` removes a peer stream only once its flag is set).
#[verifier::opaque]
spec fn wf_rel(entries: Seq<Entry>, removed: Set<u64>, released: Set<u64>) -> bool {
    &&& forall|k: int| 0 <= k < entries.len() && (#[trigger] entries[k]).released ==> released.contains(entries[k].id)
    &&& removed.subset_of(released)
    &&& forall|x: u64| #[trigger] released.contains(x) && x % 4 != 3 ==> removed.contains(x) || flagged(entries, x)
}

/// Stream `x` has an entry, and its flag is set.
spec fn flagged(entries: Seq<Entry>, x: u64) -> bool {
    exists|k: int| 0 <= k < entries.len() && (#[trigger] entries[k]).id == x && entries[k].released
}

/// What the peer let us send: its transport parameters' limits (the connection's bytes, our streams, the bytes of a stream
/// it opened and of one we did), then its credit frames.
pub ghost struct Grants {
    pub data: u64,
    pub streams: u64,
    pub bidi: u64,
    pub uni: u64,
    pub fs: Seq<SpecFrame>,
}

/// `g` starts from the client's transport parameters `p` (§18.2; its `bidi_local` limit is for the streams it opens).
pub open spec fn grants_from(g: Grants, p: SpecTp) -> bool {
    &&& g.data == p.initial_max_data
    &&& g.streams == p.initial_max_streams_uni
    &&& g.bidi == p.initial_max_stream_data_bidi_local
    &&& g.uni == p.initial_max_stream_data_uni
}

/// `g` after frame `f`.
pub open spec fn grants_after(g: Grants, f: SpecFrame) -> Grants {
    Grants { fs: granted(g.fs, f), ..g }
}

/// No credit frame came in between, and no byte sent is forgotten.
pub open spec fn grants_kept(s0: Streams, s1: Streams) -> bool {
    s1.grants_spec() == s0.grants_spec() && ends_up(s0, s1)
}

/// `grants_kept` composes.
pub proof fn lemma_grants_trans(a: Streams, b: Streams, c: Streams)
    requires
        grants_kept(a, b),
        grants_kept(b, c),
    ensures
        grants_kept(a, c),
{
    assert forall|j: u64| #[trigger] a.ends_spec().contains_key(j) implies c.ends_spec().contains_key(j) && a.ends_spec()[j]
        <= c.ends_spec()[j] by {
        assert(b.ends_spec().contains_key(j));
    }
}

/// The send limit a stream of ours starts with (§18.2).
pub open spec fn tx_init(id: u64, txb: u64, txu: u64) -> u64 {
    if id % 4 == 0 {
        txb
    } else {
        txu
    }
}

/// `Streams::wf`'s credit record: the connection's, each stream's and the stream count's limit is the fold of the credit
/// frames received (api_spec/grants.rs), and those name created streams only.
#[verifier::opaque]
spec fn wf_grants(entries: Seq<Entry>, ids: StreamIds, conn_send: SendCredit, txb: u64, txu: u64, g: Grants, ends: Map<u64, nat>) -> bool {
    &&& conn_send.max_spec() == rfc_max_data(g.fs, g.data)
    &&& ids.local_uni_limit_spec() == rfc_max_streams(g.fs, false, g.streams)
    &&& forall|k: int| 0 <= k < entries.len() ==> ((#[trigger] entries[k]).send matches Some(p) ==> p.max_spec()
        == rfc_max_stream_data(g.fs, entries[k].id, tx_init(entries[k].id, txb, txu)))
    &&& forall|i: int| 0 <= i < g.fs.len() ==> ((#[trigger] g.fs[i]) matches SpecFrame::MaxStreamData { stream_id, .. } ==> created(ids, stream_id))
    &&& g.bidi == txb && g.uni == txu
    // §19.9: the credit spent is the bytes sent on every stream, removed ones included.
    &&& ends.dom().finite()
    &&& conn_send.used_spec() == ends_sum(ends)
    &&& forall|j: u64| #[trigger] ids.local_uni_created_spec(j) ==> ends.contains_key(j)
    &&& forall|k: int| 0 <= k < entries.len() ==> ((#[trigger] entries[k]).send matches Some(p) ==> ends.contains_key(entries[k].id)
        && ends[entries[k].id] == p.sent_end_spec())
    &&& forall|j: u64| #[trigger] ends.contains_key(j) ==> created(ids, j) && (j % 4 == 0 || j % 4 == 3) && ends[j]
        <= rfc_max_stream_data(g.fs, j, tx_init(j, txb, txu))
}

/// The entry's sending part, if it has one before and after, sent as much.
spec fn size_stands(a: Entry, b: Entry) -> bool {
    a.send matches Some(p) ==> b.send matches Some(q) ==> q.sent_end_spec() == p.sent_end_spec()
}

/// The bytes sent on a stream are never forgotten, and only grow, until the stream is reset (RFC 9000 §4.5: its final size stands).
pub open spec fn ends_up(s0: Streams, s1: Streams) -> bool {
    &&& forall|j: u64| #[trigger] s0.ends_spec().contains_key(j) ==> s1.ends_spec().contains_key(j) && s0.ends_spec()[j] <= s1.ends_spec()[j]
    &&& forall|j: u64| #[trigger] s0.send_reset(j) ==> s1.send_reset(j) && (s0.ends_spec().contains_key(j) ==> s1.ends_spec()[j] == s0.ends_spec()[j])
    &&& windows_same(s0, s1)
}

/// The windows our transport parameters gave the client, which no op changes.
pub open spec fn windows_same(s0: Streams, s1: Streams) -> bool {
    &&& s1.init_max_data() == s0.init_max_data()
    &&& forall|b: bool| #[trigger] s1.init_max_streams(b) == s0.init_max_streams(b)
    &&& forall|j: u64| #[trigger] s1.rx_window(j) == s0.rx_window(j)
}

/// Entry `i` becomes `ne`, its sending part's limit and the credit frames as they were, or both moved by a MAX_STREAM_DATA.
spec fn swap_grants(s0: Streams, s1: Streams, e0: Entry, ne: Entry) -> bool {
    &&& s1.conn_send.max_spec() == s0.conn_send.max_spec()
    &&& ne.send matches Some(p) ==> e0.send matches Some(p0) && {
        ||| s1.grants == s0.grants && p.max_spec() == p0.max_spec()
        ||| exists|max: u64| {
            &&& s1.grants@ == (Grants { fs: #[trigger] s0.grants@.fs.push(SpecFrame::MaxStreamData { stream_id: ne.id, max }), ..s0.grants@ })
            &&& p.max_spec() == if max > p0.max_spec() { max } else { p0.max_spec() }
        }
    }
    &&& ne.send is None ==> s1.grants == s0.grants && s1.ends == s0.ends
    &&& ne.send matches Some(p) ==> e0.send matches Some(p0) && {
        ||| s1.ends == s0.ends && p.sent_end_spec() == p0.sent_end_spec()
        ||| s1.ends@ == s0.ends@.insert(ne.id, p.sent_end_spec() as nat) && p.sent_end_spec() >= p0.sent_end_spec()
    }
    &&& ne.send is None ==> e0.send is None
}

/// Every entry of `s1` is one of `s0`'s, or its claims hold.
proof fn lemma_told_set(s0: Streams, s1: Streams, x: Option<u64>)
    requires
        wf_told(s0.entries@, s0.ids, s0.conn_recv, s0.marks@),
        marks_by(s0.marks@, s1.marks@, x),
        x matches Some(y) ==> created(s1.ids, y),
        forall|y: u64| #[trigger] created(s0.ids, y) ==> created(s1.ids, y),
        conn_told(s1.ids, s1.conn_recv, s1.marks@),
        forall|k: int|
            0 <= k < s1.entries@.len() ==> s0.entries@.contains(#[trigger] s1.entries@[k]) && x != Some(s1.entries@[k].id) || ent_told(s1.entries@[k], s1.marks@),
    ensures
        wf_told(s1.entries@, s1.ids, s1.conn_recv, s1.marks@),
{
    reveal(wf_told);
    let (a, b) = (s0.marks@, s1.marks@);
    assert forall|q: Claim| #[trigger] b.all.contains(q) implies (tx_id(q) matches Some(id) ==> created(s1.ids, id)) by {
        if a.all.contains(q) && tx_id(q) is Some {
            assert(created(s0.ids, tx_id(q)->0));
        }
    }
    assert forall|q: Claim| #[trigger] b.heard.contains(q) implies b.all.contains(q) by {
        if a.heard.contains(q) {
            assert(a.all.contains(q));
        }
    }
    assert forall|k: int| 0 <= k < s1.entries@.len() implies ent_told(#[trigger] s1.entries@[k], s1.marks@) by {
        if !ent_told(s1.entries@[k], s1.marks@) {
            let j = choose|j: int| 0 <= j < s0.entries@.len() && s0.entries@[j] == s1.entries@[k];
            assert(ent_told(s0.entries@[j], s0.marks@));
            if let Some(p) = s1.entries@[k].send {
                lemma_known_by(s1.entries@[k].id, p, a, b, x);
            }
        }
    }
}

/// The parts of a new stream know all there is: nothing was said of it.
proof fn lemma_new_known(s: Streams, e: Entry)
    requires
        wf_told(s.entries@, s.ids, s.conn_recv, s.marks@),
        !created(s.ids, e.id),
        ent_unsaid(e),
    ensures
        ent_told(e, s.marks@),
{
    reveal(wf_told);
    let (m, id) = (s.marks@, e.id);
    if let Some(p) = e.send {
        assert forall|o: nat| !m.heard.contains(#[trigger] byte(id, o)) by {
            assert(tx_id(byte(id, o)) == Some(id));
        }
        let q = Claim::End { id };
        assert(tx_id(q) == Some(id));
        assert(!m.all.contains(q) && !m.heard.contains(q));
        assert forall|code: u64, final_size: u64| !m.all.contains(#[trigger] is(crate::sent::RecFrame::ResetStream { id, code, final_size })) by {
            assert(tx_id(is(crate::sent::RecFrame::ResetStream { id, code, final_size })) == Some(id));
        }
        if reset_heard(id, m) {
            let (code, final_size) = choose|code: u64, final_size: u64| m.heard.contains(#[trigger] is(crate::sent::RecFrame::ResetStream { id, code, final_size }));
            assert(tx_id(is(crate::sent::RecFrame::ResetStream { id, code, final_size })) == Some(id));
        }
        assert(tx_known(id, p, m));
    }
}

/// Only the record of what was sent differs.
#[verifier::spinoff_prover]
proof fn lemma_marks_only(s0: Streams, s1: Streams)
    requires
        s0.wf(),
        s1 == (Streams { marks: s1.marks, ..s0 }),
        s0.marks@.got.subset_of(s1.marks@.got),
        wf_told(s1.entries@, s1.ids, s1.conn_recv, s1.marks@),
    ensures
        s1.wf(),
        s1.failed_spec() == s0.failed_spec(),
        s1.tx_held() == s0.tx_held(),
        s1.measure() == s0.measure(),
        s1.n_entries() == s0.n_entries(),
        qs4_rest(s0, s1),
        grants_kept(s0, s1),
        grants_kept(s1, s0),
        inits_kept(s0, s1),
        inits_kept(s1, s0),
        tx_kept_but(s0, s1, None),
        hist::tops_kept(s0, s1),
        ends_up(s0, s1),
        ends_up(s1, s0),
        forall|j: u64| #![trigger s1.rx_trace(j)] #![trigger s0.rx_trace(j)] s1.rx_trace(j) == s0.rx_trace(j),
        forall|j: u64| #![trigger s1.rx_spec(j)] #![trigger s0.rx_spec(j)] s1.rx_spec(j) == s0.rx_spec(j),
        forall|j: u64| #![trigger s1.reset_rec(j)] #![trigger s0.reset_rec(j)] s1.reset_rec(j) == s0.reset_rec(j),
        forall|j: u64| #![trigger s1.send_reset(j)] #![trigger s0.send_reset(j)] s1.send_reset(j) == s0.send_reset(j),
        forall|j: u64| #![trigger s1.is_removed(j)] #![trigger s0.is_removed(j)] s1.is_removed(j) == s0.is_removed(j),
        forall|j: u64| #![trigger s1.tx_out(j)] #![trigger s0.tx_out(j)] s1.tx_out(j) == s0.tx_out(j),
        forall|j: u64| #![trigger s1.tx_part(j)] #![trigger s0.tx_part(j)] s1.tx_part(j) == s0.tx_part(j),
        forall|b: bool| #[trigger] s1.peer_closed(b) == s0.peer_closed(b),
        forall|f: SpecFrame| #[trigger] ack_send_cost(s1, f) == ack_send_cost(s0, f),
        forall|f: SpecFrame| #[trigger] ack_send_cost_lost(s1, f) == ack_send_cost_lost(s0, f),
{
    lemma_over_up(s0.entries@, s1.entries@, s0.removed@, s0.ends@, s1.ends@, s0.marks@, s1.marks@);
    assert forall|j: u64| #[trigger] s1.tx_part(j) == s0.tx_part(j) by {}
    assert forall|j: u64| #[trigger] s1.tx_out(j) == s0.tx_out(j) by {}
    assert forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j) by {}
    assert forall|j: u64| #[trigger] s1.rx_spec(j) == s0.rx_spec(j) by {
        assert(s1.rx_window(j) == s0.rx_window(j));
    }
    assert(s1.rxw() =~= s0.rxw());
    lemma_tops_refl(s0, s1);
}

/// Only the record of what was sent grew, by a frame that is no STREAM; a RESET_STREAM's part has reset itself.
proof fn lemma_marked(s0: Streams, s1: Streams, s2: Streams, n: int, o: Seq<Frame>, x: Option<u64>)
    requires
        kept(s0, s1),
        out_tx(s1, n, o),
        s2 == (Streams { marks: s2.marks, ..s1 }),
        marks_by(s1.marks@, s2.marks@, x),
        s2.marks@.heard == s1.marks@.heard,
        x matches Some(id) ==> created(s1.ids, id) && !s2.marks@.all.contains(Claim::End { id }) == !s1.marks@.all.contains(Claim::End { id }) && forall|k: int|
            0 <= k < s1.entries@.len() && (#[trigger] s1.entries@[k]).id == id ==> (s1.entries@[k].send matches Some(p) ==> is_reset(p.state())),
    ensures
        kept(s0, s2),
        sends_same(s0, s1) ==> sends_same(s0, s2),
        out_tx(s2, n, o),
        forall|j: u64| #[trigger] s2.rx_spec(j) == s1.rx_spec(j),
{
    lemma_over_up(s1.entries@, s2.entries@, s1.removed@, s1.ends@, s2.ends@, s1.marks@, s2.marks@);
    lemma_told_conn(s1);
    assert forall|k: int| 0 <= k < s2.entries@.len() && x == Some((#[trigger] s2.entries@[k]).id) implies ent_told(s2.entries@[k], s2.marks@) by {
        lemma_told_ent(s1, k);
    }
    lemma_told_set(s1, s2, x);
    assert forall|j: u64| #[trigger] s2.rx_spec(j) == s1.rx_spec(j) by {
        assert(s2.rx_trace(j) == s1.rx_trace(j) && s2.rx_window(j) == s1.rx_window(j));
    }
}

proof fn lemma_grants_update(s0: Streams, s1: Streams, i: int, ne: Entry)
    requires
        wf_grants(s0.entries@, s0.ids, s0.conn_send, s0.tx_bidi, s0.tx_uni, s0.grants@, s0.ends@),
        wf_told(s0.entries@, s0.ids, s0.conn_recv, s0.marks@),
        marks_by(s0.marks@, s1.marks@, Some(ne.id)),
        wf_over(s0.entries@, s0.removed@, s0.ends@, s0.marks@),
        s1.removed == s0.removed,
        !s0.removed@.contains(ne.id),
        conn_told(s1.ids, s1.conn_recv, s1.marks@),
        ent_claims_kept(s0.entries@[i], ne) && s1.marks@ == s0.marks@ || ent_told(ne, s1.marks@),
        forall|j: int, k: int| 0 <= j < s0.entries@.len() && 0 <= k < s0.entries@.len() && j != k ==> (#[trigger] s0.entries@[j]).id != (#[trigger] s0.entries@[k]).id,
        0 <= i < s0.entries@.len(),
        created(s0.ids, ne.id),
        ne.id == s0.entries@[i].id,
        windows_same(s0, s1),
        forall|j: u64| #[trigger] s0.send_reset(j) ==> s1.send_reset(j),
        s0.send_reset(ne.id) ==> size_stands(s0.entries@[i], ne),
        s1.ids == s0.ids,
        s1.tx_bidi == s0.tx_bidi,
        s1.tx_uni == s0.tx_uni,
        s1.entries@ == s0.entries@.update(i, ne),
        swap_grants(s0, s1, s0.entries@[i], ne),
        ne.send matches Some(p) ==> p.wf(),
        s1.conn_send.used_spec() + val(s0.entries@[i], 8) == s0.conn_send.used_spec() + val(ne, 8),
    ensures
        wf_grants(s1.entries@, s1.ids, s1.conn_send, s1.tx_bidi, s1.tx_uni, s1.grants@, s1.ends@),
        wf_told(s1.entries@, s1.ids, s1.conn_recv, s1.marks@),
        ends_up(s0, s1),
        wf_over(s1.entries@, s1.removed@, s1.ends@, s1.marks@),
{
    lemma_in_update(s0.entries@, i, ne);
    assert(has_id(s1.entries@, ne.id)) by {
        assert(s1.entries@[i].id == ne.id);
    }
    assert(s1.ends@ == s0.ends@ || s1.ends@ == s0.ends@.insert(ne.id, ne.send->0.sent_end_spec() as nat));
    lemma_over_up(s0.entries@, s1.entries@, s0.removed@, s0.ends@, s1.ends@, s0.marks@, s1.marks@);
    reveal(wf_grants);
    assert(ent_told(s0.entries@[i], s0.marks@)) by {
        reveal(wf_told);
    }
    assert forall|k: int| 0 <= k < s1.entries@.len() implies s0.entries@.contains(#[trigger] s1.entries@[k]) && Some(ne.id) != Some(s1.entries@[k].id) || ent_told(s1.entries@[k], s1.marks@) by {
        if k != i {
            assert(s0.entries@[k].id != s0.entries@[i].id);
            assert(s1.entries@[k] == s0.entries@[k]);
        }
    }
    lemma_told_set(s0, s1, Some(ne.id));
    let (a, t) = (s0.entries@, s1.entries@);
    if let Some(p) = ne.send {
        p.lemma_wf();
        assert(s0.ends@.contains_key(a[i].id));
    }
    if s1.ends != s0.ends {
        assert(a[i].send is Some && s0.ends@.contains_key(a[i].id) && s0.ends@[a[i].id] == a[i].send->0.sent_end_spec());
        lemma_ends_insert(s0.ends@, ne.id, ne.send->0.sent_end_spec() as nat);
    }
    assert forall|k: int| 0 <= k < t.len() implies ((#[trigger] t[k]).send matches Some(p) ==> s1.ends@.contains_key(t[k].id) && s1.ends@[t[k].id] == p.sent_end_spec()) by {
        if k != i {
            assert(t[k] == a[k]);
            assert(a[k].id != a[i].id);
        }
    }
    if s1.grants != s0.grants {
        let max = choose|max: u64| s1.grants@ == (Grants { fs: #[trigger] s0.grants@.fs.push(SpecFrame::MaxStreamData { stream_id: ne.id, max }), ..s0.grants@ })
            && ne.send->0.max_spec() == if max > a[i].send->0.max_spec() { max } else { a[i].send->0.max_spec() };
        assert(s1.grants@.fs.drop_last() =~= s0.grants@.fs);
    }
    assert forall|k: int| 0 <= k < t.len() implies ((#[trigger] t[k]).send matches Some(p) ==> p.max_spec()
        == rfc_max_stream_data(s1.grants@.fs, t[k].id, tx_init(t[k].id, s1.tx_bidi, s1.tx_uni))) by {
        if k != i {
            assert(t[k] == a[k]);
            assert(a[k].id != a[i].id);
        }
    }
}

/// A new entry `e` with its initial limit, of a stream no credit frame named.
proof fn lemma_grants_insert(s0: Streams, s1: Streams, r: int, e: Entry)
    requires
        forall|y: u64| #[trigger] s1.ids.local_uni_created_spec(y) ==> s0.ids.local_uni_created_spec(y) || y == e.id && e.send is Some,
        wf_grants(s0.entries@, s0.ids, s0.conn_send, s0.tx_bidi, s0.tx_uni, s0.grants@, s0.ends@),
        wf_told(s0.entries@, s0.ids, s0.conn_recv, s0.marks@),
        marks_by(s0.marks@, s1.marks@, None),
        conn_told(s1.ids, s1.conn_recv, s1.marks@),
        ent_told(e, s1.marks@),
        0 <= r <= s0.entries@.len(),
        !created(s0.ids, e.id),
        forall|y: u64| #[trigger] created(s0.ids, y) ==> created(s1.ids, y),
        s1.ids.local_uni_limit_spec() == s0.ids.local_uni_limit_spec(),
        windows_same(s0, s1),
        forall|j: u64| #[trigger] s0.send_reset(j) ==> s1.send_reset(j),
        s1.conn_send == s0.conn_send,
        s1.tx_bidi == s0.tx_bidi,
        s1.tx_uni == s0.tx_uni,
        s1.grants == s0.grants,
        s1.entries@ == s0.entries@.insert(r, e),
        e.send matches Some(p) ==> p.max_spec() == tx_init(e.id, s0.tx_bidi, s0.tx_uni) && p.sent_end_spec() == 0,
        s1.ends@ == if e.send is Some { s0.ends@.insert(e.id, 0) } else { s0.ends@ },
        e.send is Some ==> created(s1.ids, e.id) && (e.id % 4 == 0 || e.id % 4 == 3),
    ensures
        wf_grants(s1.entries@, s1.ids, s1.conn_send, s1.tx_bidi, s1.tx_uni, s1.grants@, s1.ends@),
        wf_told(s1.entries@, s1.ids, s1.conn_recv, s1.marks@),
        ends_up(s0, s1),
{
    reveal(wf_grants);
    assert forall|k: int| 0 <= k < s1.entries@.len() implies s0.entries@.contains(#[trigger] s1.entries@[k]) || None != Some(s1.entries@[k].id) && ent_told(s1.entries@[k], s1.marks@) by {
        if k != r {
            assert(s1.entries@[k] == s0.entries@[if k < r { k } else { k - 1 }]);
        }
    }
    lemma_told_set(s0, s1, None);
    let (a, t) = (s0.entries@, s1.entries@);
    let fs = s0.grants@.fs;
    lemma_ends_insert(s0.ends@, e.id, 0);
    assert forall|k: int| 0 <= k < t.len() implies ((#[trigger] t[k]).send matches Some(p) ==> s1.ends@.contains_key(t[k].id) && s1.ends@[t[k].id] == p.sent_end_spec()) by {
        if k < r {
            assert(t[k] == a[k]);
            assert(s0.ends@.contains_key(a[k].id) || a[k].send is None);
        } else if k > r {
            assert(t[k] == a[k - 1]);
            assert(s0.ends@.contains_key(a[k - 1].id) || a[k - 1].send is None);
        }
    }
    lemma_grants_none(fs, e.id, tx_init(e.id, s0.tx_bidi, s0.tx_uni));
    assert forall|k: int| 0 <= k < t.len() implies ((#[trigger] t[k]).send matches Some(p) ==> p.max_spec()
        == rfc_max_stream_data(fs, t[k].id, tx_init(t[k].id, s1.tx_bidi, s1.tx_uni))) by {
        if k < r {
            assert(t[k] == a[k]);
        } else if k > r {
            assert(t[k] == a[k - 1]);
        }
    }
}

/// Neither the limits nor the entries moved.
proof fn lemma_grants_same(s0: Streams, s1: Streams)
    requires
        forall|y: u64| #[trigger] s1.ids.local_uni_created_spec(y) ==> s0.ids.local_uni_created_spec(y),
        wf_grants(s0.entries@, s0.ids, s0.conn_send, s0.tx_bidi, s0.tx_uni, s0.grants@, s0.ends@),
        wf_told(s0.entries@, s0.ids, s0.conn_recv, s0.marks@),
        marks_by(s0.marks@, s1.marks@, None),
        conn_told(s1.ids, s1.conn_recv, s1.marks@),
        s1.entries@ == s0.entries@,
        s1.tx_bidi == s0.tx_bidi,
        s1.tx_uni == s0.tx_uni,
        s1.grants == s0.grants,
        s1.ends == s0.ends,
        s1.conn_send.used_spec() == s0.conn_send.used_spec(),
        s1.conn_send.max_spec() == s0.conn_send.max_spec(),
        s1.ids.local_uni_limit_spec() == s0.ids.local_uni_limit_spec(),
        forall|y: u64| #[trigger] created(s0.ids, y) ==> created(s1.ids, y),
    ensures
        wf_grants(s1.entries@, s1.ids, s1.conn_send, s1.tx_bidi, s1.tx_uni, s1.grants@, s1.ends@),
        wf_told(s1.entries@, s1.ids, s1.conn_recv, s1.marks@),
{
    reveal(wf_grants);
    lemma_told_set(s0, s1, None);
}

/// Entry `i` removed.
proof fn lemma_grants_remove(s0: Streams, s1: Streams, i: int)
    requires
        forall|y: u64| #[trigger] s1.ids.local_uni_created_spec(y) ==> s0.ids.local_uni_created_spec(y),
        wf_grants(s0.entries@, s0.ids, s0.conn_send, s0.tx_bidi, s0.tx_uni, s0.grants@, s0.ends@),
        wf_told(s0.entries@, s0.ids, s0.conn_recv, s0.marks@),
        marks_by(s0.marks@, s1.marks@, None),
        conn_told(s1.ids, s1.conn_recv, s1.marks@),
        0 <= i < s0.entries@.len(),
        forall|y: u64| #[trigger] created(s0.ids, y) ==> created(s1.ids, y),
        s1.ids.local_uni_limit_spec() == s0.ids.local_uni_limit_spec(),
        s1.conn_send == s0.conn_send,
        s1.tx_bidi == s0.tx_bidi,
        s1.tx_uni == s0.tx_uni,
        s1.grants == s0.grants,
        s1.ends == s0.ends,
        s1.entries@ == s0.entries@.remove(i),
    ensures
        wf_grants(s1.entries@, s1.ids, s1.conn_send, s1.tx_bidi, s1.tx_uni, s1.grants@, s1.ends@),
        wf_told(s1.entries@, s1.ids, s1.conn_recv, s1.marks@),
{
    reveal(wf_grants);
    assert forall|k: int| 0 <= k < s1.entries@.len() implies s0.entries@.contains(#[trigger] s1.entries@[k]) || ent_told(s1.entries@[k], s1.marks@) by {
        assert(s1.entries@[k] == s0.entries@[if k < i { k } else { k + 1 }]);
    }
    lemma_told_set(s0, s1, None);
    let (a, t) = (s0.entries@, s1.entries@);
    assert forall|k: int| 0 <= k < t.len() implies ((#[trigger] t[k]).send matches Some(p) ==> s1.ends@.contains_key(t[k].id) && s1.ends@[t[k].id] == p.sent_end_spec()) by {
        assert(t[k] == a[if k < i { k } else { k + 1 }]);
    }
    assert forall|k: int| 0 <= k < t.len() implies ((#[trigger] t[k]).send matches Some(p) ==> p.max_spec()
        == rfc_max_stream_data(s1.grants@.fs, t[k].id, tx_init(t[k].id, s1.tx_bidi, s1.tx_uni))) by {
        assert(t[k] == a[if k < i { k } else { k + 1 }]);
    }
}

/// Credit frame `f` for the connection, for our stream count, or for a stream with no entry left: the entries stay.
proof fn lemma_grants_push(s0: Streams, s1: Streams, f: SpecFrame)
    requires
        forall|y: u64| #[trigger] s1.ids.local_uni_created_spec(y) ==> s0.ids.local_uni_created_spec(y),
        wf_grants(s0.entries@, s0.ids, s0.conn_send, s0.tx_bidi, s0.tx_uni, s0.grants@, s0.ends@),
        wf_told(s0.entries@, s0.ids, s0.conn_recv, s0.marks@),
        marks_by(s0.marks@, s1.marks@, None),
        conn_told(s1.ids, s1.conn_recv, s1.marks@),
        s1.entries@ == s0.entries@,
        s1.tx_bidi == s0.tx_bidi,
        s1.tx_uni == s0.tx_uni,
        s1.grants@ == (Grants { fs: granted(s0.grants@.fs, f), ..s0.grants@ }),
        forall|y: u64| #[trigger] created(s0.ids, y) ==> created(s1.ids, y),
        s1.ends == s0.ends,
        s1.conn_send.used_spec() == s0.conn_send.used_spec(),
        s1.conn_send.max_spec() == match f {
            SpecFrame::MaxData(x) if x > s0.conn_send.max_spec() => x,
            _ => s0.conn_send.max_spec(),
        },
        s1.ids.local_uni_limit_spec() == match f {
            SpecFrame::MaxStreams { bidi, max } if !bidi && max > s0.ids.local_uni_limit_spec() => max,
            _ => s0.ids.local_uni_limit_spec(),
        },
        f matches SpecFrame::MaxStreamData { stream_id, .. } ==> created(s0.ids, stream_id) && !has_id(s0.entries@, stream_id),
    ensures
        wf_grants(s1.entries@, s1.ids, s1.conn_send, s1.tx_bidi, s1.tx_uni, s1.grants@, s1.ends@),
        wf_told(s1.entries@, s1.ids, s1.conn_recv, s1.marks@),
{
    reveal(wf_grants);
    lemma_told_set(s0, s1, None);
    if is_grant(f) {
        assert(s1.grants@.fs.drop_last() =~= s0.grants@.fs);
    }
}

/// Entry `i` replaced by `ne` with the same id and flag: `wf_rel` holds.
proof fn lemma_rel_update(a: Seq<Entry>, i: int, ne: Entry, removed: Set<u64>, r0: Set<u64>, r1: Set<u64>)
    requires
        wf_rel(a, removed, r0),
        0 <= i < a.len(),
        ne.id == a[i].id,
        r0.subset_of(r1),
        ne.released ==> r1.contains(ne.id),
        a[i].released ==> ne.released,
        forall|x: u64| #[trigger] r1.contains(x) ==> r0.contains(x) || x == ne.id && ne.released,
    ensures
        wf_rel(a.update(i, ne), removed, r1),
{
    reveal(wf_rel);
    let t = a.update(i, ne);
    assert forall|k: int| 0 <= k < t.len() && (#[trigger] t[k]).released implies r1.contains(t[k].id) by {
        if k != i {
            assert(t[k] == a[k]);
            assert(r0.contains(a[k].id));
        }
    }
    assert forall|x: u64| #[trigger] r1.contains(x) && x % 4 != 3 implies removed.contains(x) || flagged(t, x) by {
        if !r0.contains(x) {
            assert(t[i].id == x);
        } else if !removed.contains(x) {
            let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == x && a[k].released;
            assert(t[k].id == x && t[k].released);
        }
    }
}

/// What `apply_send`'s proof reads off `wf` for entry `i` (so the fn itself reveals nothing): the entry's invariant,
/// the send credit's, its receive trace's record and the reset record's tie to its sending part.
#[verifier::spinoff_prover]
proof fn lemma_send_pre(s0: Streams, i: int)
    requires
        s0.wf(),
        0 <= i < s0.entries@.len(),
    ensures
        entry_ok(s0.entries@[i], s0.rx_bidi, s0.rx_uni),
        s0.conn_send.wf(),
        s0.entries@[i].recv matches Some(r) ==> s0.rtr@.contains_key(s0.entries@[i].id) && s0.rtr@[s0.entries@[i].id]
            == r.trace(),
        s0.entries@[i].send matches Some(p) ==> (p.reset_spec() matches Some(c) ==> s0.resets@.contains_key(
            s0.entries@[i].id,
        ) && s0.resets@[s0.entries@[i].id].0 == c.0) && (s0.resets@.contains_key(s0.entries@[i].id)
            ==> p.reset_spec() is Some),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
}

/// An entry's flag is in the set.
proof fn lemma_rel_flag(a: Seq<Entry>, i: int, removed: Set<u64>, released: Set<u64>)
    requires
        wf_rel(a, removed, released),
        0 <= i < a.len(),
    ensures
        a[i].released ==> released.contains(a[i].id),
{
    reveal(wf_rel);
}

/// An entry inserted with its flag clear: `wf_rel` holds.
proof fn lemma_rel_insert(a: Seq<Entry>, r: int, e: Entry, removed: Set<u64>, released: Set<u64>)
    requires
        wf_rel(a, removed, released),
        0 <= r <= a.len(),
        !e.released,
    ensures
        wf_rel(a.insert(r, e), removed, released),
{
    reveal(wf_rel);
    let t = a.insert(r, e);
    assert forall|k: int| 0 <= k < t.len() && (#[trigger] t[k]).released implies released.contains(t[k].id) by {
        if k < r {
            assert(t[k] == a[k]);
        } else if k > r {
            assert(t[k] == a[k - 1]);
        }
    }
    assert forall|x: u64| #[trigger] released.contains(x) && x % 4 != 3 implies removed.contains(x) || flagged(t, x) by {
        if !removed.contains(x) {
            let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == x && a[k].released;
            let kk = if k < r { k } else { k + 1 };
            assert(t[kk] == a[k]);
        }
    }
}

/// Entry `i` removed, its id joining `removed` only if its flag is set (a peer stream's), or not at all.
proof fn lemma_rel_remove(a: Seq<Entry>, i: int, m0: Set<u64>, m1: Set<u64>, released: Set<u64>)
    requires
        wf_rel(a, m0, released),
        0 <= i < a.len(),
        m1 == m0 && a[i].id % 4 == 3 || (m1 == m0.insert(a[i].id) && a[i].released),
    ensures
        wf_rel(a.remove(i), m1, released),
{
    reveal(wf_rel);
    let t = a.remove(i);
    assert forall|k: int| 0 <= k < t.len() && (#[trigger] t[k]).released implies released.contains(t[k].id) by {
        let kk = if k < i { k } else { k + 1 };
        assert(t[k] == a[kk]);
    }
    assert(m1.subset_of(released)) by {
        if m1 != m0 {
            assert(released.contains(a[i].id));
        }
    }
    assert forall|x: u64| #[trigger] released.contains(x) && x % 4 != 3 implies m1.contains(x) || flagged(t, x) by {
        if !m1.contains(x) {
            let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == x && a[k].released;
            let kk = if k < i { k } else { k - 1 };
            assert(k != i);
            assert(t[kk] == a[k]);
        }
    }
}

/// The connection's streams.
pub struct Streams {
    ids: StreamIds,
    /// The open streams' entries, on `byteq::avl` keyed by stream id (9b4 OD4, scaffold QS-1).
    entries: EntryMap,
    /// Our MAX_DATA: `consumed` is Σ credited over every stream, removed ones included (H34F-R15: a byte's credit
    /// returns once the application takes it).
    conn_recv: RecvCredit,
    /// Σ counted (final size, else high-water mark) over every stream, removed ones included.
    conn_counted: u64,
    /// The peer's MAX_DATA.
    conn_send: SendCredit,
    /// `conn_recv`'s window, `local.initial_max_data`, pinned. Only `wf` reads it, which a
    /// plain `cargo build` erases.
    #[allow(dead_code)]
    rx_conn: Ghost<u64>,
    /// Our receive window on client bidi and client uni streams
    /// (`local.initial_max_stream_data_bidi_remote`, `_uni`).
    rx_bidi: u64,
    rx_uni: u64,
    /// Our initial send limit on client bidi streams (`peer.initial_max_stream_data_bidi_local`)
    /// and on our uni streams (`peer.initial_max_stream_data_uni`).
    tx_bidi: u64,
    tx_uni: u64,
    failed: bool,
    /// Every peer stream's receive trace, removed streams included.
    rtr: Ghost<Map<u64, Seq<SpecRecvIn>>>,
    /// Peer streams whose entry was removed.
    removed: Ghost<Set<u64>>,
    /// The code each sending part was reset with: by the peer's STOP_SENDING (§3.5) or by
    /// `reset` (§11.2), the only two writers.
    resets: Ghost<Map<u64, (u64, bool)>>,
    /// QS-4b: the streams whose FIN the application wrote (`write` with `fin`), removed streams included. With
    /// `resets`, the send side's history: a sending part ends only after one of them (`wf_fins`).
    /// Master clause A: beside them the bytes it wrote on each stream (`TxHist`).
    fins: Ghost<TxHist>,
    /// H34-R1: the peer streams the application released (`release`): their credit may return once both parts are
    /// terminal. Only `release` grows it; `wf_rel` ties it to the entries' flags and `removed`.
    released: Ghost<Set<u64>>,
    /// The peer's initial MAX_DATA and MAX_STREAMS (its transport parameters), and the credit frames it sent since, in
    /// order (`wf_grants`).
    grants: Ghost<Grants>,
    /// The bytes sent on each stream that has or had a sending part (`wf_grants`): no removal forgets them.
    ends: Ghost<Map<u64, nat>>,
    /// What the frames sent told the client, and what of it was acknowledged (`wf_told`).
    marks: Ghost<Marks>,
    /// Σ counted (which equals Σ credited: a removed stream is terminal with nothing queued) over the removed streams.
    gone: Ghost<nat>,
    /// Σ bytes sent (`sent_end`) over the removed entries.
    tx_gone: Ghost<nat>,
    /// The streams with bytes or the FIN left to deliver (9b2 D13), each once.
    q: IdQueue,
    /// Where `poll_frames_b`'s next scans resume: the least stream id not yet visited this lap (0: from the start). No
    /// spec reads it (`lemma_cursor_post`).
    cursor: u64,
}

/// A dead entry's parts: each well formed, the sending part's weighted nodes within what `MAX_SEND_BUFFER` allowed
/// when the connection closed (`SendStream::lemma_weight`).
spec fn dead_ok(e: Entry) -> bool {
    &&& e.recv matches Some(r) ==> r.wf()
    &&& e.send matches Some(p) ==> p.wf() && 2 * p.ranges_held() + p.td_nodes() <= 2058
}

/// A closed connection's streams (D13, D10 (e)): moved here whole when the connection leaves Open, in O(1), and freed
/// one bounded step per `backlog_step` (`reap`), so neither the close nor any step frees more than a budget.
pub struct DeadStreams {
    entries: EntryMap,
}

/// What dropping an emptied `DeadStreams` frees: its entry vector (the delivery queue is not kept: its slots are inline,
/// 9b2 Task 10d).
pub open spec fn c_dfree() -> nat {
    1
}

/// A dead step's frees besides its reaping: a sending part's queue at retirement, and an entry's receiving ring and
/// sending queue when it goes.
pub open spec fn c_dstep() -> nat {
    c_rfree() + 2 * c_sfree()
}

/// `c_dstep()`, exec: what `backlog_step` sets aside of its teardown `B_PUMP` for a dead step's frees.
pub const C_DSTEP: u64 = 1037;

impl Streams {

    pub closed spec fn ids_spec(&self) -> StreamIds {
        self.ids
    }

    pub closed spec fn failed_spec(&self) -> bool {
        self.failed
    }

    /// This state with the latch set.
    pub closed spec fn latched(&self) -> Streams {
        Streams { failed: true, ..*self }
    }

    /// Our receive window on peer stream `id`.
    pub closed spec fn rx_window(&self, id: u64) -> u64 {
        if id % 4 == 0 {
            self.rx_bidi
        } else {
            self.rx_uni
        }
    }

    /// Every STREAM and RESET_STREAM input stream `id`'s receiving part has taken.
    pub closed spec fn rx_trace(&self, id: u64) -> Seq<SpecRecvIn> {
        if self.rtr@.contains_key(id) {
            self.rtr@[id]
        } else {
            Seq::empty()
        }
    }

    /// Stream `id`'s receiving part, as specified.
    pub open spec fn rx_spec(&self, id: u64) -> SpecRecv {
        rfc_recv(id, self.rx_window(id), self.rx_trace(id))
    }

    /// What counts as sent and as acknowledged (`wf_told`).
    pub closed spec fn marks_spec(&self) -> Marks {
        self.marks@
    }

    /// The peer's limits on what we send (api_spec/grants.rs): what they started at and the credit frames since.
    pub closed spec fn grants_spec(&self) -> Grants {
        self.grants@
    }

    /// The bytes sent on each stream that has or had a sending part.
    pub closed spec fn ends_spec(&self) -> Map<u64, nat> {
        self.ends@
    }

    /// Before the client gives any credit nothing is in flight.
    pub proof fn lemma_grounded(&self)
        requires
            self.wf(),
            self.grants_spec().data == 0,
            self.grants_spec().fs.len() == 0,
        ensures
            crate::api_spec::conn_flown::grounded(*self),
    {
        self.lemma_send_limits();
        reveal(crate::api_spec::conn_flown::grounded);
        assert forall|id: u64, q: (u64, u64)| #[trigger] self.tx_flight(id).contains(q) implies q.0 >= q.1 by {
            let p = self.tx_part(id)->0;
            crate::api_spec::grants::lemma_ends_remove(self.ends_spec(), id);
            assert(p.wf()) by {
                reveal(wf_entries);
                let k = choose|k: int| 0 <= k < self.entries@.len() && (#[trigger] self.entries@[k]).id == id && self.entries@[k].send == Some(p);
                assert(entry_ok(self.entries@[k], self.rx_bidi, self.rx_uni));
            }
            p.lemma_flight_low(q);
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-4.1
    //# Senders MUST NOT send data in excess of either limit.
    /// Every limit on what we send is the largest value the peer gave (api_spec/grants.rs), and we are within it: each
    /// stream's bytes, all streams' together, and how many streams we opened.
    pub proof fn lemma_send_limits(&self)
        requires
            self.wf(),
        ensures
            ({
                let g = self.grants_spec();
                &&& self.ends_spec().dom().finite()
                &&& ends_sum(self.ends_spec()) <= rfc_max_data(g.fs, g.data)
                &&& self.ids_spec().local_uni_limit_spec() == rfc_max_streams(g.fs, false, g.streams)
                // Removed streams included.
                &&& forall|j: u64| #[trigger] self.ends_spec().contains_key(j) ==> {
                    &&& self.ends_spec()[j] <= rfc_max_stream_data(g.fs, j, tx_init(j, g.bidi, g.uni))
                    &&& j % 4 == 3 ==> j / 4 < rfc_max_streams(g.fs, false, g.streams)
                    &&& j % 4 == 0 || j % 4 == 3
                }
                &&& forall|j: u64| #[trigger] self.tx_part(j) matches Some(p) ==> {
                    &&& self.ends_spec().contains_key(j)
                    &&& self.ends_spec()[j] == p.sent_end_spec() <= p.max_spec()
                    &&& p.max_spec() == rfc_max_stream_data(g.fs, j, tx_init(j, g.bidi, g.uni))
                    &&& j % 4 == 3 ==> j / 4 < rfc_max_streams(g.fs, false, g.streams)
                    &&& j % 4 == 0 || j % 4 == 3
                }
            }),
    {
        reveal(wf_grants);
        reveal(wf_entries);
        reveal(wf_flow);
        reveal(wf_limits);
        self.lemma_wf();
        self.ids.lemma_wf();
        self.ids.local_uni_spec().lemma_wf();
        self.conn_send.lemma_wf();
        assert forall|j: u64| #[trigger] self.ends_spec().contains_key(j) implies j % 4 == 3 ==> j / 4 < rfc_max_streams(
            self.grants@.fs, false, self.grants@.streams) by {
            assert(created(self.ids, j));
        }
        assert forall|j: u64| #[trigger] self.tx_part(j) matches Some(p) ==> {
            &&& self.ends_spec().contains_key(j)
            &&& self.ends_spec()[j] == p.sent_end_spec() <= p.max_spec()
            &&& p.max_spec() == rfc_max_stream_data(self.grants@.fs, j, tx_init(j, self.grants@.bidi, self.grants@.uni))
            &&& j % 4 == 3 ==> j / 4 < rfc_max_streams(self.grants@.fs, false, self.grants@.streams)
            &&& j % 4 == 0 || j % 4 == 3
        } by {
            if self.tx_part(j) is Some {
                let k = choose|k: int| 0 <= k < self.entries@.len() && (#[trigger] self.entries@[k]).id == j;
                lemma_part_at(*self, k);
                assert(entry_ok(self.entries@[k], self.rx_bidi, self.rx_uni));
                assert(created(self.ids, self.entries@[k].id));
                self.entries@[k].send->0.lemma_wf();
            }
        }
    }

    /// The application released peer stream `id` (H34-R1).
    pub closed spec fn is_released(&self, id: u64) -> bool {
        self.released@.contains(id)
    }

    /// Every removed stream was released: a peer stream's credit returns only after the application let go.
    pub proof fn lemma_removed_released(&self)
        requires
            self.wf(),
        ensures
            forall|x: u64| #[trigger] self.is_removed(x) ==> self.is_released(x),
    {
        reveal(wf_rel);
    }

    /// Peer stream `id` was removed: both its parts reached a terminal state.
    pub closed spec fn is_removed(&self, id: u64) -> bool {
        self.removed@.contains(id)
    }

    /// Our sending part of stream `id` was reset: by the peer's STOP_SENDING or by `reset`.
    pub closed spec fn send_reset(&self, id: u64) -> bool {
        self.resets@.contains_key(id)
    }

    /// Stream `id` has a receiving part of which no byte was handed to the application (`recv_unread`): the application
    /// cannot have heard of the stream from its bytes (RFC 9114 §4.1).
    pub open spec fn part_unread(&self, id: u64) -> bool {
        self.rx_part(id) matches Some(r) && recv_unread(r.rfc())
    }

    /// Our sending part of stream `id` has an entry and was reset (`send_reset` while the entry is there).
    pub open spec fn part_reset(&self, id: u64) -> bool {
        self.tx_part(id) matches Some(p) && is_reset(p.state())
    }

    /// Our sending part of stream `id`, once reset: the code, and whether the application reset it (`reset`) or the peer's
    /// STOP_SENDING did (RFC 9000 §3.5). Kept after removal.
    pub closed spec fn reset_rec(&self, id: u64) -> Option<(u64, bool)> {
        if self.resets@.contains_key(id) {
            Some(self.resets@[id])
        } else {
            None
        }
    }

    /// The code our sending part of stream `id` was reset with, once reset.
    pub open spec fn reset_code(&self, id: u64) -> Option<u64> {
        match self.reset_rec(id) {
            Some(r) => Some(r.0),
            None => None,
        }
    }

    /// The application reset stream `id`'s sending part (`reset`), not the peer's STOP_SENDING.
    pub open spec fn reset_ours(&self, id: u64) -> bool {
        self.reset_rec(id) matches Some(r) && r.1
    }

    /// QS-4b: the application wrote stream `id`'s FIN (`write` with `fin`); kept after removal.
    pub closed spec fn fin_sent(&self, id: u64) -> bool {
        self.fins@.fins.contains(id)
    }

    /// Every byte the application wrote on stream `id`, in order; kept after removal.
    pub closed spec fn wrote(&self, id: u64) -> Seq<u8> {
        wrote_at(self.fins@, id)
    }

    /// Everything the application wrote: every stream's bytes, and which FINs.
    pub closed spec fn tx_hist(&self) -> TxHist {
        self.fins@
    }

    /// QS-4b: stream `id`'s send side has an end recorded: our FIN, our reset, or the peer's STOP_SENDING (whose
    /// `StopSending` event was pushed; h3 may not know the stream yet). Kept after removal.
    pub open spec fn send_ended(&self, id: u64) -> bool {
        self.fin_sent(id) || self.send_reset(id)
    }

    /// The sending part of stream `id`, while it has an entry.
    pub closed spec fn tx_part(&self, id: u64) -> Option<SendStream> {
        if has_id(self.entries@, id) {
            let k = choose|k: int|
                0 <= k < self.entries@.len() && (#[trigger] self.entries@[k]).id == id;
            self.entries@[k].send
        } else {
            None
        }
    }

    /// A stream of ours with a sending part is created.
    pub proof fn lemma_tx_part_made(&self, id: u64)
        requires
            self.wf(),
            self.tx_part(id) is Some,
            id % 4 == 3,
        ensures
            id / 4 < self.ids_spec().local_uni_spec().used_spec(),
    {
        reveal(wf_limits);
        reveal(wf_entries);
        self.ids.lemma_wf();
        let k = choose|k: int| 0 <= k < self.entries@.len() && (#[trigger] self.entries@[k]).id == id;
        assert(created(self.ids, self.entries@[k].id));
    }

    /// The RESET_STREAM `(code, final size)` pending for stream `id`'s sending part, if any (RFC 9000 §19.4):
    /// `poll_frames` sends it, and a loss pends it again.
    pub open spec fn reset_pending(&self, id: u64) -> Option<(u64, u64)> {
        match self.tx_part(id) {
            Some(p) => p.pending_reset_spec(),
            None => None,
        }
    }

    /// The receiving part of stream `id`, while it has an entry.
    pub closed spec fn rx_part(&self, id: u64) -> Option<RecvStream> {
        if has_id(self.entries@, id) {
            let k = choose|k: int|
                0 <= k < self.entries@.len() && (#[trigger] self.entries@[k]).id == id;
            self.entries@[k].recv
        } else {
            None
        }
    }

    /// The STOP_SENDING code pending for stream `id`'s receiving part, if any (RFC 9000 §19.5): `poll_frames` sends
    /// it, and a loss pends it again while data may still arrive.
    pub open spec fn stop_pending(&self, id: u64) -> Option<u64> {
        match self.rx_part(id) {
            Some(r) => r.pending_stop_spec(),
            None => None,
        }
    }

    /// The pieces in flight of stream `id`'s sending part; none without one (D10 (b)).
    pub closed spec fn tx_flight(&self, id: u64) -> Set<(u64, u64)> {
        match self.tx_part(id) {
            Some(p) => p.flight_spec(),
            None => Set::empty(),
        }
    }

    /// The sending part of stream `id` was reset and is over: what becomes of the pieces it had in flight is nothing to it any more.
    pub closed spec fn let_go(&self, id: u64) -> bool {
        match self.tx_part(id) {
            Some(p) => p.state() is ResetRecvd,
            None => self.send_reset(id),
        }
    }

    pub open spec fn tx_out(&self, id: u64) -> (bool, Set<(u64, u64)>) {
        (self.let_go(id), self.tx_flight(id))
    }

    /// Per stream: let go, and its pieces in flight (conn's `pieces_ok` reads only this).
    pub open spec fn tx_view(&self) -> TxView {
        |id: u64| self.tx_out(id)
    }

    /// A stream not reset is not let go.
    pub proof fn lemma_let_go(&self, id: u64)
        requires
            self.wf(),
        ensures
            self.let_go(id) ==> self.send_reset(id),
    {
        reveal(wf_entries);
        reveal(wf_limits);
        if self.tx_part(id) is Some {
            let k = choose|k: int| 0 <= k < self.entries@.len() && (#[trigger] self.entries@[k]).id == id;
            lemma_part_at(*self, k);
            assert(entry_ok(self.entries@[k], self.rx_bidi, self.rx_uni));
            self.entries@[k].send->0.lemma_wf();
        }
    }

    /// Peer stream `id` is open: created and not yet removed, so it has a receiving part.
    pub open spec fn rx_live(&self, id: u64) -> bool {
        self.ids_spec().peer_created_spec(id) && !self.is_removed(id)
    }

    /// Σ bytes sent over every sending part, removed ones included: what the peer's MAX_DATA
    /// has been spent on (§4.1, §19.9).
    pub closed spec fn tx_sent(&self) -> int {
        self.tx_gone@ + sum(self.entries@, 8)
    }

    /// Σ `held_spec()` over the sending parts: their send queues' reservations.
    pub closed spec fn tx_held(&self) -> int {
        sum(self.entries@, 9)
    }

    /// Σ `capacity_spec()` over the sending parts: the bytes their send queues requested from the allocator.
    pub closed spec fn tx_capacity(&self) -> int {
        sum(self.entries@, 10)
    }

    /// Streams with an entry.
    pub closed spec fn live_streams(&self) -> nat {
        self.entries@.len()
    }

    /// How many peer streams of this direction were closed (MAX_STREAMS `consumed`).
    pub closed spec fn peer_closed(&self, bidi: bool) -> u64 {
        self.ids.peer_credit_spec(bidi).consumed_spec()
    }

    /// Connection credit left under the MAX_DATA we sent.
    pub closed spec fn conn_room(&self) -> int {
        self.conn_recv.limit_spec() - self.conn_counted
    }

    pub closed spec fn conn_counted_spec(&self) -> u64 {
        self.conn_counted
    }

    pub closed spec fn conn_recv_spec(&self) -> RecvCredit {
        self.conn_recv
    }

    pub closed spec fn conn_send_spec(&self) -> SendCredit {
        self.conn_send
    }

    /// Open peer streams of this direction.
    pub closed spec fn live_peer_streams(&self, bidi: bool) -> int {
        sum(self.entries@, kq(bidi))
    }

    /// Our `initial_max_streams_*` for this direction: the MAX_STREAMS window, which never
    /// changes.
    pub closed spec fn init_max_streams(&self, bidi: bool) -> u64 {
        self.ids.peer_credit_spec(bidi).window_spec()
    }

    /// Our `initial_max_data`: the MAX_DATA window, which never changes.
    pub closed spec fn init_max_data(&self) -> u64 {
        self.rx_conn@
    }

    /// Σ `buffered_len()` over the receiving parts.
    pub closed spec fn rx_buffered(&self) -> int {
        sum(self.entries@, 2)
    }

    /// Σ `buffered_phys()` over the receiving parts.
    pub closed spec fn rx_buffered_phys(&self) -> int {
        sum(self.entries@, 3)
    }

    /// Σ `unpolled` over the receiving parts: the bytes in the connection's queued `Data` events (H34F-R15).
    pub closed spec fn rx_unpolled(&self) -> int {
        sum(self.entries@, 12)
    }

    /// The conjunction of the opaque parts (design §8.1, form C): a fn that needs a part's body reveals it.
    pub open(self) spec fn wf(&self) -> bool {
        &&& wf_limits(
            self.ids,
            self.conn_recv,
            self.conn_send,
            self.rx_bidi,
            self.rx_uni,
            self.tx_uni,
            self.rx_conn@,
        )
        &&& wf_flow(
            self.entries@,
            self.ids,
            self.conn_recv,
            self.conn_send,
            self.conn_counted,
            self.gone@,
            self.tx_gone@,
        )
        &&& wf_send_buf(self.entries@)
        &&& wf_entries(self.entries@, self.ids, self.rx_bidi, self.rx_uni, self.rtr@, self.removed@, self.resets@)
        &&& wf_fins(self.entries@, self.resets@, self.removed@, self.fins@)
        &&& wf_wrote(self.ids, self.fins@)
        &&& wf_rel(self.entries@, self.removed@, self.released@)
        // §4.1, §4.6: every send limit is the largest the peer gave.
        &&& wf_grants(self.entries@, self.ids, self.conn_send, self.tx_bidi, self.tx_uni, self.grants@, self.ends@)
        // §13.3: what has no frame pending was told.
        &&& wf_told(self.entries@, self.ids, self.conn_recv, self.marks@)
        &&& wf_over(self.entries@, self.removed@, self.ends@, self.marks@)
        // §4.5, §19.9: the connection's count is the credit every stream consumed, off the frames received.
        &&& wf_credit(self.rtr@, self.conn_counted as nat)
        // §4.2: a peer with no credit left was given more, unless something of it waits (`spent`).
        &&& spent::wf_spent(self.entries@, self.conn_recv, self.conn_counted)
        // D13: the delivery queue.
        &&& queue_ok(self.entries@, self.q)
        &&& self.entries.wf()
    }

    /// The per-id term of `rx_backlog`: the receiving part's delivery weight.
    spec fn rxw(&self) -> spec_fn(u64) -> nat {
        |id: u64| rx_wt(self.rx_spec(id))
    }

    /// D13's STREAM backlog measure (EVCAP-R4): one per queued stream, and every entry's delivery weight (`rx_wt`: its
    /// bytes past delivery twice, a FIN left, its events queued for the application). Each `deliver_some` lowers it
    /// while the queue is non-empty (it pops the head, whose delivery leaves it gated and not queued); taking an event
    /// (`on_polled`) pays for the stream's return to the queue.
    pub closed spec fn rx_backlog(&self) -> nat {
        self.q@.len() + ew(self.rxw(), self.entries@)
    }

    /// The sending parts' nodes, those in their sets weighing twice: `deliver_some`'s reaping and the closing
    /// connection's teardown work them off; a `reset` halves a part's (D13, D10 (e)).
    pub closed spec fn td_weight(&self) -> nat {
        sum(self.entries@, 11) as nat
    }

    /// D13's measure for the streams: the delivery backlog and the sending parts' weighted nodes. `deliver_some`
    /// lowers it while the queue is non-empty; `write`, `flush`, `reset` and `stop_sending` never raise it.
    pub closed spec fn measure(&self) -> nat {
        self.rx_backlog() + self.td_weight()
    }

    /// Some stream has bytes or the FIN left to deliver: the queue is non-empty.
    pub closed spec fn stream_backlog_spec(&self) -> bool {
        self.q@.len() > 0
    }

    /// With the queue empty no stream has bytes or its FIN left to deliver: one that has an entry would be queued (D13), one that
    /// was removed is terminal, and one never opened received nothing.
    #[verifier::spinoff_prover]
    pub proof fn lemma_none_ready(&self, x: u64)
        requires
            self.wf(),
            !self.stream_backlog_spec(),
        ensures
            !recv_ready(self.rx_spec(x)),
    {
        reveal(wf_limits);
        reveal(wf_entries);
        let a = self.entries@;
        lemma_queue_ok(a, self.q);
        if !self.rtr@.contains_key(x) {
            let m = rfc_received(Seq::<(nat, Seq<u8>)>::empty());
            crate::reassembly::lemma_contiguous_exists(m);
            assert(!m.contains_key(0));
            crate::reassembly::lemma_contiguous_le(m, 0);
            assert(self.rx_spec(x) == recv_init(self.rx_window(x)));
        } else if !self.removed@.contains(x) {
            assert(has_id(a, x));
            let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == x;
            self.ids.lemma_wf();
            assert(entry_ok(a[k], self.rx_bidi, self.rx_uni));
            assert(self.rx_spec(x) == a[k].recv->0.rfc());
            if eready(a[k]) {
                reveal(qinv);
                lemma_qcount_update(a, k, Entry { queued: false, ..a[k] });
            }
        }
    }

    /// The streams with an entry (9b2 Task 10d: `gc`'s removals are charged against them).
    pub closed spec fn n_entries(&self) -> nat {
        self.entries@.len()
    }

    /// At most `max_entries()` streams have an entry.
    pub proof fn lemma_n_entries(&self)
        requires
            self.wf(),
        ensures
            self.n_entries() <= max_entries(),
    {
        reveal(wf_limits);
        reveal(wf_flow);
        reveal(wf_send_buf);
    reveal(wf_entries);
        lemma_entries_bound(*self);
    }

    /// Some stream has bytes or the FIN left to deliver. O(1).
    pub fn stream_backlog(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.stream_backlog_spec(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        proof {
            lemma_queue_ok(self.entries@, self.q);
        }
        self.q.len() > 0
    }

    /// The backlog's bound: `IDQ_CAP` queued streams, and per entry at most two windows and three.
    pub proof fn lemma_rx_backlog(&self)
        requires
            self.wf(),
        ensures
            self.rx_backlog() <= IDQ_CAP * (2 * MAX_RECV_WINDOW + 4),
            self.stream_backlog_spec() ==> self.rx_backlog() > 0,
    {
        reveal(wf_limits);
        reveal(wf_flow);
        reveal(wf_send_buf);
        reveal(wf_entries);
        let a = self.entries@;
        let b = (2 * MAX_RECV_WINDOW + 3) as nat;
        lemma_queue_ok(a, self.q);
        assert forall|k: int| 0 <= k < a.len() implies (self.rxw())(#[trigger] a[k].id) <= b by {
            lemma_rxw_le(*self, k);
        }
        lemma_ew_bound(self.rxw(), a, b);
        self.q.lemma_len();
        lemma_entries_bound(*self);
        assert(IDQ_CAP == max_entries()) by (compute_only);
        assert(a.len() * b <= IDQ_CAP * b) by (nonlinear_arith)
            requires
                a.len() <= IDQ_CAP,
        ;
    }

    /// The measure's bound: the queue's (`lemma_rx_backlog`) and every sending part's weight within its reservation
    /// (`SendStream::lemma_weight`).
    pub proof fn lemma_measure(&self)
        requires
            self.wf(),
        ensures
            self.measure() <= IDQ_CAP * (2 * MAX_RECV_WINDOW + 4) + max_entries() * (2058 * kw()),
            self.stream_backlog_spec() ==> self.measure() > 0,
            self.td_weight() <= self.measure(),
    {
        reveal(wf_limits);
        reveal(wf_flow);
        reveal(wf_send_buf);
    reveal(wf_entries);
        self.lemma_rx_backlog();
        lemma_entries_bound(*self);
        let s = self.entries@;
        assert forall|k: int| 0 <= k < s.len() implies dead_ok(#[trigger] s[k]) by {
            assert(entry_ok(s[k], self.rx_bidi, self.rx_uni));
            if let Some(p) = s[k].send {
                lemma_sum_buf_le(s, k);
                assert(MAX_SEND_BUFFER == 1048576) by (compute_only);
                p.lemma_weight();
            }
        }
        lemma_sum_w_le(s);
        lemma_sum_w_nonneg(s);
        let n = s.len() as int;
        assert(n * (2058 * kw()) <= max_entries() * (2058 * kw())) by (nonlinear_arith)
            requires
                n <= max_entries(),
                kw() > 0,
        ;
    }

    /// The invariant's consequences, in terms of the accessors.
    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.ids_spec().wf(),
            self.conn_recv_spec().wf(),
            self.conn_send_spec().wf(),
            // Connection flow control: a violation is detectable (§4.1, §19.9).
            self.conn_recv_spec().consumed_spec() <= self.conn_counted_spec()
                <= self.conn_recv_spec().limit_spec() <= VARINT_MAX,
            // Memory: no receive buffer goes beyond the advertised connection window, and the
            // ring pages hold at most that plus two pages per stream (D11).
            0 <= self.rx_buffered(),
            0 <= self.rx_buffered_phys() <= self.rx_buffered() + 2 * PAGE * self.live_streams(),
            self.rx_buffered() <= self.conn_counted_spec() - self.conn_recv_spec().consumed_spec(),
            self.rx_buffered_phys() <= self.conn_recv_spec().limit_spec() + 2 * PAGE * self.live_streams(),
            // H34F-R15: the bytes queued in `Data` events still hold their credit, so the ring pages and those
            // events' payloads together stay within the window plus two pages per stream (T7).
            0 <= self.rx_unpolled(),
            self.rx_buffered() + self.rx_unpolled() <= self.conn_counted_spec() - self.conn_recv_spec().consumed_spec(),
            self.rx_buffered_phys() + self.rx_unpolled() <= self.conn_recv_spec().limit_spec() + 2 * PAGE
                * self.live_streams(),
            // Live peer streams: at most our initial limit (binding obligation 1).
            forall|b: bool|
                0 <= #[trigger] self.live_peer_streams(b) <= self.init_max_streams(b)
                    <= local_streams_max(b),
            // E5: a removed stream's receiving part is terminal, so its terminal event went out.
            forall|id: u64| #[trigger]
                self.is_removed(id) ==> terminal(self.rx_spec(id).state) && self.rx_spec(
                    id,
                ).err is None,
            // E4: streams 1 and 3 mod 4 never take receive inputs, so never emit Data/Reset.
            forall|id: u64|
                (id % 4 == 1 || id % 4 == 3) ==> #[trigger] self.rx_trace(id) == Seq::<
                    SpecRecvIn,
                >::empty(),
            // Sending: every byte sent, removed streams included, is within the peer's MAX_DATA
            // (§4.1, §19.9), and each stream's within its MAX_STREAM_DATA (§19.10).
            self.conn_send_spec().used_spec() == self.tx_sent() <= self.conn_send_spec().max_spec(),
            forall|id: u64| #[trigger]
                self.tx_part(id) is Some ==> self.tx_part(id)->0.wf() && self.tx_part(
                    id,
                )->0.sent_end_spec() <= self.tx_part(id)->0.max_spec(),
            // Memory: the send queues' buffers hold at most their reservations, at most
            // `MAX_SEND_BUFFER` bytes in all.
            0 <= self.tx_capacity() <= self.tx_held() <= MAX_SEND_BUFFER,
            // Memory: receive buffers within the pinned window plus two pages per stream (3d D8, D11).
            self.rx_buffered_phys() <= self.conn_recv_spec().window_spec() + 2 * PAGE * self.live_streams(),
            self.live_streams() <= max_entries(),
            self.ids_spec().local_uni_spec().used_spec() <= OPEN_UNI,
    {
        reveal(wf_limits);
        reveal(wf_flow);
        reveal(wf_send_buf);
    reveal(wf_entries);
        self.ids.lemma_wf();
        self.conn_recv.lemma_wf();
        let s = self.entries@;
        assert forall|k: int| 0 <= k < s.len() implies terms_ok(#[trigger] s[k]) by {
            lemma_terms(s[k], self.rx_bidi, self.rx_uni);
        }
        lemma_sum_bounds(s);
        lemma_sum_kind_nonneg(s, 4);
        lemma_sum_kind_nonneg(s, 6);
        assert forall|b: bool|
            0 <= #[trigger] self.live_peer_streams(b) <= self.init_max_streams(b)
                <= local_streams_max(b) by {
            assert(self.ids.peer_side_ok(b));
        }
        assert forall|id: u64| #[trigger] self.is_removed(id) implies terminal(
            self.rx_spec(id).state,
        ) && self.rx_spec(id).err is None by {
            assert(self.removed@.contains(id));
        }
        assert forall|id: u64| (id % 4 == 1 || id % 4 == 3) implies #[trigger] self.rx_trace(id)
            == Seq::<SpecRecvIn>::empty() by {
            assert(!self.rtr@.contains_key(id));
        }
        self.conn_send.lemma_wf();
        assert forall|id: u64| #[trigger] self.tx_part(id) is Some implies self.tx_part(
            id,
        )->0.wf() && self.tx_part(id)->0.sent_end_spec() <= self.tx_part(id)->0.max_spec() by {
            if has_id(s, id) {
                let k = choose|k: int| 0 <= k < s.len() && (#[trigger] s[k]).id == id;
                assert(entry_ok(s[k], self.rx_bidi, self.rx_uni));
                if let Some(p) = s[k].send {
                    p.lemma_wf();
                }
            }
        }
        lemma_sum_buf_nonneg(s);
        assert forall|k: int| 0 <= k < s.len() implies 0 <= val(#[trigger] s[k], 10) <= val(s[k], 9) by {
            assert(entry_ok(s[k], self.rx_bidi, self.rx_uni));
            if let Some(p) = s[k].send {
                p.lemma_held();
            }
        }
        lemma_sum_cap(s);
        lemma_entries_bound(*self);
    }

    /// QS-4b: a removed peer bidirectional stream's send side ended through a recorded cause: our FIN or a reset (RFC
    /// 9000 §3.1: its sending part reached "Data Recvd" or "Reset Recvd" before `gc` removed it).
    pub proof fn lemma_tx_history(&self)
        requires
            self.wf(),
        ensures
            forall|x: u64| #[trigger] self.is_removed(x) ==> (x % 4 == 0 ==> self.send_ended(x)),
    {
        reveal(wf_fins);
        assert forall|x: u64| #[trigger] self.is_removed(x) implies (x % 4 == 0 ==> self.send_ended(x)) by {
            if x % 4 == 0 {
                assert(ended_rec(self.fins@.fins, self.resets@, x));
            }
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9114#section-6.2
    //# Therefore, the transport parameters sent by both clients
    //# and servers MUST allow the peer to create at least three
    //# unidirectional streams.
    /// `local` is our transport parameters, `peer` the client's. `initial_max_streams_uni >= 3`
    /// is `h3::limits::MIN_PEER_UNI_STREAMS`, written as a literal so `quic` needn't depend on
    /// `h3`.
    pub fn new(local: &TransportParams, peer: &TransportParams) -> (r: Streams)
        requires
            local.initial_max_streams_uni >= 3,
            local.initial_max_streams_bidi <= MAX_LOCAL_STREAMS,
            local.initial_max_streams_uni <= MAX_LOCAL_UNI,
            local.initial_max_stream_data_bidi_remote <= MAX_RECV_WINDOW,
            local.initial_max_stream_data_uni <= MAX_RECV_WINDOW,
            local.initial_max_data <= crate::ring::LOCAL_MAX_DATA,
            stream_tp_ok(local@),
            stream_tp_ok(peer@),
        ensures
            r.wf(),
            tidy(r),
            r.marks_spec() == Marks::none(),
            !r.failed_spec(),
            r.init_max_streams(true) == local.initial_max_streams_bidi,
            r.init_max_streams(false) == local.initial_max_streams_uni,
            r.init_max_data() == local.initial_max_data,
            // QS-4: the limit `StreamIds::on_peer_stream` enforces starts at what our transport parameters advertise.
            r.peer_limit(true) == local.initial_max_streams_bidi,
            r.peer_limit(false) == local.initial_max_streams_uni,
            r.conn_recv_spec().limit_spec() == local.initial_max_data,
            r.conn_send_spec().max_spec() == peer.initial_max_data,
            grants_from(r.grants_spec(), peer@),
            r.grants_spec().fs.len() == 0,
            r.ends_spec() == Map::<u64, nat>::empty(),
            r.rx_window(0) == local.initial_max_stream_data_bidi_remote,
            r.rx_window(2) == local.initial_max_stream_data_uni,
            // §4.1: each stream's first limit is what our transport parameters advertise for its type.
            forall|j: u64| #[trigger] r.rx_window(j) == (if j % 4 == 0 { local.initial_max_stream_data_bidi_remote } else { local.initial_max_stream_data_uni }),
            forall|id: u64| #[trigger] r.rx_trace(id) == Seq::<SpecRecvIn>::empty(),
            forall|id: u64| !#[trigger] r.is_removed(id),
            // QS-4: no receive history yet (`streams_fresh`, conn/stream_count.rs).
            forall|id: u64| #[trigger] r.rx_spec(id).events.len() == 0,
            forall|id: u64| !#[trigger] r.let_go(id),
            forall|id: u64| !#[trigger] r.send_reset(id),
            forall|id: u64| #[trigger] r.reset_rec(id) is None,
            // QS-4b: no send-side history yet.
            forall|id: u64| !#[trigger] r.fin_sent(id),
            forall|id: u64| #[trigger] r.wrote(id) == Seq::<u8>::empty(),
            forall|id: u64| #[trigger] r.tx_flight(id) == Set::<(u64, u64)>::empty(),
            r.conn_recv_spec().window_spec() == local.initial_max_data,
            r.tx_held() == 0,
            r.measure() == 0,
            // SAT-OPEN: all connection credit left (ConnApi's Open witness opens a peer stream with data).
            r.conn_room() == local.initial_max_data,
            forall|id: u64| !#[trigger] r.is_released(id),
            // ruling POLLC-R1: nothing owed yet.
            r.tx_clear(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); reveal(wf_fins); reveal(wf_rel); reveal(wf_wrote); reveal(wf_told); reveal(wf_grants); }
        let r = Streams {
            ids: StreamIds::new(
                local.initial_max_streams_bidi,
                local.initial_max_streams_uni,
                peer.initial_max_streams_uni,
            ),
            entries: EntryMap::em_new(),
            conn_recv: RecvCredit::new(local.initial_max_data, VARINT_MAX),
            conn_counted: 0,
            conn_send: SendCredit::new(peer.initial_max_data),
            rx_conn: Ghost(local.initial_max_data),
            rx_bidi: local.initial_max_stream_data_bidi_remote,
            rx_uni: local.initial_max_stream_data_uni,
            tx_bidi: peer.initial_max_stream_data_bidi_local,
            tx_uni: peer.initial_max_stream_data_uni,
            failed: false,
            rtr: Ghost(Map::empty()),
            removed: Ghost(Set::empty()),
            resets: Ghost(Map::empty()),
            fins: Ghost(TxHist { fins: Set::empty(), wrote: Map::empty() }),
            released: Ghost(Set::empty()),
            grants: Ghost(Grants { data: peer.initial_max_data, streams: peer.initial_max_streams_uni, bidi: peer.initial_max_stream_data_bidi_local, uni: peer.initial_max_stream_data_uni, fs: Seq::empty() }),
            ends: Ghost(Map::empty()),
            marks: Ghost(Marks::none()),
            gone: Ghost(0),
            tx_gone: Ghost(0),
            q: IdQueue::new(),
            cursor: 0,
        };
        proof {
            lemma_qinv_empty();
            lemma_wf_credit_new();
            assert(r.entries@ =~= Seq::<Entry>::empty());
            lemma_queue_ok(r.entries@, r.q);
            r.ids.lemma_wf();
            crate::ring::lemma_window_ok(r.rx_bidi);
            crate::ring::lemma_window_ok(r.rx_uni);
            assert(r.ids.peer_credit_spec(true).window_spec() == r.ids.peer_limit_spec(true));
            assert(r.ids.peer_credit_spec(false).window_spec() == r.ids.peer_limit_spec(false));
            assert forall|id: u64| #[trigger] r.rtr@.contains_key(id) == r.ids.peer_created_spec(id) by {
                assert(r.ids.peer_opened_spec(true) == 0 && r.ids.peer_opened_spec(false) == 0);
            }
            assert forall|id: u64| #[trigger] r.resets@.contains_key(id) implies created(r.ids, id)
                by {}
            assert forall|id: u64| #[trigger] r.rx_spec(id).events.len() == 0 by {
                assert(r.rx_trace(id) == Seq::<SpecRecvIn>::empty());
            }
            assert(wf_over(r.entries@, r.removed@, r.ends@, r.marks@)) by {
                reveal(wf_over);
            }
            assert(spent::wf_spent(r.entries@, r.conn_recv, r.conn_counted)) by {
                reveal(spent::wf_spent);
            }
            assert(r.wf());
            poll::lemma_clear_empty(r);
            lemma_tidy_none(r);
        }
        r
    }

    pub fn failed(&self) -> (r: bool)
        ensures
            r == self.failed_spec(),
    {
        self.failed
    }

    /// The peer's MAX_DATA.
    pub fn peer_max_data(&self) -> (r: u64)
        ensures
            r == self.conn_send_spec().max_spec(),
    {
        self.conn_send.max()
    }

    /// The peer's limit on our unidirectional streams.
    pub fn local_uni_limit(&self) -> (r: u64)
        ensures
            r == self.ids_spec().local_uni_limit_spec(),
    {
        self.ids.local_uni_limit()
    }

    /// Streams with an entry: not yet terminal in both parts.
    pub fn open_streams(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == self.live_streams(),
    {
        self.entries.em_len()
    }

    /// Everything but the entries and the stream IDs is as in `o`, and so is every receive
    /// trace.
    spec fn same_rest(&self, o: Streams) -> bool {
        &&& self.conn_recv == o.conn_recv
        &&& self.conn_counted == o.conn_counted
        &&& self.conn_send == o.conn_send
        &&& self.rx_conn == o.rx_conn
        &&& self.rx_bidi == o.rx_bidi
        &&& self.rx_uni == o.rx_uni
        &&& self.tx_bidi == o.tx_bidi
        &&& self.tx_uni == o.tx_uni
        &&& self.failed == o.failed
        &&& self.removed == o.removed
        &&& self.resets == o.resets
        &&& self.fins == o.fins
        &&& self.released == o.released
        &&& self.grants == o.grants
        &&& self.marks == o.marks
        &&& ends_up(o, *self)
        &&& self.gone == o.gone
        &&& self.tx_gone == o.tx_gone
        &&& self.q == o.q
        &&& forall|j: u64| #[trigger] self.rx_trace(j) == o.rx_trace(j)
    }

    /// Every receive trace is as in `o`.
    spec fn same_traces(&self, o: Streams) -> bool {
        &&& self.rx_bidi == o.rx_bidi
        &&& self.rx_uni == o.rx_uni
        &&& self.q == o.q
        &&& forall|j: u64| #[trigger] self.rx_trace(j) == o.rx_trace(j)
    }
}

/// One `gc` removes at most one entry, so its cost is at most one removal's.
proof fn lemma_gc_one(c: nat, n0: nat, n1: nat)
    requires
        n1 <= n0 <= n1 + 1,
        c <= c_swap() + (n0 - n1) * c_gc(),
    ensures
        c <= c_swap() + c_gc(),
{
    assert((n0 - n1) * c_gc() <= c_gc()) by (nonlinear_arith)
        requires
            0 <= n0 - n1 <= 1,
    ;
}

/// `open_to`'s charge is within `c_open()`: at most `max_entries()` streams opened.
proof fn lemma_open_le(c: nat, n0: nat, n1: nat)
    requires
        n0 <= n1 <= max_entries(),
        c <= (n1 - n0) * c_open1(),
    ensures
        c <= c_open(),
{
    assert((n1 - n0) * c_open1() <= c_open()) by (nonlinear_arith)
        requires
            n1 - n0 <= max_entries(),
            c_open() == (max_entries() + 1) * c_open1(),
    ;
}

/// `open_to_b`'s charge is within `c_open()`.
proof fn lemma_open_le_b(b0: nat, b1: nat, n0: nat, n1: nat)
    requires
        n0 <= n1 <= max_entries(),
        b0 - b1 <= (n1 - n0) * c_open1(),
    ensures
        b0 - b1 <= c_open(),
{
    lemma_open_le(((n1 - n0) * c_open1()) as nat, n0, n1);
}

/// `open_to_b`'s charge so far, one more insert added.
proof fn lemma_ins_step_b(b0: nat, b1: nat, b2: nat, n0: nat, n1: nat, n2: nat)
    requires
        n0 <= n1,
        b0 - b1 <= (n1 - n0) * c_open1(),
        b1 - b2 <= c_open1(),
        n2 == n1 + 1,
    ensures
        b0 - b2 <= (n2 - n0) * c_open1(),
{
    assert((n1 - n0) * c_open1() + c_open1() == (n2 - n0) * c_open1()) by (nonlinear_arith)
        requires
            n2 == n1 + 1,
    ;
}

/// What feeding a receive frame to its stream asks for: the bytes of a STREAM frame stored (`m_ring`, a page or two and the
/// slots) and delivered.
pub open spec fn feed_ask(f: SpecFrame) -> nat {
    match f {
        SpecFrame::Stream { data, .. } => m_ring(data.len(), true) + data.len(),
        _ => 0,
    }
}

impl Streams {
    /// What the implicit opens still allowed can cost: `c_open1()` for each stream the peer may open within the limits
    /// we sent (RFC 9000 §4.6). An open lowers it by its cost; only a MAX_STREAMS we send raises it.
    pub closed spec fn open_debt(&self) -> nat {
        ((self.ids.peer_limit_spec(true) - self.ids.peer_opened_spec(true) + self.ids.peer_limit_spec(false)
            - self.ids.peer_opened_spec(false)) as nat) * c_open1()
    }

    /// The entries that the implicit opens still allowed can ask for: `open_debt` in bytes.
    pub closed spec fn open_ask(&self) -> nat {
        ((self.ids.peer_limit_spec(true) - self.ids.peer_opened_spec(true) + self.ids.peer_limit_spec(false)
            - self.ids.peer_opened_spec(false)) as nat) * entry_node()
    }

    /// The streams the peer may still open number at most `max_entries()`.
    pub proof fn lemma_open_debt(&self)
        requires
            self.wf(),
        ensures
            self.open_debt() <= c_open(),
            self.open_ask() <= (max_entries() + 1) * entry_node(),
    {
        reveal(wf_limits);
        self.ids.lemma_wf();
        let n = (self.ids.peer_limit_spec(true) - self.ids.peer_opened_spec(true) + self.ids.peer_limit_spec(false)
            - self.ids.peer_opened_spec(false)) as nat;
        assert(n * c_open1() <= (max_entries() + 1) * c_open1()) by (nonlinear_arith)
            requires
                n <= max_entries() + 1,
        ;
        assert(n * entry_node() <= (max_entries() + 1) * entry_node()) by (nonlinear_arith)
            requires
                n <= max_entries() + 1,
        ;
    }

    /// Opening one peer stream lowers `open_debt` by `c_open1()`.
    proof fn lemma_open_debt_step(s0: Streams, s1: Streams, b: bool)
        requires
            s0.wf(),
            s1.wf(),
            forall|x: bool| #[trigger] s1.ids.peer_credit_spec(x) == s0.ids.peer_credit_spec(x),
            s1.ids.peer_opened_spec(b) == s0.ids.peer_opened_spec(b) + 1,
            s1.ids.peer_opened_spec(!b) == s0.ids.peer_opened_spec(!b),
        ensures
            s0.open_debt() == s1.open_debt() + c_open1(),
            s0.open_ask() == s1.open_ask() + entry_node(),
    {
        reveal(wf_limits);
        s0.ids.lemma_wf();
        s1.ids.lemma_wf();
        assert(s1.ids.peer_credit_spec(b) == s0.ids.peer_credit_spec(b));
        assert(s1.ids.peer_credit_spec(!b) == s0.ids.peer_credit_spec(!b));
        let n = (s1.ids.peer_limit_spec(true) - s1.ids.peer_opened_spec(true) + s1.ids.peer_limit_spec(false)
            - s1.ids.peer_opened_spec(false)) as nat;
        assert((n + 1) * c_open1() == n * c_open1() + c_open1()) by (nonlinear_arith);
        assert((n + 1) * entry_node() == n * entry_node() + entry_node()) by (nonlinear_arith);
    }
}

/// The peer streams opened, both directions, are as they were.
pub(super) closed spec fn opened_kept(s0: Streams, s1: Streams) -> bool {
    &&& s1.ids.peer_opened_spec(true) == s0.ids.peer_opened_spec(true)
    &&& s1.ids.peer_opened_spec(false) == s0.ids.peer_opened_spec(false)
}

/// The budget left for one more insert in `open_to_b`: at most `max_entries()` inserts are charged before it.
proof fn lemma_open_room(b0: nat, b1: nat, n0: nat, n1: nat)
    requires
        n0 <= n1 <= max_entries(),
        b0 >= c_open(),
        b0 - b1 <= (n1 - n0) * c_open1(),
    ensures
        b1 >= c_open1(),
{
    assert((n1 - n0) * c_open1() + c_open1() <= c_open()) by (nonlinear_arith)
        requires
            n1 - n0 <= max_entries(),
            c_open() == (max_entries() + 1) * c_open1(),
    ;
}

/// Entries whose ids are distinct and of the form `4·n + 3` with `n < u`: at most `u`.
proof fn lemma_sum7_le(s: Seq<Entry>, u: nat)
    requires
        ids_distinct(s),
        forall|k: int| 0 <= k < s.len() && (#[trigger] s[k]).id % 4 == 3 ==> s[k].id / 4 < u,
    ensures
        sum(s, 7) <= u,
    decreases u, s.len(),
{
    if u == 0 {
        lemma_sum7_zero(s);
        return;
    }
    let top = (4 * (u - 1) + 3) as int;
    if exists|k: int| 0 <= k < s.len() && (#[trigger] s[k]).id == top {
        let k = choose|k: int| 0 <= k < s.len() && (#[trigger] s[k]).id == top;
        let t = s.remove(k);
        lemma_sum_remove(s, k, 7);
        assert forall|a: int, b: int| 0 <= a < t.len() && 0 <= b < t.len() && a != b implies (#[trigger] t[a]).id
            != (#[trigger] t[b]).id by {
            let aa = if a < k { a } else { a + 1 };
            let bb = if b < k { b } else { b + 1 };
            assert(t[a] == s[aa] && t[b] == s[bb]);
        }
        assert forall|j: int| 0 <= j < t.len() && (#[trigger] t[j]).id % 4 == 3 implies t[j].id / 4 < (u - 1) as nat by {
            let jj = if j < k { j } else { j + 1 };
            assert(t[j] == s[jj]);
            assert(jj != k);
        }
        lemma_sum7_le(t, (u - 1) as nat);
    } else {
        assert forall|j: int| 0 <= j < s.len() && (#[trigger] s[j]).id % 4 == 3 implies s[j].id / 4 < (u - 1) as nat by {
            assert(s[j].id != top);
        }
        lemma_sum7_le(s, (u - 1) as nat);
    }
}

proof fn lemma_sum7_zero(s: Seq<Entry>)
    requires
        forall|k: int| 0 <= k < s.len() ==> (#[trigger] s[k]).id % 4 != 3,
    ensures
        sum(s, 7) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        assert forall|k: int| 0 <= k < p.len() implies (#[trigger] p[k]).id % 4 != 3 by {
            assert(p[k] == s[k]);
        }
        lemma_sum7_zero(p);
        assert(s.last() == s[s.len() - 1]);
    }
}

/// Every entry is of type 0, 2 or 3: the entries are the three kinds' counts.
proof fn lemma_len_kinds(s: Seq<Entry>)
    requires
        forall|k: int| 0 <= k < s.len() ==> (#[trigger] s[k]).id % 4 != 1,
    ensures
        s.len() == sum(s, 4) + sum(s, 6) + sum(s, 7),
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        assert forall|k: int| 0 <= k < p.len() implies (#[trigger] p[k]).id % 4 != 1 by {
            assert(p[k] == s[k]);
        }
        lemma_len_kinds(p);
        assert(s.last() == s[s.len() - 1]);
    }
}

/// At most `max_entries()` streams have an entry.
proof fn lemma_entries_bound(st: Streams)
    requires
        st.wf(),
    ensures
        st.entries@.len() <= max_entries(),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let s = st.entries@;
    st.ids.lemma_wf();
    lemma_sum_kind_nonneg(s, 4);
    lemma_sum_kind_nonneg(s, 6);
    assert(st.ids.peer_side_ok(true));
    assert(st.ids.peer_side_ok(false));
    assert forall|k: int| 0 <= k < s.len() implies (#[trigger] s[k]).id % 4 != 1 by {
        assert(entry_ok(s[k], st.rx_bidi, st.rx_uni));
    }
    lemma_len_kinds(s);
    assert forall|k: int| 0 <= k < s.len() && (#[trigger] s[k]).id % 4 == 3 implies s[k].id / 4
        < st.ids.local_uni_spec().used_spec() by {
        assert(created(st.ids, s[k].id));
    }
    lemma_sum7_le(s, st.ids.local_uni_spec().used_spec() as nat);
    assert(st.live_peer_streams(true) <= MAX_LOCAL_STREAMS);
    assert(st.live_peer_streams(false) <= MAX_LOCAL_UNI);
}

/// Entry `i` of `t1` with its sending part's slot reaped (`ne`, all but the slot as before): the entry invariants
/// hold on, the sums but the reservation and the weight are unchanged, and those two do not grow.
proof fn lemma_reap_entry(
    t1: Seq<Entry>,
    i: int,
    ne: Entry,
    ids: StreamIds,
    rxb: u64,
    rxu: u64,
    rtr: Map<u64, Seq<SpecRecvIn>>,
    removed: Set<u64>,
    resets: Map<u64, (u64, bool)>,
)
    requires
        entries_ok(t1, ids, rxb, rxu, rtr, removed, resets),
        records_ok(t1, ids, rxb, rxu, rtr, removed, resets),
        0 <= i < t1.len(),
        ne.id == t1[i].id,
        ne.recv == t1[i].recv,
        ne.send is Some == t1[i].send is Some,
        ne.send matches Some(p) ==> p.wf() && p.same_but_td(t1[i].send->0) && p.td_window()
            <= t1[i].send->0.td_window() && p.td_nodes() <= t1[i].send->0.td_nodes() && (t1[i].send->0.td_nodes()
            > 0 ==> p.td_nodes() < t1[i].send->0.td_nodes()),
    ensures
        entries_ok(t1.update(i, ne), ids, rxb, rxu, rtr, removed, resets),
        records_ok(t1.update(i, ne), ids, rxb, rxu, rtr, removed, resets),
        sum(t1.update(i, ne), 0) == sum(t1, 0),
        sum(t1.update(i, ne), 1) == sum(t1, 1),
        sum(t1.update(i, ne), 4) == sum(t1, 4),
        sum(t1.update(i, ne), 6) == sum(t1, 6),
        sum(t1.update(i, ne), 8) == sum(t1, 8),
        sum(t1.update(i, ne), 9) <= sum(t1, 9),
        val(ne, 11) <= val(t1[i], 11),
        etd(t1[i]) ==> val(ne, 11) < val(t1[i], 11),
        sum(t1.update(i, ne), 11) == sum(t1, 11) - val(t1[i], 11) + val(ne, 11),
        sflight(ne) == sflight(t1[i]),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let t = t1.update(i, ne);
    assert(entry_ok(t1[i], rxb, rxu));
    if let Some(p) = ne.send {
        let q = t1[i].send->0;
        p.lemma_same_but_td(q);
        lemma_wt(p.ranges_held(), p.td_nodes(), q.ranges_held(), q.td_nodes());
    }
    assert(entry_ok(ne, rxb, rxu));
    assert forall|k: int| 0 <= k < t.len() && k != i implies #[trigger] t[k] == t1[k] by {}
    assert(forall|k: int| 0 <= k < t.len() ==> #[trigger] t[k].id == t1[k].id);
    assert forall|id: u64| #[trigger] has_id(t, id) == has_id(t1, id) by {
        if has_id(t1, id) {
            let k = choose|k: int| 0 <= k < t1.len() && (#[trigger] t1[k]).id == id;
            assert(t[k].id == id);
        }
        if has_id(t, id) {
            let k = choose|k: int| 0 <= k < t.len() && (#[trigger] t[k]).id == id;
            assert(t1[k].id == id);
        }
    }
    lemma_sum_update(t1, i, ne, 0);
    lemma_sum_update(t1, i, ne, 1);
    lemma_sum_update(t1, i, ne, 4);
    lemma_sum_update(t1, i, ne, 6);
    lemma_sum_update(t1, i, ne, 8);
    lemma_sum_update(t1, i, ne, 9);
    lemma_sum_update(t1, i, ne, 11);
}

/// `deliver_at_head`'s entry step: entry `i`'s receiving part delivered (`e1`, when it has one) and its sending part's
/// slot reaped (`ne`): the entry invariants and sums `wf` reads, the delivery's retired credit in `sum(.., 1)`.
#[verifier::spinoff_prover]
proof fn lemma_head_ok(s0: Streams, i: int, e1: Entry, ne: Entry)
    requires
        s0.wf(),
        0 <= i < s0.entries@.len(),
        s0.entries@[i].recv is None ==> e1 == s0.entries@[i],
        s0.entries@[i].recv is Some ==> {
            &&& e1.id == s0.entries@[i].id
            &&& e1.released == s0.entries@[i].released
            &&& e1.send == s0.entries@[i].send
            &&& e1.recv is Some
            &&& e1.recv->0.wf()
            &&& e1.recv->0.id_spec() == s0.entries@[i].recv->0.id_spec()
            &&& e1.recv->0.window_spec() == s0.entries@[i].recv->0.window_spec()
            &&& counted(e1.recv->0.rfc()) == counted(s0.entries@[i].recv->0.rfc())
        },
        e1.recv matches Some(r) ==> spent_ok(r),
        ne.id == e1.id,
        ne.released == s0.entries@[i].released,
        ne.recv == e1.recv,
        ne.send is Some == e1.send is Some,
        ne.send matches Some(p) ==> p.wf() && p.same_but_td(e1.send->0) && p.td_window() <= e1.send->0.td_window()
            && p.td_nodes() <= e1.send->0.td_nodes() && (e1.send->0.td_nodes() > 0 ==> p.td_nodes()
            < e1.send->0.td_nodes()),
    ensures
        ({
            let a = s0.entries@;
            let t = a.update(i, ne);
            let rtr = match ne.recv {
                Some(r) => s0.rtr@.insert(ne.id, r.trace()),
                None => s0.rtr@,
            };
            &&& entries_ok(t, s0.ids, s0.rx_bidi, s0.rx_uni, rtr, s0.removed@, s0.resets@)
            &&& records_ok(t, s0.ids, s0.rx_bidi, s0.rx_uni, rtr, s0.removed@, s0.resets@)
            &&& s0.conn_counted == s0.gone@ + sum(t, 0)
            &&& wf_credit(rtr, s0.conn_counted as nat)
            &&& sum(t, 1) == sum(a, 1) - val(a[i], 1) + val(ne, 1)
            &&& sum(t, 1) <= sum(t, 0)
            &&& sum(t, 4) == sum(a, 4)
            &&& sum(t, 6) == sum(a, 6)
            &&& sum(t, 8) == sum(a, 8)
            &&& sum(t, 9) <= sum(a, 9)
            &&& val(ne, 11) <= val(a[i], 11)
            &&& etd(a[i]) ==> val(ne, 11) < val(a[i], 11)
            &&& sum(t, 11) == sum(a, 11) - val(a[i], 11) + val(ne, 11)
            &&& sflight(ne) == sflight(a[i])
            &&& wf_fins(t, s0.resets@, s0.removed@, s0.fins@)
            &&& wf_rel(t, s0.removed@, s0.released@)
        }),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let a = s0.entries@;
    if let Some(p) = ne.send {
        p.lemma_same_but_td(e1.send->0);
    }
    lemma_wrote_part(a, i, s0.resets@, s0.removed@, s0.fins@);
    lemma_fins_update(a, i, ne, s0.resets@, s0.resets@, s0.removed@, s0.fins@, s0.fins@);
    lemma_rel_flag(a, i, s0.removed@, s0.released@);
    lemma_rel_update(a, i, ne, s0.removed@, s0.released@, s0.released@);
    let t1 = a.update(i, e1);
    assert(entry_ok(a[i], s0.rx_bidi, s0.rx_uni));
    if a[i].recv is Some {
        s0.conn_recv.lemma_wf();
        lemma_recv_ok(s0, i, e1, 0);
        let rtr = s0.rtr@.insert(ne.id, ne.recv->0.trace());
        lemma_reap_entry(t1, i, ne, s0.ids, s0.rx_bidi, s0.rx_uni, rtr, s0.removed@, s0.resets@);
        assert(t1.update(i, ne) =~= a.update(i, ne));
        lemma_sum_update(a, i, e1, 1);
        lemma_sum_update(a, i, e1, 11);
        lemma_sum_update(a, i, e1, 9);
    } else {
        assert(t1 =~= a);
        lemma_reap_entry(a, i, ne, s0.ids, s0.rx_bidi, s0.rx_uni, s0.rtr@, s0.removed@, s0.resets@);
        assert forall|k: int| 0 <= k < a.len() implies terms_ok(#[trigger] a[k]) by {
            lemma_terms(a[k], s0.rx_bidi, s0.rx_uni);
        }
        let t = a.update(i, ne);
        assert forall|k: int| 0 <= k < t.len() implies terms_ok(#[trigger] t[k]) by {
            lemma_terms(t[k], s0.rx_bidi, s0.rx_uni);
        }
        lemma_sum_bounds(t);
        lemma_sum_update(a, i, ne, 1);
    }
}

/// `deliver_some`'s step on the queue's head, entry `i` (now `ne`): its id leaves the queue, or comes back with a
/// lighter receiving part or sending part; no entry's delivery weight rises. `measure` falls.
proof fn lemma_head_measure(s0: Streams, s1: Streams, i: int, ne: Entry)
    requires
        s0.wf(),
        0 <= i < s0.entries@.len(),
        s0.q@.len() > 0,
        s0.q@[0] == s0.entries@[i].id,
        ne.id == s0.entries@[i].id,
        s1.entries@ == s0.entries@.update(i, ne),
        forall|j: u64| j != ne.id ==> #[trigger] s1.rx_spec(j) == s0.rx_spec(j),
        s1.q@ == (if ne.queued {
            s0.q@.drop_first().push(ne.id)
        } else {
            s0.q@.drop_first()
        }),
        rx_wt(s1.rx_spec(ne.id)) <= rx_wt(s0.rx_spec(ne.id)),
        val(ne, 11) <= val(s0.entries@[i], 11),
        ne.queued ==> rx_wt(s1.rx_spec(ne.id)) < rx_wt(s0.rx_spec(ne.id)) || val(ne, 11) < val(
            s0.entries@[i],
            11,
        ),
    ensures
        s1.measure() < s0.measure(),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let a = s0.entries@;
    let t = s1.entries@;
    assert(ids_distinct(a));
    assert forall|k: int| 0 <= k < a.len() implies #[trigger] t[k].id == a[k].id by {}
    assert forall|k: int| 0 <= k < a.len() && k != i implies (s0.rxw())(#[trigger] a[k].id) == (s1.rxw())(a[k].id) by {
        assert(a[k].id != a[i].id);
    }
    lemma_ew_one(s0.rxw(), s1.rxw(), a, t, i);
    lemma_sum_update(a, i, ne, 11);
    lemma_sum_w_nonneg(a);
    lemma_sum_w_nonneg(t);
}

/// Same queue, same ids in place, same receiving parts: same `rx_backlog`.
proof fn lemma_backlog_same(s0: Streams, s1: Streams)
    requires
        s1.q@ == s0.q@,
        s1.rx_bidi == s0.rx_bidi,
        s1.rx_uni == s0.rx_uni,
        forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
        same_ids(s0.entries@, s1.entries@),
    ensures
        s1.rx_backlog() == s0.rx_backlog(),
{
    let a = s0.entries@;
    assert forall|k: int| 0 <= k < a.len() implies (s0.rxw())(#[trigger] a[k].id) == (s1.rxw())(a[k].id) by {
        assert(s1.rx_trace(a[k].id) == s0.rx_trace(a[k].id));
    }
    lemma_ew_ext(s0.rxw(), s1.rxw(), a, s1.entries@);
}

/// Same queue, ids, receiving parts and teardown weight: same `measure` (CIFM-R1: the frame handlers' no-rise facts).
proof fn lemma_measure_td(s0: Streams, s1: Streams)
    requires
        s1.q@ == s0.q@,
        s1.rx_bidi == s0.rx_bidi,
        s1.rx_uni == s0.rx_uni,
        forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
        same_ids(s0.entries@, s1.entries@),
        s1.td_weight() == s0.td_weight(),
    ensures
        s1.measure() == s0.measure(),
{
    lemma_backlog_same(s0, s1);
}

/// The same entries (so the same sending parts) under the same queue and receiving parts: same `measure`.
proof fn lemma_measure_ent(s0: Streams, s1: Streams)
    requires
        s1.entries@ == s0.entries@,
        s1.q@ == s0.q@,
        s1.rx_bidi == s0.rx_bidi,
        s1.rx_uni == s0.rx_uni,
        forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
    ensures
        s1.measure() == s0.measure(),
{
    lemma_measure_td(s0, s1);
}

/// A sending part's ack or loss (entry `i` becomes `ne`) holds no more set nodes and as many teardown nodes: the
/// measure does not rise (its weight `wt` is monotone in `2 * ranges_held + td_nodes`; the queue and receiving parts
/// are as they were).
proof fn lemma_send_swap_measure(s0: Streams, s1: Streams, i: int, ne: Entry)
    requires
        0 <= i < s0.entries@.len(),
        ne.id == s0.entries@[i].id,
        s1.entries@ == s0.entries@.update(i, ne),
        s1.q@ == s0.q@,
        s1.rx_bidi == s0.rx_bidi,
        s1.rx_uni == s0.rx_uni,
        forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
        s0.entries@[i].send matches Some(p0) ==> ne.send matches Some(p1) && p1.ranges_held() <= p0.ranges_held()
            && p1.td_nodes() == p0.td_nodes(),
        s0.entries@[i].send is None ==> ne.send is None,
    ensures
        s1.measure() <= s0.measure(),
{
    assert forall|k: int| 0 <= k < s0.entries@.len() implies #[trigger] s1.entries@[k].id == s0.entries@[k].id by {}
    lemma_backlog_same(s0, s1);
    lemma_sum_update(s0.entries@, i, ne, 11);
    lemma_sum_w_nonneg(s1.entries@);
    if let Some(p0) = s0.entries@[i].send {
        let p1 = ne.send->0;
        lemma_wt(p1.ranges_held(), p1.td_nodes(), p0.ranges_held(), p0.td_nodes());
    }
}

/// Same queue, ids in place, and the same delivery weight on every receiving part: same `rx_backlog`.
proof fn lemma_backlog_pending(s0: Streams, s1: Streams)
    requires
        s1.q@ == s0.q@,
        same_ids(s0.entries@, s1.entries@),
        forall|j: u64| #[trigger] rx_wt(s1.rx_spec(j)) == rx_wt(s0.rx_spec(j)),
    ensures
        s1.rx_backlog() == s0.rx_backlog(),
{
    let a = s0.entries@;
    assert forall|k: int| 0 <= k < a.len() implies (s0.rxw())(#[trigger] a[k].id) == (s1.rxw())(a[k].id) by {
        assert(rx_wt(s1.rx_spec(a[k].id)) == rx_wt(s0.rx_spec(a[k].id)));
    }
    lemma_ew_ext(s0.rxw(), s1.rxw(), a, s1.entries@);
}

/// A step on entry `i`'s sending part that may fill its slot (a reset; `ne` after it, queued now if `enq`): the queue
/// step `lemma_swap` takes, with room for the id.
proof fn lemma_reset_enqueue(s0: Streams, i: int, ne: Entry, enq: bool)
    requires
        s0.wf(),
        0 <= i < s0.entries@.len(),
        ne.id == s0.entries@[i].id,
        // EVCAP-R2b: the receiving part as it was, or only its `StopSending` flag set (no delivery readiness change).
        (ne.recv is Some) == (s0.entries@[i].recv is Some),
        eready(ne) ==> eready(s0.entries@[i]),
        etd(s0.entries@[i]) ==> etd(ne),
        enq == (!s0.entries@[i].queued && etd(ne)),
        ne.queued == (s0.entries@[i].queued || enq),
    ensures
        s0.q.wf(),
        enq ==> s0.q@.len() < IDQ_CAP,
        !enq ==> qkeep(s0.entries@[i], ne),
        enq ==> !s0.entries@[i].queued && ne.queued && etd(ne),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let a = s0.entries@;
    lemma_queue_ok(a, s0.q);
    lemma_qinv_facts(a, s0.q@);
    if enq {
        lemma_entries_bound(s0);
        lemma_qcount_le(a);
        assert(IDQ_CAP == max_entries()) by (compute_only);
    }
}

/// The queue after entry `i` became `ne`: unchanged with the flag kept (`qkeep`), or the id appended as it became
/// queued.
proof fn lemma_queue_step(s0: Streams, i: int, ne: Entry, q1: IdQueue)
    requires
        s0.wf(),
        0 <= i < s0.entries@.len(),
        ne.id == s0.entries@[i].id,
        entry_ok(ne, s0.rx_bidi, s0.rx_uni),
        ({
            ||| q1 == s0.q && qkeep(s0.entries@[i], ne)
            ||| q1.wf() && q1@ == s0.q@.push(ne.id) && !s0.entries@[i].queued && ne.queued && (ne.recv is Some
                || etd(ne)) && (etd(s0.entries@[i]) ==> etd(ne))
        }),
    ensures
        queue_ok(s0.entries@.update(i, ne), q1),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let a = s0.entries@;
    lemma_queue_ok(a, s0.q);
    lemma_qinv_facts(a, s0.q@);
    assert(ids_distinct(a));
    assert(entry_ok(a[i], s0.rx_bidi, s0.rx_uni));
    if eready(ne) && !ne.queued {
        assert(eready(a[i]) ==> a[i].queued);
    }
    if etd(ne) && !ne.queued {
        assert(etd(a[i]) ==> a[i].queued);
    }
    if ne.queued && q1 == s0.q {
        assert(a[i].recv is Some || etd(a[i]));
    }
    lemma_qinv_set(a, i, ne, s0.q@, q1@);
    lemma_queue_ok(a.update(i, ne), q1);
}

/// `gc`'s measure: the queue, the receiving parts and the sending weight as they were, and the entry it removed, if
/// any, weighed nothing (terminal, every event taken; or our unidirectional stream, with no receiving part).
proof fn lemma_gc_measure(s0: Streams, s1: Streams, i: int)
    requires
        s0.wf(),
        0 <= i < s0.entries@.len(),
        s1.q@ == s0.q@,
        s1.rx_bidi == s0.rx_bidi,
        s1.rx_uni == s0.rx_uni,
        forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
        s1.td_weight() == s0.td_weight(),
        s1.entries@ == s0.entries@ || (s1.entries@ == s0.entries@.remove(i) && (s0.entries@[i].recv matches Some(
            r) ==> terminal(r.rfc().state) && recv_queued(r.rfc()).len() == 0)),
    ensures
        s1.measure() == s0.measure(),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let a = s0.entries@;
    if s1.entries@ == a {
        lemma_measure_ent(s0, s1);
    } else {
        let e = a[i];
        let id = e.id;
        assert(entry_ok(e, s0.rx_bidi, s0.rx_uni));
        if let Some(r) = e.recv {
            assert(s0.rx_spec(id) == r.rfc());
        } else {
            assert(!s0.rtr@.contains_key(id)) by {
                s0.ids.lemma_wf();
                assert(created(s0.ids, id));
            }
            assert(s0.rx_trace(id) == Seq::<SpecRecvIn>::empty());
            assert(s0.rx_spec(id) == recv_init(s0.rx_window(id)));
            assert(recv_queued(s0.rx_spec(id)) =~= Seq::<SpecStreamEvent>::empty());
        }
        assert((s0.rxw())(id) == 0);
        lemma_ew_remove(s0.rxw(), a, i);
        let t = a.remove(i);
        assert forall|k: int| 0 <= k < t.len() implies (s0.rxw())(#[trigger] t[k].id) == (s1.rxw())(t[k].id) by {
            assert(s1.rx_trace(t[k].id) == s0.rx_trace(t[k].id));
        }
        assert forall|k: int| 0 <= k < t.len() implies #[trigger] t[k].id == t[k].id by {}
        lemma_ew_ext(s0.rxw(), s1.rxw(), t, s1.entries@);
    }
}

/// A new stream's entry inserted (`write_new`: our next unidirectional stream, never opened, so no receive trace): the
/// receiving parts and the queue as they were, the same `rx_backlog`.
proof fn lemma_backlog_ins(s0: Streams, s1: Streams, r: int, e: Entry)
    requires
        s0.wf(),
        0 <= r <= s0.entries@.len(),
        !created(s0.ids, e.id),
        s1.entries@ == s0.entries@.insert(r, e),
        s1.q@ == s0.q@,
        s1.rx_bidi == s0.rx_bidi,
        s1.rx_uni == s0.rx_uni,
        forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
    ensures
        s1.rx_backlog() == s0.rx_backlog(),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let a = s0.entries@;
    let t = s1.entries@;
    lemma_ins_idx(a, r, e);
    lemma_ew_remove(s1.rxw(), t, r);
    assert(!s0.rtr@.contains_key(e.id));
    assert(s1.rx_trace(e.id) == Seq::<SpecRecvIn>::empty());
    assert(recv_queued(s1.rx_spec(e.id)) =~= Seq::<SpecStreamEvent>::empty());
    assert((s1.rxw())(e.id) == 0);
    assert forall|k: int| 0 <= k < a.len() implies (s0.rxw())(#[trigger] a[k].id) == (s1.rxw())(a[k].id) by {
        assert(s1.rx_trace(a[k].id) == s0.rx_trace(a[k].id));
    }
    assert forall|k: int| 0 <= k < a.len() implies #[trigger] a[k].id == a[k].id by {}
    lemma_ew_ext(s0.rxw(), s1.rxw(), a, a);
}

/// An entry's delivery weight is at most two windows and three: its bytes past delivery twice, a FIN, two events.
proof fn lemma_rxw_le(s: Streams, i: int)
    requires
        s.wf(),
        0 <= i < s.entries@.len(),
    ensures
        (s.rxw())(s.entries@[i].id) <= 2 * MAX_RECV_WINDOW + 3,
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let e = s.entries@[i];
    let id = e.id;
    assert(entry_ok(e, s.rx_bidi, s.rx_uni));
    if let Some(r) = e.recv {
        r.lemma_wf();
        assert(s.rx_spec(id) == r.rfc());
    } else {
        assert(!s.rtr@.contains_key(id)) by {
            s.ids.lemma_wf();
            assert(created(s.ids, id));
        }
        assert(s.rx_trace(id) == Seq::<SpecRecvIn>::empty());
        assert(s.rx_spec(id) == recv_init(s.rx_window(id)));
        assert(recv_queued(s.rx_spec(id)) =~= Seq::<SpecStreamEvent>::empty());
    }
}

/// The reset's measure: the part's weight falls by at least `kw()` when its slot takes a node, more than its queueing
/// adds; the receiving parts and the rest of the queue are as they were.
proof fn lemma_reset_measure(s0: Streams, s1: Streams, i: int, ne: Entry, enq: bool)
    requires
        s0.wf(),
        0 <= i < s0.entries@.len(),
        ne.id == s0.entries@[i].id,
        s1.entries@ == s0.entries@.update(i, ne),
        s1.rx_bidi == s0.rx_bidi,
        s1.rx_uni == s0.rx_uni,
        forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
        enq ==> s1.q@ == s0.q@.push(ne.id),
        !enq ==> s1.q@ == s0.q@,
        val(ne, 11) + (if enq { kw() } else { 0int }) <= val(s0.entries@[i], 11),
    ensures
        s1.measure() <= s0.measure(),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let a = s0.entries@;
    lemma_sum_update(a, i, ne, 11);
    lemma_sum_w_nonneg(a);
    lemma_sum_w_nonneg(s1.entries@);
    assert forall|k: int| 0 <= k < a.len() implies #[trigger] s1.entries@[k].id == a[k].id by {}
    assert forall|k: int| 0 <= k < a.len() implies (s0.rxw())(#[trigger] a[k].id) == (s1.rxw())(a[k].id) by {
        assert(s1.rx_trace(a[k].id) == s0.rx_trace(a[k].id));
    }
    lemma_ew_ext(s0.rxw(), s1.rxw(), a, s1.entries@);
    assert(kw() >= 1);
}

/// A queue step for entry `i`, now `ne`: queued now (`enq`, its id to be appended) if it has bytes or the FIN left,
/// or a non-empty teardown slot, and was not; the queue has room for it: every queued id is a live entry's, at most
/// `max_entries()` (`IDQ_CAP`, D13).
proof fn lemma_enqueue(s0: Streams, i: int, ne: Entry, enq: bool)
    requires
        s0.wf(),
        0 <= i < s0.entries@.len(),
        ne.id == s0.entries@[i].id,
        ne.queued ==> ne.recv is Some || etd(ne),
        enq == ((eready(ne) || etd(ne)) && !s0.entries@[i].queued),
        ne.queued == (s0.entries@[i].queued || enq),
    ensures
        s0.q.wf(),
        enq ==> s0.q@.len() < IDQ_CAP,
        qinv(s0.entries@.update(i, ne), if enq {
            s0.q@.push(ne.id)
        } else {
            s0.q@
        }),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let a = s0.entries@;
    lemma_queue_ok(a, s0.q);
    lemma_qinv_facts(a, s0.q@);
    assert(ids_distinct(a));
    lemma_qinv_set(a, i, ne, s0.q@, if enq {
        s0.q@.push(ne.id)
    } else {
        s0.q@
    });
    if enq {
        lemma_entries_bound(s0);
        lemma_qcount_le(a);
        assert(IDQ_CAP == max_entries()) by (compute_only);
    }
}

/// The stream a frame names, exec.
fn frame_id(f: &Frame) -> (r: Option<u64>)
    ensures
        r == frame_stream_id(f@),
{
    match f {
        Frame::Stream { stream_id, .. } => Some(*stream_id),
        Frame::ResetStream { stream_id, .. } => Some(*stream_id),
        Frame::StopSending { stream_id, .. } => Some(*stream_id),
        Frame::MaxStreamData { stream_id, .. } => Some(*stream_id),
        Frame::StreamDataBlocked { stream_id, .. } => Some(*stream_id),
        _ => None,
    }
}

/// What feeding frame `f` to receiving part `r0` (now `r1`) did, with `room` bytes of connection
/// credit left: `on_data` (then `deliver` of at most the frame's bytes) or `on_reset`. Its error
/// and credit are those of the frame's own input.
spec fn fed(
    r0: RecvStream,
    r1: RecvStream,
    f: SpecFrame,
    room: u64,
    ev0: Seq<StreamEvent>,
    ev1: Seq<StreamEvent>,
    r: Result<u64, u64>,
) -> bool {
    let t2 = r0.trace().push(frame_recv_in(f)->0);
    let s1 = r0.rfc();
    let s2 = rfc_recv(r0.id_spec(), r0.window_spec(), t2);
    &&& r1.wf()
    &&& r1.id_spec() == r0.id_spec()
    &&& r1.window_spec() == r0.window_spec()
    &&& rx_claims_kept(r0, r1)
    &&& s2.err matches Some(c) ==> r == Err::<u64, u64>(c) && r1 == r0 && ev1 == ev0
    &&& (s2.err is None && counted(s2) - counted(s1) > room) ==> r == Err::<u64, u64>(
        FLOW_CONTROL_ERROR,
    ) && r1 == r0 && ev1 == ev0
    &&& (s2.err is None && counted(s2) - counted(s1) <= room) ==> {
        &&& r == Ok::<u64, u64>((counted(s2) - counted(s1)) as u64)
        &&& r1.trace() == r0.trace() + frame_recv_ins(f)
        &&& counted(r1.rfc()) == counted(s2)
        &&& event_views(ev1) == event_views(ev0) + r1.rfc().events.skip(s1.events.len() as int)
    }
}

/// H34F-R14: a STREAM or RESET_STREAM frame's inputs push events of at most the frame's load (`frame_load`): a STREAM
/// frame's `Data` input pushes none and its `Deliver { max: data.len() }` one `Data` event of at most `data.len()` bytes
/// (a gap it fills releases no more than its own length; the rest waits for `deliver_some`, D13); a RESET_STREAM pushes
/// at most one `Reset`.
pub proof fn lemma_ins_load(id: u64, w: u64, t: Seq<SpecRecvIn>, f: SpecFrame)
    requires
        frame_recv_in(f) is Some,
    ensures
        rfc_recv(id, w, t).events.is_prefix_of(rfc_recv(id, w, t + frame_recv_ins(f)).events),
        h3s_events_load(
            rfc_recv(id, w, t + frame_recv_ins(f)).events.skip(rfc_recv(id, w, t).events.len() as int),
        ) <= crate::crypto_count::frame_load(f),
{
    match f {
        SpecFrame::Stream { offset, data, fin, .. } => lemma_stream_ins_load(id, w, t, offset as nat, data, fin, f),
        SpecFrame::ResetStream { error_code, final_size, .. } => lemma_reset_ins_load(id, w, t, error_code, final_size as nat, f),
        _ => {},
    }
}

/// One event's load: its bytes (a `Data` event's) and one.
proof fn lemma_load_one(x: SpecStreamEvent)
    ensures
        h3s_events_load(seq![x]) == match x {
            SpecStreamEvent::Data { data, .. } => data.len() + 1,
            _ => 1nat,
        },
{
    assert(seq![x].drop_last() =~= Seq::<SpecStreamEvent>::empty());
    assert(h3s_events_load(Seq::<SpecStreamEvent>::empty()) == 0);
}

proof fn lemma_stream_ins_load(id: u64, w: u64, t: Seq<SpecRecvIn>, off: nat, data: Seq<u8>, fin: bool, f: SpecFrame)
    requires
        frame_recv_ins(f) == seq![SpecRecvIn::Data { off, data, fin }, SpecRecvIn::Deliver { max: data.len() }],
        crate::crypto_count::frame_load(f) == 1 + data.len(),
    ensures
        rfc_recv(id, w, t).events.is_prefix_of(rfc_recv(id, w, t + frame_recv_ins(f)).events),
        h3s_events_load(
            rfc_recv(id, w, t + frame_recv_ins(f)).events.skip(rfc_recv(id, w, t).events.len() as int),
        ) <= crate::crypto_count::frame_load(f),
{
    let s = rfc_recv(id, w, t);
    let i1 = SpecRecvIn::Data { off, data, fin };
    let i2 = SpecRecvIn::Deliver { max: data.len() };
    lemma_recv_push(id, w, t, i1);
    lemma_recv_push(id, w, t.push(i1), i2);
    assert(t + frame_recv_ins(f) =~= t.push(i1).push(i2));
    let s2 = rfc_recv(id, w, t.push(i1));
    let s3 = rfc_recv(id, w, t.push(i1).push(i2));
    assert(s2.events == s.events);
    lemma_recv_inv(id, w, t.push(i1));
    let e = s3.events.skip(s.events.len() as int);
    if s3.events == s2.events {
        assert(e =~= Seq::<SpecStreamEvent>::empty());
    } else {
        assert(s2.err is None);
        lemma_deliver_fields(id, s2, data.len());
        assert(!terminal(s2.state));
        let m = rfc_received(s2.ins);
        let n = rfc_contiguous(m);
        let k = if data.len() < recv_avail(s2) { data.len() } else { recv_avail(s2) };
        assert(s2.delivered <= n);
        let x = SpecStreamEvent::Data {
            id,
            data: rfc_prefix(m, n).subrange(s2.delivered as int, (s2.delivered + k) as int),
            fin: s2.state is DataRecvd && s2.final_size == Some((s2.delivered + k) as nat),
        };
        assert(s3.events == s2.events.push(x));
        assert(e =~= seq![x]);
        lemma_load_one(x);
    }
}

/// QS-G (G9): one `Deliver { max }` input pushes at most one `Data` event of at most `max` bytes: its load is at most
/// `max + 1` (`deliver_some`'s queued events weigh at most the budget it ticks for them).
pub(super) proof fn lemma_deliver_load(id: u64, w: u64, t: Seq<SpecRecvIn>, max: nat)
    ensures
        rfc_recv(id, w, t).events.is_prefix_of(rfc_recv(id, w, t.push(SpecRecvIn::Deliver { max })).events),
        h3s_events_load(
            rfc_recv(id, w, t.push(SpecRecvIn::Deliver { max })).events.skip(rfc_recv(id, w, t).events.len() as int),
        ) <= max + 1,
{
    let s = rfc_recv(id, w, t);
    let d = SpecRecvIn::Deliver { max };
    lemma_recv_push(id, w, t, d);
    lemma_recv_inv(id, w, t);
    let s3 = rfc_recv(id, w, t.push(d));
    let e = s3.events.skip(s.events.len() as int);
    if s3.events == s.events {
        assert(e =~= Seq::<SpecStreamEvent>::empty());
        assert(h3s_events_load(Seq::<SpecStreamEvent>::empty()) == 0);
    } else {
        assert(s.err is None);
        lemma_deliver_fields(id, s, max);
        assert(!terminal(s.state));
        let m = rfc_received(s.ins);
        let n = rfc_contiguous(m);
        let k = if max < recv_avail(s) { max } else { recv_avail(s) };
        assert(s.delivered <= n);
        let x = SpecStreamEvent::Data {
            id,
            data: rfc_prefix(m, n).subrange(s.delivered as int, (s.delivered + k) as int),
            fin: s.state is DataRecvd && s.final_size == Some((s.delivered + k) as nat),
        };
        assert(s3.events == s.events.push(x));
        assert(e =~= seq![x]);
        lemma_load_one(x);
    }
}

proof fn lemma_reset_ins_load(id: u64, w: u64, t: Seq<SpecRecvIn>, code: u64, fs: nat, f: SpecFrame)
    requires
        frame_recv_ins(f) == seq![SpecRecvIn::Reset { code, final_size: fs }],
        crate::crypto_count::frame_load(f) == 1,
    ensures
        rfc_recv(id, w, t).events.is_prefix_of(rfc_recv(id, w, t + frame_recv_ins(f)).events),
        h3s_events_load(
            rfc_recv(id, w, t + frame_recv_ins(f)).events.skip(rfc_recv(id, w, t).events.len() as int),
        ) <= crate::crypto_count::frame_load(f),
{
    let s = rfc_recv(id, w, t);
    let i1 = SpecRecvIn::Reset { code, final_size: fs };
    lemma_recv_push(id, w, t, i1);
    assert(t + frame_recv_ins(f) =~= t.push(i1));
    let s2 = rfc_recv(id, w, t.push(i1));
    let e = s2.events.skip(s.events.len() as int);
    if s2.events == s.events {
        assert(e =~= Seq::<SpecStreamEvent>::empty());
    } else {
        assert(s.err is None);
        assert(s2 == recv_reset(id, s, code, fs));
        let x = SpecStreamEvent::Reset { id, code };
        assert(s2.events == s.events.push(x));
        assert(e =~= seq![x]);
        lemma_load_one(x);
    }
}

/// H34F-R14: one frame's events (`frame_post`) weigh at most its load: its stream's new receive events
/// (`lemma_ins_load`), or one StopSending; a frame that feeds no receive input leaves its stream's history alone.
proof fn lemma_frame_load(s0: Streams, s1: Streams, f: SpecFrame, ev0: Seq<StreamEvent>, ev1: Seq<StreamEvent>, r: Result<(), u64>)
    requires
        frame_post(s0, s1, f, event_views(ev0), event_views(ev1), r),
        s1.rx_bidi == s0.rx_bidi,
        s1.rx_uni == s0.rx_uni,
    ensures
        h3s_events_load(ev_pushed(ev0, ev1)) <= crate::crypto_count::frame_load(f),
{
    let n = ev_pushed(ev0, ev1);
    assert(event_views(ev0).len() == ev0.len());
    if r is Err {
        assert(n =~= Seq::<SpecStreamEvent>::empty());
        return;
    }
    assert(n =~= frame_events(s0, s1, f));
    if let SpecFrame::StopSending { stream_id, error_code } = f {
        if n.len() > 0 {
            let x = SpecStreamEvent::StopSending { id: stream_id, code: error_code };
            assert(n =~= seq![x]);
            lemma_load_one(x);
        } else {
            assert(n =~= Seq::<SpecStreamEvent>::empty());
        }
        return;
    }
    if let Some(id) = frame_stream_id(f) {
        assert(s1.rx_window(id) == s0.rx_window(id));
        assert(s1.rx_trace(id) == rx_trace_after(s0, f, r, id) + stop_ins(s0, s1, f, id));
        assert(rx_trace_after(s0, f, r, id) + stop_ins(s0, s1, f, id) =~= rx_trace_after(s0, f, r, id));
        if frame_recv_in(f) is Some && !s0.is_removed(id) {
            lemma_ins_load(id, s0.rx_window(id), s0.rx_trace(id), f);
        } else {
            assert(n =~= Seq::<SpecStreamEvent>::empty());
        }
    } else {
        assert(n =~= Seq::<SpecStreamEvent>::empty());
    }
}

/// Nothing appended weighs nothing.
pub proof fn lemma_ev_load_none(e: Seq<StreamEvent>)
    ensures
        h3s_events_load(ev_pushed(e, e)) == 0,
        ev_appended(e, e),
{
    assert(ev_pushed(e, e) =~= Seq::<SpecStreamEvent>::empty());
    assert(event_views(e) + ev_pushed(e, e) =~= event_views(e));
}

/// STREAM or RESET_STREAM `f` to `rs`, with its cost (`c_feed`): `on_data` and `deliver`'s, or `on_reset`'s, charged
/// up through `Streams::on_frame` and `Connection::on_datagram` (9b2 Task 10d item 4).
fn feed_recv(rs: &mut RecvStream, f: &Frame, room: u64, ev: &mut Vec<StreamEvent>) -> (r: (Result<u64, u64>, Ghost<nat>))
    requires
        old(rs).wf(),
        frame_wf(f@),
        frame_recv_in(f@) is Some,
    ensures
        final(rs).stop_code() == old(rs).stop_code(),
        f@ is Stream && final(rs).rfc().state is Recv ==> final(rs).pending_credit_spec() == old(rs).pending_credit_spec(),
        !(f@ is Stream) && spent_ok(*old(rs)) ==> spent_ok(*final(rs)),
        fed(*old(rs), *final(rs), f@, room, old(ev)@, final(ev)@, r.0),
        r.1@ <= c_feed(f@),
        // Rule 5: `on_data`'s errors, or `on_reset`'s, a RESET_STREAM judged as a FIN at its Final Size (RFC 9000 §4.5).
        r.0 matches Err(c) ==> recv_allowed_err(
            old(rs).window_spec(),
            old(rs).trace(),
            frame_end(f@),
            0,
            frame_final(f@),
            room as nat,
            c,
        ),
{
    proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
    proof {
        reveal(recv_allowed_err);
    }
    let ghost r0 = *rs;
    let ghost mut work: nat = 0;
    match f {
        Frame::Stream { .. } => {
            let (r, Ghost(c)) = feed_stream(rs, f, room, ev);
            proof {
                work = work + c;
            }
            (r, Ghost(work))
        },
        Frame::ResetStream { error_code, final_size, .. } => {
            let (r, Ghost(c)) = rs.on_reset(*error_code, *final_size, room, ev);
            proof {
                assert(r0.trace() + frame_recv_ins(f@) =~= r0.trace().push(frame_recv_in(f@)->0));
                work = work + c;
            }
            (r, Ghost(work))
        },
        _ => (Ok(0), Ghost(work)),
    }
}

/// `feed_recv` for STREAM: `on_data`, then `deliver` of at most the frame's bytes (D12).
#[verifier::spinoff_prover]
fn feed_stream(rs: &mut RecvStream, f: &Frame, room: u64, ev: &mut Vec<StreamEvent>) -> (r: (Result<u64, u64>, Ghost<nat>))
    requires
        old(rs).wf(),
        frame_wf(f@),
        f@ is Stream,
    ensures
        final(rs).stop_code() == old(rs).stop_code(),
        f@ is Stream && final(rs).rfc().state is Recv ==> final(rs).pending_credit_spec() == old(rs).pending_credit_spec(),
        fed(*old(rs), *final(rs), f@, room, old(ev)@, final(ev)@, r.0),
        r.1@ <= c_feed(f@),
        r.0 matches Err(c) ==> match f@ {
            SpecFrame::Stream { offset, data, fin, .. } => recv_allowed_err(
                old(rs).window_spec(),
                old(rs).trace(),
                offset as nat,
                data.len(),
                fin,
                room as nat,
                c,
            ),
            _ => true,
        },
{
    proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
    let ghost r0 = *rs;
    let ghost mut work: nat = 0;
    proof {
        r0.lemma_wf();
    }
    match f {
        Frame::Stream { offset, data, fin, .. } => {
            let (r, Ghost(c1)) = rs.on_data(*offset, data.as_slice(), *fin, room);
            proof {
                work = work + c1;
            }
            if r.is_ok() {
                let ghost r1 = *rs;
                let (_, Ghost(c2)) = rs.deliver(data.len() as u64, ev);
                proof {
                    work = work + c2;
                }
                proof {
                    lemma_feed_deliver(r0, r1, f@);
                }
            }
            (r, Ghost(work))
        },
        _ => (Ok(0), Ghost(work)),
    }
}

/// `feed_stream`'s delivery after `on_data` (split from it for the rlimit): the frame's two inputs, and a delivery
/// counts no byte.
#[verifier::spinoff_prover]
proof fn lemma_feed_deliver(r0: RecvStream, r1: RecvStream, f: SpecFrame)
    requires
        r1.wf(),
        f is Stream,
        r1.id_spec() == r0.id_spec(),
        r1.window_spec() == r0.window_spec(),
    ensures
        ({
            let d = SpecRecvIn::Deliver { max: f->Stream_data.len() };
            &&& r0.trace() + frame_recv_ins(f) == r0.trace().push(frame_recv_in(f)->0).push(d)
            &&& counted(rfc_recv(r0.id_spec(), r0.window_spec(), r1.trace().push(d))) == counted(r1.rfc())
            &&& rfc_recv(r0.id_spec(), r0.window_spec(), r1.trace().push(d)).state is Recv ==> r1.rfc().state is Recv
        }),
        r1.rfc().events == r1.emitted(),
{
    let i = frame_recv_in(f)->0;
    let d = SpecRecvIn::Deliver { max: f->Stream_data.len() };
    r1.lemma_wf();
    lemma_recv_push(r0.id_spec(), r0.window_spec(), r1.trace(), d);
    lemma_deliver_fields(r0.id_spec(), r1.rfc(), f->Stream_data.len());
    assert(r0.trace() + frame_recv_ins(f) =~= r0.trace().push(i).push(d));
}

/// `deliver_at_head`'s step on the entry it took out: at most `budget` bytes delivered, the entry
/// queued again while bytes or the FIN are left. Returns the credit retired, the cost, and whether
/// it stays queued (split for the rlimit).
#[verifier::spinoff_prover]
fn deliver_entry(e: &mut Entry, budget: u64, ev: &mut Vec<StreamEvent>) -> (r: (u64, Ghost<nat>, bool))
    requires
        old(e).recv is Some,
        old(e).recv->0.wf(),
        budget >= 1,
    ensures
        rx_claims_kept(old(e).recv->0, final(e).recv->0),
        final(e).id == old(e).id,
        final(e).released == old(e).released,
        final(e).send == old(e).send,
        final(e).recv is Some,
        ({
            let r0 = old(e).recv->0;
            let r1 = final(e).recv->0;
            &&& spent_ok(r0) ==> spent_ok(r1)
            &&& entry_lags_of(r0) ==> entry_lags_of(r1)
            &&& r1.wf()
            &&& r1.id_spec() == r0.id_spec()
            &&& r1.window_spec() == r0.window_spec()
            &&& r1.trace() == r0.trace().push(SpecRecvIn::Deliver { max: budget as nat })
            // QS-4: the events delivered are the part's new history.
            &&& event_views(final(ev)@) == event_views(old(ev)@) + r1.rfc().events.skip(r0.rfc().events.len() as int)
            &&& r0.rfc().events.is_prefix_of(r1.rfc().events)
            &&& counted(r1.rfc()) == counted(r0.rfc())
            &&& credited(r0.rfc()) + r.0 == credited(r1.rfc())
            // EVCAP-R4: the delivery leaves the part gated or with nothing to deliver, its weight not raised.
            &&& rx_wt(r1.rfc()) <= rx_wt(r0.rfc())
            &&& r1.rfc().taken == r0.rfc().taken
            &&& r1.rfc().stop_ev == r0.rfc().stop_ev
            &&& rx_part_kept(r0.rfc(), r1.rfc())
            &&& rx_judges_same(r0.rfc(), r1.rfc())
        }),
        !r.2,
        r.2 == eready(*final(e)),
        final(e).queued == r.2,
        // QS-G (G9): the events queued weigh at most the budget plus one.
        h3s_events_load(ev_pushed(old(ev)@, final(ev)@)) <= budget as nat + 1,
        r.1@ <= c_rd() * (budget + budget as nat / (PAGE as nat) + 2) + 1,
{
    proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
    let mut rs = match e.recv.take() {
        Some(rs) => rs,
        None => RecvStream::new(0, 0),  // unreachable: required Some
    };
    let ghost rs0 = rs;
    let t0 = rs.credited_exec();
    let (_, c) = rs.deliver(budget, ev);
    proof {
        let x = rs0.id_spec();
        let w = rs0.window_spec();
        let d = SpecRecvIn::Deliver { max: budget as nat };
        rs0.lemma_wf();
        lemma_counted_monotone(x, w, rs0.trace(), d);
        lemma_credited_push(x, w, rs0.trace(), d);
        lemma_recv_push(x, w, rs0.trace(), d);
        lemma_deliver_fields(x, rs0.rfc(), budget as nat);
        lemma_recv_inv(x, w, rs0.trace());
        lemma_deliver_wt(x, rs0.rfc(), budget as nat);
        assert(rs0.trace().push(d) =~= rs0.trace() + seq![d]);
        lemma_ins_keep(x, w, rs0.trace(), seq![d]);
        // QS-G (G9).
        lemma_deliver_load(x, w, rs0.trace(), budget as nat);
        RecvStream::lemma_deliver_lags(rs0, rs, budget as nat);
        let ev0 = old(ev)@;
        assert(event_views(ev0).len() == ev0.len());
        assert(ev_pushed(ev0, ev@) =~= rs.rfc().events.skip(rs0.rfc().events.len() as int));
    }
    let t1 = rs.credited_exec();
    let ready = rs.has_ready();
    e.recv = Some(rs);
    e.queued = ready;
    (t1 - t0, c, ready)
}

/// `lagging`, of a part.
pub(super) open spec fn entry_lags_of(r: RecvStream) -> bool {
    lagging(r.rfc())
}

/// What `spent` needs of a frame fed to a part: `spent_ok` kept, and `lagging`'s step.
#[verifier::spinoff_prover]
proof fn lemma_feed_spent(r0: RecvStream, r2: RecvStream, f: SpecFrame)
    requires
        r0.wf(),
        r2.wf(),
        r2.id_spec() == r0.id_spec(),
        r2.window_spec() == r0.window_spec(),
        r2.stop_code() == r0.stop_code(),
        f is Stream && r2.rfc().state is Recv ==> r2.pending_credit_spec() == r0.pending_credit_spec(),
        frame_recv_in(f) is Some,
        r2.trace() == if f is Stream {
            r0.trace().push(frame_recv_in(f)->0).push(frame_recv_ins(f)[1])
        } else {
            r0.trace().push(frame_recv_in(f)->0)
        },
    ensures
        f is Stream && spent_ok(r0) ==> spent_ok(r2),
        lagging(r2.rfc()) || credited(r2.rfc()) > credited(r0.rfc()) || !lagging(r0.rfc()) && counted(r2.rfc()) == counted(r0.rfc()),
{
    match f {
        SpecFrame::Stream { offset, data, fin, .. } => {
            if spent_ok(r0) {
                RecvStream::lemma_spent_fed(r0, r2, offset as nat, data, fin);
            }
            RecvStream::lemma_fed_lags(r0, r2, offset as nat, data, fin);
        },
        SpecFrame::ResetStream { error_code, final_size, .. } => {
            RecvStream::lemma_reset_lags(r0, r2, error_code, final_size as nat);
        },
        _ => {},
    }
}

/// `apply_recv`'s step on the entry it took out: the frame to its receiving part, then the queue
/// flag (D13: an entry with bytes or the FIN left undelivered is queued). Returns the frame's
/// result, the credit the part retired, and whether the entry was newly queued (split for the
/// rlimit).
#[verifier::spinoff_prover]
fn feed_entry(e: &mut Entry, f: &Frame, room: u64, ev: &mut Vec<StreamEvent>) -> (r: (
    Result<u64, u64>,
    u64,
    bool,
    Ghost<nat>,
))
    requires
        old(e).recv is Some,
        old(e).recv->0.wf(),
        frame_wf(f@),
        frame_recv_in(f@) is Some,
        eready(*old(e)) ==> old(e).queued,
    ensures
        final(e).id == old(e).id,
        final(e).released == old(e).released,
        final(e).send == old(e).send,
        final(e).recv is Some,
        fed(old(e).recv->0, final(e).recv->0, f@, room, old(ev)@, final(ev)@, r.0),
        credited(old(e).recv->0.rfc()) + r.1 == credited(final(e).recv->0.rfc()),
        r.0 matches Ok(n) ==> counted(old(e).recv->0.rfc()) + n == counted(final(e).recv->0.rfc()),
        spent_ok(old(e).recv->0) ==> spent_ok(final(e).recv->0),
        r.0 is Ok ==> entry_lags_of(final(e).recv->0) || r.1 > 0 || !entry_lags_of(old(e).recv->0) && counted(final(e).recv->0.rfc())
            == counted(old(e).recv->0.rfc()),
        r.2 == (eready(*final(e)) && !old(e).queued),
        final(e).queued == (old(e).queued || r.2),
        r.0 is Err ==> *final(e) == *old(e),
        r.3@ <= c_feed(f@),
        // A STREAM frame's errors are RFC 9000's (`on_data`); a RESET_STREAM's are `on_reset`'s.
        r.0 matches Err(c) ==> match f@ {
            SpecFrame::Stream { offset, data, fin, .. } => recv_allowed_err(
                old(e).recv->0.window_spec(),
                old(e).recv->0.trace(),
                offset as nat,
                data.len(),
                fin,
                room as nat,
                c,
            ),
            _ => true,
        },
{
    proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
    let mut rs = match e.recv.take() {
        Some(rs) => rs,
        None => RecvStream::new(0, 0),  // unreachable: required Some
    };
    let ghost rs0 = rs;
    let t0 = rs.credited_exec();
    let (res, Ghost(c)) = match f {
        Frame::Stream { .. } => feed_stream(&mut rs, f, room, ev),
        _ => feed_recv(&mut rs, f, room, ev),
    };
    proof {
        let id = rs0.id_spec();
        let w = rs0.window_spec();
        let i = frame_recv_in(f@)->0;
        let t2 = rs0.trace().push(i);
        if res is Ok {
            lemma_counted_monotone(id, w, rs0.trace(), i);
            lemma_credited_push(id, w, rs0.trace(), i);
            if f@ is Stream {
                lemma_counted_monotone(id, w, t2, frame_recv_ins(f@)[1]);
                lemma_credited_push(id, w, t2, frame_recv_ins(f@)[1]);
                assert(rs.trace() =~= t2.push(frame_recv_ins(f@)[1]));
            } else {
                assert(rs.trace() =~= t2);
            }
            lemma_feed_spent(rs0, rs, f@);
        }
    }
    let t1 = rs.credited_exec();
    let ready = rs.has_ready();
    e.recv = Some(rs);
    let enq = ready && !e.queued;
    if enq {
        e.queued = true;
    }
    (res, t1 - t0, enq, Ghost(c))
}

/// `apply_recv`'s bookkeeping after its stream took `n` more bytes of connection credit.
proof fn lemma_recv_ok(s0: Streams, i: int, ne: Entry, n: u64)
    requires
        s0.wf(),
        0 <= i < s0.entries@.len(),
        ne.id == s0.entries@[i].id,
        ne.released == s0.entries@[i].released,
        ne.send == s0.entries@[i].send,
        ne.recv is Some,
        s0.entries@[i].recv is Some,
        spent_ok(ne.recv->0),
        ne.recv->0.wf(),
        ne.recv->0.id_spec() == s0.entries@[i].recv->0.id_spec(),
        ne.recv->0.window_spec() == s0.entries@[i].recv->0.window_spec(),
        counted(ne.recv->0.rfc()) - counted(s0.entries@[i].recv->0.rfc()) == n,
        n <= s0.conn_room(),
    ensures
        ({
            let t = s0.entries@.update(i, ne);
            let r = ne.recv->0;
            let rtr = s0.rtr@.insert(ne.id, r.trace());
            &&& entries_ok(t, s0.ids, s0.rx_bidi, s0.rx_uni, rtr, s0.removed@, s0.resets@)
            &&& records_ok(t, s0.ids, s0.rx_bidi, s0.rx_uni, rtr, s0.removed@, s0.resets@)
            &&& wf_fins(t, s0.resets@, s0.removed@, s0.fins@)
            &&& wf_rel(t, s0.removed@, s0.released@)
            &&& s0.conn_counted + n == s0.gone@ + sum(t, 0)
            &&& wf_credit(rtr, (s0.conn_counted + n) as nat)
            &&& sum(t, 1) == sum(s0.entries@, 1) - val(s0.entries@[i], 1) + val(ne, 1)
            &&& sum(t, 1) <= sum(t, 0)
            &&& sum(t, 4) == sum(s0.entries@, 4)
            &&& sum(t, 6) == sum(s0.entries@, 6)
            &&& sum(t, 8) == sum(s0.entries@, 8)
            &&& sum(t, 9) == sum(s0.entries@, 9)
        }),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let a = s0.entries@;
    let t = a.update(i, ne);
    assert(entry_ok(a[i], s0.rx_bidi, s0.rx_uni));
    assert(!s0.removed@.contains(ne.id));
    lemma_sum_update(a, i, ne, 0);
    lemma_sum_update(a, i, ne, 1);
    lemma_sum_update(a, i, ne, 4);
    lemma_sum_update(a, i, ne, 6);
    lemma_sum_update(a, i, ne, 8);
    lemma_rel_flag(a, i, s0.removed@, s0.released@);
    lemma_rel_update(a, i, ne, s0.removed@, s0.released@, s0.released@);
    lemma_sum_update(a, i, ne, 9);
    lemma_update(s0, i, ne, s0.rtr@.insert(ne.id, ne.recv->0.trace()), s0.resets@);
    lemma_wf_credit_step(s0.rtr@, ne.id, a[i].recv->0, ne.recv->0, s0.conn_counted as nat, (s0.conn_counted + n) as nat);
    assert forall|k: int| 0 <= k < t.len() implies terms_ok(#[trigger] t[k]) by {
        lemma_terms(t[k], s0.rx_bidi, s0.rx_uni);
    }
    lemma_sum_bounds(t);
}

/// `a` and `b` agree on everything `frame_post` reads.
spec fn equiv(a: Streams, b: Streams) -> bool {
    &&& a.rx_bidi == b.rx_bidi
    &&& a.rx_uni == b.rx_uni
    &&& forall|j: u64| #[trigger] a.rx_trace(j) == b.rx_trace(j)
    &&& a.removed == b.removed
    &&& a.resets == b.resets
    &&& forall|bb: bool| #[trigger] a.peer_closed(bb) == b.peer_closed(bb)
    &&& a.conn_recv == b.conn_recv
    &&& a.conn_counted == b.conn_counted
    &&& a.grants == b.grants
    &&& ends_up(a, b)
}

proof fn lemma_post_refl(s: Streams, f: SpecFrame, ev: Seq<SpecStreamEvent>, r: Result<(), u64>)
    requires
        r is Err,
    ensures
        post_rest(s, s, f, ev, ev, r),
{
    assert forall|j: u64| #[trigger] s.rx_trace(j) == rx_trace_after(s, f, r, j) + stop_ins(s, s, f, j) by {
        assert(s.rx_trace(j) + Seq::<SpecRecvIn>::empty() =~= s.rx_trace(j));
    }
}

/// `post_rest` from a state equivalent to the starting one.
#[verifier::spinoff_prover]
proof fn lemma_post_before(
    s0: Streams,
    s1: Streams,
    s2: Streams,
    f: SpecFrame,
    ev0: Seq<SpecStreamEvent>,
    ev1: Seq<SpecStreamEvent>,
    r: Result<(), u64>,
)
    requires
        equiv(s0, s1),
        parts_kept(s0, s1),
        f matches SpecFrame::StopSending { stream_id, .. } ==> stream_id % 4 == 0 && !s0.ids.peer_created_spec(stream_id)
            ==> (s1.tx_part(stream_id) matches Some(p) && p.state() is Ready),
        forall|j: u64| #[trigger] s1.tx_out(j) == s0.tx_out(j),
        post_rest(s1, s2, f, ev0, ev1, r),
    ensures
        post_rest(s0, s2, f, ev0, ev1, r),
        rx_outcome(s1, f) == rx_outcome(s0, f),
{
    assert forall|j: u64| !#[trigger] s2.let_go(j) implies s2.tx_out(j) == s0.tx_out(j) by {
        assert(s1.send_reset(j) == s0.send_reset(j));
        assert(s1.tx_out(j) == s0.tx_out(j));
    }
    assert(ends_up(s0, s2)) by {
        assert forall|j: u64| #[trigger] s0.send_reset(j) implies s2.send_reset(j) by {
            assert(s1.send_reset(j));
        }
        assert forall|j: u64| #[trigger] s0.ends_spec().contains_key(j) implies s2.ends_spec().contains_key(j) && s0.ends_spec()[j] <= s2.ends_spec()[j] by {
            assert(s1.ends_spec().contains_key(j));
        }
    }
    if let SpecFrame::StopSending { stream_id, .. } = f {
        if s0.tx_part(stream_id) is Some {
            assert(s1.tx_part(stream_id) == s0.tx_part(stream_id));
        }
    }
    assert forall|j: u64| #[trigger] s0.reset_code(j) is Some implies s2.reset_code(j)
        == s0.reset_code(j) by {
        assert(s1.reset_rec(j) == s0.reset_rec(j));
    }
    assert(frame_events(s1, s2, f) == frame_events(s0, s2, f));
    assert forall|j: u64| #[trigger] s2.rx_trace(j) == rx_trace_after(s0, f, r, j) + stop_ins(s0, s2, f, j) by {
        assert(s2.rx_trace(j) == rx_trace_after(s1, f, r, j) + stop_ins(s1, s2, f, j));
        assert(s1.send_reset(j) == s0.send_reset(j));
    }
    assert forall|j: u64| #[trigger] s0.is_removed(j) implies s2.is_removed(j) by {
        assert(s1.is_removed(j));
    }
    assert forall|j: u64| #[trigger] s2.is_removed(j) && !s0.is_removed(j) implies frame_stream_id(
        f,
    ) == Some(j) by {
        assert(!s1.is_removed(j));
    }
    assert forall|j: u64| #[trigger] s0.send_reset(j) implies s2.send_reset(j) by {
        assert(s1.send_reset(j));
    }
    assert forall|j: u64| #[trigger] s2.send_reset(j) && !s0.send_reset(j) implies f
        is StopSending && frame_stream_id(f) == Some(j) by {
        assert(!s1.send_reset(j));
    }
    assert forall|bb: bool| #[trigger]
        s2.peer_closed(bb) == s0.peer_closed(bb) || (s2.peer_closed(bb) == s0.peer_closed(bb) + 1
            && (frame_stream_id(f) matches Some(id) && (id % 4 == 0) == bb && (id % 4 == 0 || id
            % 4 == 2) && s2.is_removed(id) && !s0.is_removed(id))) by {
        assert(s1.peer_closed(bb) == s0.peer_closed(bb));
        if let Some(id) = frame_stream_id(f) {
            assert(s1.is_removed(id) == s0.is_removed(id));
        }
    }
}

/// `post_rest` to a state equivalent to the final one.
proof fn lemma_post_after(
    s0: Streams,
    s1: Streams,
    s2: Streams,
    f: SpecFrame,
    ev0: Seq<SpecStreamEvent>,
    ev1: Seq<SpecStreamEvent>,
    r: Result<(), u64>,
)
    requires
        equiv(s1, s2),
        forall|j: u64| #[trigger] s2.tx_out(j) == s1.tx_out(j),
        post_rest(s0, s1, f, ev0, ev1, r),
    ensures
        post_rest(s0, s2, f, ev0, ev1, r),
{
    assert forall|j: u64| #[trigger] s2.reset_rec(j) == s1.reset_rec(j) by {}
    assert forall|j: u64| #[trigger] s2.reset_ours(j) implies s0.reset_ours(j) by {
        assert(s1.reset_ours(j));
    }
    assert(codes_kept(s0, s2) && stops_from(s0, s2, iset![f])) by {
        assert(codes_kept(s0, s1) && stops_from(s0, s1, iset![f]));
    }
    assert forall|j: u64| !#[trigger] s2.let_go(j) implies s2.tx_out(j) == s0.tx_out(j) by {
        assert(s1.send_reset(j) == s2.send_reset(j));
        assert(s2.tx_out(j) == s1.tx_out(j));
    }
    assert(frame_events(s0, s1, f) == frame_events(s0, s2, f));
    assert forall|j: u64| #[trigger] s2.rx_trace(j) == rx_trace_after(s0, f, r, j) + stop_ins(s0, s2, f, j) by {
        assert(s1.rx_trace(j) == rx_trace_after(s0, f, r, j) + stop_ins(s0, s1, f, j));
        assert(s1.send_reset(j) == s2.send_reset(j));
    }
    assert forall|j: u64| #[trigger] s0.is_removed(j) implies s2.is_removed(j) by {
        assert(s1.is_removed(j));
    }
    assert forall|j: u64| #[trigger] s2.is_removed(j) && !s0.is_removed(j) implies frame_stream_id(
        f,
    ) == Some(j) by {
        assert(s1.is_removed(j));
    }
    assert forall|j: u64| #[trigger] s0.send_reset(j) implies s2.send_reset(j) by {
        assert(s1.send_reset(j));
    }
    assert forall|j: u64| #[trigger] s2.send_reset(j) && !s0.send_reset(j) implies f
        is StopSending && frame_stream_id(f) == Some(j) by {
        assert(s1.send_reset(j));
    }
    assert forall|bb: bool| #[trigger]
        s2.peer_closed(bb) == s0.peer_closed(bb) || (s2.peer_closed(bb) == s0.peer_closed(bb) + 1
            && (frame_stream_id(f) matches Some(id) && (id % 4 == 0) == bb && (id % 4 == 0 || id
            % 4 == 2) && s2.is_removed(id) && !s0.is_removed(id))) by {
        assert(s1.peer_closed(bb) == s2.peer_closed(bb));
        if let Some(id) = frame_stream_id(f) {
            assert(s1.is_removed(id) == s2.is_removed(id));
        }
    }
}

/// `post_rest` across `gc` of the frame's stream.
proof fn lemma_post_gc(
    s0: Streams,
    s1: Streams,
    s2: Streams,
    f: SpecFrame,
    id: u64,
    ev0: Seq<SpecStreamEvent>,
    ev1: Seq<SpecStreamEvent>,
    r: Result<(), u64>,
)
    requires
        post_rest(s0, s1, f, ev0, ev1, r),
        forall|j: u64| #[trigger] s1.is_removed(j) == s0.is_removed(j),
        forall|b: bool| #[trigger] s1.peer_closed(b) == s0.peer_closed(b),
        frame_stream_id(f) == Some(id),
        s2.same_traces(s1),
        s2.resets == s1.resets,
        s2.grants == s1.grants,
        ends_up(s1, s2),
        forall|j: u64| #[trigger]
            s2.is_removed(j) == (s1.is_removed(j) || (j == id && s2.is_removed(id))),
        s2.is_removed(id) ==> !s1.is_removed(id) && (id % 4 == 0 || id % 4 == 2),
        forall|b: bool| #[trigger]
            s2.peer_closed(b) == s1.peer_closed(b) || (s2.peer_closed(b) == s1.peer_closed(b) + 1
                && (id % 4 == 0) == b && s2.is_removed(id)),
        tx_kept_but(s1, s2, None),
    ensures
        post_rest(s0, s2, f, ev0, ev1, r),
{
    assert forall|j: u64| #[trigger] s2.reset_rec(j) == s1.reset_rec(j) by {}
    assert forall|j: u64| #[trigger] s2.reset_ours(j) implies s0.reset_ours(j) by {
        assert(s1.reset_ours(j));
    }
    assert(codes_kept(s0, s2) && stops_from(s0, s2, iset![f])) by {
        assert(codes_kept(s0, s1) && stops_from(s0, s1, iset![f]));
    }
    assert forall|j: u64| !#[trigger] s2.let_go(j) implies s2.tx_out(j) == s0.tx_out(j) by {
        assert(s1.send_reset(j) == s2.send_reset(j));
    }
    assert(frame_events(s0, s1, f) == frame_events(s0, s2, f));
    assert forall|j: u64| #[trigger] s2.rx_trace(j) == rx_trace_after(s0, f, r, j) + stop_ins(s0, s2, f, j) by {
        assert(s1.rx_trace(j) == rx_trace_after(s0, f, r, j) + stop_ins(s0, s1, f, j));
        assert(s1.send_reset(j) == s2.send_reset(j));
    }
    assert forall|j: u64| #[trigger] s0.is_removed(j) implies s2.is_removed(j) by {
        assert(s1.is_removed(j));
    }
    assert forall|j: u64| #[trigger] s0.send_reset(j) implies s2.send_reset(j) by {
        assert(s1.send_reset(j));
    }
    assert forall|j: u64| #[trigger] s2.send_reset(j) && !s0.send_reset(j) implies f
        is StopSending && frame_stream_id(f) == Some(j) by {
        assert(s1.send_reset(j));
    }
    assert forall|bb: bool| #[trigger]
        s2.peer_closed(bb) == s0.peer_closed(bb) || (s2.peer_closed(bb) == s0.peer_closed(bb) + 1
            && (frame_stream_id(f) matches Some(id) && (id % 4 == 0) == bb && (id % 4 == 0 || id
            % 4 == 2) && s2.is_removed(id) && !s0.is_removed(id))) by {
        assert(s1.peer_closed(bb) == s0.peer_closed(bb));
        assert(s1.is_removed(id) == s0.is_removed(id));
    }
}

/// Only the stream IDs changed, keeping every count of streams opened and closed.
proof fn lemma_ids_frame(s0: Streams, s1: Streams)
    requires
        s0.wf(),
        s1.ids.wf(),
        forall|b: bool|
            {
                &&& #[trigger] s1.ids.peer_opened_spec(b) == s0.ids.peer_opened_spec(b)
                &&& s1.ids.peer_credit_spec(b).consumed_spec() == s0.ids.peer_credit_spec(
                    b,
                ).consumed_spec()
                &&& s1.ids.peer_credit_spec(b).window_spec() == s0.ids.peer_credit_spec(
                    b,
                ).window_spec()
            },
        s1.ids.local_uni_spec().used_spec() == s0.ids.local_uni_spec().used_spec(),
        s1 == (Streams { ids: s1.ids, grants: s1.grants, marks: s1.marks, ..s0 }),
        wf_grants(s1.entries@, s1.ids, s1.conn_send, s1.tx_bidi, s1.tx_uni, s1.grants@, s1.ends@),
        s0.marks@.got.subset_of(s1.marks@.got),
        wf_told(s1.entries@, s1.ids, s1.conn_recv, s1.marks@),
    ensures
        s1.wf(),
{
    lemma_over_up(s0.entries@, s1.entries@, s0.removed@, s0.ends@, s1.ends@, s0.marks@, s1.marks@);
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    s0.ids.lemma_wf();
    s1.ids.lemma_wf();
    assert(s1.ids.peer_opened_spec(true) == s0.ids.peer_opened_spec(true));
    assert(s1.ids.peer_opened_spec(false) == s0.ids.peer_opened_spec(false));
    assert(s1.ids.peer_credit_spec(true).window_spec() == s0.ids.peer_credit_spec(
        true,
    ).window_spec());
    assert(s1.ids.peer_credit_spec(false).window_spec() == s0.ids.peer_credit_spec(
        false,
    ).window_spec());
    assert(s1.ids.peer_credit_spec(true).consumed_spec() == s0.ids.peer_credit_spec(
        true,
    ).consumed_spec());
    assert(s1.ids.peer_credit_spec(false).consumed_spec() == s0.ids.peer_credit_spec(
        false,
    ).consumed_spec());
    assert(forall|y: u64| #[trigger] s1.ids.peer_created_spec(y) == s0.ids.peer_created_spec(y));
    assert forall|y: u64| #[trigger] created(s1.ids, y) == created(s0.ids, y) by {}
    lemma_wrote_ids(s0.ids, s1.ids, s0.fins@);
}

/// `poll_max_data` committed MAX_DATA (`s1` to `s2`, only `conn_recv` changed, its limit not lowered): the polling
/// state is still kept (split from `poll_max_data` for the rlimit).
proof fn lemma_max_data_kept(s0: Streams, s1: Streams, s2: Streams, n: int, out: Seq<Frame>)
    requires
        kept(s0, s1),
        sends_same(s0, s1),
        out_tx(s1, n, out),
        s1.conn_recv.advertised() <= s2.conn_recv.advertised(),
        s2.conn_recv.wf(),
        s1.conn_recv.limit_spec() <= s2.conn_recv.limit_spec(),
        s2.conn_recv.consumed_spec() == s1.conn_recv.consumed_spec(),
        s2.conn_recv.window_spec() == s1.conn_recv.window_spec(),
        s2.conn_recv.cap_spec() == s1.conn_recv.cap_spec(),
        s2 == (Streams { conn_recv: s2.conn_recv, marks: s2.marks, ..s1 }),
        marks_by(s1.marks@, s2.marks@, None),
        conn_told(s2.ids, s2.conn_recv, s2.marks@),
        s2.marks@.heard == s1.marks@.heard,
    ensures
        kept(s0, s2),
        sends_same(s0, s2),
        out_tx(s2, n, out),
{
    spent::lemma_spent_told(s1.entries@, s1.conn_recv, s2.conn_recv, s1.conn_counted);
    lemma_over_up(s1.entries@, s2.entries@, s1.removed@, s1.ends@, s2.ends@, s1.marks@, s2.marks@);
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    lemma_told_set(s1, s2, None);
    assert(forall|j: u64| #[trigger] s2.rx_spec(j) == s1.rx_spec(j));
}

/// `poll_max_streams` committed this direction's MAX_STREAMS (`s1` to `s2`, only `ids`
/// changed): the polling state is still kept (split from `poll_max_streams` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_max_streams_kept(
    s0: Streams,
    s1: Streams,
    s2: Streams,
    bidi: bool,
    n: int,
    out: Seq<Frame>,
)
    requires
        kept(s0, s1),
        sends_same(s0, s1),
        out_tx(s1, n, out),
        s2.ids.wf(),
        forall|b: bool| #[trigger] s2.ids.peer_opened_spec(b) == s1.ids.peer_opened_spec(b),
        s2.ids.peer_credit_spec(!bidi) == s1.ids.peer_credit_spec(!bidi),
        s2.ids.local_uni_spec() == s1.ids.local_uni_spec(),
        ({
            let c0 = s1.ids.peer_credit_spec(bidi);
            let c1 = s2.ids.peer_credit_spec(bidi);
            &&& c1.consumed_spec() == c0.consumed_spec()
            &&& c1.window_spec() == c0.window_spec()
        }),
        // QS-4b: MAX_STREAMS only raises the limit (RFC 9000 §4.6).
        s1.ids.pending_max_streams_spec(bidi) is Some,
        s2.ids.peer_limit_spec(bidi) == s1.ids.pending_max_streams_spec(bidi)->0,
        s2 == (Streams { ids: s2.ids, marks: s2.marks, ..s1 }),
        marks_by(s1.marks@, s2.marks@, None),
        conn_told(s2.ids, s2.conn_recv, s2.marks@),
        s2.marks@.heard == s1.marks@.heard,
    ensures
        kept(s0, s2),
        sends_same(s0, s2),
        out_tx(s2, n, out),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    assert forall|b: bool|
        {
            &&& #[trigger] s2.ids.peer_opened_spec(b) == s1.ids.peer_opened_spec(b)
            &&& s2.ids.peer_credit_spec(b).consumed_spec() == s1.ids.peer_credit_spec(
                b,
            ).consumed_spec()
            &&& s2.ids.peer_credit_spec(b).window_spec() == s1.ids.peer_credit_spec(
                b,
            ).window_spec()
        } by {
        if b != bidi {
            assert(b == !bidi);
        }
    }
    s1.ids.lemma_wf();
    s2.ids.lemma_wf();
    assert forall|b: bool| #[trigger] s0.ids.peer_limit_spec(b) <= s2.ids.peer_limit_spec(b) by {
        assert(s0.ids.peer_limit_spec(b) <= s1.ids.peer_limit_spec(b));
        if b != bidi {
            assert(b == !bidi);
        }
    }
    lemma_grants_same(s1, s2);
    lemma_ids_frame(s1, s2);
    assert(forall|j: u64| #[trigger] s2.rx_spec(j) == s1.rx_spec(j));
}

/// QS-4b: entry `i` replaced by `ne` (same id), the reset and FIN records only grown: `wf_fins` holds if `ne`'s FIN,
/// if written, was written before or is recorded.
proof fn lemma_fins_update(
    a: Seq<Entry>,
    i: int,
    ne: Entry,
    r0: Map<u64, (u64, bool)>,
    r1: Map<u64, (u64, bool)>,
    removed: Set<u64>,
    f0: TxHist,
    f1: TxHist,
)
    requires
        wf_fins(a, r0, removed, f0),
        0 <= i < a.len(),
        ne.id == a[i].id,
        forall|x: u64| #[trigger] r0.contains_key(x) ==> r1.contains_key(x),
        hist_grown(f0, f1, ne.id),
        wrote_ok(ne, f1),
        forall|k: int| 0 <= k < a.len() && k != i ==> (#[trigger] a[k]).id != ne.id,
        fin_of(ne) ==> fin_of(a[i]) || f1.fins.contains(ne.id),
    ensures
        wf_fins(a.update(i, ne), r1, removed, f1),
{
    reveal(wf_fins);
    let t = a.update(i, ne);
    assert forall|k: int| 0 <= k < t.len() implies wrote_ok(#[trigger] t[k], f1) by {
        if k != i {
            assert(t[k] == a[k]);
            assert(wrote_ok(a[k], f0));
        }
    }
    assert forall|k: int| 0 <= k < t.len() && fin_of(#[trigger] t[k]) implies f1.fins.contains(t[k].id) by {
        if k != i {
            assert(t[k] == a[k]);
            assert(f0.fins.contains(a[k].id));
        } else if fin_of(a[i]) {
            assert(f0.fins.contains(a[i].id));
        }
    }
    assert forall|x: u64| #[trigger] removed.contains(x) && x % 4 == 0 implies ended_rec(f1.fins, r1, x) by {
        assert(ended_rec(f0.fins, r0, x));
    }
    assert forall|x: u64| x % 4 == 3 && #[trigger] f1.wrote.contains_key(x) && !has_id(t, x) implies ended_rec(f1.fins, r1, x) by {
        assert(t[i].id == ne.id);
        assert(!has_id(a, x)) by {
            if has_id(a, x) {
                let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == x;
                assert(t[k].id == x);
            }
        }
        assert(ended_rec(f0.fins, r0, x));
    }
}

/// QS-4b: an entry inserted whose FIN, if written, is recorded, the history grown at most by its writes: `wf_fins` holds.
proof fn lemma_fins_insert(a: Seq<Entry>, r: int, e: Entry, resets: Map<u64, (u64, bool)>, removed: Set<u64>, f0: TxHist, f: TxHist)
    requires
        wf_fins(a, resets, removed, f0),
        f == f0 || (hist_grown(f0, f, e.id) && forall|k: int| 0 <= k < a.len() ==> (#[trigger] a[k]).id != e.id),
        0 <= r <= a.len(),
        fin_of(e) ==> f.fins.contains(e.id),
        wrote_ok(e, f),
    ensures
        wf_fins(a.insert(r, e), resets, removed, f),
{
    reveal(wf_fins);
    let t = a.insert(r, e);
    assert(t[r] == e);
    assert forall|k: int| 0 <= k < a.len() implies wrote_ok(#[trigger] a[k], f) && (fin_of(a[k]) ==> f.fins.contains(a[k].id)) by {
        assert(wrote_ok(a[k], f0));
        if fin_of(a[k]) {
            assert(f0.fins.contains(a[k].id));
        }
    }
    assert forall|x: u64| #[trigger] removed.contains(x) && x % 4 == 0 implies ended_rec(f.fins, resets, x) by {
        assert(ended_rec(f0.fins, resets, x));
    }
    assert forall|k: int| 0 <= k < t.len() implies wrote_ok(#[trigger] t[k], f) by {
        if k < r {
            assert(t[k] == a[k]);
        } else if k > r {
            assert(t[k] == a[k - 1]);
        }
    }
    assert forall|k: int| 0 <= k < t.len() && fin_of(#[trigger] t[k]) implies f.fins.contains(t[k].id) by {
        if k < r {
            assert(t[k] == a[k]);
        } else if k > r {
            assert(t[k] == a[k - 1]);
        }
    }
    assert forall|x: u64| x % 4 == 3 && #[trigger] f.wrote.contains_key(x) && !has_id(t, x) implies ended_rec(f.fins, resets, x) by {
        if has_id(a, x) {
            let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == x;
            let kk = if k < r { k } else { k + 1 };
            assert(t[kk] == a[k]);
        }
        assert(x != e.id);
        assert(f0.wrote.contains_key(x));
        assert(ended_rec(f0.fins, resets, x));
    }
}

/// QS-4b: entry `i` removed, its id joining `removed` (a peer stream's), only if its sending part ended through a recorded cause
/// (RFC 9000 §3.1: "Data Recvd" follows the FIN, "Reset Recvd" a reset).
proof fn lemma_fins_remove(a: Seq<Entry>, i: int, resets: Map<u64, (u64, bool)>, m0: Set<u64>, m1: Set<u64>, f: TxHist)
    requires
        wf_fins(a, resets, m0, f),
        0 <= i < a.len(),
        m1 == m0 || m1 == m0.insert(a[i].id),
        a[i].id % 4 == 0 || a[i].id % 4 == 3 ==> fin_of(a[i]) || resets.contains_key(a[i].id),
    ensures
        wf_fins(a.remove(i), resets, m1, f),
{
    reveal(wf_fins);
    let t = a.remove(i);
    assert forall|k: int| 0 <= k < t.len() implies wrote_ok(#[trigger] t[k], f) by {
        let kk = if k < i { k } else { k + 1 };
        assert(t[k] == a[kk]);
    }
    assert forall|k: int| 0 <= k < t.len() && fin_of(#[trigger] t[k]) implies f.fins.contains(t[k].id) by {
        let kk = if k < i { k } else { k + 1 };
        assert(t[k] == a[kk]);
    }
    assert forall|x: u64| #[trigger] m1.contains(x) && x % 4 == 0 implies ended_rec(f.fins, resets, x) by {
        if !m0.contains(x) {
            assert(x == a[i].id);
            if fin_of(a[i]) {
                assert(ended_rec(f.fins, resets, a[i].id));
            }
        }
    }
    assert forall|x: u64| x % 4 == 3 && #[trigger] f.wrote.contains_key(x) && !has_id(t, x) implies ended_rec(f.fins, resets, x) by {
        if has_id(a, x) {
            let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == x;
            if k != i {
                let kk = if k < i { k } else { k - 1 };
                assert(t[kk] == a[k]);
            } else if fin_of(a[i]) {
                assert(ended_rec(f.fins, resets, a[i].id));
            }
        }
    }
}

/// Entry `i` replaced by `ne`, with the same ID, the trace record following its receiving part
/// and the reset record its sending part: the entry invariants still hold.
#[verifier::spinoff_prover]
proof fn lemma_update(
    s0: Streams,
    i: int,
    ne: Entry,
    rtr: Map<u64, Seq<SpecRecvIn>>,
    resets: Map<u64, (u64, bool)>,
)
    requires
        s0.wf(),
        0 <= i < s0.entries@.len(),
        ne.id == s0.entries@[i].id,
        entry_ok(ne, s0.rx_bidi, s0.rx_uni),
        rtr == match ne.recv {
            Some(r) => s0.rtr@.insert(ne.id, r.trace()),
            None => s0.rtr@,
        },
        forall|y: u64|
            y != ne.id ==> #[trigger] resets.contains_key(y) == s0.resets@.contains_key(y)
            && resets[y] == s0.resets@[y],
        s0.resets@.contains_key(ne.id) ==> resets.contains_key(ne.id),
        ne.send matches Some(p) ==> (p.reset_spec() matches Some(c) ==> resets.contains_key(ne.id)
            && resets[ne.id].0 == c.0) && (resets.contains_key(ne.id) ==> p.reset_spec() is Some),
        ne.recv matches Some(r) ==> s0.removed@.contains(ne.id) ==> removed_ok(r.rfc()),
    ensures
        // QS-4b: if a FIN written was written before, or the sending part is reset, and it wrote nothing new.
        (fin_of(ne) ==> fin_of(s0.entries@[i])) && wrote_kept(s0.entries@[i], ne)
            ==> wf_fins(
            s0.entries@.update(i, ne),
            resets,
            s0.removed@,
            s0.fins@,
        ),
        qkeep(s0.entries@[i], ne) ==> queue_ok(s0.entries@.update(i, ne), s0.q),
        entries_ok(
            s0.entries@.update(i, ne),
            s0.ids,
            s0.rx_bidi,
            s0.rx_uni,
            rtr,
            s0.removed@,
            resets,
        ),
        records_ok(
            s0.entries@.update(i, ne),
            s0.ids,
            s0.rx_bidi,
            s0.rx_uni,
            rtr,
            s0.removed@,
            resets,
        ),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let a = s0.entries@;
    let t = a.update(i, ne);
    let id = ne.id;
    if (fin_of(ne) ==> fin_of(a[i])) && wrote_kept(a[i], ne) {
        lemma_wrote_part(a, i, s0.resets@, s0.removed@, s0.fins@);
        lemma_fins_update(a, i, ne, s0.resets@, resets, s0.removed@, s0.fins@, s0.fins@);
    }
    assert(entry_ok(a[i], s0.rx_bidi, s0.rx_uni));
    assert(!s0.removed@.contains(id));
    if qkeep(a[i], ne) {
        lemma_queue_ok(a, s0.q);
        lemma_qinv_facts(a, s0.q@);
        assert(ids_distinct(a));
        if eready(ne) {
            assert(eready(a[i]) ==> a[i].queued);
        }
        if etd(ne) {
            assert(etd(a[i]) ==> a[i].queued);
        }
        if ne.queued {
            assert(a[i].recv is Some || etd(a[i]));
            assert(entry_ok(ne, s0.rx_bidi, s0.rx_uni));
        }
        lemma_qinv_set(a, i, ne, s0.q@, s0.q@);
        lemma_queue_ok(t, s0.q);
    }
    assert(s0.rtr@.contains_key(id) == (id % 4 == 0 || id % 4 == 2)) by {
        s0.ids.lemma_wf();
        assert(created(s0.ids, id));
    }
    assert forall|k: int| 0 <= k < t.len() && k != i implies (#[trigger] t[k]).id != id by {
        assert(t[k] == a[k]);
    }
    assert forall|j: int, k: int|
        0 <= j < t.len() && 0 <= k < t.len() && j != k implies (#[trigger] t[j]).id != (
        #[trigger] t[k]).id by {
        assert(a[j].id != a[k].id);
    }
    assert forall|k: int| 0 <= k < t.len() implies {
        &&& entry_ok(#[trigger] t[k], s0.rx_bidi, s0.rx_uni)
        &&& created(s0.ids, t[k].id)
        &&& !s0.removed@.contains(t[k].id)
        &&& (t[k].recv matches Some(r) ==> rtr.contains_key(t[k].id) && rtr[t[k].id] == r.trace())
        &&& (t[k].send matches Some(p) ==> (p.reset_spec() matches Some(c) ==> resets.contains_key(
            t[k].id,
        ) && resets[t[k].id].0 == c.0) && (resets.contains_key(t[k].id) ==> p.reset_spec() is Some))
    } by {
        assert(a[k].id == t[k].id);
        if k != i {
            assert(t[k] == a[k]);
            assert(t[k].id != id);
        }
    }
    assert forall|y: u64| #[trigger] rtr.contains_key(y) == s0.ids.peer_created_spec(y) by {
        assert(rtr.contains_key(y) == s0.rtr@.contains_key(y));
    }
    assert forall|y: u64| #[trigger] s0.removed@.contains(y) implies rtr.contains_key(y)
        && removed_ok(rfc_recv(y, if y % 4 == 0 { s0.rx_bidi } else { s0.rx_uni }, rtr[y])) by {
        assert(y != id);
    }
    assert forall|y: u64| #[trigger]
        rtr.contains_key(y) && !s0.removed@.contains(y) implies has_id(t, y) by {
        assert(s0.rtr@.contains_key(y));
        let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == y;
        assert(t[k].id == y);
    }
    assert forall|y: u64| #[trigger] resets.contains_key(y) implies created(s0.ids, y) by {
        if y == id {
            assert(created(s0.ids, a[i].id));
        }
    }
}

/// Inserting an entry keeps every existing sending part where `tx_part` finds it.
proof fn lemma_part_push(s0: Streams, s1: Streams, r: int, e: Entry)
    requires
        s0.wf(),
        s1.wf(),
        0 <= r <= s0.entries@.len(),
        s1.entries@ == s0.entries@.insert(r, e),
    ensures
        forall|j: u64| #[trigger] s0.tx_part(j) is Some ==> s1.tx_part(j) == s0.tx_part(j),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    lemma_ins_idx(s0.entries@, r, e);
    assert forall|j: u64| #[trigger] s0.tx_part(j) is Some implies s1.tx_part(j) == s0.tx_part(
        j,
    ) by {
        assert(has_id(s0.entries@, j));
        let k = choose|k: int| 0 <= k < s0.entries@.len() && (#[trigger] s0.entries@[k]).id == j;
        lemma_part_at(s0, k);
        let kk = if k < r { k } else { k + 1 };
        assert(s1.entries@[kk] == s0.entries@[k]);
        lemma_part_at(s1, kk);
    }
}

/// `lemma_gc`'s entries and records (split from it for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_gc_entries(s0: Streams, s1: Streams, i: int, e: Entry)
    requires
        s1.entries.wf(),
        s0.wf(),
        0 <= i < s0.entries@.len(),
        e == s0.entries@[i],
        !e.queued,
        e.recv matches Some(r) ==> terminal(r.rfc().state) && recv_queued(r.rfc()).len() == 0 && !r.rfc().stop_ev,
        s1.entries@ == s0.entries@.remove(i),
        s1.q == s0.q,
        s1.conn_recv == s0.conn_recv,
        s1.conn_counted == s0.conn_counted,
        s1.conn_send == s0.conn_send,
        s1.rx_conn == s0.rx_conn,
        s1.rx_bidi == s0.rx_bidi,
        s1.rx_uni == s0.rx_uni,
        s1.tx_bidi == s0.tx_bidi,
        s1.tx_uni == s0.tx_uni,
        s1.tx_gone@ == s0.tx_gone@ + val(e, 8),
        s1.failed == s0.failed,
        s1.rtr == s0.rtr,
        s1.resets == s0.resets,
        s1.fins == s0.fins,
        s1.released == s0.released,
        s1.grants == s0.grants,
        s1.ends == s0.ends,
        // H34-R1: a peer stream is removed only once released.
        e.id % 4 != 3 ==> e.released,
        // QS-4b: `gc`'s condition: the sending part is terminal (RFC 9000 §3.1).
        e.send matches Some(p) ==> p.state() is DataRecvd || p.state() is ResetRecvd,
        e.id % 4 == 3 ==> s1.ids == s0.ids && s1.removed == s0.removed && s1.gone == s0.gone,
        e.id % 4 != 3 ==> {
            let b = e.id % 4 == 0;
            let c0 = s0.ids.peer_credit_spec(b);
            let c1 = s1.ids.peer_credit_spec(b);
            &&& s1.ids.wf()
            &&& forall|bb: bool| #[trigger]
                s1.ids.peer_opened_spec(bb) == s0.ids.peer_opened_spec(bb)
            &&& s1.ids.peer_credit_spec(!b) == s0.ids.peer_credit_spec(!b)
            &&& s1.ids.local_uni_spec() == s0.ids.local_uni_spec()
            &&& c1.consumed_spec() == c0.consumed_spec() + 1
            &&& c1.window_spec() == c0.window_spec()
            &&& s1.removed@ == s0.removed@.insert(e.id)
            &&& s1.gone@ == s0.gone@ + val(e, 0)
        },
    ensures
        wf_entries(s1.entries@, s1.ids, s1.rx_bidi, s1.rx_uni, s1.rtr@, s1.removed@, s1.resets@),
{
    reveal(wf_entries);
    assert(s0.ids.wf() && s1.ids.wf()) by {
        reveal(wf_limits);
    }
    s0.ids.lemma_wf();
    s1.ids.lemma_wf();
    let a = s0.entries@;
    let t = s1.entries@;
    let id = e.id;
    assert(entry_ok(e, s0.rx_bidi, s0.rx_uni));
    if let Some(r) = e.recv {
        r.lemma_wf();
        let w = if id % 4 == 0 {
            s0.rx_bidi
        } else {
            s0.rx_uni
        };
        assert(r.rfc() == rfc_recv(id, w, s0.rtr@[id]));
    }
    assert forall|k: int| 0 <= k < t.len() implies t[k] == a[if k < i { k } else { k + 1 }] by {}
    assert forall|y: u64| #[trigger] created(s1.ids, y) == created(s0.ids, y) by {}
    assert forall|k: int| 0 <= k < t.len() implies (#[trigger] t[k]).id != id by {
        let kk = if k < i { k } else { k + 1 };
        assert(t[k] == a[kk]);
    }
    assert forall|j: int, k: int|
        0 <= j < t.len() && 0 <= k < t.len() && j != k implies (#[trigger] t[j]).id != (
        #[trigger] t[k]).id by {
        let jj = if j < i { j } else { j + 1 };
        let kk = if k < i { k } else { k + 1 };
        assert(t[j] == a[jj] && t[k] == a[kk]);
    }
    assert forall|k: int| 0 <= k < t.len() implies {
        &&& entry_ok(#[trigger] t[k], s1.rx_bidi, s1.rx_uni)
        &&& created(s1.ids, t[k].id)
        &&& !s1.removed@.contains(t[k].id)
        &&& (t[k].recv matches Some(r) ==> s1.rtr@.contains_key(t[k].id) && s1.rtr@[t[k].id]
            == r.trace())
        &&& (t[k].send matches Some(p) ==> (p.reset_spec() matches Some(c)
            ==> s1.resets@.contains_key(t[k].id) && s1.resets@[t[k].id].0 == c.0) && (
        s1.resets@.contains_key(t[k].id) ==> p.reset_spec() is Some))
    } by {
        let kk = if k < i { k } else { k + 1 };
        assert(t[k] == a[kk]);
    }
    assert forall|y: u64| #[trigger] s1.rtr@.contains_key(y) == s1.ids.peer_created_spec(y) by {
        assert(s0.rtr@.contains_key(y) == s0.ids.peer_created_spec(y));
    }
    assert forall|y: u64| #[trigger] s1.removed@.contains(y) implies s1.rtr@.contains_key(y)
        && removed_ok(rfc_recv(y, if y % 4 == 0 { s1.rx_bidi } else { s1.rx_uni }, s1.rtr@[y]))
        by {
        if y != id {
            assert(s0.removed@.contains(y));
        }
    }
    assert forall|y: u64| #[trigger]
        s1.rtr@.contains_key(y) && !s1.removed@.contains(y) implies has_id(t, y) by {
        assert(y != id) by {
            if y == id {
                assert(id % 4 == 0 || id % 4 == 2);
            }
        }
        let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == y;
        assert(k != i);
        let kk = if k < i { k } else { k - 1 };
        assert(t[kk] == a[k]);
    }
    assert forall|y: u64| #[trigger] s1.resets@.contains_key(y) implies created(s1.ids, y) by {
        assert(created(s0.ids, y));
    }
}

/// `gc` removed entry `i`, whose sending part, if it has one, is over.
proof fn lemma_over_gc(s0: Streams, s1: Streams, i: int)
    requires
        s0.wf(),
        0 <= i < s0.entries@.len(),
        s1.ends == s0.ends,
        s1.marks == s0.marks,
        s0.entries@[i].send matches Some(p) ==> p.state() is DataRecvd || p.state() is ResetRecvd,
        s1.entries@ == s0.entries@.remove(i),
        s1.removed@ == s0.removed@.insert(s0.entries@[i].id) || s1.removed == s0.removed,
    ensures
        wf_over(s1.entries@, s1.removed@, s1.ends@, s1.marks@),
{
    let e = s0.entries@[i];
    reveal(wf_entries);
    assert(entry_ok(e, s0.rx_bidi, s0.rx_uni));
    if let Some(p) = e.send {
        lemma_told_ent(s0, i);
        assert(s0.ends@.contains_key(e.id) && s0.ends@[e.id] == p.sent_end_spec()) by {
            reveal(wf_grants);
        }
        lemma_over_removed(s0.entries@, i, s0.removed@, s0.ends@, s0.marks@, p);
    } else {
        reveal(wf_over);
        lemma_gone_one(s0.entries@, i, s0.ends@);
    }
}

/// `gc`'s removal preserves the invariant.
#[verifier::spinoff_prover]
proof fn lemma_gc(s0: Streams, s1: Streams, i: int, e: Entry)
    requires
        s1.entries.wf(),
        s0.wf(),
        0 <= i < s0.entries@.len(),
        e == s0.entries@[i],
        !e.queued,
        e.recv matches Some(r) ==> terminal(r.rfc().state) && recv_queued(r.rfc()).len() == 0 && !r.rfc().stop_ev,
        s1.entries@ == s0.entries@.remove(i),
        s1.q == s0.q,
        s1.conn_recv == s0.conn_recv,
        s1.conn_counted == s0.conn_counted,
        s1.conn_send == s0.conn_send,
        s1.rx_conn == s0.rx_conn,
        s1.rx_bidi == s0.rx_bidi,
        s1.rx_uni == s0.rx_uni,
        s1.tx_bidi == s0.tx_bidi,
        s1.tx_uni == s0.tx_uni,
        s1.tx_gone@ == s0.tx_gone@ + val(e, 8),
        s1.failed == s0.failed,
        s1.rtr == s0.rtr,
        s1.resets == s0.resets,
        s1.fins == s0.fins,
        s1.released == s0.released,
        s1.grants == s0.grants,
        s1.ends == s0.ends,
        s1.marks == s0.marks,
        ids_claims_kept(s0.ids, s1.ids),
        // H34-R1: a peer stream is removed only once released.
        e.id % 4 != 3 ==> e.released,
        // QS-4b: `gc`'s condition: the sending part is terminal (RFC 9000 §3.1).
        e.send matches Some(p) ==> p.state() is DataRecvd || p.state() is ResetRecvd,
        e.id % 4 == 3 ==> s1.ids == s0.ids && s1.removed == s0.removed && s1.gone == s0.gone,
        e.id % 4 != 3 ==> {
            let b = e.id % 4 == 0;
            let c0 = s0.ids.peer_credit_spec(b);
            let c1 = s1.ids.peer_credit_spec(b);
            &&& s1.ids.wf()
            &&& forall|bb: bool| #[trigger]
                s1.ids.peer_opened_spec(bb) == s0.ids.peer_opened_spec(bb)
            &&& s1.ids.peer_credit_spec(!b) == s0.ids.peer_credit_spec(!b)
            &&& s1.ids.local_uni_spec() == s0.ids.local_uni_spec()
            &&& c1.consumed_spec() == c0.consumed_spec() + 1
            &&& c1.window_spec() == c0.window_spec()
            &&& s1.removed@ == s0.removed@.insert(e.id)
            &&& s1.gone@ == s0.gone@ + val(e, 0)
        },
    ensures
        grants_kept(s0, s1),
        s1.wf(),
        s1.tx_held() <= s0.tx_held(),
        hist::tops_kept(s0, s1),
{
    assert(entry_ok(e, s0.rx_bidi, s0.rx_uni)) by {
        reveal(wf_entries);
    }
    spent::lemma_done_lags_not(e, s0.rx_bidi, s0.rx_uni);
    spent::lemma_spent_remove(s0.entries@, i, s0.conn_recv, s0.conn_counted);
    lemma_told_conn(s0);
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let a = s0.entries@;
    let t = s1.entries@;
    let id = e.id;
    s0.ids.lemma_wf();
    s1.ids.lemma_wf();
    lemma_queue_ok(a, s0.q);
    lemma_qinv_remove(a, i, s0.q@);
    lemma_queue_ok(t, s1.q);
    assert(entry_ok(e, s0.rx_bidi, s0.rx_uni));
    lemma_sum_remove(a, i, 0);
    lemma_sum_remove(a, i, 1);
    lemma_sum_remove(a, i, 4);
    lemma_sum_remove(a, i, 6);
    lemma_sum_remove(a, i, 8);
    lemma_sum_remove(a, i, 9);
    if let Some(r) = e.recv {
        r.lemma_wf();
        assert(val(e, 0) == val(e, 1));
        let w = if id % 4 == 0 {
            s0.rx_bidi
        } else {
            s0.rx_uni
        };
        assert(r.rfc() == rfc_recv(id, w, s0.rtr@[id]));
    }
    lemma_gc_entries(s0, s1, i, e);
    lemma_over_gc(s0, s1, i);
    if let Some(p) = e.send {
        p.lemma_wf();
    }
    lemma_wrote_ids(s0.ids, s1.ids, s0.fins@);
    lemma_fins_remove(a, i, s0.resets@, s0.removed@, s1.removed@, s0.fins@);
    lemma_rel_remove(a, i, s0.removed@, s1.removed@, s0.released@);
    lemma_tops_gone(s0, s1, i);
    lemma_grants_remove(s0, s1, i);
}

/// `open_one`'s step preserves the invariant.
#[verifier::spinoff_prover]
proof fn lemma_open_one(s0: Streams, s1: Streams, x: u64, r: int, e: Entry)
    requires
        s0.wf(),
        x % 4 == 0 || x % 4 == 2,
        x / 4 == s0.ids.peer_opened_spec(x % 4 == 0),
        s1.ids.wf(),
        s1.ids.peer_opened_spec(x % 4 == 0) == x / 4 + 1,
        s1.ids.peer_opened_spec(x % 4 != 0) == s0.ids.peer_opened_spec(x % 4 != 0),
        forall|b: bool| #[trigger] s1.ids.peer_credit_spec(b) == s0.ids.peer_credit_spec(b),
        s1.ids.local_uni_spec() == s0.ids.local_uni_spec(),
        e.id == x,
        e.recv matches Some(r) && r.wf() && r.id_spec() == x && r.window_spec() == s0.rx_window(x)
            && r.trace() == Seq::<SpecRecvIn>::empty(),
        e.recv matches Some(r) ==> spent_ok(r),
        (x % 4 == 0) == (e.send is Some),
        e.send matches Some(p) ==> p.wf() && p.max_spec() == tx_init(x, s0.tx_bidi, s0.tx_uni) && p.reset_spec() is None && p.sent_end_spec() == 0
            && p.held_spec() == 0 && p.td_nodes() == 0 && p.td_window() == 0 && !p.fin_written_spec()
            && p.all_written() == Seq::<u8>::empty(),
        0 <= r <= s0.entries@.len(),
        s1.entries@ == s0.entries@.insert(r, e),
        s1.entries.wf(),
        s1.rtr@ == s0.rtr@.insert(x, Seq::<SpecRecvIn>::empty()),
        s1.q == s0.q,
        !e.queued,
        !e.released,
        s1.released == s0.released,
        s1.grants == s0.grants,
        s1.marks == s0.marks,
        ent_unsaid(e),
        s1.ends@ == if e.send is Some { s0.ends@.insert(e.id, 0) } else { s0.ends@ },
        s1.conn_recv == s0.conn_recv,
        s1.conn_counted == s0.conn_counted,
        s1.conn_send == s0.conn_send,
        s1.rx_conn == s0.rx_conn,
        s1.rx_bidi == s0.rx_bidi,
        s1.rx_uni == s0.rx_uni,
        s1.tx_bidi == s0.tx_bidi,
        s1.tx_uni == s0.tx_uni,
        s1.tx_gone == s0.tx_gone,
        s1.failed == s0.failed,
        s1.removed == s0.removed,
        s1.resets == s0.resets,
        s1.fins == s0.fins,
        s1.gone == s0.gone,
    ensures
        s1.wf(),
        s1.same_rest(s0),
        s1.tx_held() == s0.tx_held(),
{
    spent::lemma_spent_insert(s0.entries@, r, e, s0.conn_recv, s0.conn_counted);
    lemma_rel_insert(s0.entries@, r, e, s0.removed@, s0.released@);
    lemma_told_conn(s0);
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let b = x % 4 == 0;
    let a = s0.entries@;
    let t = s1.entries@;
    s0.ids.lemma_wf();
    s1.ids.lemma_wf();
    let rs = e.recv->0;
    rs.lemma_wf();
    lemma_recv_inv(x, rs.window_spec(), Seq::empty());
    lemma_ins_idx(a, r, e);
    // Nothing to deliver yet: the queue is unchanged.
    let m0 = rfc_received(Seq::<(nat, Seq<u8>)>::empty());
    assert(m0 =~= Map::<nat, u8>::empty());
    lemma_contiguous_is(m0, 0);
    assert(!eready(e));
    lemma_queue_ok(a, s0.q);
    lemma_qinv_insert(a, r, e, s0.q@);
    lemma_queue_ok(t, s1.q);
    // The new entry counts nothing yet.
    assert(val(e, 0) == 0 && val(e, 1) == 0 && val(e, 2) == 0 && val(e, 3) == 0);
    assert(val(e, kq(b)) == 1 && val(e, kq(!b)) == 0 && val(e, 8) == 0 && val(e, 9) == 0);
    lemma_sum_insert(a, r, e, 9);
    lemma_sum_insert(a, r, e, 0);
    lemma_sum_insert(a, r, e, 1);
    lemma_sum_insert(a, r, e, 2);
    lemma_sum_insert(a, r, e, 3);
    lemma_sum_insert(a, r, e, 4);
    lemma_sum_insert(a, r, e, 6);
    lemma_sum_insert(a, r, e, 8);
    // Created before means a lower ID of this type, or another type.
    assert forall|y: u64| #[trigger] created(s0.ids, y) implies created(s1.ids, y) && y != x by {}
    lemma_wrote_none(s0.ids, s0.fins@, x);
    lemma_wrote_ids(s0.ids, s1.ids, s0.fins@);
    lemma_fins_insert(a, r, e, s0.resets@, s0.removed@, s0.fins@, s0.fins@);
    assert forall|y: u64| #[trigger] s1.ids.peer_created_spec(y) == (s0.ids.peer_created_spec(y) || y == x)
        by {}
    assert(!s0.rtr@.contains_key(x));
    lemma_wf_credit_open(s0.rtr@, x, s0.conn_counted as nat);
    assert(!s0.removed@.contains(x));
    lemma_in_insert(a, r, e);
    lemma_over_up(s0.entries@, s1.entries@, s0.removed@, s0.ends@, s1.ends@, s0.marks@, s1.marks@);
    assert(!s0.resets@.contains_key(x));
    assert forall|k: int| 0 <= k < a.len() implies (#[trigger] a[k]).id != x by {
        assert(created(s0.ids, a[k].id));
    }
    assert forall|k: int| 0 <= k < t.len() implies entry_ok(#[trigger] t[k], s1.rx_bidi, s1.rx_uni)
        by {
        if k < r {
            assert(t[k] == a[k]);
        } else if k > r {
            assert(t[k] == a[k - 1]);
        }
    }
    assert forall|j: int, k: int|
        0 <= j < t.len() && 0 <= k < t.len() && j != k implies (#[trigger] t[j]).id != (
        #[trigger] t[k]).id by {
        if j < r {
            assert(t[j] == a[j]);
        } else if j > r {
            assert(t[j] == a[j - 1]);
        }
        if k < r {
            assert(t[k] == a[k]);
        } else if k > r {
            assert(t[k] == a[k - 1]);
        }
    }
    assert forall|k: int| 0 <= k < t.len() implies {
        &&& created(s1.ids, (#[trigger] t[k]).id)
        &&& !s1.removed@.contains(t[k].id)
        &&& (t[k].recv matches Some(r) ==> s1.rtr@.contains_key(t[k].id) && s1.rtr@[t[k].id]
            == r.trace())
        &&& (t[k].send matches Some(p) ==> (p.reset_spec() matches Some(c)
            ==> s1.resets@.contains_key(t[k].id) && s1.resets@[t[k].id].0 == c.0) && (
        s1.resets@.contains_key(t[k].id) ==> p.reset_spec() is Some))
    } by {
        if k < r {
            assert(t[k] == a[k]);
        } else if k > r {
            assert(t[k] == a[k - 1]);
        }
    }
    assert forall|id: u64| #[trigger]
        s1.rtr@.contains_key(id) && !s1.removed@.contains(id) implies has_id(t, id) by {
        if id == x {
            assert(t[r].id == x);
        } else {
            let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == id;
            let kk = if k < r { k } else { k + 1 };
            assert(t[kk] == a[k]);
        }
    }
    assert forall|id: u64| #[trigger] s1.removed@.contains(id) implies s1.rtr@.contains_key(id)
        && removed_ok(rfc_recv(id, if id % 4 == 0 { s1.rx_bidi } else { s1.rx_uni }, s1.rtr@[id]))
        by {
        assert(s0.rtr@.contains_key(id));
    }
    assert forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j) by {}
    lemma_new_known(s0, e);
    lemma_grants_insert(s0, s1, r, e);
}

// ---- Transmit ----

//= https://www.rfc-editor.org/rfc/rfc9000#section-2.2
//# The data at a given offset MUST NOT change if it is sent
//# multiple times;
/// Master clause A: the bytes of a STREAM frame on `id` are those the application wrote there at its offset, and its FIN
/// ends all of them, once the application wrote the FIN.
pub open spec fn stream_from(s: Streams, id: u64, offset: u64, data: Seq<u8>, fin: bool) -> bool {
    &&& offset + data.len() <= s.wrote(id).len()
    &&& data == s.wrote(id).subrange(offset as int, offset + data.len())
    &&& fin ==> offset + data.len() == s.wrote(id).len() && s.fin_sent(id)
    // A frame says something: bytes, or the end.
    &&& data.len() > 0 || fin
}

/// The STREAM frame `f` begins with a byte that the client did not acknowledge, by `m`; or, with none, it did not acknowledge the end.
pub open spec fn unheard(m: Marks, f: SpecFrame) -> bool {
    f matches SpecFrame::Stream { stream_id, offset, data, .. } ==> if data.len() > 0 {
        !m.heard.contains(byte(stream_id, offset as nat))
    } else {
        !m.heard.contains(Claim::End { id: stream_id })
    }
}

/// `p` is stream `id`'s sending part, not reset, as `s` records it, and knows of each acknowledgement of its bytes and their end.
spec fn part_of(s: Streams, id: u64, p: SendStream) -> bool {
    &&& p.all_written() == s.wrote(id) && (p.fin_written_spec() ==> s.fin_sent(id)) && s.reset_code(id) is None
    &&& forall|o: nat| s.marks_spec().heard.contains(#[trigger] byte(id, o)) ==> p.ackd(o)
    &&& s.marks_spec().heard.contains(Claim::End { id }) ==> p.fin_acked_spec()
}

/// An entry's sending part that may still send data is `part_of` the state the poll started from.
proof fn lemma_part_of(s0: Streams, s: Streams, i: int)
    requires
        kept(s0, s),
        0 <= i < s.entries@.len(),
        s.entries@[i].send matches Some(p) && !no_data(p.state()),
    ensures
        part_of(s0, s.entries@[i].id, s.entries@[i].send->0),
{
    let id = s.entries@[i].id;
    lemma_wrote_part(s.entries@, i, s.resets@, s.removed@, s.fins@);
    lemma_send_pre(s, i);
    s.entries@[i].send->0.lemma_wf();
    lemma_told_ent(s, i);
}

/// An entry whose sending part owes its RESET_STREAM: the client has acknowledged neither one nor all the stream sent.
proof fn lemma_cut_owed(s0: Streams, s: Streams, i: int)
    requires
        kept(s0, s),
        0 <= i < s.entries@.len(),
        s.entries@[i].send matches Some(p) && p.pending_reset_spec() is Some,
    ensures
        s.entries@[i].send->0.pending_reset_spec() matches Some((_, n)) && !over_heard(s.entries@[i].id, n as nat, s0.marks_spec()),
{
    let p = s.entries@[i].send->0;
    lemma_told_ent(s, i);
    lemma_told_said(s);
    lemma_send_pre(s, i);
    p.lemma_wf();
    lemma_unheard_cut(s.entries@[i].id, p, s.marks@);
}

/// What each frame `poll_frames` returns guarantees besides being sendable, judged against the
/// state before the call: MAX_STREAM_DATA only for a live receiving part in Recv that we did
/// not stop, STREAM never from a sending part in Data Recvd, Reset Sent or Reset Recvd, and
/// RESET_STREAM only with the code it was reset with (by `reset` or the peer's STOP_SENDING) and while the client did not
/// acknowledge one, nor all the stream sent (`over_heard`), STOP_SENDING only with the
/// code the application stopped the stream with. A STREAM frame carries
/// bytes the application wrote (`stream_from`) on a stream not reset, and begins with one not acknowledged (`unheard`); no
/// STREAM_DATA_BLOCKED is sent.
pub open spec fn polled_rule(s: Streams, f: SpecFrame) -> bool {
    match f {
        SpecFrame::MaxStreamData { stream_id, .. } => s.rx_live(stream_id) && s.rx_spec(
            stream_id,
        ).state is Recv && !s.rx_spec(stream_id).stopped,
        SpecFrame::Stream { stream_id, offset, data, fin } => (match s.tx_part(stream_id) {
            Some(p) => !no_data(p.state()),
            None => false,
        }) && stream_from(s, stream_id, offset, data, fin) && s.reset_code(stream_id) is None && unheard(s.marks_spec(), f),
        SpecFrame::StreamDataBlocked { .. } => false,
        SpecFrame::ResetStream { stream_id, error_code, final_size } => s.reset_code(stream_id) == Some(error_code) && !over_heard(
            stream_id,
            final_size as nat,
            s.marks_spec(),
        ),
        SpecFrame::StopSending { stream_id, error_code } => s.rx_spec(stream_id).stop == Some(error_code),
        _ => is_stream_layer_frame(f),
    }
}

/// A frame `poll_frames` may return: encodable, permitted in a 1-RTT packet, and `polled_rule`.
pub open spec fn polled_ok(s: Streams, f: SpecFrame) -> bool {
    &&& frame_wf(f)
    &&& frame_permitted(spec_frame_type(f), PacketKind::OneRtt)
    &&& polled_rule(s, f)
}

/// `SendStream::write` of `n` bytes succeeds on `p`.
pub open spec fn write_ok(p: SendStream, n: nat) -> bool {
    &&& p.state() is Ready || p.state() is Send
    &&& !p.fin_written_spec()
    &&& p.all_written().len() + n <= VARINT_MAX
}

/// The encoded size of a STREAM frame on stream `id` at offset `off` carrying `n` bytes: the
/// type, the ID, the offset only when nonzero, the length, then the data.
pub open spec fn stream_frame_len(id: u64, off: u64, n: u64) -> nat {
    1 + rfc_varint_min_len(id) + (if off > 0 {
        rfc_varint_min_len(off)
    } else {
        0
    }) + rfc_varint_min_len(n) + n as nat
}

pub proof fn lemma_stream_frame_len(id: u64, off: u64, d: Seq<u8>, fin: bool)
    requires
        id <= VARINT_MAX,
        off + d.len() <= VARINT_MAX,
    ensures
        spec_frame_bytes(SpecFrame::Stream { stream_id: id, offset: off, data: d, fin }).len()
            == stream_frame_len(id, off, d.len() as u64),
        spec_frame_type(SpecFrame::Stream { stream_id: id, offset: off, data: d, fin }) <= 0x0f,
{
    let f = SpecFrame::Stream { stream_id: id, offset: off, data: d, fin };
    let a: u64 = if off > 0 {
        0x04
    } else {
        0
    };
    let b: u64 = if fin {
        0x01
    } else {
        0
    };
    assert((0x08u64 | a | 0x02u64 | b) <= 0x0f) by (bit_vector)
        requires
            a == 0 || a == 4,
            b == 0 || b == 1,
    ;
    assert(spec_frame_type(f) == (0x08u64 | a | 0x02u64 | b));
    theorem_serialize_matches_rfc(spec_frame_type(f));
    theorem_serialize_matches_rfc(id);
    theorem_serialize_matches_rfc(off);
    theorem_serialize_matches_rfc(d.len() as u64);
}

proof fn lemma_vlen_mono(a: u64, b: u64)
    requires
        a <= b,
    ensures
        rfc_varint_min_len(a) <= rfc_varint_min_len(b),
{
}

pub proof fn lemma_frames_bytes_push(fs: Seq<SpecFrame>, f: SpecFrame)
    ensures
        spec_frames_bytes(fs.push(f)).len() == spec_frames_bytes(fs).len() + spec_frame_bytes(
            f,
        ).len(),
    decreases fs.len(),
{
    if fs.len() == 0 {
        assert(fs.push(f).skip(1) =~= Seq::<SpecFrame>::empty());
        assert(fs.push(f)[0] == f);
        reveal_with_fuel(spec_frames_bytes, 2);
    } else {
        assert(fs.push(f).skip(1) =~= fs.skip(1).push(f));
        assert(fs.push(f)[0] == fs[0]);
        lemma_frames_bytes_push(fs.skip(1), f);
    }
}

/// What each frame `poll_frames` returns says about the state after the call: a STREAM frame's
/// bytes end at or below its stream's bytes sent, which are within the peer's MAX_STREAM_DATA
/// (and, by `lemma_wf`, Σ bytes sent is within MAX_DATA), and a RESET_STREAM's final size is
/// its stream's bytes sent (§4.1, §19.9, §19.10).
pub open spec fn tx_ok(s: Streams, f: SpecFrame) -> bool {
    match f {
        SpecFrame::Stream { stream_id, offset, data, .. } => match s.tx_part(stream_id) {
            Some(q) => offset + data.len() <= q.sent_end_spec() && q.sent_end_spec() <= q.max_spec(),
            None => false,
        },
        SpecFrame::ResetStream { stream_id, final_size, .. } => match s.tx_part(stream_id) {
            Some(q) => final_size == q.sent_end_spec() && s.send_reset(stream_id),
            None => false,
        },
        SpecFrame::StopSending { stream_id, .. } => s.rx_spec(stream_id).stop is Some,
        _ => true,
    }
}

/// `tx_ok` as carried through `poll_frames`: a RESET_STREAM by its part's reset.
spec fn tx_inv(s: Streams, f: SpecFrame) -> bool {
    match f {
        SpecFrame::Stream { stream_id, offset, data, .. } => match s.tx_part(stream_id) {
            Some(q) => offset + data.len() <= q.sent_end_spec(),
            None => false,
        },
        SpecFrame::ResetStream { stream_id, error_code, final_size } => match s.tx_part(
            stream_id,
        ) {
            Some(q) => q.reset_spec() == Some((error_code, final_size)) && s.send_reset(stream_id),
            None => false,
        },
        SpecFrame::StopSending { stream_id, .. } => s.rx_spec(stream_id).stop is Some,
        _ => true,
    }
}

/// Every frame from index `n` on satisfies `tx_inv` in `s`.
spec fn out_tx(s: Streams, n: int, out: Seq<Frame>) -> bool {
    forall|k: int| n <= k < out.len() ==> tx_inv(s, (#[trigger] out[k])@)
}

/// Every frame from index `n` on is a STREAM frame of stream `id` ending at or below `se`, and one ends there unless `se`
/// is `se0`, the most sent before them.
spec fn streamed(out: Seq<Frame>, n: int, id: u64, se0: u64, se: u64) -> bool {
    &&& forall|k: int|
        n <= k < out.len() ==> match (#[trigger] out[k])@ {
            SpecFrame::Stream { stream_id, offset, data, .. } => stream_id == id && offset
                + data.len() <= se,
            _ => false,
        }
    &&& se == se0 || exists|k: int| n <= k < out.len() && ends_at((#[trigger] out[k])@, id, se)
}

/// `streamed` frames move the most sent of their stream, and of no other.
proof fn lemma_streamed_top(out: Seq<Frame>, n: int, id: u64, se0: u64, se: u64)
    requires
        0 <= n <= out.len(),
        se0 <= se,
        streamed(out, n, id, se0, se),
    ensures
        top_moved(frame_set(frames_view(out.skip(n))), id, se0, se),
        forall|f: SpecFrame| #[trigger] frame_set(frames_view(out.skip(n))).contains(f) ==> (f matches SpecFrame::Stream {
            stream_id,
            ..
        } ==> stream_id == id),
{
    let v = frames_view(out.skip(n));
    assert forall|f: SpecFrame| #[trigger] frame_set(v).contains(f) implies (f matches SpecFrame::Stream {
        stream_id,
        offset,
        data,
        ..
    } ==> stream_id == id && offset + data.len() <= se) by {
        let i = choose|i: int| 0 <= i < v.len() && v[i] == f;
        assert(v[i] == out[n + i]@);
    }
    if se != se0 {
        let k = choose|k: int| n <= k < out.len() && ends_at((#[trigger] out[k])@, id, se);
        assert(v[k - n] == out[k]@);
        assert(frame_set(v).contains(out[k]@));
    }
}

proof fn lemma_out_tx_push(s: Streams, n: int, out: Seq<Frame>, f: Frame)
    requires
        out_tx(s, n, out),
        tx_inv(s, f@),
    ensures
        out_tx(s, n, out.push(f)),
{
    assert forall|k: int| n <= k < out.push(f).len() implies tx_inv(
        s,
        (#[trigger] out.push(f)[k])@,
    ) by {
        if k < out.len() {
            assert(out.push(f)[k] == out[k]);
        }
    }
}

proof fn lemma_streamed_push(out: Seq<Frame>, o0: Seq<Frame>, id: u64, se0: u64, se: u64, se2: u64, f: Frame)
    requires
        out.len() >= o0.len(),
        out.subrange(0, o0.len() as int) == o0,
        streamed(out, o0.len() as int, id, se0, se),
        se <= se2,
        se2 == se || ends_at(f@, id, se2),
        f@ matches SpecFrame::Stream { stream_id, offset, data, .. } && stream_id == id && offset
            + data.len() <= se2,
    ensures
        out.push(f).subrange(0, o0.len() as int) == o0,
        streamed(out.push(f), o0.len() as int, id, se0, se2),
{
    if se2 != se {
        assert(out.push(f)[out.len() as int] == f);
    } else if se != se0 {
        let k = choose|k: int| o0.len() <= k < out.len() && ends_at((#[trigger] out[k])@, id, se);
        assert(out.push(f)[k] == out[k]);
    }
    assert(out.push(f).subrange(0, o0.len() as int) =~= out.subrange(0, o0.len() as int));
    assert forall|k: int| o0.len() <= k < out.push(f).len() implies match (#[trigger] out.push(
        f,
    )[k])@ {
        SpecFrame::Stream { stream_id, offset, data, .. } => stream_id == id && offset + data.len()
            <= se2,
        _ => false,
    } by {
        if k < out.len() {
            assert(out.push(f)[k] == out[k]);
        }
    }
}

/// Entry `i` changed only by bytes sent growing, with its ID and reset kept: `out_tx` carries
/// over.
proof fn lemma_tx_grows(s1: Streams, s2: Streams, i: int, n: int, o: Seq<Frame>)
    requires
        s1.wf(),
        s2.wf(),
        0 <= i < s1.entries@.len(),
        s2.entries@.len() == s1.entries@.len(),
        forall|k: int|
            0 <= k < s1.entries@.len() && k != i ==> #[trigger] s2.entries@[k] == s1.entries@[k],
        s2.entries@[i].id == s1.entries@[i].id,
        s1.entries@[i].send is Some ==> s2.entries@[i].send is Some
            && s2.entries@[i].send->0.sent_end_spec() >= s1.entries@[i].send->0.sent_end_spec()
            && s2.entries@[i].send->0.reset_spec() == s1.entries@[i].send->0.reset_spec(),
        s2.resets == s1.resets,
        forall|j: u64| stop_stays(s1.rx_spec(j), #[trigger] s2.rx_spec(j)),
        out_tx(s1, n, o),
    ensures
        out_tx(s2, n, o),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    assert forall|k: int| n <= k < o.len() implies tx_inv(s2, (#[trigger] o[k])@) by {
        let f = o[k]@;
        assert(tx_inv(s1, f));
        if let SpecFrame::StopSending { stream_id, .. } = f {
            assert(stop_stays(s1.rx_spec(stream_id), s2.rx_spec(stream_id)));
        }
        let id = match f {
            SpecFrame::Stream { stream_id, .. } => stream_id,
            SpecFrame::ResetStream { stream_id, .. } => stream_id,
            _ => 0,
        };
        if (f is Stream || f is ResetStream) && s1.tx_part(id) is Some {
            assert(has_id(s1.entries@, id));
            let j = choose|j: int|
                0 <= j < s1.entries@.len() && (#[trigger] s1.entries@[j]).id == id;
            lemma_part_at(s1, j);
            assert(s2.entries@[j].id == id);
            lemma_part_at(s2, j);
        }
    }
}

/// `out_tx` after `poll_stream` on entry `i` (stream `id`): the frames before it by
/// `lemma_tx_grows`, the new ones by `streamed`.
proof fn lemma_out_tx_stream(s: Streams, n: int, o0: Seq<Frame>, out: Seq<Frame>, id: u64, se0: u64)
    requires
        out_tx(s, n, o0),
        0 <= n <= o0.len(),
        out.len() >= o0.len(),
        out.subrange(0, o0.len() as int) == o0,
        s.tx_part(id) is Some,
        streamed(out, o0.len() as int, id, se0, s.tx_part(id)->0.sent_end_spec()),
    ensures
        out_tx(s, n, out),
{
    assert forall|k: int| n <= k < out.len() implies tx_inv(s, (#[trigger] out[k])@) by {
        if k < o0.len() {
            assert(out[k] == out.subrange(0, o0.len() as int)[k]);
        }
    }
}

/// `poll_frames`'s ensures, from the passes' invariants.
proof fn lemma_poll_post(
    s0: Streams,
    s: Streams,
    pre: Seq<Frame>,
    budget: nat,
    out: Seq<Frame>,
    room: usize,
)
    requires
        kept(s0, s),
        out_ok(s0, pre, budget, out, room),
        out_tx(s, pre.len() as int, out),
        credit_tx(s0, s, pre.len() as int, out),
        tx_gained(s0, s, frames_view(out.skip(pre.len() as int))),
    ensures
        out.len() <= crate::sent::MAX_REC_FRAMES,
        ({
            let new = out.skip(pre.len() as int);
            &&& out.len() >= pre.len()
            &&& out.subrange(0, pre.len() as int) == pre
            &&& frames_sendable(frames_view(new), PacketKind::OneRtt)
            &&& spec_frames_bytes(frames_view(new)).len() <= budget
            &&& forall|k: int| 0 <= k < new.len() ==> polled_rule(s0, (#[trigger] new[k])@)
            &&& forall|k: int| 0 <= k < new.len() ==> tx_ok(s, (#[trigger] new[k])@)
        }),
        s.wf(),
        s.failed_spec() == s0.failed_spec(),
        s.conn_send_spec().used_spec() == s.tx_sent() <= s.conn_send_spec().max_spec(),
        forall|j: u64| #[trigger] s.reset_rec(j) == s0.reset_rec(j),
        forall|j: u64| #[trigger] s.is_removed(j) == s0.is_removed(j),
        forall|j: u64| #[trigger] s.rx_spec(j).events == s0.rx_spec(j).events,
        forall|j: u64| #[trigger] s.rx_spec(j).taken == s0.rx_spec(j).taken,
        forall|j: u64| #[trigger] s.rx_spec(j).stop_ev == s0.rx_spec(j).stop_ev,
        forall|j: u64| #[trigger] s.send_reset(j) == s0.send_reset(j),
        hist_sent(s0, s, ISet::empty(), None, frame_set(frames_view(out.skip(pre.len() as int)))),
        credits_sent(s0, s, frames_view(out.skip(pre.len() as int))),
        told_sent(s0, s, frames_view(out.skip(pre.len() as int))),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    lemma_out_final(s0, pre, budget, out, room);
    lemma_out_tx_final(s, pre, out);
    lemma_credit_tx_final(s0, s, pre.len() as int, out);
    s.lemma_wf();
    assert forall|j: u64| #[trigger] s.send_reset(j) == s0.send_reset(j) by {
        assert(s.reset_rec(j) == s0.reset_rec(j));
    }
    assert forall|j: u64| #[trigger] s.rx_spec(j).events == s0.rx_spec(j).events by {
        assert(s.rx_spec(j).state == s0.rx_spec(j).state);
    }
    assert forall|j: u64| #[trigger] s.rx_spec(j).taken == s0.rx_spec(j).taken by {
        assert(s.rx_spec(j).state == s0.rx_spec(j).state);
    }
    assert forall|j: u64| #[trigger] s.rx_spec(j).stop_ev == s0.rx_spec(j).stop_ev by {
        assert(s.rx_spec(j).state == s0.rx_spec(j).state);
    }
    assert forall|j: u64| rx_part_kept(s0.rx_spec(j), #[trigger] s.rx_spec(j)) by {
        assert(s.rx_spec(j).state == s0.rx_spec(j).state);
    }
    assert forall|j: u64| part_on(s0.rx_spec(j), #[trigger] s.rx_spec(j)) by {
        assert(s.rx_spec(j).state == s0.rx_spec(j).state);
        lemma_same_delivered(s0, s, j);
    }
    lemma_turn_on(s0, s);
    lemma_hist_poll(s0, s, frames_view(out.skip(pre.len() as int)));
}

/// `out_tx` at the end of `poll_frames` gives `tx_ok`.
proof fn lemma_out_tx_final(s: Streams, pre: Seq<Frame>, out: Seq<Frame>)
    requires
        s.wf(),
        pre.len() <= out.len(),
        out_tx(s, pre.len() as int, out),
    ensures
        forall|k: int|
            0 <= k < out.skip(pre.len() as int).len() ==> tx_ok(
                s,
                (#[trigger] out.skip(pre.len() as int)[k])@,
            ),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    s.lemma_wf();
    let new = out.skip(pre.len() as int);
    assert forall|k: int| 0 <= k < new.len() implies tx_ok(s, (#[trigger] new[k])@) by {
        assert(new[k] == out[pre.len() + k]);
        let f = new[k]@;
        let id = match f {
            SpecFrame::Stream { stream_id, .. } => stream_id,
            SpecFrame::ResetStream { stream_id, .. } => stream_id,
            _ => 0,
        };
        if (f is Stream || f is ResetStream) && s.tx_part(id) is Some {
            s.tx_part(id)->0.lemma_wf();
        }
    }
}

/// `poll_frames`'s output so far: `pre` kept, each new frame `polled_ok` against `s0`, and
/// their bytes plus `room` the budget.
spec fn out_ok(s0: Streams, pre: Seq<Frame>, budget: nat, out: Seq<Frame>, room: usize) -> bool {
    &&& pre.len() <= out.len()
    &&& out.subrange(0, pre.len() as int) == pre
    &&& forall|k: int| pre.len() <= k < out.len() ==> polled_ok(s0, (#[trigger] out[k])@)
    &&& spec_frames_bytes(frames_view(out.skip(pre.len() as int))).len() + room == budget
    // D19: a packet's frames, ACK included, fit one record's descriptors (`MAX_REC_FRAMES`).
    &&& out.len() <= crate::sent::MAX_REC_FRAMES
}

proof fn lemma_out_push(
    s0: Streams,
    pre: Seq<Frame>,
    budget: nat,
    out: Seq<Frame>,
    room: usize,
    f: Frame,
    room2: usize,
)
    requires
        out_ok(s0, pre, budget, out, room),
        polled_ok(s0, f@),
        out.len() < crate::sent::MAX_REC_FRAMES,
        room2 + spec_frame_bytes(f@).len() == room,
    ensures
        out_ok(s0, pre, budget, out.push(f), room2),
{
    let n = pre.len() as int;
    let o2 = out.push(f);
    assert(o2.subrange(0, n) =~= out.subrange(0, n));
    assert(frames_view(o2.skip(n)) =~= frames_view(out.skip(n)).push(f@));
    lemma_frames_bytes_push(frames_view(out.skip(n)), f@);
    assert forall|k: int| n <= k < o2.len() implies polled_ok(s0, (#[trigger] o2[k])@) by {
        if k < out.len() {
            assert(o2[k] == out[k]);
        }
    }
}

proof fn lemma_out_init(s0: Streams, pre: Seq<Frame>, budget: nat, room: usize)
    requires
        s0.wf(),
        room == budget,
        pre.len() <= crate::sent::MAX_REC_FRAMES,
    ensures
        out_ok(s0, pre, budget, pre, room),
        out_tx(s0, pre.len() as int, pre),
        kept(s0, s0),
        sends_same(s0, s0),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    assert(pre.subrange(0, pre.len() as int) =~= pre);
    assert(frames_view(pre.skip(pre.len() as int)) =~= Seq::<SpecFrame>::empty());
}

proof fn lemma_out_final(s0: Streams, pre: Seq<Frame>, budget: nat, out: Seq<Frame>, room: usize)
    requires
        out_ok(s0, pre, budget, out, room),
    ensures
        out.len() <= crate::sent::MAX_REC_FRAMES,
        ({
            let new = out.skip(pre.len() as int);
            &&& out.len() >= pre.len()
            &&& out.subrange(0, pre.len() as int) == pre
            &&& frames_sendable(frames_view(new), PacketKind::OneRtt)
            &&& spec_frames_bytes(frames_view(new)).len() <= budget
            &&& forall|k: int| 0 <= k < new.len() ==> polled_rule(s0, (#[trigger] new[k])@)
        }),
{
    let new = out.skip(pre.len() as int);
    assert forall|k: int| 0 <= k < new.len() implies polled_ok(s0, (#[trigger] new[k])@) by {
        assert(new[k] == out[pre.len() + k]);
    }
    assert forall|k: int| 0 <= k < frames_view(new).len() implies frame_wf(
        #[trigger] frames_view(new)[k],
    ) && frame_permitted(spec_frame_type(frames_view(new)[k]), PacketKind::OneRtt) by {
        assert(frames_view(new)[k] == new[k]@);
        assert(polled_ok(s0, new[k]@));
    }
}

/// Appends control frame `f` if its encoding fits in `room`.
fn emit(
    f: Frame,
    room: &mut usize,
    out: &mut Vec<Frame>,
    Ghost(s0): Ghost<Streams>,
    Ghost(pre): Ghost<Seq<Frame>>,
    Ghost(budget): Ghost<nat>,
    Ghost(cur): Ghost<Streams>,
) -> (sent: bool)
    requires
        frame_wf(f@),
        polled_rule(s0, f@),
        out_ok(s0, pre, budget, old(out)@, *old(room)),
        out_tx(cur, pre.len() as int, old(out)@),
        tx_inv(cur, f@),
        piece_of(f@) is None,
        !(f@ is Stream),
        no_piece(old(out)@, pre.len() as int),
    ensures
        out_ok(s0, pre, budget, final(out)@, *final(room)),
        out_tx(cur, pre.len() as int, final(out)@),
        no_piece(final(out)@, pre.len() as int),
        // ruling POLLC-R1: it goes out when the record has a slot and it fits.
        sent ==> final(out)@ == old(out)@.push(f),
        !sent ==> final(out)@ == old(out)@ && *final(room) == *old(room),
        old(out)@.len() < crate::sent::MAX_REC_FRAMES && spec_frame_bytes(f@).len() <= *old(room) ==> sent,
{
    // D19: the packet's frame cap (`out_ok`).
    if out.len() >= crate::sent::MAX_REC_FRAMES {
        return false;
    }
    // Control frames are serialized twice (once to measure); `varint_len` would compute the length.
    let mut b: Vec<u8> = Vec::new();
    serialize_frame(&f, &mut b);
    proof {
        lemma_frame_type_small(f@);
    }
    if b.len() <= *room {
        proof {
            lemma_out_push(s0, pre, budget, out@, *room, f, (*room - b.len()) as usize);
            lemma_out_tx_push(cur, pre.len() as int, out@, f);
        }
        *room = *room - b.len();
        out.push(f);
        true
    } else {
        false
    }
}

/// The largest STREAM payload whose frame fits in `room` with a `w`-byte length, at most
/// `want` (the fit rule for one `w`).
fn fit(room: usize, hdr: usize, w: usize, want: u64) -> (r: Option<u64>)
    ensures
        r matches Some(n) ==> hdr + w + n <= room && rfc_varint_min_len(n) <= w && n <= VARINT_MAX,
        w == 8 && room >= hdr + 8 + 2 * crate::ranges::FLOOR ==> (r matches Some(n) && (n >= 2 * crate::ranges::FLOOR
            || n >= want)),
{
    if hdr > room || w > room - hdr {
        return None;
    }
    let avail = (room - hdr - w) as u64;
    let mut n = if avail < want {
        avail
    } else {
        want
    };
    if n > VARINT_MAX {
        n = VARINT_MAX;
    }
    if varint_len(n) <= w {
        Some(n)
    } else {
        None
    }
}

/// The fit rule: the best length over 1-, 2-, 4- and 8-byte length fields; 0 (a lone FIN) when
/// only `hdr + 1` fits (split from `poll_stream` for the rlimit).
fn best_fit(room: usize, hdr: usize, want: u64) -> (best: u64)
    requires
        hdr + 1 <= room,
    ensures
        best <= VARINT_MAX,
        hdr + rfc_varint_min_len(best) + best <= room,
        // ruling POLLC-R1: an 8-byte length and `2 · FLOOR` bytes fit, so `poll_data` gets `2 · FLOOR` or `want`.
        room >= hdr + 8 + 2 * crate::ranges::FLOOR ==> best >= 2 * crate::ranges::FLOOR || best >= want,
{
    let mut best: u64 = 0;
    let ghost mut bw: int = 1;
    if let Some(n) = fit(room, hdr, 1, want) {
        if n > best {
            best = n;
            proof {
                bw = 1;
            }
        }
    }
    if let Some(n) = fit(room, hdr, 2, want) {
        if n > best {
            best = n;
            proof {
                bw = 2;
            }
        }
    }
    if let Some(n) = fit(room, hdr, 4, want) {
        if n > best {
            best = n;
            proof {
                bw = 4;
            }
        }
    }
    if let Some(n) = fit(room, hdr, 8, want) {
        if n > best {
            best = n;
            proof {
                bw = 8;
            }
        }
    }
    assert(hdr + bw + best <= room && rfc_varint_min_len(best) <= bw);
    best
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-2.2
//# An endpoint MUST NOT send data on any stream without ensuring that it
//# is within the flow control limits set by its peer.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-4.1
//# Senders MUST NOT send data in excess of either limit.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.10
//# The data sent on a stream MUST NOT exceed the largest maximum stream
//# data value advertised by the receiver.
/// STREAM chunks of sending part `p` (stream `id`) while they fit in `room`: `poll_data` stays
/// under the stream's limit and, with `cs.available()`, the connection's, and `cs` is charged
/// each chunk's new bytes.
#[verifier::spinoff_prover]
fn poll_stream(
    p: &mut SendStream,
    id: u64,
    cs: &mut SendCredit,
    room: &mut usize,
    out: &mut Vec<Frame>,
    Ghost(s0): Ghost<Streams>,
    Ghost(pre): Ghost<Seq<Frame>>,
    Ghost(budget): Ghost<nat>,
)
    requires
        old(p).wf(),
        old(cs).wf(),
        id <= VARINT_MAX,
        part_of(s0, id, *old(p)),
        match s0.tx_part(id) {
            Some(q) => !no_data(q.state()),
            None => false,
        },
        out_ok(s0, pre, budget, old(out)@, *old(room)),
    ensures
        tx_polled(*old(p), *final(p), framed(frames_view(final(out)@.skip(old(out)@.len() as int)), Claim::End { id })),
        cuts_from(*old(p), *final(p), id, frames_view(final(out)@.skip(old(out)@.len() as int))),
        final(p).cap_spec() == old(p).cap_spec(),
        final(p).td_nodes() == old(p).td_nodes(),
        final(p).td_window() == old(p).td_window(),
        final(p).wf(),
        no_data(final(p).state()) ==> no_data(old(p).state()),
        final(p).max_spec() == old(p).max_spec(),
        final(cs).wf(),
        final(p).reset_spec() == old(p).reset_spec(),
        final(p).fin_written_spec() == old(p).fin_written_spec(),
        final(p).all_written() == old(p).all_written(),
        final(cs).max_spec() == old(cs).max_spec(),
        final(p).sent_end_spec() - old(p).sent_end_spec() == final(cs).used_spec() - old(cs).used_spec(),
        final(p).sent_end_spec() >= old(p).sent_end_spec(),
        final(p).held_spec() <= old(p).held_spec(),
        out_ok(s0, pre, budget, final(out)@, *final(room)),
        final(out)@.len() >= old(out)@.len(),
        final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
        streamed(final(out)@, old(out)@.len() as int, id, old(p).sent_end_spec(), final(p).sent_end_spec()),
        gained(old(p).flight_spec(), final(p).flight_spec(), frames_view(final(out)@.skip(old(out)@.len() as int)), id),
{
    hide(out_ok);
    proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
    proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
    let ghost p0 = *p;
    let ghost c0 = *cs;
    let ghost o0 = out@;
    proof {
        assert(out@.subrange(0, o0.len() as int) =~= o0);
        assert(frames_view(o0.skip(o0.len() as int)) =~= Seq::<SpecFrame>::empty());
        lemma_gained_empty(p0.flight_spec(), id);
        lemma_cuts_none(p0, id);
    }
    loop
        invariant
            p.cap_spec() == p0.cap_spec(),
            p.td_nodes() == p0.td_nodes(),
            p.td_window() == p0.td_window(),
            p.wf(),
            no_data(p.state()) ==> no_data(p0.state()),
            p.max_spec() == p0.max_spec(),
            cs.wf(),
            id <= VARINT_MAX,
            match s0.tx_part(id) {
                Some(q) => !no_data(q.state()),
                None => false,
            },
            out_ok(s0, pre, budget, out@, *room),
            p.reset_spec() == p0.reset_spec(),
            tx_polled(p0, *p, framed(frames_view(out@.skip(o0.len() as int)), Claim::End { id })),
            cuts_from(p0, *p, id, frames_view(out@.skip(o0.len() as int))),
            p.fin_written_spec() == p0.fin_written_spec(),
            p.all_written() == p0.all_written(),
            part_of(s0, id, *p),
            cs.max_spec() == c0.max_spec(),
            p.sent_end_spec() - p0.sent_end_spec() == cs.used_spec() - c0.used_spec(),
            p.sent_end_spec() >= p0.sent_end_spec(),
            p.held_spec() <= p0.held_spec(),
            out@.len() >= o0.len(),
            out@.subrange(0, o0.len() as int) == o0,
            streamed(out@, o0.len() as int, id, p0.sent_end_spec(), p.sent_end_spec()),
            gained(p0.flight_spec(), p.flight_spec(), frames_view(out@.skip(o0.len() as int)), id),
        decreases *room,
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        // `next_off` Some does not mean `poll_data` sends: loop on what `poll_data` returns.
        let off = match p.next_off() {
            Some(o) => o,
            None => break,
        };
        proof {
            p.lemma_wf();
        }
        let hdr: usize = 1 + varint_len(id) + if off > 0 {
            varint_len(off)
        } else {
            0
        };
        if *room < hdr + 1 {
            break;
        }
        let best = best_fit(*room, hdr, p.want());
        let ghost ps = p.sent_end_spec();
        let ghost ob = out@;
        let ghost pf = p.flight_spec();
        let ghost pm = *p;
        if !poll_chunk(p, id, off, hdr, best, cs, room, out, Ghost(s0), Ghost(pre), Ghost(budget)) {
            break;
        }
        proof {
            lemma_framed_push(frames_view(ob.skip(o0.len() as int)), out@.last()@, Claim::End { id });
            lemma_streamed_push(ob, o0, id, p0.sent_end_spec(), ps, p.sent_end_spec(), out@.last());
            assert(ob.push(out@.last()) =~= out@);
            assert(frames_view(out@.skip(o0.len() as int)) =~= frames_view(ob.skip(o0.len() as int)) + seq![
                out@.last()@,
            ]);
            lemma_cuts_add(p0, pm, *p, id, frames_view(ob.skip(o0.len() as int)), seq![out@.last()@]);
            lemma_gained_trans(p0.flight_spec(), pf, p.flight_spec(), frames_view(ob.skip(o0.len() as int)), seq![
                out@.last()@,
            ], id);
        }
    }
}

/// One `poll_data` of `p` at `off`, sized `best`, appended to `out` as a STREAM frame of stream `id` (split from
/// `poll_stream` for the rlimit). `false`: nothing sent, nothing changed.
#[verifier::spinoff_prover]
fn poll_chunk(
    p: &mut SendStream,
    id: u64,
    off: u64,
    hdr: usize,
    best: u64,
    cs: &mut SendCredit,
    room: &mut usize,
    out: &mut Vec<Frame>,
    Ghost(s0): Ghost<Streams>,
    Ghost(pre): Ghost<Seq<Frame>>,
    Ghost(budget): Ghost<nat>,
) -> (sent: bool)
    requires
        old(p).wf(),
        old(cs).wf(),
        id <= VARINT_MAX,
        part_of(s0, id, *old(p)),
        match s0.tx_part(id) {
            Some(q) => !no_data(q.state()),
            None => false,
        },
        out_ok(s0, pre, budget, old(out)@, *old(room)),
        old(p).next_off_spec() == Some(off),
        hdr == 1 + rfc_varint_min_len(id) + if off > 0 {
            rfc_varint_min_len(off)
        } else {
            0
        },
        best <= VARINT_MAX,
        hdr + rfc_varint_min_len(best) + best <= *old(room),
    ensures
        no_data(final(p).state()) ==> no_data(old(p).state()),
        tx_polled(*old(p), *final(p), sent && says(final(out)@.last()@, Claim::End { id })),
        sent ==> cuts_from(*old(p), *final(p), id, seq![final(out)@.last()@]),
        final(p).cap_spec() == old(p).cap_spec(),
        final(p).td_nodes() == old(p).td_nodes(),
        final(p).td_window() == old(p).td_window(),
        final(p).wf(),
        final(cs).wf(),
        final(p).max_spec() == old(p).max_spec(),
        final(p).reset_spec() == old(p).reset_spec(),
        final(p).fin_written_spec() == old(p).fin_written_spec(),
        final(p).all_written() == old(p).all_written(),
        final(cs).max_spec() == old(cs).max_spec(),
        final(p).sent_end_spec() - old(p).sent_end_spec() == final(cs).used_spec() - old(cs).used_spec(),
        final(p).sent_end_spec() >= old(p).sent_end_spec(),
        final(p).held_spec() <= old(p).held_spec(),
        out_ok(s0, pre, budget, final(out)@, *final(room)),
        !sent ==> final(out)@ == old(out)@ && *final(p) == *old(p),
        sent ==> *final(room) < *old(room) && final(out)@.len() == old(out)@.len() + 1 && final(out)@.drop_last()
            == old(out)@ && (final(out)@.last()@ matches SpecFrame::Stream { stream_id, offset, data, .. }
            && stream_id == id && offset + data.len() <= final(p).sent_end_spec() && (final(p).sent_end_spec()
            == old(p).sent_end_spec() || offset + data.len() == final(p).sent_end_spec())),
        sent ==> gained(old(p).flight_spec(), final(p).flight_spec(), seq![final(out)@.last()@], id),
{
    hide(out_ok);
    proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
    proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
    proof {
        cs.lemma_wf();
    }
    // D19: the packet's frame cap (`out_ok`).
    if out.len() >= crate::sent::MAX_REC_FRAMES {
        return false;
    }
    let ghost p0 = *p;
    match p.poll_data(best, cs.available()) {
        None => false,
        Some(c) => {
            let ghost cv = c@;
            proof {
                p.lemma_wf();
                lemma_stream_frame_len(id, cv.off, cv.data, cv.fin);
                lemma_vlen_mono(cv.data.len() as u64, best);
            }
            //= https://www.rfc-editor.org/rfc/rfc9000#section-19.9
            //# The sum of
            //# the final sizes on all streams -- including streams in terminal
            //# states -- MUST NOT exceed the value advertised by a receiver.
            cs.consume(c.new_bytes);
            let n = c.data.len();
            let len = hdr + varint_len(n as u64) + n;
            let f = Frame::Stream { stream_id: id, offset: c.off, data: c.data, fin: c.fin };
            proof {
                assert(f@ == SpecFrame::Stream { stream_id: id, offset: cv.off, data: cv.data, fin: cv.fin });
                lemma_out_push(s0, pre, budget, out@, *room, f, (*room - len) as usize);
            }
            *room = *room - len;
            let ghost ob = out@;
            out.push(f);
            proof {
                assert(out@.drop_last() =~= ob);
                p0.lemma_wf();
                lemma_says_end(id, cv.off, cv.data, cv.fin);
                lemma_gained_one(p0.flight_spec(), p.flight_spec(), out@.last()@, id);
                lemma_cuts_one(p0, *p, id, cv, out@.last()@);
                assert(p0.ended_spec() || cv.fin ==> p.ended_spec());
            }
            true
        },
    }
}

/// `poll_frames_ensures` reads no poll cursor: a state differing only in it keeps the relation (`poll_frames_b`'s
/// last step).
proof fn lemma_cursor_post(s0: Streams, s1: Streams, s2: Streams, budget: usize, o0: Seq<Frame>, o1: Seq<Frame>)
    requires
        Streams::poll_frames_ensures(s0, s1, budget, o0, o1),
        s2 == (Streams { cursor: s2.cursor, ..s1 }),
    ensures
        Streams::poll_frames_ensures(s0, s2, budget, o0, o1),
        forall|j: u64| #[trigger] s2.rx_spec(j) == s1.rx_spec(j),
        hist_quiet(s1, s2),
{
    lemma_tidy_same(s1, s2);
    assert(s2.entries == s1.entries && s2.ids == s1.ids && s2.conn_recv == s1.conn_recv && s2.conn_send
        == s1.conn_send && s2.conn_counted == s1.conn_counted && s2.rtr == s1.rtr && s2.removed == s1.removed
        && s2.resets == s1.resets && s2.gone == s1.gone && s2.tx_gone == s1.tx_gone && s2.q == s1.q && s2.failed
        == s1.failed && s2.rx_bidi == s1.rx_bidi && s2.rx_uni == s1.rx_uni && s2.tx_bidi == s1.tx_bidi && s2.tx_uni
        == s1.tx_uni && s2.rx_conn == s1.rx_conn);
    assert(s2.wf());
    assert(s2.tx_held() == s1.tx_held() && s2.tx_sent() == s1.tx_sent());
    assert(s2.conn_recv_spec() == s1.conn_recv_spec() && s2.conn_send_spec() == s1.conn_send_spec());
    assert forall|j: u64| #[trigger] s2.tx_part(j) == s1.tx_part(j) by {}
    assert forall|j: u64| #[trigger] s2.tx_out(j) == s1.tx_out(j) by {}
    assert forall|j: u64| #[trigger] s2.reset_rec(j) == s1.reset_rec(j) by {}
    assert forall|j: u64| #[trigger] s2.send_reset(j) == s1.send_reset(j) by {}
    assert forall|j: u64| #[trigger] s2.is_removed(j) == s1.is_removed(j) by {}
    assert forall|j: u64| #[trigger] s2.rx_trace(j) == s1.rx_trace(j) by {}
    assert forall|j: u64| #[trigger] s2.rx_spec(j) == s1.rx_spec(j) by {
        assert(s2.rx_window(j) == s1.rx_window(j));
    }
    lemma_tops_refl(s1, s2);
    lemma_turn_same(s1, s2);
    lemma_hist_same(s1, s2, ISet::empty());
    let fresh = frames_view(o1.skip(o0.len() as int));
    assert forall|j: u64| #[trigger] s2.let_go(j) == s0.let_go(j) by {
        assert(s2.tx_out(j) == s1.tx_out(j));
        assert(s1.let_go(j) == s0.let_go(j));
    }
    assert forall|j: u64| #[trigger] s2.tx_flight(j) == s1.tx_flight(j) by {
        assert(s2.tx_out(j) == s1.tx_out(j));
    }
    assert(tx_gained(s0, s2, fresh));
    lemma_credits_sent_same(s0, s1, s2, fresh);
    assert forall|k: int| 0 <= k < o1.skip(o0.len() as int).len() implies tx_ok(s2, (#[trigger] o1.skip(o0.len() as int)[k])@) by {
        assert(tx_ok(s1, o1.skip(o0.len() as int)[k]@));
    }
}

/// The send state of an entry's sending part.
spec fn sstate(e: Entry) -> Option<SendState> {
    match e.send {
        Some(p) => Some(p.state()),
        None => None,
    }
}

/// The state during `poll_frames` against the one at its start: still `wf`, with the same
/// entries (by ID), records, peer streams and receive-side states and events.
spec fn kept(s0: Streams, s: Streams) -> bool {
    &&& s0.wf()
    &&& s.wf()
    &&& s.failed == s0.failed
    &&& s.removed == s0.removed
    &&& s.resets == s0.resets
    &&& s.fins == s0.fins
    &&& s.released == s0.released
    &&& s.grants == s0.grants
    &&& s.marks@.heard == s0.marks@.heard
    &&& ends_up(s0, s)
    &&& forall|b: bool| #[trigger] s0.ids.peer_limit_spec(b) <= s.ids.peer_limit_spec(b)
    &&& inits_kept(s0, s)
    &&& s.rx_bidi == s0.rx_bidi
    &&& s.rx_uni == s0.rx_uni
    &&& s.rx_conn == s0.rx_conn
    &&& s.q == s0.q
    &&& s.tx_held() <= s0.tx_held()
    &&& s.entries@.len() == s0.entries@.len()
    &&& forall|k: int|
        0 <= k < s.entries@.len() ==> (#[trigger] s.entries@[k]).id == s0.entries@[k].id
    &&& forall|b: bool| #[trigger] s.ids.peer_opened_spec(b) == s0.ids.peer_opened_spec(b)
    &&& forall|j: u64| #[trigger]
        s.rx_spec(j).state == s0.rx_spec(j).state && s.rx_spec(j).stopped == s0.rx_spec(
            j,
        ).stopped && s.rx_spec(j).events == s0.rx_spec(j).events && s.rx_spec(j).taken == s0.rx_spec(j).taken
            && s.rx_spec(j).stop_ev == s0.rx_spec(j).stop_ev && rx_part_kept(s0.rx_spec(j), s.rx_spec(j))
}

/// The pieces in flight of an entry's sending part.
spec fn sflight(e: Entry) -> Option<(bool, Set<(u64, u64)>)> {
    match e.send {
        Some(p) => Some((p.state() is ResetRecvd, p.flight_spec())),
        None => None,
    }
}

/// The most an entry's sending part sent.
spec fn stop_of(e: Entry) -> Option<u64> {
    match e.send {
        Some(p) => Some(p.sent_end_spec()),
        None => None,
    }
}

/// Every sending part is in the state it had at the start, with the same pieces in flight and nothing more sent.
spec fn sends_same(s0: Streams, s: Streams) -> bool {
    &&& forall|k: int|
        0 <= k < s.entries@.len() ==> sstate(#[trigger] s.entries@[k]) == sstate(s0.entries@[k])
    &&& forall|k: int|
        0 <= k < s.entries@.len() ==> sflight(#[trigger] s.entries@[k]) == sflight(s0.entries@[k])
    &&& forall|k: int|
        0 <= k < s.entries@.len() ==> stop_of(#[trigger] s.entries@[k]) == stop_of(s0.entries@[k])
}

/// No frame of `out` from `n` on has a piece: the control frames (D10 (b)).
spec fn no_piece(out: Seq<Frame>, n: int) -> bool {
    forall|k: int| n <= k < out.len() ==> piece_of(#[trigger] out[k]@) is None && !(out[k]@ is Stream)
}

#[verifier::spinoff_prover]
proof fn lemma_no_piece(out: Seq<Frame>, n: int)
    requires
        0 <= n <= out.len(),
        no_piece(out, n),
    ensures
        frame_pieces(frames_view(out.skip(n))) == Multiset::<PieceKey>::empty(),
        forall|f: SpecFrame| #[trigger] frame_set(frames_view(out.skip(n))).contains(f) ==> !(f is Stream),
{
    let v = frames_view(out.skip(n));
    assert forall|f: SpecFrame| #[trigger] frame_set(v).contains(f) implies !(f is Stream) by {
        let i = choose|i: int| 0 <= i < v.len() && v[i] == f;
        assert(v[i] == out[n + i]@);
    }
    assert forall|i: int| 0 <= i < v.len() implies piece_of(#[trigger] v[i]) is None by {
        assert(v[i] == out[n + i]@);
    }
    lemma_frame_pieces_none(v);
}

/// `sends_same` with the same IDs at each index: every stream's flight as at the start.
#[verifier::spinoff_prover]
proof fn lemma_flights_same(s0: Streams, s: Streams)
    requires
        kept(s0, s),
        sends_same(s0, s),
    ensures
        forall|j: u64| #[trigger] s.tx_out(j) == s0.tx_out(j),
        tops_kept(s0, s),
{
    assert forall|k: int| 0 <= k < s.entries@.len() implies top_from(s0, #[trigger] s.entries@[k]) by {
        lemma_part_at(s0, k);
        assert(stop_of(s.entries@[k]) == stop_of(s0.entries@[k]));
    }
    lemma_tops_entries(s0, s);
    assert forall|j: u64| #[trigger] s.tx_out(j) == s0.tx_out(j) by {
        if has_id(s.entries@, j) {
            let k = choose|k: int| 0 <= k < s.entries@.len() && (#[trigger] s.entries@[k]).id == j;
            lemma_part_at(s, k);
            lemma_part_at(s0, k);
            assert(sflight(s.entries@[k]) == sflight(s0.entries@[k]));
        } else if has_id(s0.entries@, j) {
            let k = choose|k: int| 0 <= k < s0.entries@.len() && (#[trigger] s0.entries@[k]).id == j;
            assert(s.entries@[k].id == j);
        }
    }
}

/// A receiving part's spec after at most one more Credit or Stop input `i`: the same but
/// for the limit or the stop flag.
proof fn lemma_ctl(r0: RecvStream, r1: RecvStream, i: SpecRecvIn)
    requires
        r0.wf(),
        r1.id_spec() == r0.id_spec(),
        r1.window_spec() == r0.window_spec(),
        i is Stop || i is Credit,
        r1.trace() == r0.trace() || r1.trace() == r0.trace().push(i),
    ensures
        r1.rfc().state == r0.rfc().state,
        r1.rfc().events == r0.rfc().events,
        counted(r1.rfc()) == counted(r0.rfc()),
        retired(r1.rfc()) == retired(r0.rfc()),
        credited(r1.rfc()) == credited(r0.rfc()),
        r1.rfc().taken == r0.rfc().taken,
        r1.rfc().stop_ev == r0.rfc().stop_ev,
        rx_part_same(r0.rfc(), r1.rfc()),
        (r1.trace() == r0.trace() || i is Credit) ==> rx_part_kept(r0.rfc(), r1.rfc()),
        recv_ready(r1.rfc()) == recv_ready(r0.rfc()),
        recv_pending(r1.rfc()) == recv_pending(r0.rfc()),
        (r1.trace() == r0.trace() || i is Credit) ==> r1.rfc().stopped == r0.rfc().stopped,
        r1.trace() == r0.trace().push(i) && i is Stop ==> r1.rfc().stopped,
        lagging(r0.rfc()) ==> lagging(r1.rfc()),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    reveal(rfc_recv_step);
    r0.lemma_wf();
    lemma_recv_push(r0.id_spec(), r0.window_spec(), r0.trace(), i);
    lemma_credited_push(r0.id_spec(), r0.window_spec(), r0.trace(), i);
    lemma_stop_ev_push(r0.id_spec(), r0.window_spec(), r0.trace(), i);
    lemma_ins_push(r0.id_spec(), r0.window_spec(), r0.trace(), i);
    if r1.trace() == r0.trace().push(i) {
        assert(r1.trace().len() == r0.trace().len() + 1);
    }
}

/// Entry `i` replaced by `ne` (same ID), with the trace record following its receiving part and
/// `resets` its sending part, and the bytes sent charged to `conn_send`: `wf` again.
/// EVCAP-R2b: `apply_send` left entry `id`'s receiving part as it was, or (`stop`: the peer's STOP_SENDING freshly
/// reset the sending part) with `PeerStop` appended; so the traces are `stop_ins`'s.
proof fn lemma_send_stop_trace(s0: Streams, s1: Streams, f: SpecFrame, id: u64, e0: Entry, ne: Entry, stop: bool)
    requires
        f is StopSending || f is MaxStreamData,
        frame_stream_id(f) == Some(id),
        id % 4 == 0 || id % 4 == 3,
        (e0.recv is Some) == (id % 4 == 0),
        e0.recv matches Some(r) ==> s0.rx_trace(id) == r.trace(),
        s1.rtr@ == match ne.recv {
            Some(r) => s0.rtr@.insert(id, r.trace()),
            None => s0.rtr@,
        },
        !stop ==> ne.recv == e0.recv && s1.resets@ == s0.resets@,
        stop ==> f is StopSending && s1.resets@.contains_key(id) && !s0.resets@.contains_key(id),
        stop ==> (ne.recv is Some) == (e0.recv is Some),
        stop && e0.recv is Some ==> ne.recv->0.trace() == e0.recv->0.trace().push(SpecRecvIn::PeerStop),
    ensures
        forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j) + stop_ins(s0, s1, f, j),
{
    assert forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j) + stop_ins(s0, s1, f, j) by {
        if j != id || !(stop && e0.recv is Some) {
            assert(stop_ins(s0, s1, f, j) =~= Seq::<SpecRecvIn>::empty());
            assert(s0.rx_trace(j) + Seq::<SpecRecvIn>::empty() =~= s0.rx_trace(j));
        } else {
            assert(s0.rx_trace(j).push(SpecRecvIn::PeerStop) =~= s0.rx_trace(j) + seq![SpecRecvIn::PeerStop]);
        }
    }
}

proof fn lemma_swap(s0: Streams, s1: Streams, i: int, ne: Entry)
    requires
        s1.entries.wf(),
        s0.wf(),
        0 <= i < s0.entries@.len(),
        ne.id == s0.entries@[i].id,
        // H34-R1: the flag as it was, or `release` setting it and the id joining `released`.
        ({
            ||| ne.released == s0.entries@[i].released && s1.released == s0.released
            ||| ne.released && s1.released@ == s0.released@.insert(ne.id)
        }),
        spent::entry_lags(s0.entries@[i]) ==> spent::entry_lags(ne),
        entry_ok(ne, s0.rx_bidi, s0.rx_uni),
        swap_grants(s0, s1, s0.entries@[i], ne),
        marks_by(s0.marks@, s1.marks@, Some(ne.id)),
        ent_claims_kept(s0.entries@[i], ne) && s1.marks@ == s0.marks@ || ent_told(ne, s1.marks@),
        s1.entries@ == s0.entries@.update(i, ne),
        s1.rtr@ == match ne.recv {
            Some(r) => s0.rtr@.insert(ne.id, r.trace()),
            None => s0.rtr@,
        },
        val(ne, 0) == val(s0.entries@[i], 0),
        val(ne, 1) == val(s0.entries@[i], 1),
        s1.conn_send.wf(),
        s1.conn_send.used_spec() + val(s0.entries@[i], 8) == s0.conn_send.used_spec() + val(ne, 8),
        val(ne, 9) <= val(s0.entries@[i], 9) || sum(s0.entries@, 9) - val(s0.entries@[i], 9) + val(
            ne,
            9,
        ) <= MAX_SEND_BUFFER,
        forall|y: u64|
            y != ne.id ==> #[trigger] s1.resets@.contains_key(y) == s0.resets@.contains_key(y)
                && s1.resets@[y] == s0.resets@[y],
        s0.resets@.contains_key(ne.id) ==> s1.resets@.contains_key(ne.id),
        s0.resets@.contains_key(ne.id) ==> size_stands(s0.entries@[i], ne),
        ne.send matches Some(p) ==> (p.reset_spec() matches Some(c) ==> s1.resets@.contains_key(
            ne.id,
        ) && s1.resets@[ne.id].0 == c.0) && (s1.resets@.contains_key(ne.id) ==> p.reset_spec()
            is Some),
        // QS-4b: the FIN records only grow, and a FIN written here is recorded.
        hist_grown(s0.fins@, s1.fins@, ne.id),
        s1.fins == s0.fins && wrote_kept(s0.entries@[i], ne) || wrote_ok(ne, s1.fins@),
        fin_of(ne) ==> fin_of(s0.entries@[i]) || s1.fins@.fins.contains(ne.id),
        s1.ids == s0.ids,
        s1.conn_recv == s0.conn_recv,
        s1.conn_counted == s0.conn_counted,
        s1.rx_conn == s0.rx_conn,
        s1.rx_bidi == s0.rx_bidi,
        s1.rx_uni == s0.rx_uni,
        s1.tx_bidi == s0.tx_bidi,
        s1.tx_uni == s0.tx_uni,
        s1.failed == s0.failed,
        s1.removed == s0.removed,
        s1.gone == s0.gone,
        s1.tx_gone == s0.tx_gone,
        // The queue: as it was, or the entry's id appended as it becomes queued (a reset's slot, D10 (e)).
        ({
            ||| s1.q == s0.q && qkeep(s0.entries@[i], ne)
            ||| s1.q.wf() && s1.q@ == s0.q@.push(ne.id) && !s0.entries@[i].queued && ne.queued && (ne.recv is Some
                || etd(ne)) && (etd(s0.entries@[i]) ==> etd(ne))
        }),
    ensures
        s1.wf(),
        ends_up(s0, s1),
        s1.tx_held() == s0.tx_held() - val(s0.entries@[i], 9) + val(ne, 9),
        s1.td_weight() == s0.td_weight() - val(s0.entries@[i], 11) + val(ne, 11),
        forall|j: u64| j != ne.id ==> #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
        ne.recv matches Some(r) ==> s1.rx_spec(ne.id) == r.rfc(),
        ne.recv is None ==> s1.rx_trace(ne.id) == s0.rx_trace(ne.id),
        s0.entries@[i].recv matches Some(r) ==> s0.rx_spec(ne.id) == r.rfc(),
        forall|k: int|
            0 <= k < s1.entries@.len() && k != i ==> #[trigger] s1.entries@[k] == s0.entries@[k],
        stop_of(ne) == stop_of(s0.entries@[i]) ==> hist::tops_kept(s0, s1),
{
    spent::lemma_spent_update(s0.entries@, i, ne, s0.conn_recv, s0.conn_counted);
    lemma_told_conn(s0);
    lemma_told_ent(s0, i);
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let a = s0.entries@;
    assert(entry_ok(a[i], s0.rx_bidi, s0.rx_uni));
    assert(!s0.removed@.contains(ne.id));
    lemma_update(s0, i, ne, s1.rtr@, s1.resets@);
    if ne.recv is Some {
        assert(val(ne, 0) == counted(ne.recv->0.rfc()) && val(a[i], 0) == counted(a[i].recv->0.rfc()));
        lemma_wf_credit_step(s0.rtr@, ne.id, a[i].recv->0, ne.recv->0, s0.conn_counted as nat, s0.conn_counted as nat);
    }
    lemma_wrote_part(a, i, s0.resets@, s0.removed@, s0.fins@);
    assert(created(s0.ids, a[i].id));
    lemma_wrote_grown(s0.ids, s0.fins@, s1.fins@, ne.id);
    lemma_fins_update(a, i, ne, s0.resets@, s1.resets@, s0.removed@, s0.fins@, s1.fins@);
    lemma_rel_flag(a, i, s0.removed@, s0.released@);
    lemma_rel_update(a, i, ne, s0.removed@, s0.released@, s1.released@);
    lemma_grants_update(s0, s1, i, ne);
    lemma_sum_update(a, i, ne, 0);
    lemma_sum_update(a, i, ne, 1);
    lemma_sum_update(a, i, ne, 4);
    lemma_sum_update(a, i, ne, 6);
    lemma_sum_update(a, i, ne, 8);
    lemma_sum_update(a, i, ne, 9);
    lemma_sum_update(a, i, ne, 11);
    lemma_sum_w_nonneg(s1.entries@);
    lemma_sum_w_nonneg(a);
    assert(val(ne, 4) == val(a[i], 4) && val(ne, 6) == val(a[i], 6));
    s0.ids.lemma_wf();
    lemma_queue_step(s0, i, ne, s1.q);
    if stop_of(ne) == stop_of(s0.entries@[i]) {
        lemma_part_at(s0, i);
        hist::lemma_tops_swap(s0, s1, i);
    }
}

/// `recv_op_at`'s proof once entry `i` (`e0`) is back as `ne`, its receiving part moved by one control operation
/// (`lemma_ctl`'s facts; `ctl_only`: no Credit input): `wf`, `kept`, `out_tx` and the traces (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_recv_op_post(
    s0: Streams,
    s1: Streams,
    s2: Streams,
    i: int,
    e0: Entry,
    ne: Entry,
    n: int,
    o: Seq<Frame>,
    ctl_only: bool,
)
    requires
        kept(s0, s1),
        0 <= i < s1.entries@.len(),
        out_tx(s1, n, o),
        e0 == s1.entries@[i],
        s2.entries@ == s1.entries@.update(i, ne),
        ne.id == e0.id,
        ne.released == e0.released,
        ne.send == e0.send,
        ne.queued == e0.queued,
        ne.recv is Some == e0.recv is Some,
        e0.recv is None ==> s2.rtr@ == s1.rtr@,
        ne.recv matches Some(r) ==> {
            let r0 = e0.recv->0;
            &&& s2.rtr@ == s1.rtr@.insert(ne.id, r.trace())
            &&& r.wf()
            &&& r.id_spec() == r0.id_spec()
            &&& r.window_spec() == r0.window_spec()
            &&& r.rfc().state == r0.rfc().state
            &&& r.rfc().events == r0.rfc().events
            &&& stop_stays(r0.rfc(), r.rfc())
            &&& r.rfc().stopped == r0.rfc().stopped
            &&& r.rfc().taken == r0.rfc().taken
            &&& r.rfc().stop_ev == r0.rfc().stop_ev
            &&& rx_part_kept(r0.rfc(), r.rfc())
            &&& counted(r.rfc()) == counted(r0.rfc())
            &&& retired(r.rfc()) == retired(r0.rfc())
            &&& credited(r.rfc()) == credited(r0.rfc())
            &&& recv_ready(r.rfc()) == recv_ready(r0.rfc())
            &&& ctl_only ==> r.trace() == r0.trace()
        },
        ne.recv matches Some(r) ==> {
            let r0 = e0.recv->0;
            &&& spent_ok(r0) ==> spent_ok(r)
            &&& lagging(r0.rfc()) ==> lagging(r.rfc())
        },
        s2.entries.wf(),
        s2 == (Streams { entries: s2.entries, rtr: s2.rtr, marks: s2.marks, ..s1 }),
        marks_by(s1.marks@, s2.marks@, None),
        s2.marks@.heard == s1.marks@.heard,
        ent_claims_kept(s1.entries@[i], ne) && s2.marks@ == s1.marks@ || ent_told(ne, s2.marks@),
    ensures
        out_tx(s2, n, o),
        kept(s0, s2),
        sends_same(s0, s1) ==> sends_same(s0, s2),
        forall|j: u64| j != e0.id ==> #[trigger] s2.rx_trace(j) == s1.rx_trace(j),
        ctl_only ==> forall|j: u64| #[trigger] s2.rx_trace(j) == s1.rx_trace(j),
        s2.td_weight() == s1.td_weight(),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let id = e0.id;
    assert(entry_ok(e0, s1.rx_bidi, s1.rx_uni));
    lemma_sum_update(s1.entries@, i, ne, 11);
    lemma_swap(s1, s2, i, ne);
    lemma_swap_kept(s0, s1, s2, i, ne);
    assert forall|j: u64| stop_stays(s1.rx_spec(j), #[trigger] s2.rx_spec(j)) by {
        assert(s2.rx_window(j) == s1.rx_window(j));
        if j == id && ne.recv is Some {
            assert(s1.rtr@[id] == e0.recv->0.trace());
        } else {
            assert(s2.rx_trace(j) == s1.rx_trace(j));
        }
    }
    lemma_tx_grows(s1, s2, i, n, o);
    if ctl_only {
        assert forall|j: u64| #[trigger] s2.rx_trace(j) == s1.rx_trace(j) by {
            if j == id && ne.recv is Some {
                assert(s1.rtr@[id] == e0.recv->0.trace());
            }
        }
    }
}

/// `recv_op_at`'s step on the limits enforced (`credit_tx`), after `lemma_recv_op_post`: with `credit`, the entry's
/// MAX_STREAM_DATA, the last frame of `o`, was committed; else none moved.
#[verifier::spinoff_prover]
proof fn lemma_recv_op_credit(
    s0: Streams,
    s1: Streams,
    s2: Streams,
    i: int,
    ne: Entry,
    n: int,
    o: Seq<Frame>,
    credit: bool,
)
    requires
        s1.wf(),
        0 <= i < s1.entries@.len(),
        ne.id == s1.entries@[i].id,
        0 <= n <= o.len(),
        s2 == (Streams { entries: s2.entries, rtr: s2.rtr, marks: s2.marks, ..s1 }),
        s2.marks@ == if credit { s1.marks@.sent(o.last()@) } else { s1.marks@ },
        forall|j: u64| j != ne.id ==> #[trigger] s2.rx_trace(j) == s1.rx_trace(j),
        tidy_kept(s1, s2),
        !credit ==> credit_tx(s0, s1, n, o) && forall|j: u64| #[trigger] s2.rx_trace(j) == s1.rx_trace(j),
        credit ==> n < o.len() && credit_tx(s0, s1, n, o.drop_last()) && (s1.entries@[i].recv matches Some(r)
            && r.pending_credit_spec() matches Some(v) && o.last()@ == (SpecFrame::MaxStreamData {
            stream_id: ne.id,
            max: v,
        }) && s2.rtr@ == s1.rtr@.insert(ne.id, r.trace().push(SpecRecvIn::Credit { limit: v as nat }))),
    ensures
        credit_tx(s0, s2, n, o),
{
    reveal(wf_entries);
    assert forall|j: u64| j != ne.id || !credit implies #[trigger] s2.rx_spec(j) == s1.rx_spec(j) by {
        assert(s2.rx_trace(j) == s1.rx_trace(j) && s2.rx_window(j) == s1.rx_window(j));
    }
    if credit {
        let r = s1.entries@[i].recv->0;
        let v = r.pending_credit_spec()->0;
        assert(entry_ok(s1.entries@[i], s1.rx_bidi, s1.rx_uni));
        r.lemma_wf();
        assert(s1.rx_trace(ne.id) == r.trace());
        lemma_recv_push(ne.id, s1.rx_window(ne.id), r.trace(), SpecRecvIn::Credit { limit: v as nat });
        assert(s2.rx_trace(ne.id) == r.trace().push(SpecRecvIn::Credit { limit: v as nat }));
        assert(s2.rx_window(ne.id) == s1.rx_window(ne.id));
        assert(created(s1.ids, ne.id));
        reveal(wf_limits);
        s1.ids.lemma_wf();
        lemma_credit_tx_push(s0, s1, s2, n, o.drop_last(), o.last());
        assert(o.drop_last().push(o.last()) =~= o);
    } else {
        assert(o.subrange(0, o.len() as int) =~= o);
        lemma_credit_tx_other(s0, s1, s2, n, o, o);
    }
}

/// Traces, windows and the connection's credit as in `s1` (`id`'s receiving part by its spec): so is every limit.
proof fn lemma_same_rx_limits(s1: Streams, s2: Streams, id: u64)
    requires
        s2.rx_bidi == s1.rx_bidi,
        s2.rx_uni == s1.rx_uni,
        s2.rx_spec(id) == s1.rx_spec(id),
        forall|j: u64| j != id ==> #[trigger] s2.rx_trace(j) == s1.rx_trace(j),
    ensures
        forall|j: u64| #[trigger] s2.rx_spec(j) == s1.rx_spec(j),
{
    assert forall|j: u64| #[trigger] s2.rx_spec(j) == s1.rx_spec(j) by {
        if j != id {
            assert(s2.rx_trace(j) == s1.rx_trace(j) && s2.rx_window(j) == s1.rx_window(j));
        }
    }
}

/// `lemma_swap` during `poll_frames`: `kept` and `sends_same` carry over when the new entry's
/// receive side and send state are as before (up to a Credit input).
proof fn lemma_swap_kept(s0: Streams, s1: Streams, s2: Streams, i: int, ne: Entry)
    requires
        kept(s0, s1),
        0 <= i < s1.entries@.len(),
        ne.id == s1.entries@[i].id,
        s2.resets == s1.resets,
        s2.fins == s1.fins,
        s2.released == s1.released,
        s2.q == s1.q,
        s2.wf(),
        forall|j: u64| j != ne.id ==> #[trigger] s2.rx_trace(j) == s1.rx_trace(j),
        ne.recv matches Some(r) ==> s2.rx_spec(ne.id) == r.rfc(),
        ne.recv is None ==> s2.rx_trace(ne.id) == s1.rx_trace(ne.id),
        s1.entries@[i].recv matches Some(r) ==> s1.rx_spec(ne.id) == r.rfc(),
        ne.recv is Some == s1.entries@[i].recv is Some,
        ne.recv matches Some(r) ==> (r.rfc().state == s1.entries@[i].recv->0.rfc().state
            && r.rfc().stopped == s1.entries@[i].recv->0.rfc().stopped && r.rfc().events
            == s1.entries@[i].recv->0.rfc().events && r.rfc().taken == s1.entries@[i].recv->0.rfc().taken
            && r.rfc().stop_ev == s1.entries@[i].recv->0.rfc().stop_ev && rx_part_kept(s1.entries@[i].recv->0.rfc(), r.rfc())),
        forall|k: int|
            0 <= k < s2.entries@.len() && k != i ==> #[trigger] s2.entries@[k] == s1.entries@[k],
        s2.entries@.len() == s1.entries@.len(),
        s2.entries@[i] == ne,
        s2.ids == s1.ids,
        s2.failed == s1.failed,
        s2.removed == s1.removed,
        s2.grants == s1.grants,
        s2.marks@.heard == s1.marks@.heard,
        ends_up(s1, s2),
        s2.rx_bidi == s1.rx_bidi,
        s2.rx_uni == s1.rx_uni,
        s2.rx_conn == s1.rx_conn,
        s2.tx_held() <= s1.tx_held(),
    ensures
        kept(s0, s2),
        sends_same(s0, s1) && sstate(ne) == sstate(s1.entries@[i]) && sflight(ne) == sflight(s1.entries@[i]) && stop_of(ne) == stop_of(s1.entries@[i])
            ==> sends_same(s0, s2),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    assert forall|k: int| 0 <= k < s2.entries@.len() implies (#[trigger] s2.entries@[k]).id
        == s0.entries@[k].id by {
        if k != i {
            assert(s2.entries@[k] == s1.entries@[k]);
        }
    }
    assert forall|j: u64| #[trigger]
        s2.rx_spec(j).state == s0.rx_spec(j).state && s2.rx_spec(j).stopped == s0.rx_spec(
            j,
        ).stopped && s2.rx_spec(j).events == s0.rx_spec(j).events && s2.rx_spec(j).taken == s0.rx_spec(j).taken
            && s2.rx_spec(j).stop_ev == s0.rx_spec(j).stop_ev && rx_part_kept(s0.rx_spec(j), s2.rx_spec(j)) by {
        assert(s1.rx_spec(j).state == s0.rx_spec(j).state);
        if j != ne.id {
            assert(s2.rx_trace(j) == s1.rx_trace(j));
        } else if ne.recv is None {
            assert(s2.rx_trace(j) == s1.rx_trace(j));
        } else {
            assert(s2.rx_spec(j) == ne.recv->0.rfc());
            assert(s1.rx_spec(j) == s1.entries@[i].recv->0.rfc());
        }
    }
    if sends_same(s0, s1) && sstate(ne) == sstate(s1.entries@[i]) && sflight(ne) == sflight(s1.entries@[i]) && stop_of(ne) == stop_of(s1.entries@[i]) {
        assert forall|k: int| 0 <= k < s2.entries@.len() implies sstate(#[trigger] s2.entries@[k])
            == sstate(s0.entries@[k]) by {
            if k != i {
                assert(s2.entries@[k] == s1.entries@[k]);
            }
        }
        assert forall|k: int| 0 <= k < s2.entries@.len() implies sflight(#[trigger] s2.entries@[k])
            == sflight(s0.entries@[k]) by {
            if k != i {
                assert(s2.entries@[k] == s1.entries@[k]);
            }
        }
        assert forall|k: int| 0 <= k < s2.entries@.len() implies stop_of(#[trigger] s2.entries@[k])
            == stop_of(s0.entries@[k]) by {
            if k != i {
                assert(s2.entries@[k] == s1.entries@[k]);
            }
        }
    }
}

/// The sending part of the entry at `k` is `tx_part` of its ID.
proof fn lemma_part_at(s: Streams, k: int)
    requires
        s.wf(),
        0 <= k < s.entries@.len(),
    ensures
        s.tx_part(s.entries@[k].id) == s.entries@[k].send,
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let a = s.entries@;
    let id = a[k].id;
    assert(has_id(a, id));
    let k2 = choose|k2: int| 0 <= k2 < a.len() && (#[trigger] a[k2]).id == id;
    if k2 != k {
        assert(a[k2].id != a[k].id);
    }
}

proof fn lemma_rx_part_at(s: Streams, k: int)
    requires
        s.wf(),
        0 <= k < s.entries@.len(),
    ensures
        s.rx_part(s.entries@[k].id) == s.entries@[k].recv,
{
    reveal(wf_entries);
    let a = s.entries@;
    let id = a[k].id;
    assert(has_id(a, id));
    let k2 = choose|k2: int| 0 <= k2 < a.len() && (#[trigger] a[k2]).id == id;
    if k2 != k {
        assert(a[k2].id != a[k].id);
    }
}

/// Every entry's ID is a stream ID (§2.1: at most 2^62 - 1).
proof fn lemma_id_bound(s: Streams, k: int)
    requires
        s.wf(),
        0 <= k < s.entries@.len(),
    ensures
        s.entries@[k].id <= VARINT_MAX,
        s.entries@[k].recv is Some ==> s.ids.peer_created_spec(s.entries@[k].id),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    s.ids.lemma_wf();
    assert(MAX_STREAMS_LIMIT == 0x1000_0000_0000_0000) by (compute_only);
    assert(created(s.ids, s.entries@[k].id));
    assert(entry_ok(s.entries@[k], s.rx_bidi, s.rx_uni));
}

/// A receiving part at entry `k` during `poll_frames` is a live peer stream whose spec matches
/// the starting state's.
proof fn lemma_rx_entry(s0: Streams, s: Streams, k: int)
    requires
        kept(s0, s),
        0 <= k < s.entries@.len(),
        s.entries@[k].recv is Some,
    ensures
        ({
            let id = s.entries@[k].id;
            let r = s.entries@[k].recv->0;
            &&& id <= VARINT_MAX
            &&& r.wf()
            &&& s.rx_spec(id) == r.rfc()
            &&& s0.rx_live(id)
            &&& s0.rx_spec(id).state == r.rfc().state
            &&& s0.rx_spec(id).stopped == r.rfc().stopped
        }),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let id = s.entries@[k].id;
    lemma_id_bound(s, k);
    assert(entry_ok(s.entries@[k], s.rx_bidi, s.rx_uni));
    assert(!s.removed@.contains(id));
    s.ids.lemma_wf();
    s0.ids.lemma_wf();
    assert(s.ids.peer_opened_spec(id % 4 == 0) == s0.ids.peer_opened_spec(id % 4 == 0));
    assert(s.rx_spec(id).state == s0.rx_spec(id).state);
}

impl Streams {
    /// Our next unidirectional stream is `id`, within the peer's limit.
    pub open spec fn uni_openable(&self, id: u64) -> bool {
        let u = self.ids_spec().local_uni_spec();
        &&& id % 4 == 3
        &&& id / 4 == u.used_spec()
        &&& u.available_spec() > 0
        &&& id / 4 < OPEN_UNI
    }

}

/// Another id's sending part is untouched by a swap at `i`.
proof fn lemma_part_other(s0: Streams, s1: Streams, i: int, j: u64)
    requires
        s0.wf(),
        s1.wf(),
        0 <= i < s0.entries@.len(),
        s1.entries@ == s0.entries@.update(i, s1.entries@[i]),
        s1.entries@[i].id == s0.entries@[i].id,
        j != s0.entries@[i].id,
    ensures
        s1.tx_part(j) == s0.tx_part(j),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    if has_id(s0.entries@, j) {
        let k = choose|k: int| 0 <= k < s0.entries@.len() && (#[trigger] s0.entries@[k]).id == j;
        assert(s1.entries@[k] == s0.entries@[k]);
        lemma_part_at(s0, k);
        lemma_part_at(s1, k);
    } else {
        assert(!has_id(s1.entries@, j)) by {
            if has_id(s1.entries@, j) {
                let k = choose|k: int| 0 <= k < s1.entries@.len() && (#[trigger] s1.entries@[k]).id == j;
                assert(s1.entries@[k] == s0.entries@[k]);
            }
        }
    }
}

/// `lemma_part_other` for the receiving parts.
proof fn lemma_rx_part_other(s0: Streams, s1: Streams, i: int, j: u64)
    requires
        s0.wf(),
        s1.wf(),
        0 <= i < s0.entries@.len(),
        s1.entries@ == s0.entries@.update(i, s1.entries@[i]),
        s1.entries@[i].id == s0.entries@[i].id,
        j != s0.entries@[i].id,
    ensures
        s1.rx_part(j) == s0.rx_part(j),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    if has_id(s0.entries@, j) {
        let k = choose|k: int| 0 <= k < s0.entries@.len() && (#[trigger] s0.entries@[k]).id == j;
        assert(s1.entries@[k] == s0.entries@[k]);
        lemma_rx_part_at(s0, k);
        lemma_rx_part_at(s1, k);
    } else {
        assert(!has_id(s1.entries@, j)) by {
            if has_id(s1.entries@, j) {
                let k = choose|k: int| 0 <= k < s1.entries@.len() && (#[trigger] s1.entries@[k]).id == j;
                assert(s1.entries@[k] == s0.entries@[k]);
            }
        }
    }
}

/// A swap at `i` that keeps the entry's sending part keeps every stream's RESET_STREAM pending and every other
/// stream's STOP_SENDING; one that keeps its receiving part too keeps `id`'s (ruling RSF-R2: `stop_sending`, `release`).
proof fn lemma_swap_pending(s0: Streams, s1: Streams, i: int)
    requires
        s0.wf(),
        s1.wf(),
        0 <= i < s0.entries@.len(),
        s1.entries@ == s0.entries@.update(i, s1.entries@[i]),
        s1.entries@[i].id == s0.entries@[i].id,
        s1.entries@[i].send == s0.entries@[i].send,
    ensures
        forall|j: u64| #[trigger] s1.reset_pending(j) == s0.reset_pending(j),
        forall|j: u64| j != s0.entries@[i].id ==> #[trigger] s1.stop_pending(j) == s0.stop_pending(j),
        s1.entries@[i].recv == s0.entries@[i].recv ==> forall|j: u64| #[trigger] s1.stop_pending(j)
            == s0.stop_pending(j),
{
    let id = s0.entries@[i].id;
    lemma_part_at(s0, i);
    lemma_part_at(s1, i);
    lemma_rx_part_at(s0, i);
    lemma_rx_part_at(s1, i);
    assert forall|j: u64| #[trigger] s1.reset_pending(j) == s0.reset_pending(j) by {
        if j != id {
            lemma_part_other(s0, s1, i, j);
        }
    }
    assert forall|j: u64| j != id implies #[trigger] s1.stop_pending(j) == s0.stop_pending(j) by {
        lemma_rx_part_other(s0, s1, i, j);
    }
    if s1.entries@[i].recv == s0.entries@[i].recv {
        assert forall|j: u64| #[trigger] s1.stop_pending(j) == s0.stop_pending(j) by {
            if j != id {
                lemma_rx_part_other(s0, s1, i, j);
            }
        }
    }
}

/// A swap at `i` that keeps the part's reservation keeps the connection's sum.
proof fn lemma_held_same(s0: Streams, s1: Streams, i: int)
    requires
        0 <= i < s0.entries@.len(),
        s1.entries@ == s0.entries@.update(i, s1.entries@[i]),
        val(s1.entries@[i], 9) == val(s0.entries@[i], 9),
    ensures
        s1.tx_held() == s0.tx_held(),
{
    lemma_sum_update(s0.entries@, i, s1.entries@[i], 9);
}

/// `lemma_swap` for an entry whose receiving part is unchanged and whose sending part kept its
/// bytes sent and its reset: no record changes.
proof fn lemma_swap_same_rx(s0: Streams, s1: Streams, i: int, ne: Entry)
    requires
        s1.entries.wf(),
        s0.wf(),
        0 <= i < s0.entries@.len(),
        ne.id == s0.entries@[i].id,
        ne.recv == s0.entries@[i].recv,
        ne.queued == s0.entries@[i].queued,
        ne.released == s0.entries@[i].released,
        ne.send is Some == s0.entries@[i].send is Some,
        ne.send matches Some(p) ==> p.wf() && p.sent_end_spec() == s0.entries@[i].send->0.sent_end_spec()
            && p.max_spec() == s0.entries@[i].send->0.max_spec() && p.reset_spec() == s0.entries@[i].send->0.reset_spec() && p.held_spec()
            <= s0.entries@[i].send->0.held_spec() && p.td_nodes() == s0.entries@[i].send->0.td_nodes()
            && p.td_window() == s0.entries@[i].send->0.td_window()
            && p.fin_written_spec() == s0.entries@[i].send->0.fin_written_spec()
            && p.all_written() == s0.entries@[i].send->0.all_written(),
        marks_by(s0.marks@, s1.marks@, Some(ne.id)),
        ent_claims_kept(s0.entries@[i], ne) && s1.marks@ == s0.marks@ || ent_told(ne, s1.marks@),
        s1.entries@ == s0.entries@.update(i, ne),
        s1 == (Streams { entries: s1.entries, marks: s1.marks, ..s0 }),
    ensures
        s1.wf(),
        s1.tx_held() <= s0.tx_held(),
        s1.td_weight() == s0.td_weight() - val(s0.entries@[i], 11) + val(ne, 11),
        forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
        ne.recv matches Some(r) ==> s1.rx_spec(ne.id) == r.rfc(),
        ne.recv is None ==> s1.rx_trace(ne.id) == s0.rx_trace(ne.id),
        s0.entries@[i].recv matches Some(r) ==> s0.rx_spec(ne.id) == r.rfc(),
        forall|k: int|
            0 <= k < s1.entries@.len() && k != i ==> #[trigger] s1.entries@[k] == s0.entries@[k],
        hist::tops_kept(s0, s1),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    assert(entry_ok(s0.entries@[i], s0.rx_bidi, s0.rx_uni));
    if let Some(r) = ne.recv {
        assert(s0.rtr@.insert(ne.id, r.trace()) =~= s0.rtr@);
    }
    lemma_swap(s0, s1, i, ne);

}

/// A peer stream is open exactly when it has an entry; an entry's flag is in `released`.
proof fn lemma_live_entry(s: Streams, id: u64)
    requires
        s.wf(),
        id % 4 == 0 || id % 4 == 2,
    ensures
        s.rx_live(id) == has_id(s.entries@, id),
        has_id(s.entries@, id) ==> forall|k: int|
            0 <= k < s.entries@.len() && (#[trigger] s.entries@[k]).id == id && s.entries@[k].released ==> s.is_released(id),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    s.ids.lemma_wf();
    if s.rx_live(id) {
        assert(s.rtr@.contains_key(id));
    }
    if has_id(s.entries@, id) {
        let k = choose|k: int| 0 <= k < s.entries@.len() && (#[trigger] s.entries@[k]).id == id;
        assert(created(s.ids, id));
        assert(!s.removed@.contains(id));
    }
    assert forall|k: int| 0 <= k < s.entries@.len() && (#[trigger] s.entries@[k]).id == id && s.entries@[k].released
        implies s.is_released(id) by {
        lemma_rel_flag(s.entries@, k, s.removed@, s.released@);
    }
}

/// `release`'s flag step: entry `i` replaced by its twin with the flag set, its id joining `released`; nothing else moves.
#[verifier::spinoff_prover]
proof fn lemma_release(s0: Streams, s1: Streams, i: int, ne: Entry)
    requires
        s1.entries.wf(),
        s0.wf(),
        0 <= i < s0.entries@.len(),
        ne == (Entry { released: true, ..s0.entries@[i] }),
        s1.entries@ == s0.entries@.update(i, ne),
        s1 == (Streams { entries: s1.entries, released: Ghost(s0.released@.insert(ne.id)), ..s0 }),
    ensures
        s1.wf(),
        s1.tx_held() == s0.tx_held(),
        s1.td_weight() == s0.td_weight(),
        forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
        forall|k: int|
            0 <= k < s1.entries@.len() && k != i ==> #[trigger] s1.entries@[k] == s0.entries@[k],
        hist::tops_kept(s0, s1),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    assert(entry_ok(s0.entries@[i], s0.rx_bidi, s0.rx_uni));
    if let Some(r) = ne.recv {
        assert(s0.rtr@.insert(ne.id, r.trace()) =~= s0.rtr@);
    }
    assert(ne.recv == s0.entries@[i].recv && ne.send == s0.entries@[i].send && ne.queued == s0.entries@[i].queued);
    lemma_swap(s0, s1, i, ne);

}

/// The peer's streams opened and the credit given it stand.
pub(super) open spec fn peer_side_kept(a: StreamIds, b: StreamIds) -> bool {
    forall|x: bool| #[trigger] b.peer_opened_spec(x) == a.peer_opened_spec(x) && b.peer_credit_spec(x) == a.peer_credit_spec(x)
}

/// Opening our next unidirectional stream `e` preserves the invariant.
#[verifier::spinoff_prover]
proof fn lemma_push_local(s0: Streams, s1: Streams, r: int, e: Entry)
    requires
        s0.wf(),
        e.id % 4 == 3,
        !created(s0.ids, e.id),
        s1.ids.wf(),
        s1.ids.local_uni_created_spec(e.id),
        s1.ids.local_uni_spec().used_spec() == e.id / 4 + 1,
        s0.ids.local_uni_spec().used_spec() == e.id / 4,
        s1.ids.local_uni_limit_spec() == s0.ids.local_uni_limit_spec(),
        forall|x: u64| #[trigger] s0.ids.local_uni_created_spec(x) ==> s1.ids.local_uni_created_spec(x),
        peer_side_kept(s0.ids, s1.ids),
        e.recv is None,
        ent_unsaid(e),
        !e.queued,
        !e.released,
        e.send matches Some(p) && p.wf() && p.max_spec() == s0.tx_uni && p.reset_spec() is None && p.sent_end_spec() == 0 && p.td_nodes() == 0,
        // QS-4b: a FIN written is recorded.
        hist_grown(s0.fins@, s1.fins@, e.id),
        s1.fins@.wrote.contains_key(e.id),
        wrote_ok(e, s1.fins@),
        fin_of(e) ==> s1.fins@.fins.contains(e.id),
        sum(s0.entries@, 9) + val(e, 9) <= MAX_SEND_BUFFER,
        0 <= r <= s0.entries@.len(),
        s1.entries@ == s0.entries@.insert(r, e),
        s1.entries.wf(),
        s1 == (Streams { entries: s1.entries, ids: s1.ids, fins: s1.fins, ends: Ghost(s0.ends@.insert(e.id, 0)), ..s0 }),
    ensures
        s1.wf(),
        ends_up(s0, s1),
        forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
        s1.tx_held() == s0.tx_held() + val(e, 9),
        s1.td_weight() == s0.td_weight() + val(e, 11),
        hist::tops_kept(s0, s1),
{
    spent::lemma_spent_insert(s0.entries@, r, e, s0.conn_recv, s0.conn_counted);
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    assert forall|k: int| 0 <= k < s0.entries@.len() implies (#[trigger] s0.entries@[k]).id != e.id by {
        assert(created(s0.ids, s0.entries@[k].id));
    }
    lemma_fins_insert(s0.entries@, r, e, s0.resets@, s0.removed@, s0.fins@, s1.fins@);
    lemma_rel_insert(s0.entries@, r, e, s0.removed@, s0.released@);
    lemma_sum_insert(s0.entries@, r, e, 11);
    lemma_ins_idx(s0.entries@, r, e);
    lemma_sum_w_nonneg(s0.entries@);
    if let Some(p) = e.send {
        lemma_wt(p.ranges_held(), p.td_nodes(), 0, 0);
    }
    let a = s0.entries@;
    let t = s1.entries@;
    lemma_queue_ok(a, s0.q);
    lemma_qinv_insert(a, r, e, s0.q@);
    lemma_queue_ok(t, s1.q);
    s0.ids.lemma_wf();
    s1.ids.lemma_wf();
    lemma_sum_insert(a, r, e, 9);
    lemma_sum_insert(a, r, e, 0);
    lemma_sum_insert(a, r, e, 1);
    lemma_sum_insert(a, r, e, 4);
    lemma_sum_insert(a, r, e, 6);
    lemma_sum_insert(a, r, e, 8);
    assert(val(e, 0) == 0 && val(e, 1) == 0 && val(e, 4) == 0 && val(e, 6) == 0 && val(e, 8)
        == 0);
    assert(s1.ids.peer_credit_spec(true) == s0.ids.peer_credit_spec(true));
    assert(s1.ids.peer_credit_spec(false) == s0.ids.peer_credit_spec(false));
    lemma_told_conn(s0);
    assert(!s0.removed@.contains(e.id));
    lemma_in_insert(a, r, e);
    lemma_over_up(s0.entries@, s1.entries@, s0.removed@, s0.ends@, s1.ends@, s0.marks@, s1.marks@);
    assert(ids_claims_kept(s0.ids, s1.ids));
    assert forall|y: u64| #[trigger] s1.ids.peer_created_spec(y) == s0.ids.peer_created_spec(y) by {
        assert(s1.ids.peer_opened_spec(true) == s0.ids.peer_opened_spec(true));
        assert(s1.ids.peer_opened_spec(false) == s0.ids.peer_opened_spec(false));
    }
    assert forall|x: u64| #[trigger] created(s0.ids, x) implies created(s1.ids, x) by {}
    lemma_wrote_new(s0.ids, s1.ids, s0.fins@, s1.fins@, e.id);
    assert forall|y: u64| #[trigger] created(s0.ids, y) implies created(s1.ids, y) by {}
    assert(!s0.resets@.contains_key(e.id));
    assert(!s0.rtr@.contains_key(e.id));
    assert forall|k: int| 0 <= k < a.len() implies (#[trigger] a[k]).id != e.id by {
        assert(created(s0.ids, a[k].id));
    }
    assert forall|k: int| 0 <= k < t.len() implies {
        &&& entry_ok(#[trigger] t[k], s1.rx_bidi, s1.rx_uni)
        &&& created(s1.ids, t[k].id)
        &&& !s1.removed@.contains(t[k].id)
        &&& (t[k].recv matches Some(r) ==> s1.rtr@.contains_key(t[k].id) && s1.rtr@[t[k].id]
            == r.trace())
        &&& (t[k].send matches Some(p) ==> (p.reset_spec() matches Some(c)
            ==> s1.resets@.contains_key(t[k].id) && s1.resets@[t[k].id].0 == c.0) && (
        s1.resets@.contains_key(t[k].id) ==> p.reset_spec() is Some))
    } by {
        if k < r {
            assert(t[k] == a[k]);
        } else if k > r {
            assert(t[k] == a[k - 1]);
        } else {
            assert(t[k] == e);
        }
    }
    assert forall|j: int, k: int|
        0 <= j < t.len() && 0 <= k < t.len() && j != k implies (#[trigger] t[j]).id != (
        #[trigger] t[k]).id by {
        if j < r {
            assert(t[j] == a[j]);
        } else if j > r {
            assert(t[j] == a[j - 1]);
        }
        if k < r {
            assert(t[k] == a[k]);
        } else if k > r {
            assert(t[k] == a[k - 1]);
        }
    }
    assert forall|y: u64| #[trigger]
        s1.rtr@.contains_key(y) && !s1.removed@.contains(y) implies has_id(t, y) by {
        let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == y;
        let kk = if k < r { k } else { k + 1 };
        assert(t[kk] == a[k]);
    }
    assert forall|y: u64| #[trigger] s1.rtr@.contains_key(y) == s1.ids.peer_created_spec(y) by {
        assert(s0.rtr@.contains_key(y) == s0.ids.peer_created_spec(y));
    }
    assert forall|y: u64| #[trigger] s1.resets@.contains_key(y) implies created(s1.ids, y) by {
        assert(created(s0.ids, y));
    }
    lemma_tops_push(s0, s1, r, e);
    lemma_new_known(s0, e);
    lemma_grants_insert(s0, s1, r, e);
}


// ---- The budget forms (FD-7, T17-template.md): `NAME_b` is `NAME` with its ghost cost ticked on `bud`.

fn feed_recv_b(rs: &mut RecvStream, f: &Frame, room: u64, ev: &mut Vec<StreamEvent>, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<u64, u64>)
    requires
        old(rs).wf(),
        frame_wf(f@),
        frame_recv_in(f@) is Some,
        old(bud).n() >= c_feed(f@),
    ensures
        final(rs).stop_code() == old(rs).stop_code(),
        f@ is Stream && final(rs).rfc().state is Recv ==> final(rs).pending_credit_spec() == old(rs).pending_credit_spec(),
        !(f@ is Stream) && spent_ok(*old(rs)) ==> spent_ok(*final(rs)),
        final(bud).asked() <= old(bud).asked() + feed_ask(f@),
        fed(*old(rs), *final(rs), f@, room, old(ev)@, final(ev)@, r),
        old(bud).n() - final(bud).n() <= c_feed(f@),
        // Rule 5: `on_data`'s errors, or `on_reset`'s, a RESET_STREAM judged as a FIN at its Final Size (RFC 9000 §4.5).
        r matches Err(c) ==> recv_allowed_err(
            old(rs).window_spec(),
            old(rs).trace(),
            frame_end(f@),
            0,
            frame_final(f@),
            room as nat,
            c,
        ),
{
    proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
    proof {
        reveal(recv_allowed_err);
    }
    let ghost r0 = *rs;
    match f {
        Frame::Stream { .. } => {
            feed_stream_b(rs, f, room, ev, Tracked(bud))
        },
        Frame::ResetStream { error_code, final_size, .. } => {
            let r = rs.on_reset_b(*error_code, *final_size, room, ev, Tracked(bud));
            proof {
                assert(r0.trace() + frame_recv_ins(f@) =~= r0.trace().push(frame_recv_in(f@)->0));
            }
            r
        },
        _ => Ok(0),
    }
}

#[verifier::spinoff_prover]
fn feed_stream_b(rs: &mut RecvStream, f: &Frame, room: u64, ev: &mut Vec<StreamEvent>, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<u64, u64>)
    requires
        old(rs).wf(),
        frame_wf(f@),
        f@ is Stream,
        old(bud).n() >= c_feed(f@),
    ensures
        final(rs).stop_code() == old(rs).stop_code(),
        f@ is Stream && final(rs).rfc().state is Recv ==> final(rs).pending_credit_spec() == old(rs).pending_credit_spec(),
        final(bud).asked() <= old(bud).asked() + feed_ask(f@),
        fed(*old(rs), *final(rs), f@, room, old(ev)@, final(ev)@, r),
        old(bud).n() - final(bud).n() <= c_feed(f@),
        r matches Err(c) ==> match f@ {
            SpecFrame::Stream { offset, data, fin, .. } => recv_allowed_err(
                old(rs).window_spec(),
                old(rs).trace(),
                offset as nat,
                data.len(),
                fin,
                room as nat,
                c,
            ),
            _ => true,
        },
{
    proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
    let ghost r0 = *rs;
    proof {
        r0.lemma_wf();
    }
    match f {
        Frame::Stream { offset, data, fin, .. } => {
            let r = rs.on_data_b(*offset, data.as_slice(), *fin, room, Tracked(bud));
            if r.is_ok() {
                let ghost r1 = *rs;
                let _ = rs.deliver_b(data.len() as u64, ev, Tracked(bud));
                proof {
                    lemma_feed_deliver(r0, r1, f@);
                }
            }
            r
        },
        _ => Ok(0),
    }
}

#[verifier::spinoff_prover]
fn deliver_entry_b(e: &mut Entry, budget: u64, ev: &mut Vec<StreamEvent>, Tracked(bud): Tracked<&mut Budget>) -> (r: (u64, bool))
    requires
        old(e).recv is Some,
        old(e).recv->0.wf(),
        budget >= 1,
        old(bud).n() >= c_rd() * (budget + budget as nat / (PAGE as nat) + 2) + 1,
    ensures
        rx_claims_kept(old(e).recv->0, final(e).recv->0),
        final(bud).asked() <= old(bud).asked() + budget,
        final(e).id == old(e).id,
        final(e).released == old(e).released,
        final(e).send == old(e).send,
        final(e).recv is Some,
        ({
            let r0 = old(e).recv->0;
            let r1 = final(e).recv->0;
            &&& spent_ok(r0) ==> spent_ok(r1)
            &&& entry_lags_of(r0) ==> entry_lags_of(r1)
            &&& r1.wf()
            &&& r1.id_spec() == r0.id_spec()
            &&& r1.window_spec() == r0.window_spec()
            &&& r1.trace() == r0.trace().push(SpecRecvIn::Deliver { max: budget as nat })
            // QS-4: the events delivered are the part's new history.
            &&& event_views(final(ev)@) == event_views(old(ev)@) + r1.rfc().events.skip(r0.rfc().events.len() as int)
            &&& r0.rfc().events.is_prefix_of(r1.rfc().events)
            &&& counted(r1.rfc()) == counted(r0.rfc())
            &&& credited(r0.rfc()) + r.0 == credited(r1.rfc())
            // EVCAP-R4: the delivery leaves the part gated or with nothing to deliver, its weight not raised.
            &&& rx_wt(r1.rfc()) <= rx_wt(r0.rfc())
            &&& r1.rfc().taken == r0.rfc().taken
            &&& r1.rfc().stop_ev == r0.rfc().stop_ev
            &&& rx_part_kept(r0.rfc(), r1.rfc())
            &&& rx_judges_same(r0.rfc(), r1.rfc())
        }),
        !r.1,
        r.1 == eready(*final(e)),
        final(e).queued == r.1,
        // QS-G (G9): the events queued weigh at most the budget plus one.
        h3s_events_load(ev_pushed(old(ev)@, final(ev)@)) <= budget as nat + 1,
        old(bud).n() - final(bud).n() <= c_rd() * (budget + budget as nat / (PAGE as nat) + 2) + 1,
{
    proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
    let mut rs = match e.recv.take() {
        Some(rs) => rs,
        None => RecvStream::new(0, 0),  // unreachable: required Some
    };
    let ghost rs0 = rs;
    let t0 = rs.credited_exec();
    let _ = rs.deliver_b(budget, ev, Tracked(bud));
    proof {
        let x = rs0.id_spec();
        let w = rs0.window_spec();
        let d = SpecRecvIn::Deliver { max: budget as nat };
        rs0.lemma_wf();
        lemma_counted_monotone(x, w, rs0.trace(), d);
        lemma_credited_push(x, w, rs0.trace(), d);
        lemma_recv_push(x, w, rs0.trace(), d);
        lemma_deliver_fields(x, rs0.rfc(), budget as nat);
        lemma_recv_inv(x, w, rs0.trace());
        lemma_deliver_wt(x, rs0.rfc(), budget as nat);
        assert(rs0.trace().push(d) =~= rs0.trace() + seq![d]);
        lemma_ins_keep(x, w, rs0.trace(), seq![d]);
        // QS-G (G9).
        lemma_deliver_load(x, w, rs0.trace(), budget as nat);
        RecvStream::lemma_deliver_lags(rs0, rs, budget as nat);
        let ev0 = old(ev)@;
        assert(event_views(ev0).len() == ev0.len());
        assert(ev_pushed(ev0, ev@) =~= rs.rfc().events.skip(rs0.rfc().events.len() as int));
    }
    let t1 = rs.credited_exec();
    let ready = rs.has_ready();
    e.recv = Some(rs);
    e.queued = ready;
    (t1 - t0, ready)
}

#[verifier::spinoff_prover]
fn feed_entry_b(e: &mut Entry, f: &Frame, room: u64, ev: &mut Vec<StreamEvent>, Tracked(bud): Tracked<&mut Budget>) -> (r: (
    Result<u64, u64>,
    u64,
    bool,
))
    requires
        old(e).recv is Some,
        old(e).recv->0.wf(),
        frame_wf(f@),
        frame_recv_in(f@) is Some,
        eready(*old(e)) ==> old(e).queued,
        old(bud).n() >= c_feed(f@),
    ensures
        final(bud).asked() <= old(bud).asked() + feed_ask(f@),
        final(e).id == old(e).id,
        final(e).released == old(e).released,
        final(e).send == old(e).send,
        final(e).recv is Some,
        fed(old(e).recv->0, final(e).recv->0, f@, room, old(ev)@, final(ev)@, r.0),
        credited(old(e).recv->0.rfc()) + r.1 == credited(final(e).recv->0.rfc()),
        r.0 matches Ok(n) ==> counted(old(e).recv->0.rfc()) + n == counted(final(e).recv->0.rfc()),
        spent_ok(old(e).recv->0) ==> spent_ok(final(e).recv->0),
        r.0 is Ok ==> entry_lags_of(final(e).recv->0) || r.1 > 0 || !entry_lags_of(old(e).recv->0) && counted(final(e).recv->0.rfc())
            == counted(old(e).recv->0.rfc()),
        r.2 == (eready(*final(e)) && !old(e).queued),
        final(e).queued == (old(e).queued || r.2),
        r.0 is Err ==> *final(e) == *old(e),
        old(bud).n() - final(bud).n() <= c_feed(f@),
        // A STREAM frame's errors are RFC 9000's (`on_data`); a RESET_STREAM's are `on_reset`'s.
        r.0 matches Err(c) ==> match f@ {
            SpecFrame::Stream { offset, data, fin, .. } => recv_allowed_err(
                old(e).recv->0.window_spec(),
                old(e).recv->0.trace(),
                offset as nat,
                data.len(),
                fin,
                room as nat,
                c,
            ),
            _ => true,
        },
{
    proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
    let mut rs = match e.recv.take() {
        Some(rs) => rs,
        None => RecvStream::new(0, 0),  // unreachable: required Some
    };
    let ghost rs0 = rs;
    let t0 = rs.credited_exec();
    let res = match f {
        Frame::Stream { .. } => feed_stream_b(&mut rs, f, room, ev, Tracked(bud)),
        _ => feed_recv_b(&mut rs, f, room, ev, Tracked(bud)),
    };
    proof {
        let id = rs0.id_spec();
        let w = rs0.window_spec();
        let i = frame_recv_in(f@)->0;
        let t2 = rs0.trace().push(i);
        if res is Ok {
            lemma_counted_monotone(id, w, rs0.trace(), i);
            lemma_credited_push(id, w, rs0.trace(), i);
            if f@ is Stream {
                lemma_counted_monotone(id, w, t2, frame_recv_ins(f@)[1]);
                lemma_credited_push(id, w, t2, frame_recv_ins(f@)[1]);
                assert(rs.trace() =~= t2.push(frame_recv_ins(f@)[1]));
            } else {
                assert(rs.trace() =~= t2);
            }
            lemma_feed_spent(rs0, rs, f@);
        }
    }
    proof {
    }
    let t1 = rs.credited_exec();
    let ready = rs.has_ready();
    e.recv = Some(rs);
    let enq = ready && !e.queued;
    if enq {
        e.queued = true;
    }
    (res, t1 - t0, enq)
}

/// `lemma_gc_one` on budget levels: `gc_b`'s drop from `b0` to `b1` is at most one entry's removal.
proof fn lemma_gc_one_b(b0: nat, b1: nat, n0: nat, n1: nat)
    requires
        n1 <= n0 <= n1 + 1,
        b0 - b1 <= c_swap() + (n0 - n1) * c_gc(),
    ensures
        b0 - b1 <= c_swap() + c_gc(),
{
    assert((n0 - n1) * c_gc() <= c_gc()) by (nonlinear_arith)
        requires
            0 <= n0 - n1 <= 1,
    ;
}


/// What an ACK (op 0) or loss (op 2) costs stream `id`'s sending part: its worker's `c_ss1() * (h + 1) + c_ss2() *
/// MAX_FLUSH` (D10 (e)), 0 for no such entry, for no sending part and for the reset ops. The old `send_op` left it out of
/// its cost (the callee's cost was dropped, `sc-budget-unticked`); the budget form states it.
spec fn entry_ack_cost(e: Entry) -> nat {
    match e.send {
        Some(p) => (c_ss1() * (p.ht() + 1) + c_ss2() * crate::ranges::MAX_FLUSH) as nat,
        None => 0,
    }
}

/// `send_op_b`'s cost besides the removal: the lookup, the entry's two swaps and the removal's read (`c_swap` each), and
/// the worker of an ACK or loss of data (`entry_ack_cost`).
spec fn send_op_cost(s: Streams, id: u64, op: u8) -> nat {
    c_find() + 3 * c_swap() + if (op == 0 || op == 2) && has_id(s.entries@, id) {
        entry_ack_cost(s.entries@[choose|k: int| 0 <= k < s.entries@.len() && (#[trigger] s.entries@[k]).id == id])
    } else {
        0
    }
}

/// `on_frame_acked`'s cost besides the removal: a STREAM frame's ACK (op 0), a RESET_STREAM's (op 1).
pub closed spec fn ack_send_cost(s: Streams, f: SpecFrame) -> nat {
    match f {
        SpecFrame::Stream { stream_id, .. } => send_op_cost(s, stream_id, 0),
        SpecFrame::ResetStream { stream_id, .. } => send_op_cost(s, stream_id, 1),
        _ => 0,
    }
}

/// The removal `on_frame_acked` may charge: STREAM and RESET_STREAM frames run `gc`.
pub open spec fn ack_gc_room(f: SpecFrame) -> nat {
    match f {
        SpecFrame::Stream { .. } | SpecFrame::ResetStream { .. } => c_gc(),
        _ => 0,
    }
}

/// The entry found at `i` is the one `send_op_cost` reads (ids are distinct).
proof fn lemma_send_op_cost_at(s: Streams, i: int, op: u8)
    requires
        s.wf(),
        0 <= i < s.entries@.len(),
    ensures
        send_op_cost(s, s.entries@[i].id, op) == c_find() + 3 * c_swap() + if op == 0 || op == 2 {
            entry_ack_cost(s.entries@[i])
        } else {
            0
        },
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let a = s.entries@;
    assert(ids_distinct(a));
    assert(has_id(a, a[i].id));
    if op == 0 || op == 2 {
        let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == a[i].id;
        assert(k == i);
    }
}


/// What a loss costs: a STREAM frame's (op 2) or RESET_STREAM's (op 3) `send_op_b`, a STOP_SENDING's or
/// MAX_STREAM_DATA's lookup and two swaps (`recv_lost_b`); the other frames cost nothing.
pub closed spec fn ack_send_cost_lost(s: Streams, f: SpecFrame) -> nat {
    match f {
        SpecFrame::Stream { stream_id, .. } => send_op_cost(s, stream_id, 2),
        SpecFrame::ResetStream { stream_id, .. } => send_op_cost(s, stream_id, 3),
        SpecFrame::StopSending { .. } | SpecFrame::MaxStreamData { .. } => c_find() + 2 * c_swap(),
        _ => 0,
    }
}


/// One map lookup (`Streams::find`): avl's `get_le` at most `map_ht()` high, and the key compare.
pub open spec fn c_find() -> nat {
    crate::avl::c_get() * (emap::map_ht() + 1) + 1
}

/// The most one ACK or loss of a frame costs past its removal: the map lookup, three descents (two swaps and the
/// removal's read) and the sending part's worker at height 126 (`SendStream::lemma_ht_le`). Input-only, so conn budgets
/// the ACK/loss twins with it (`lemma_ack_cost_le`; L-QS concern 2).
pub open spec fn c_ack_part() -> nat {
    (c_ss1() * 127 + c_ss2() * crate::ranges::MAX_FLUSH + c_find() + 3 * c_swap()) as nat
}

/// `on_frame_acked_b`'s and `on_frame_lost_b`'s state-reading costs are within `c_ack_part()`.
pub proof fn lemma_ack_cost_le(s: Streams, f: SpecFrame)
    requires
        s.wf(),
    ensures
        ack_send_cost(s, f) <= c_ack_part(),
        ack_send_cost_lost(s, f) <= c_ack_part(),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    if let SpecFrame::Stream { stream_id, .. } = f {
        let a = s.entries@;
        if has_id(a, stream_id) {
            let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == stream_id;
            assert(entry_ok(a[k], s.rx_bidi, s.rx_uni));
            if let Some(p) = a[k].send {
                p.lemma_ht_le();
                assert(c_ss1() * (p.ht() + 1) <= c_ss1() * 127) by (nonlinear_arith)
                    requires
                        p.ht() <= 126,
                ;
            }
        }
    }
}


/// The capacity of stream `id`'s send queue: its part's, or `STREAM_SEND_CAP` for the part `write` makes.
pub closed spec fn write_cap(s: Streams, id: u64) -> nat {
    match s.tx_part(id) {
        Some(p) => p.cap_spec(),
        None => STREAM_SEND_CAP as nat,
    }
}


} // verus!

const _: () = assert!(core::mem::size_of::<byteq::avl::Node<Entry>>() <= 640);
