//! The receiving part of a stream (RFC 9000 §3.2): STREAM and RESET_STREAM frames checked
//! against the final size (§4.5) and the stream data limit we sent (§4.1). A frame records and
//! buffers its bytes; delivery is its own input (`Deliver { max }`, 9b2 D12), which hands over at
//! most `max` contiguous bytes as one event, so no call delivers more than it is given.
use vstd::prelude::*;
use byteq::budget::{tick, Budget};
use crate::codes::*;
use crate::flow::*;
use crate::reassembly::*;
// Used only in contracts, which a plain `cargo build` erases.
#[allow(unused_imports)]
use crate::ring::*;
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use wire::varint::*;

verus! {

/// Figure 3's receive states. "Reset Recvd" is passed through within one call; "Data Recvd"
/// holds until delivery reaches the final size (9b2 D12).
#[derive(Clone, Copy)]
#[cfg_attr(feature = "test-support", derive(Debug, PartialEq, Eq))]
pub enum RecvState {
    Recv,
    SizeKnown,
    DataRecvd,
    DataRead,
    ResetRead,
}

/// What the stream layer reports to the application.
#[cfg_attr(feature = "test-support", derive(Debug, PartialEq, Eq))]
pub enum StreamEvent {
    Data { id: u64, data: Vec<u8>, fin: bool },
    Reset { id: u64, code: u64 },
    StopSending { id: u64, code: u64 },
}

pub enum SpecStreamEvent {
    Data { id: u64, data: Seq<u8>, fin: bool },
    Reset { id: u64, code: u64 },
    StopSending { id: u64, code: u64 },
}

impl View for StreamEvent {
    type V = SpecStreamEvent;

    open spec fn view(&self) -> SpecStreamEvent {
        match self {
            StreamEvent::Data { id, data, fin } => SpecStreamEvent::Data {
                id: *id,
                data: data@,
                fin: *fin,
            },
            StreamEvent::Reset { id, code } => SpecStreamEvent::Reset { id: *id, code: *code },
            StreamEvent::StopSending { id, code } => SpecStreamEvent::StopSending {
                id: *id,
                code: *code,
            },
        }
    }
}

pub open spec fn event_views(s: Seq<StreamEvent>) -> Seq<SpecStreamEvent> {
    s.map_values(|e: StreamEvent| e@)
}

pub open spec fn terminal(a: RecvState) -> bool {
    a is DataRead || a is ResetRead
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-3.2
//# When a STREAM frame with a FIN bit is received, the final size of the
//# stream is known; see Section 4.5.  The receiving part of the stream
//# then enters the "Size Known" state.
//= https://www.rfc-editor.org/rfc/rfc9000#section-3.2
//# Receiving a RESET_STREAM frame in the "Recv" or "Size Known" state
//# causes the stream to enter the "Reset Recvd" state.
//= https://www.rfc-editor.org/rfc/rfc9000#section-3.2
//# Once the application receives the signal indicating that the stream
//# was reset, the receiving part of the stream transitions to the "Reset
//# Read" state, which is a terminal state.
//= https://www.rfc-editor.org/rfc/rfc9000#section-3.2
//# Once all data for the stream has been received, the receiving part
//# enters the "Data Recvd" state.
//= https://www.rfc-editor.org/rfc/rfc9000#section-3.2
//# Once stream data has been delivered, the stream
//# enters the "Data Read" state, which is a terminal state.
/// Figure 3's edges, "Reset Recvd" passed through within one call.
pub open spec fn recv_edge(a: RecvState, b: RecvState) -> bool {
    ||| a is Recv && b is SizeKnown
    ||| (a is Recv || a is SizeKnown) && b is ResetRead
    ||| a is SizeKnown && b is DataRecvd
    ||| a is DataRecvd && b is DataRead
}

/// One input moves along at most two edges: Recv to Data Recvd is a frame that carries the FIN
/// and completes the data; delivery is its own input.
pub open spec fn recv_step_ok(a: RecvState, b: RecvState) -> bool {
    a == b || recv_edge(a, b) || exists|c: RecvState| recv_edge(a, c) && recv_edge(c, b)
}

/// The inputs of a receiving part: STREAM, RESET_STREAM, a MAX_STREAM_DATA value we sent,
/// a local STOP_SENDING, and a delivery of at most `max` bytes to the application.
pub enum SpecRecvIn {
    Data { off: nat, data: Seq<u8>, fin: bool },
    Reset { code: u64, final_size: nat },
    Credit { limit: nat },
    /// Our STOP_SENDING with `code`: only the first counts.
    Stop { code: u64 },
    Deliver { max: nat },
    /// The application took this stream's next queued event (`poll_stream_events`, ruling H34F-R15): only `taken`
    /// moves.
    Take,
    /// The peer's STOP_SENDING freshly reset this bidirectional stream's sending part, and its `StopSending` event went
    /// to the application (EVCAP-R2b): only `stop_ev` moves, so the stream waits for the event to be taken.
    PeerStop,
    /// The application took the stream's `StopSending` event (EVCAP-R2b): only `stop_ev` moves.
    TakeStop,
}

pub struct SpecRecv {
    pub state: RecvState,
    pub ins: Seq<(nat, Seq<u8>)>,
    pub delivered: nat,
    pub high: nat,
    pub final_size: Option<nat>,
    pub limit: nat,
    pub stopped: bool,
    /// The code of our STOP_SENDING, once stopped.
    pub stop: Option<u64>,
    pub events: Seq<SpecStreamEvent>,
    /// How many of `events` the application has taken (H34F-R15): the rest are queued for it.
    pub taken: nat,
    /// A `StopSending` event of the stream's sending part is queued for the application (EVCAP-R2b).
    pub stop_ev: bool,
    pub err: Option<u64>,
}

pub open spec fn recv_init(window: u64) -> SpecRecv {
    SpecRecv {
        state: RecvState::Recv,
        ins: Seq::empty(),
        delivered: 0,
        high: 0,
        final_size: None,
        limit: window as nat,
        stopped: false,
        stop: None,
        events: Seq::empty(),
        taken: 0,
        stop_ev: false,
        err: None,
    }
}

/// A STREAM frame ending at `end` changes or passes the known final size, or carries a FIN
/// below data already received.
pub open spec fn data_final_bad(s: SpecRecv, end: nat, fin: bool) -> bool {
    match s.final_size {
        Some(f) => end > f || (fin && end != f),
        None => fin && end < s.high,
    }
}

pub open spec fn recv_data(id: u64, s: SpecRecv, off: nat, data: Seq<u8>, fin: bool) -> SpecRecv {
    let end = off + data.len();
    if data_final_bad(s, end, fin) {
        SpecRecv { err: Some(FINAL_SIZE_ERROR), ..s }
    } else if end > s.limit {
        SpecRecv { err: Some(FLOW_CONTROL_ERROR), ..s }
    } else if terminal(s.state) {
        s
    } else {
        let ins = s.ins.push((off, data));
        let n = rfc_contiguous(rfc_received(ins));
        let fs = if fin {
            Some(end)
        } else {
            s.final_size
        };
        let state = if fs == Some(n) {
            RecvState::DataRecvd
        } else if fs is Some {
            RecvState::SizeKnown
        } else {
            RecvState::Recv
        };
        SpecRecv {
            state,
            ins,
            high: if end > s.high {
                end
            } else {
                s.high
            },
            final_size: fs,
            ..s
        }
    }
}

/// The contiguous bytes received and not yet delivered.
pub open spec fn recv_avail(s: SpecRecv) -> nat {
    let n = rfc_contiguous(rfc_received(s.ins));
    if n >= s.delivered {
        (n - s.delivered) as nat
    } else {
        0
    }
}

/// A delivery of at most `max` bytes: the next contiguous ones, as one `Data` event, which
/// carries the FIN once delivery reaches the final size ("Data Recvd" to "Data Read"). Nothing
/// after a terminal state: no `Data` follows a `Reset` (9b2 D12, Review Focus 4).
#[verifier::opaque]
pub open spec fn recv_deliver(id: u64, s: SpecRecv, max: nat) -> SpecRecv {
    if terminal(s.state) || s.taken < s.events.len() {
        s
    } else {
        let m = rfc_received(s.ins);
        let n = rfc_contiguous(m);
        let k = if max < recv_avail(s) {
            max
        } else {
            recv_avail(s)
        };
        let d = s.delivered + k;
        let done = s.state is DataRecvd && s.final_size == Some(d);
        SpecRecv {
            state: if done {
                RecvState::DataRead
            } else {
                s.state
            },
            delivered: d,
            events: if k > 0 || done {
                s.events.push(
                    SpecStreamEvent::Data {
                        id,
                        data: rfc_prefix(m, n).subrange(s.delivered as int, d as int),
                        fin: done,
                    },
                )
            } else {
                s.events
            },
            ..s
        }
    }
}

/// Bytes or a FIN are left to deliver and no event of the stream is queued (H34F-R15, ruling EVCAP-R4: a delivery
/// waits until the application took the last one): a delivery would emit an event.
pub open spec fn recv_ready(s: SpecRecv) -> bool {
    !terminal(s.state) && (recv_avail(s) > 0 || s.state is DataRecvd) && s.taken == s.events.len()
}

/// Bytes or a FIN are left to deliver, but an event of the stream is queued (EVCAP-R4): the delivery waits for
/// `poll_stream_events` to take it.
pub open spec fn recv_gated(s: SpecRecv) -> bool {
    !terminal(s.state) && (recv_avail(s) > 0 || s.state is DataRecvd) && s.taken < s.events.len()
}

/// The stream's queued events: its history past what the application took.
pub open spec fn recv_queued(s: SpecRecv) -> Seq<SpecStreamEvent> {
    s.events.skip(s.taken as int)
}

/// The bytes delivered and not yet taken by the application (H34F-R15): they still hold flow-control credit.
pub open spec fn unpolled(s: SpecRecv) -> nat {
    data_of(recv_queued(s)).len()
}

/// The bytes the application took: what the stream's credit (MAX_STREAM_DATA) is keyed to.
pub open spec fn polled(s: SpecRecv) -> nat {
    data_of(s.events.take(s.taken as int)).len()
}

/// No byte of the stream was handed to the application, taken or still queued.
pub open spec fn recv_unread(s: SpecRecv) -> bool {
    polled(s) == 0 && unpolled(s) == 0
}

/// What is returned as connection credit (MAX_DATA) once the application took it (H34F-R15): `retired` less the
/// bytes still queued for the application.
pub open spec fn credited(s: SpecRecv) -> nat {
    if unpolled(s) <= retired(s) {
        (retired(s) - unpolled(s)) as nat
    } else {
        0
    }
}

/// The bytes past delivery up to the largest received offset, while not terminal: what
/// deliveries still work off (`pump_backlog`'s measure, D13).
pub open spec fn recv_pending(s: SpecRecv) -> nat {
    if terminal(s.state) || s.high < s.delivered {
        0
    } else {
        (s.high - s.delivered) as nat
    }
}

/// A receiving part's delivery weight (D13's measure, EVCAP-R4): twice its bytes past delivery, one while its FIN
/// waits to be delivered, and one per event of it queued for the application. A delivery never raises it, and
/// leaves the part gated or with nothing to deliver (`lemma_deliver_wt`); `poll_stream_events` taking an event
/// lowers it by one, which pays for the part's return to the delivery queue.
pub open spec fn rx_wt(s: SpecRecv) -> nat {
    2 * recv_pending(s) + (if s.state is DataRecvd {
        1nat
    } else {
        0nat
    }) + recv_queued(s).len()
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-3.2
//# It is possible that all stream data has already been received when a
//# RESET_STREAM is received (that is, in the "Data Recvd" state).
//= https://www.rfc-editor.org/rfc/rfc9000#section-3.2
//# An implementation is free to manage this situation as it chooses.
/// A RESET_STREAM: its final-size and flow-control checks in every state, then ignored in a
/// terminal state and in "Data Recvd", whose data is still delivered (9b2 D12).
pub open spec fn recv_reset(id: u64, s: SpecRecv, code: u64, fs: nat) -> SpecRecv {
    if (s.final_size is Some && s.final_size != Some(fs)) || fs < s.high {
        SpecRecv { err: Some(FINAL_SIZE_ERROR), ..s }
    } else if fs > s.limit {
        SpecRecv { err: Some(FLOW_CONTROL_ERROR), ..s }
    } else if terminal(s.state) || s.state is DataRecvd {
        s
    } else {
        SpecRecv {
            state: RecvState::ResetRead,
            final_size: Some(fs),
            high: fs,
            events: s.events.push(SpecStreamEvent::Reset { id, code }),
            ..s
        }
    }
}

/// One input. A local STOP_SENDING gates only credit and `stop`, never events (preflight R1).
/// Opaque: callers read it through `lemma_recv_push`'s facts or reveal it.
#[verifier::opaque]
pub open spec fn rfc_recv_step(id: u64, s: SpecRecv, i: SpecRecvIn) -> SpecRecv {
    match i {
        SpecRecvIn::Data { off, data, fin } => recv_data(id, s, off, data, fin),
        SpecRecvIn::Reset { code, final_size } => recv_reset(id, s, code, final_size),
        SpecRecvIn::Credit { limit } => SpecRecv {
            limit: if limit > s.limit {
                limit
            } else {
                s.limit
            },
            ..s
        },
        SpecRecvIn::Stop { code } => recv_stop(s, code),
        SpecRecvIn::Deliver { max } => recv_deliver(id, s, max),
        SpecRecvIn::Take => recv_take(s),
        SpecRecvIn::PeerStop => SpecRecv { stop_ev: true, ..s },
        SpecRecvIn::TakeStop => SpecRecv { stop_ev: false, ..s },
    }
}

/// We stop reading with `code`: a second stop changes nothing.
pub open spec fn recv_stop(s: SpecRecv, code: u64) -> SpecRecv {
    SpecRecv { stopped: true, stop: if s.stop is None { Some(code) } else { s.stop }, ..s }
}

/// The application takes the stream's next queued event, if any.
pub open spec fn recv_take(s: SpecRecv) -> SpecRecv {
    if s.taken < s.events.len() {
        SpecRecv { taken: s.taken + 1, ..s }
    } else {
        s
    }
}

/// The receiving part after inputs `t`; frozen at the first error.
pub open spec fn rfc_recv(id: u64, window: u64, t: Seq<SpecRecvIn>) -> SpecRecv
    decreases t.len(),
{
    if t.len() == 0 {
        recv_init(window)
    } else {
        let s = rfc_recv(id, window, t.drop_last());
        if s.err is Some {
            s
        } else {
            rfc_recv_step(id, s, t.last())
        }
    }
}

/// What the stream consumes from connection credit, counted once (§4.5).
pub open spec fn counted(s: SpecRecv) -> nat {
    match s.final_size {
        Some(f) => f,
        None => s.high,
    }
}

/// What is returned as connection credit: the final size once reset (`counted`), else the
/// bytes delivered.
pub open spec fn retired(s: SpecRecv) -> nat {
    if s.state is ResetRead {
        counted(s)
    } else {
        s.delivered
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.10
//# When counting data toward this limit, an endpoint accounts for the
//# largest received offset of data that is sent or received on the
//# stream.
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.8
//# The largest offset delivered on a stream -- the sum of the offset and
//# data length
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.8
//# When a Stream Data field has a length of 0, the offset in the STREAM
//# frame is the offset of the next byte that would be sent.
/// The largest received offset of the STREAM frames `ins`: the largest offset plus data length,
/// an empty frame's offset included (the next byte its sender would send), or 0.
pub open spec fn largest_received_offset(ins: Seq<(nat, Seq<u8>)>) -> nat
    decreases ins.len(),
{
    if ins.len() == 0 {
        0
    } else {
        let p = largest_received_offset(ins.drop_last());
        let e = ins.last().0 + ins.last().1.len();
        if e > p {
            e
        } else {
            p
        }
    }
}

/// The STREAM frames received among the inputs `t`, each its offset and data (§19.8), in order.
pub open spec fn stream_frames(t: Seq<SpecRecvIn>) -> Seq<(nat, Seq<u8>)>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        match t.last() {
            SpecRecvIn::Data { off, data, .. } => stream_frames(t.drop_last()).push((off, data)),
            _ => stream_frames(t.drop_last()),
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.5
//# The final
//# size is the sum of the Offset and Length fields of a STREAM frame
//# with a FIN flag, noting that these fields might be implicit.
//# Alternatively, the Final Size field of a RESET_STREAM frame carries
//# this value.
//= https://www.rfc-editor.org/rfc/rfc9000#section-4.5
//# Once a final size for a stream is known, it cannot change.
/// The final size the inputs `t` established: the first one received, the offset plus length of a
/// STREAM frame with a FIN, or a RESET_STREAM frame's Final Size. `None`: not known yet.
pub open spec fn rfc_final_size(t: Seq<SpecRecvIn>) -> Option<nat>
    decreases t.len(),
{
    if t.len() == 0 {
        None
    } else if rfc_final_size(t.drop_last()) is Some {
        rfc_final_size(t.drop_last())
    } else {
        match t.last() {
            SpecRecvIn::Data { off, data, fin } => if fin {
                Some(off + data.len())
            } else {
                None
            },
            SpecRecvIn::Reset { final_size, .. } => Some(final_size),
            _ => None,
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.1
//# A receiver sets initial limits for all streams through transport
//# parameters during the handshake (Section 7.4).
//= https://www.rfc-editor.org/rfc/rfc9000#section-4.1
//# A receiver can advertise a larger limit for a stream by
//# sending a MAX_STREAM_DATA frame with the corresponding stream ID.
/// The largest maximum stream data we sent for the stream (§19.10): its initial limit `window`
/// (§18.2), or the largest MAX_STREAM_DATA value among the inputs `t`.
pub open spec fn limit_sent(window: u64, t: Seq<SpecRecvIn>) -> nat
    decreases t.len(),
{
    if t.len() == 0 {
        window as nat
    } else {
        let p = limit_sent(window, t.drop_last());
        match t.last() {
            SpecRecvIn::Credit { limit } => if limit > p {
                limit
            } else {
                p
            },
            _ => p,
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.5
//# The final size is the amount of flow control credit that is consumed
//# by a stream.
/// The flow control credit the stream has consumed: its final size once known, else the
/// largest received offset of the frames received (§19.10).
#[verifier::opaque]
pub open spec fn credit_before(t: Seq<SpecRecvIn>) -> nat {
    if rfc_final_size(t) is Some {
        rfc_final_size(t)->0
    } else {
        largest_received_offset(stream_frames(t))
    }
}

/// The flow control credit the stream has consumed once a STREAM frame ending at `end` is
/// received: its final size once known (the frame's own with a FIN), else the largest received
/// offset with the frame's.
#[verifier::opaque]
pub open spec fn credit_after(t: Seq<SpecRecvIn>, end: nat, fin: bool) -> nat {
    if fin {
        end
    } else if rfc_final_size(t) is Some {
        rfc_final_size(t)->0
    } else if end > largest_received_offset(stream_frames(t)) {
        end
    } else {
        largest_received_offset(stream_frames(t))
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-20.1
//# FINAL_SIZE_ERROR (0x06):  (1) An endpoint received a STREAM frame
//# containing data that exceeded the previously established final
//# size, (2) an endpoint received a STREAM frame or a RESET_STREAM
//# frame containing a final size that was lower than the size of
//# stream data that was already received, or (3) an endpoint received
//# a STREAM frame or a RESET_STREAM frame containing a different
//# final size to the one already established.
/// A STREAM frame ending at `end` that is a final-size error, received after the inputs `t`:
/// data past the known final size, a final size below the largest received offset, or a
/// final size different from the known one. A RESET_STREAM frame is one with `fin` and its Final
/// Size as `end`.
#[verifier::opaque]
pub open spec fn final_size_trigger(t: Seq<SpecRecvIn>, end: nat, fin: bool) -> bool {
    ||| rfc_final_size(t) is Some && end > rfc_final_size(t)->0
    ||| fin && end < largest_received_offset(stream_frames(t))
    ||| fin && rfc_final_size(t) is Some && end != rfc_final_size(t)->0
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.1
//# A receiver MUST close the connection with an error of type
//# FLOW_CONTROL_ERROR if the sender violates the advertised connection
//# or stream data limits; see Section 11 for details on error handling.
/// A STREAM frame ending at `end` that violates a limit we advertised: the stream's (`limit_sent`,
/// the largest maximum stream data sent, §19.10) or the connection's, of which `conn_room`
/// bytes of credit are left for this stream to consume past what it has (`credit_before`).
/// A RESET_STREAM frame is one with `fin` and its Final Size as `end`.
#[verifier::opaque]
pub open spec fn flow_trigger(
    window: u64,
    t: Seq<SpecRecvIn>,
    end: nat,
    fin: bool,
    conn_room: nat,
) -> bool {
    ||| end > limit_sent(window, t)
    ||| credit_after(t, end, fin) > credit_before(t) + conn_room
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-11
//# In particular, an endpoint MAY use any applicable error
//# code when it detects an error condition; a generic error code (such
//# as PROTOCOL_VIOLATION or INTERNAL_ERROR) can always be used in place
//# of specific error codes.
/// The errors `on_data` may return for a STREAM frame at `off` with `len` bytes: FINAL_SIZE_ERROR
/// on a final-size trigger (§4.5's SHOULDs, which we raise), FLOW_CONTROL_ERROR on a limit
/// violation (§4.1's MUST). With both triggers either code applies (§11).
#[verifier::opaque]
pub open spec fn recv_allowed_err(
    window: u64,
    t: Seq<SpecRecvIn>,
    off: nat,
    len: nat,
    fin: bool,
    conn_room: nat,
    c: u64,
) -> bool {
    ||| c == FINAL_SIZE_ERROR && final_size_trigger(t, off + len, fin)
    ||| c == FLOW_CONTROL_ERROR && flow_trigger(window, t, off + len, fin, conn_room)
}

/// The model's `final_size` and `limit` are the RFC's (§4.5, §4.1), read off the inputs, and what
/// it counts toward connection credit is the credit the stream consumed.
pub proof fn lemma_recv_anchor(id: u64, window: u64, t: Seq<SpecRecvIn>)
    requires
        rfc_recv(id, window, t).err is None,
    ensures
        rfc_recv(id, window, t).final_size == rfc_final_size(t),
        rfc_recv(id, window, t).limit == limit_sent(window, t),
        rfc_final_size(t) is None ==> rfc_recv(id, window, t).high == largest_received_offset(
            stream_frames(t),
        ),
        rfc_final_size(t) matches Some(f) ==> largest_received_offset(stream_frames(t)) <= f,
        counted(rfc_recv(id, window, t)) == credit_before(t),
    decreases t.len(),
{
    reveal(credit_before);
    if t.len() > 0 {
        let p = t.drop_last();
        let i = t.last();
        assert(p.push(i) =~= t);
        lemma_recv_push(id, window, p, i);
        lemma_recv_inv(id, window, p);
        lemma_recv_anchor(id, window, p);
        match i {
            SpecRecvIn::Data { off, data, .. } => {
                assert(stream_frames(p).push((off, data)).drop_last() =~= stream_frames(p));
            },
            SpecRecvIn::Deliver { max } => {
                lemma_deliver_fields(id, rfc_recv(id, window, p), max);
            },
            _ => {},
        }
    }
}

/// The model's STREAM errors are the RFC's, both ways: every error `recv_data` (or the
/// connection credit check after it) raises has its trigger, and every trigger raises one, a
/// final-size trigger as FINAL_SIZE_ERROR. A model stricter than the RFC fails the first two.
pub proof fn lemma_recv_err_rfc(
    id: u64,
    window: u64,
    t: Seq<SpecRecvIn>,
    off: nat,
    data: Seq<u8>,
    fin: bool,
    conn_room: nat,
)
    requires
        rfc_recv(id, window, t).err is None,
    ensures
        ({
            let s = rfc_recv(id, window, t);
            let s2 = recv_data(id, s, off, data, fin);
            let end = off + data.len();
            &&& s2.err matches Some(c) ==> recv_allowed_err(window, t, off, data.len(), fin, conn_room, c)
            &&& (s2.err is None && counted(s2) - counted(s) > conn_room) ==> recv_allowed_err(
                window,
                t,
                off,
                data.len(),
                fin,
                conn_room,
                FLOW_CONTROL_ERROR,
            )
            &&& final_size_trigger(t, end, fin) ==> s2.err == Some(FINAL_SIZE_ERROR)
            &&& (flow_trigger(window, t, end, fin, conn_room) && !final_size_trigger(t, end, fin)) ==> (
            s2.err == Some(FLOW_CONTROL_ERROR) || (s2.err is None && counted(s2) - counted(s)
                > conn_room))
            &&& s2.err is None ==> counted(s2) == credit_after(t, end, fin)
        }),
{
    reveal(credit_before);
    reveal(credit_after);
    reveal(final_size_trigger);
    reveal(flow_trigger);
    reveal(recv_allowed_err);
    lemma_recv_inv(id, window, t);
    lemma_recv_anchor(id, window, t);
    let s = rfc_recv(id, window, t);
    let end = off + data.len();
    assert(data_final_bad(s, end, fin) <==> final_size_trigger(t, end, fin));
    if !data_final_bad(s, end, fin) && end <= s.limit {
        if terminal(s.state) {
            assert(credit_after(t, end, fin) == counted(s));
        } else {
            assert(counted(recv_data(id, s, off, data, fin)) == credit_after(t, end, fin));
        }
    }
}

/// The model's RESET_STREAM errors are the RFC's, both ways, as `lemma_recv_err_rfc`: the frame is
/// checked as an empty STREAM frame with a FIN at its Final Size (§4.5, §20.1).
pub proof fn lemma_reset_err_rfc(
    id: u64,
    window: u64,
    t: Seq<SpecRecvIn>,
    code: u64,
    fs: nat,
    conn_room: nat,
)
    requires
        rfc_recv(id, window, t).err is None,
    ensures
        ({
            let s = rfc_recv(id, window, t);
            let s2 = recv_reset(id, s, code, fs);
            &&& s2.err matches Some(c) ==> recv_allowed_err(window, t, fs, 0, true, conn_room, c)
            &&& (s2.err is None && counted(s2) - counted(s) > conn_room) ==> recv_allowed_err(
                window,
                t,
                fs,
                0,
                true,
                conn_room,
                FLOW_CONTROL_ERROR,
            )
            &&& final_size_trigger(t, fs, true) ==> s2.err == Some(FINAL_SIZE_ERROR)
            &&& (flow_trigger(window, t, fs, true, conn_room) && !final_size_trigger(t, fs, true)) ==> (
            s2.err == Some(FLOW_CONTROL_ERROR) || (s2.err is None && counted(s2) - counted(s)
                > conn_room))
            &&& s2.err is None ==> counted(s2) == credit_after(t, fs, true)
        }),
{
    reveal(credit_before);
    reveal(credit_after);
    reveal(final_size_trigger);
    reveal(flow_trigger);
    reveal(recv_allowed_err);
    lemma_recv_inv(id, window, t);
    lemma_recv_anchor(id, window, t);
}

/// `recv_allowed_err` is not vacuous: 10 bytes inside a 100-byte window with room raise
/// nothing, and an unrelated code is never allowed.
proof fn lemma_recv_allowed_err_rejects()
    ensures
        !recv_allowed_err(100, Seq::empty(), 0, 10, false, 1000, FLOW_CONTROL_ERROR),
        !recv_allowed_err(100, Seq::empty(), 0, 10, true, 1000, FINAL_SIZE_ERROR),
        !recv_allowed_err(100, Seq::empty(), 0, 200, false, 1000, PROTOCOL_VIOLATION),
        recv_allowed_err(100, Seq::empty(), 0, 200, false, 1000, FLOW_CONTROL_ERROR),
{
    reveal(credit_before);
    reveal(credit_after);
    reveal(final_size_trigger);
    reveal(flow_trigger);
    reveal(recv_allowed_err);
}

/// The concatenated `Data` payloads.
pub open spec fn data_of(evs: Seq<SpecStreamEvent>) -> Seq<u8>
    decreases evs.len(),
{
    if evs.len() == 0 {
        Seq::empty()
    } else {
        data_of(evs.drop_last()) + match evs.last() {
            SpecStreamEvent::Data { data, .. } => data,
            _ => Seq::empty(),
        }
    }
}

/// A terminal receive event: `Data{fin: true}` or `Reset`.
pub open spec fn ends_stream(e: SpecStreamEvent) -> bool {
    match e {
        SpecStreamEvent::Data { fin, .. } => fin,
        SpecStreamEvent::Reset { .. } => true,
        SpecStreamEvent::StopSending { .. } => false,
    }
}

/// One receive event of stream `id`, `last` when nothing follows it: no empty non-FIN
/// `Data` (E2), and a terminal event only last (E1, E3).
pub open spec fn recv_event_ok(e: SpecStreamEvent, id: u64, last: bool) -> bool {
    match e {
        SpecStreamEvent::Data { id: j, data, fin } => j == id && (data.len() > 0 || fin) && (fin
            ==> last),
        SpecStreamEvent::Reset { id: j, .. } => j == id && last,
        SpecStreamEvent::StopSending { .. } => false,
    }
}

/// E1–E3 for stream `id`: `Data* (Data{fin: true} | Reset)?`, no `Data{[], false}`. With
/// `data_of == rfc_prefix(..)` (in `recv_inv`) the payloads have no gaps and no repeats.
pub open spec fn recv_events_ok(evs: Seq<SpecStreamEvent>, id: u64) -> bool {
    forall|i: int|
        #![trigger evs[i]]
        0 <= i < evs.len() ==> recv_event_ok(evs[i], id, i == evs.len() - 1)
}

/// The invariant of every reachable `SpecRecv`.
pub open spec fn recv_inv(id: u64, s: SpecRecv) -> bool {
    let m = rfc_received(s.ins);
    let n = rfc_contiguous(m);
    &&& s.delivered <= n
    &&& forall|k: nat| #[trigger] m.contains_key(k) ==> k < s.high
    &&& s.delivered <= s.high <= counted(s) <= s.limit
    // `high` is the RFC's largest received offset until the final size is known (§19.10).
    &&& largest_received_offset(s.ins) <= s.high
    &&& s.final_size is None ==> s.high == largest_received_offset(s.ins)
    &&& (s.state is Recv <==> s.final_size is None)
    &&& s.state is SizeKnown ==> s.final_size != Some(n)
    &&& s.state is DataRecvd ==> s.final_size == Some(n)
    &&& s.state is DataRead ==> s.final_size == Some(s.delivered)
    &&& s.state is ResetRead ==> s.final_size == Some(s.high)
    &&& recv_events_ok(s.events, id)
    &&& data_of(s.events) == rfc_prefix(m, s.delivered)
    &&& (terminal(s.state) <==> s.events.len() > 0 && ends_stream(s.events.last()))
    &&& s.state is DataRead ==> s.events.last() is Data
    &&& s.state is ResetRead ==> s.events.last() is Reset
    // H34F-R15 (EVCAP-R4): at most one queued event, or two once reset (a `Reset` after the queued `Data`).
    &&& s.taken <= s.events.len()
    &&& s.events.len() <= s.taken + 1 || (s.events.len() == s.taken + 2 && s.events.last() is Reset)
}

/// What one step preserves and guarantees.
pub open spec fn recv_step_facts(id: u64, s: SpecRecv, s2: SpecRecv) -> bool {
    &&& recv_inv(id, s2)
    &&& recv_step_ok(s.state, s2.state)
    &&& s.events.is_prefix_of(s2.events)
    &&& terminal(s.state) ==> s2.state == s.state && s2.events == s.events
    &&& counted(s) <= counted(s2)
    &&& retired(s) <= retired(s2)
    &&& s.limit <= s2.limit
    &&& s.ins.is_prefix_of(s2.ins)
}

proof fn lemma_data_of_push(evs: Seq<SpecStreamEvent>, e: SpecStreamEvent)
    ensures
        data_of(evs.push(e)) == data_of(evs) + match e {
            SpecStreamEvent::Data { data, .. } => data,
            _ => Seq::empty(),
        },
{
    assert(evs.push(e).drop_last() =~= evs);
}

/// A receive event's bytes: a `Data` event's payload length, else 0.
pub open spec fn ev_len(e: SpecStreamEvent) -> nat {
    match e {
        SpecStreamEvent::Data { data, .. } => data.len(),
        _ => 0,
    }
}

/// `data_of` adds over a concatenation.
pub proof fn lemma_data_of_add(a: Seq<SpecStreamEvent>, b: Seq<SpecStreamEvent>)
    ensures
        data_of(a + b) == data_of(a) + data_of(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(data_of(a) + data_of(b) =~= data_of(a));
    } else {
        lemma_data_of_add(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        let x = match b.last() {
            SpecStreamEvent::Data { data, .. } => data,
            _ => Seq::empty(),
        };
        assert(data_of(a) + data_of(b.drop_last()) + x =~= data_of(a) + (data_of(b.drop_last()) + x));
    }
}

/// The history splits at `taken` into the bytes taken and the bytes queued: together, the bytes delivered.
#[verifier::spinoff_prover] pub proof fn lemma_polled_split(id: u64, s: SpecRecv)
    requires
        recv_inv(id, s),
    ensures
        polled(s) + unpolled(s) == s.delivered,
        polled(s) <= s.delivered,
        unpolled(s) <= s.delivered,
        unpolled(s) <= retired(s),
        credited(s) == retired(s) - unpolled(s),
        recv_queued(s).len() <= 2,
{
    let t = s.taken as int;
    lemma_data_of_add(s.events.take(t), s.events.skip(t));
    assert(s.events.take(t) + s.events.skip(t) =~= s.events);
    assert(rfc_prefix(rfc_received(s.ins), s.delivered).len() == s.delivered);
}

/// Taking the next queued event moves its bytes from `unpolled` to `polled`.
pub proof fn lemma_take_bytes(id: u64, s: SpecRecv)
    requires
        recv_inv(id, s),
        s.taken < s.events.len(),
    ensures
        polled(recv_take(s)) == polled(s) + ev_len(s.events[s.taken as int]),
        unpolled(recv_take(s)) + ev_len(s.events[s.taken as int]) == unpolled(s),
        recv_queued(recv_take(s)) == recv_queued(s).drop_first(),
        recv_queued(s)[0] == s.events[s.taken as int],
{
    let t = s.taken as int;
    let e = s.events[t];
    assert(s.events.take(t + 1) =~= s.events.take(t).push(e));
    lemma_data_of_push(s.events.take(t), e);
    assert(s.events.skip(t) =~= seq![e] + s.events.skip(t + 1));
    lemma_data_of_add(seq![e], s.events.skip(t + 1));
    lemma_data_of_push(Seq::<SpecStreamEvent>::empty(), e);
    assert(seq![e] =~= Seq::<SpecStreamEvent>::empty().push(e));
    assert(data_of(Seq::<SpecStreamEvent>::empty()) =~= Seq::<u8>::empty());
    assert(s.events.skip(t + 1) =~= s.events.skip(t).drop_first());
}

/// An event pushed after the taken ones joins the queue: `polled` is unchanged and `unpolled` grows by its bytes.
pub proof fn lemma_queued_push(s: SpecRecv, s2: SpecRecv, e: SpecStreamEvent)
    requires
        s.taken <= s.events.len(),
        s2.events == s.events.push(e),
        s2.taken == s.taken,
    ensures
        polled(s2) == polled(s),
        unpolled(s2) == unpolled(s) + ev_len(e),
        recv_queued(s2) == recv_queued(s).push(e),
{
    let t = s.taken as int;
    assert(s2.events.take(t) =~= s.events.take(t));
    assert(s2.events.skip(t) =~= s.events.skip(t).push(e));
    lemma_data_of_push(s.events.skip(t), e);
}

/// Every input but `Take` keeps what was taken, and never lowers the credit returned (`credited`); `Take` moves
/// `taken` by one while events are queued (H34F-R15).
pub proof fn lemma_credited_push(id: u64, window: u64, t: Seq<SpecRecvIn>, i: SpecRecvIn)
    ensures
        !(i is Take) ==> rfc_recv(id, window, t.push(i)).taken == rfc_recv(id, window, t).taken,
        !(i is Take) ==> credited(rfc_recv(id, window, t)) <= credited(rfc_recv(id, window, t.push(i))),
        !(i is Take) ==> polled(rfc_recv(id, window, t)) == polled(rfc_recv(id, window, t.push(i))),
        (i is Credit || i is Stop || i is PeerStop || i is TakeStop) ==> credited(rfc_recv(id, window, t.push(i)))
            == credited(rfc_recv(id, window, t)),
{
    lemma_recv_push(id, window, t, i);
    lemma_recv_inv(id, window, t);
    lemma_recv_inv(id, window, t.push(i));
    let s = rfc_recv(id, window, t);
    let s2 = rfc_recv(id, window, t.push(i));
    if s.err is Some || i is Take {
        return;
    }
    lemma_polled_split(id, s);
    lemma_polled_split(id, s2);
    match i {
        SpecRecvIn::Deliver { max } => {
            lemma_deliver_fields(id, s, max);
            if !(terminal(s.state) || s.taken < s.events.len()) && s2.events.len() > s.events.len() {
                assert(s2.events =~= s.events.push(s2.events.last()));
                lemma_queued_push(s, s2, s2.events.last());
            }
        },
        SpecRecvIn::Reset { code, final_size } => {
            if s2.events != s.events {
                lemma_queued_push(s, s2, SpecStreamEvent::Reset { id, code });
            }
        },
        _ => {},
    }
}

/// Only `PeerStop` and `TakeStop` move `stop_ev`, and they move nothing else (EVCAP-R2b).
pub proof fn lemma_stop_ev_push(id: u64, window: u64, t: Seq<SpecRecvIn>, i: SpecRecvIn)
    ensures
        !(i is PeerStop || i is TakeStop) ==> rfc_recv(id, window, t.push(i)).stop_ev == rfc_recv(id, window, t).stop_ev,
        (i is PeerStop || i is TakeStop) && rfc_recv(id, window, t).err is None ==> rfc_recv(id, window, t.push(i))
            == (SpecRecv { stop_ev: i is PeerStop, ..rfc_recv(id, window, t) }),
{
    lemma_recv_push(id, window, t, i);
    let s = rfc_recv(id, window, t);
    if s.err is None {
        if let SpecRecvIn::Deliver { max } = i {
            lemma_deliver_fields(id, s, max);
        }
    }
}

/// Only a STREAM frame adds to the pieces held, itself.
pub proof fn lemma_ins_push(id: u64, window: u64, t: Seq<SpecRecvIn>, i: SpecRecvIn)
    ensures
        rfc_recv(id, window, t.push(i)).ins == rfc_recv(id, window, t).ins || (i matches SpecRecvIn::Data { off, data, .. }
            && rfc_recv(id, window, t.push(i)).ins == rfc_recv(id, window, t).ins.push((off, data))),
        // Only a frame moves the final size.
        !(i is Data) && !(i is Reset) ==> rfc_recv(id, window, t.push(i)).final_size == rfc_recv(id, window, t).final_size,
        // Only our own stop sets its code, the first one.
        rfc_recv(id, window, t.push(i)).stop == rfc_recv(id, window, t).stop || (i matches SpecRecvIn::Stop { code } && rfc_recv(id, window, t).stop
            is None && rfc_recv(id, window, t.push(i)).stop == Some(code)),
{
    lemma_recv_push(id, window, t, i);
    let s = rfc_recv(id, window, t);
    if s.err is None {
        reveal(rfc_recv_step);
        if let SpecRecvIn::Deliver { max } = i {
            lemma_deliver_fields(id, s, max);
        }
    }
}

/// The first queued event holds every byte not yet taken: a second queued event is a `Reset` (EVCAP-R4).
pub proof fn lemma_unpolled_head(id: u64, s: SpecRecv)
    requires
        recv_inv(id, s),
        s.taken < s.events.len(),
    ensures
        unpolled(s) == ev_len(s.events[s.taken as int]),
        unpolled(recv_take(s)) == 0,
{
    lemma_take_bytes(id, s);
    let t2 = recv_take(s);
    let q = recv_queued(t2);
    if q.len() == 0 {
        assert(data_of(q) =~= Seq::<u8>::empty());
    } else {
        assert(q.len() == 1);
        assert(q =~= Seq::<SpecStreamEvent>::empty().push(s.events.last()));
        lemma_data_of_push(Seq::<SpecStreamEvent>::empty(), s.events.last());
        assert(data_of(Seq::<SpecStreamEvent>::empty()) =~= Seq::<u8>::empty());
        assert(data_of(q) =~= Seq::<u8>::empty());
    }
}

#[verifier::spinoff_prover]
proof fn lemma_data_step(id: u64, s: SpecRecv, off: nat, data: Seq<u8>, fin: bool)
    requires
        recv_inv(id, s),
    ensures
        recv_step_facts(id, s, recv_data(id, s, off, data, fin)),
{
    let s2 = recv_data(id, s, off, data, fin);
    let end = off + data.len();
    assert(s.events =~= s2.events.subrange(0, s.events.len() as int));
    if data_final_bad(s, end, fin) || end > s.limit || terminal(s.state) {
        assert(s.ins =~= s2.ins.subrange(0, s.ins.len() as int));
        return;
    }
    let m = rfc_received(s.ins);
    let ins = s.ins.push((off, data));
    assert(ins.drop_last() =~= s.ins);
    let m2 = rfc_received(ins);
    let n = rfc_contiguous(m);
    let n2 = rfc_contiguous(m2);
    let d = s.delivered;
    lemma_received_push(s.ins, off, data);
    lemma_contiguous_exists(m);
    lemma_contiguous_exists(m2);
    lemma_contiguous_mono(m, m2);
    assert(forall|k: nat| #[trigger] m2.contains_key(k) ==> k < s2.high);
    // The delivered prefix is unchanged: the first bytes received at an offset win.
    assert(rfc_prefix(m2, d) =~= rfc_prefix(m, d)) by {
        assert forall|i: int| 0 <= i < d implies #[trigger] rfc_prefix(m2, d)[i] == rfc_prefix(
            m,
            d,
        )[i] by {
            assert(m.contains_key(i as nat));
        }
    }
    // In "Data Recvd" every byte below the final size was received: the state stays.
    if s.state is DataRecvd {
        let f = s.final_size->0;
        assert(!m2.contains_key(f));
        lemma_contiguous_le(m2, f);
    }
    assert(s.ins =~= s2.ins.subrange(0, s.ins.len() as int));
    if s.state is Recv && s2.state is DataRecvd {
        assert(recv_edge(RecvState::Recv, RecvState::SizeKnown) && recv_edge(
            RecvState::SizeKnown,
            RecvState::DataRecvd,
        ));
    }
}

proof fn lemma_deliver_step(id: u64, s: SpecRecv, max: nat)
    requires
        recv_inv(id, s),
    ensures
        recv_step_facts(id, s, recv_deliver(id, s, max)),
{
    reveal(recv_deliver);
    let s2 = recv_deliver(id, s, max);
    assert(s.ins =~= s2.ins.subrange(0, s.ins.len() as int));
    if terminal(s.state) || s.taken < s.events.len() {
        assert(s.events =~= s2.events.subrange(0, s.events.len() as int));
        return;
    }
    let m = rfc_received(s.ins);
    let n = rfc_contiguous(m);
    let d = s.delivered;
    let d2 = s2.delivered;
    lemma_contiguous_exists(m);
    lemma_contiguous_le(m, s.high);
    // The prefix grows by the bytes delivered.
    assert(rfc_prefix(m, d) + rfc_prefix(m, n).subrange(d as int, d2 as int) =~= rfc_prefix(m, d2));
    let done = s.state is DataRecvd && s.final_size == Some(d2);
    if d2 > d || done {
        let e = SpecStreamEvent::Data {
            id,
            data: rfc_prefix(m, n).subrange(d as int, d2 as int),
            fin: done,
        };
        lemma_data_of_push(s.events, e);
        assert(s2.events == s.events.push(e));
        assert forall|i: int|
            #![trigger s2.events[i]]
            0 <= i < s2.events.len() implies recv_event_ok(
            s2.events[i],
            id,
            i == s2.events.len() - 1,
        ) by {
            if i < s.events.len() {
                assert(s2.events[i] == s.events[i]);
                assert(recv_event_ok(s.events[i], id, i == s.events.len() - 1));
                if i == s.events.len() - 1 {
                    assert(!ends_stream(s.events.last()));
                }
            }
        }
    }
    assert(s.events.is_prefix_of(s2.events)) by {
        assert(s.events =~= s2.events.subrange(0, s.events.len() as int));
    }
}

proof fn lemma_reset_step(id: u64, s: SpecRecv, code: u64, fs: nat)
    requires
        recv_inv(id, s),
    ensures
        recv_step_facts(id, s, recv_reset(id, s, code, fs)),
{
    let s2 = recv_reset(id, s, code, fs);
    if !((s.final_size is Some && s.final_size != Some(fs)) || fs < s.high || fs > s.limit
        || terminal(s.state) || s.state is DataRecvd) {
        let e = SpecStreamEvent::Reset { id, code };
        lemma_data_of_push(s.events, e);
        assert(data_of(s2.events) =~= data_of(s.events));
        assert forall|i: int|
            #![trigger s2.events[i]]
            0 <= i < s2.events.len() implies recv_event_ok(
            s2.events[i],
            id,
            i == s2.events.len() - 1,
        ) by {
            if i < s.events.len() {
                assert(s2.events[i] == s.events[i]);
                assert(recv_event_ok(s.events[i], id, i == s.events.len() - 1));
                if i == s.events.len() - 1 {
                    assert(!ends_stream(s.events.last()));
                }
            }
        }
    }
    assert(s.events.is_prefix_of(s2.events)) by {
        assert(s.events =~= s2.events.subrange(0, s.events.len() as int));
    }
    assert(s.ins =~= s2.ins.subrange(0, s.ins.len() as int));
}

/// The inputs that add no bytes and no event: credit, stops and takes.
proof fn lemma_flag_step(id: u64, s: SpecRecv, i: SpecRecvIn)
    requires
        recv_inv(id, s),
        !(i is Data || i is Reset || i is Deliver),
    ensures
        recv_step_facts(id, s, rfc_recv_step(id, s, i)),
{
    reveal(rfc_recv_step);
    let s2 = rfc_recv_step(id, s, i);
    assert(s.events =~= s2.events.subrange(0, s.events.len() as int));
    assert(s.ins =~= s2.ins.subrange(0, s.ins.len() as int));
}

proof fn lemma_step(id: u64, s: SpecRecv, i: SpecRecvIn)
    requires
        recv_inv(id, s),
    ensures
        recv_step_facts(id, s, rfc_recv_step(id, s, i)),
{
    reveal(rfc_recv_step);
    match i {
        SpecRecvIn::Data { off, data, fin } => lemma_data_step(id, s, off, data, fin),
        SpecRecvIn::Reset { code, final_size } => lemma_reset_step(id, s, code, final_size),
        SpecRecvIn::Deliver { max } => lemma_deliver_step(id, s, max),
        _ => lemma_flag_step(id, s, i),
    }
}

/// A run of the first `b` bytes is the same run of the first `c >= b`.
pub proof fn lemma_prefix_sub(m: Map<nat, u8>, a: nat, b: nat, c: nat)
    requires
        a <= b <= c,
    ensures
        rfc_prefix(m, b).subrange(a as int, b as int) == rfc_prefix(m, c).subrange(a as int, b as int),
{
    assert(rfc_prefix(m, b).subrange(a as int, b as int) =~= rfc_prefix(m, c).subrange(a as int, b as int));
}

/// `recv_deliver`'s fields, for callers that hide it: none change in a terminal state.
pub proof fn lemma_deliver_fields(id: u64, s: SpecRecv, max: nat)
    ensures
        terminal(s.state) || s.taken < s.events.len() ==> recv_deliver(id, s, max) == s,
        !terminal(s.state) && s.taken >= s.events.len() ==> ({
            let s2 = recv_deliver(id, s, max);
            let k = if max < recv_avail(s) {
                max
            } else {
                recv_avail(s)
            };
            let d = s.delivered + k;
            let done = s.state is DataRecvd && s.final_size == Some(d);
            let m = rfc_received(s.ins);
            &&& s2.delivered == d
            &&& s2.state == if done {
                RecvState::DataRead
            } else {
                s.state
            }
            &&& s2.events == if k > 0 || done {
                s.events.push(
                    SpecStreamEvent::Data {
                        id,
                        data: rfc_prefix(m, rfc_contiguous(m)).subrange(s.delivered as int, d as int),
                        fin: done,
                    },
                )
            } else {
                s.events
            }
            &&& s2.ins == s.ins
            &&& s2.high == s.high
            &&& s2.final_size == s.final_size
            &&& s2.limit == s.limit
            &&& s2.stopped == s.stopped
            &&& s2.stop == s.stop
            &&& s2.err == s.err
            &&& s2.taken == s.taken
            &&& s2.stop_ev == s.stop_ev
        }),
{
    reveal(recv_deliver);
}

/// A delivery never raises the delivery weight, and leaves nothing ready: it emitted an event (so the part waits
/// for `poll_stream_events`), or there was nothing to deliver.
pub proof fn lemma_deliver_wt(id: u64, s: SpecRecv, max: nat)
    requires
        recv_inv(id, s),
        max >= 1,
    ensures
        rx_wt(recv_deliver(id, s, max)) <= rx_wt(s),
        !recv_ready(recv_deliver(id, s, max)),
        recv_deliver(id, s, max).taken == s.taken,
{
    reveal(recv_deliver);
    let s2 = recv_deliver(id, s, max);
    if terminal(s.state) || s.taken < s.events.len() {
        return;
    }
    let m = rfc_received(s.ins);
    lemma_contiguous_exists(m);
    lemma_contiguous_le(m, s.high);
    if s2.events.len() > s.events.len() {
        assert(s2.events =~= s.events.push(s2.events.last()));
        assert(recv_queued(s2) =~= recv_queued(s).push(s2.events.last()));
    } else {
        assert(s2.events == s.events);
    }
}

/// Taking an event lowers the delivery weight by one, and changes nothing a delivery reads but the gate.
pub proof fn lemma_take_wt(id: u64, s: SpecRecv)
    requires
        recv_inv(id, s),
        s.taken < s.events.len(),
    ensures
        rx_wt(recv_take(s)) + 1 == rx_wt(s),
        recv_take(s).state == s.state,
        recv_take(s).events == s.events,
        recv_pending(recv_take(s)) == recv_pending(s),
        recv_take(s).taken == s.taken + 1,
{
    lemma_take_bytes(id, s);
}

/// No input (a part that failed takes none) is a step.
proof fn lemma_facts_refl(id: u64, s: SpecRecv)
    requires
        recv_inv(id, s),
    ensures
        recv_step_facts(id, s, s),
{
    assert(s.events =~= s.events.subrange(0, s.events.len() as int));
    assert(s.ins =~= s.ins.subrange(0, s.ins.len() as int));
}

/// One more input, in terms of the fold.
// Its own prover: under one Z3 seed the shared context sent it to 10.5M (9b2 Task 10b sweep; RCA
// docs/rca/2026-11-16-smt-order-fragility.md).
#[verifier::spinoff_prover]
pub proof fn lemma_recv_push(id: u64, window: u64, t: Seq<SpecRecvIn>, i: SpecRecvIn)
    ensures
        rfc_recv(id, window, t.push(i)) == if rfc_recv(id, window, t).err is Some {
            rfc_recv(id, window, t)
        } else {
            rfc_recv_step(id, rfc_recv(id, window, t), i)
        },
        rfc_recv_step(id, rfc_recv(id, window, t), i) == match i {
            SpecRecvIn::Data { off, data, fin } => recv_data(id, rfc_recv(id, window, t), off, data, fin),
            SpecRecvIn::Reset { code, final_size } => recv_reset(id, rfc_recv(id, window, t), code, final_size),
            SpecRecvIn::Credit { limit } => SpecRecv {
                limit: if limit > rfc_recv(id, window, t).limit {
                    limit
                } else {
                    rfc_recv(id, window, t).limit
                },
                ..rfc_recv(id, window, t)
            },
            SpecRecvIn::Stop { code } => recv_stop(rfc_recv(id, window, t), code),
            SpecRecvIn::Deliver { max } => recv_deliver(id, rfc_recv(id, window, t), max),
            SpecRecvIn::Take => recv_take(rfc_recv(id, window, t)),
            SpecRecvIn::PeerStop => SpecRecv { stop_ev: true, ..rfc_recv(id, window, t) },
            SpecRecvIn::TakeStop => SpecRecv { stop_ev: false, ..rfc_recv(id, window, t) },
        },
        recv_step_facts(id, rfc_recv(id, window, t), rfc_recv(id, window, t.push(i))),
{
    hide(recv_step_facts);
    hide(recv_inv);
    hide(recv_data);
    hide(recv_reset);
    reveal(rfc_recv_step);
    assert(t.push(i).drop_last() =~= t);
    lemma_recv_inv(id, window, t);
    let s = rfc_recv(id, window, t);
    if s.err is Some {
        lemma_facts_refl(id, s);
    } else {
        lemma_step(id, s, i);
    }
}

/// Every reachable state satisfies the invariant, E1–E3 among it.
pub proof fn lemma_recv_inv(id: u64, window: u64, t: Seq<SpecRecvIn>)
    ensures
        recv_inv(id, rfc_recv(id, window, t)),
        rfc_recv(id, window, t).limit >= window,
    decreases t.len(),
{
    if t.len() == 0 {
        let m = rfc_received(Seq::<(nat, Seq<u8>)>::empty());
        lemma_contiguous_exists(m);
        assert(!m.contains_key(0));
        lemma_contiguous_le(m, 0);
        assert(rfc_prefix(m, 0) =~= Seq::<u8>::empty());
    } else {
        let p = t.drop_last();
        lemma_recv_inv(id, window, p);
        assert(p.push(t.last()) =~= t);
        let s = rfc_recv(id, window, p);
        if s.err is None {
            lemma_step(id, s, t.last());
        }
    }
}

/// The stream's consumption of connection credit only grows (and so does what it retires).
pub proof fn lemma_counted_monotone(id: u64, window: u64, t: Seq<SpecRecvIn>, i: SpecRecvIn)
    ensures
        counted(rfc_recv(id, window, t)) <= counted(rfc_recv(id, window, t.push(i))),
        retired(rfc_recv(id, window, t)) <= retired(rfc_recv(id, window, t.push(i))),
{
    lemma_recv_push(id, window, t, i);
}

pub proof fn lemma_retired_le_counted(id: u64, window: u64, t: Seq<SpecRecvIn>)
    ensures
        retired(rfc_recv(id, window, t)) <= counted(rfc_recv(id, window, t)),
{
    lemma_recv_inv(id, window, t);
}

/// Every step follows Figure 3 (`recv_step_ok`), events only grow by appending, and nothing
/// changes the state or events after a terminal state (E3).
pub proof fn lemma_recv_step_ok(id: u64, window: u64, t: Seq<SpecRecvIn>, i: SpecRecvIn)
    ensures
        recv_step_ok(rfc_recv(id, window, t).state, rfc_recv(id, window, t.push(i)).state),
        rfc_recv(id, window, t).events.is_prefix_of(rfc_recv(id, window, t.push(i)).events),
        terminal(rfc_recv(id, window, t).state) ==> rfc_recv(id, window, t.push(i)).events
            == rfc_recv(id, window, t).events,
{
    lemma_recv_push(id, window, t, i);
}

// ---- Order independence for consistent STREAM data ----

pub open spec fn data_only(t: Seq<SpecRecvIn>) -> bool {
    forall|j: int| #![trigger t[j]] 0 <= j < t.len() ==> t[j] is Data
}

/// A STREAM input carrying bytes of `s` at their offsets, with a FIN only at its end.
pub open spec fn consistent_with(i: SpecRecvIn, s: Seq<u8>) -> bool {
    match i {
        SpecRecvIn::Data { off, data, fin } => off + data.len() <= s.len() && data == s.subrange(
            off as int,
            (off + data.len()) as int,
        ) && (fin ==> off + data.len() == s.len()),
        _ => true,
    }
}

pub open spec fn all_consistent(t: Seq<SpecRecvIn>, s: Seq<u8>) -> bool {
    forall|j: int| #![trigger t[j]] 0 <= j < t.len() ==> consistent_with(t[j], s)
}

pub open spec fn pair_of(i: SpecRecvIn) -> (nat, Seq<u8>) {
    match i {
        SpecRecvIn::Data { off, data, .. } => (off, data),
        _ => (0, Seq::empty()),
    }
}

pub open spec fn pairs(t: Seq<SpecRecvIn>) -> Seq<(nat, Seq<u8>)> {
    t.map_values(|i: SpecRecvIn| pair_of(i))
}

pub open spec fn is_fin_in(i: SpecRecvIn) -> bool {
    i matches SpecRecvIn::Data { fin: true, .. }
}

pub open spec fn has_fin(t: Seq<SpecRecvIn>) -> bool {
    exists|j: int| 0 <= j < t.len() && is_fin_in(#[trigger] t[j])
}

/// For a consistent, error-free STREAM-only trace: everything was inserted (nothing is delivered
/// without a `Deliver` input, so no state is terminal), and the final size is `s`'s once a FIN
/// arrived.
proof fn lemma_data_trace_ind(id: u64, window: u64, t: Seq<SpecRecvIn>, s: Seq<u8>)
    requires
        data_only(t),
        all_consistent(t, s),
        rfc_recv(id, window, t).err is None,
    ensures
        ({
            let st = rfc_recv(id, window, t);
            &&& !terminal(st.state)
            &&& st.ins == pairs(t)
            &&& st.final_size == if has_fin(t) {
                Some(s.len())
            } else {
                None::<nat>
            }
        }),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(pairs(t) =~= Seq::<(nat, Seq<u8>)>::empty());
        return;
    }
    let p = t.drop_last();
    let i = t.last();
    assert(p.push(i) =~= t);
    lemma_recv_push(id, window, p, i);
    assert forall|j: int| #![trigger p[j]] 0 <= j < p.len() implies p[j] is Data && consistent_with(
        p[j],
        s,
    ) by {
        assert(p[j] == t[j]);
    }
    lemma_data_trace_ind(id, window, p, s);
    assert(t[t.len() - 1] == i);
    assert(consistent_with(i, s));
    assert(pairs(t) =~= pairs(p).push(pair_of(i)));
    if has_fin(p) {
        let j = choose|j: int| 0 <= j < p.len() && is_fin_in(#[trigger] p[j]);
        assert(t[j] == p[j]);
    }
    if is_fin_in(i) {
        assert(is_fin_in(t[t.len() - 1]));
    }
    if has_fin(t) && !is_fin_in(i) {
        let j = choose|j: int| 0 <= j < t.len() && is_fin_in(#[trigger] t[j]);
        assert(p[j] == t[j]);
    }
}

/// The ranges of a consistent trace are consistent with `s`.
proof fn lemma_pairs_consistent(t: Seq<SpecRecvIn>, s: Seq<u8>, k: nat)
    requires
        data_only(t),
        all_consistent(t, s),
        k <= t.len(),
    ensures
        forall|j: int|
            #![trigger pairs(t).take(k as int)[j]]
            0 <= j < k ==> pairs(t).take(k as int)[j].0 + pairs(t).take(k as int)[j].1.len()
                <= s.len() && pairs(t).take(k as int)[j].1 == s.subrange(
                pairs(t).take(k as int)[j].0 as int,
                (pairs(t).take(k as int)[j].0 + pairs(t).take(k as int)[j].1.len()) as int,
            ),
{
    assert forall|j: int| #![trigger pairs(t).take(k as int)[j]] 0 <= j < k implies pairs(t).take(
        k as int,
    )[j].0 + pairs(t).take(k as int)[j].1.len() <= s.len() && pairs(t).take(k as int)[j].1
        == s.subrange(
        pairs(t).take(k as int)[j].0 as int,
        (pairs(t).take(k as int)[j].0 + pairs(t).take(k as int)[j].1.len()) as int,
    ) by {
        assert(pairs(t).take(k as int)[j] == pair_of(t[j]));
        assert(consistent_with(t[j], s));
    }
}

/// What a consistent STREAM-only trace has received in order, in terms of the set of ranges in
/// it: the contiguous prefix is `s`'s, and "Data Recvd" is a FIN with all of `s` received.
proof fn lemma_data_trace(id: u64, window: u64, t: Seq<SpecRecvIn>, s: Seq<u8>)
    requires
        data_only(t),
        all_consistent(t, s),
        rfc_recv(id, window, t).err is None,
    ensures
        rfc_recv(id, window, t).ins == pairs(t),
        rfc_prefix(rfc_received(pairs(t)), rfc_contiguous(rfc_received(pairs(t)))) == s.take(
            rfc_contiguous(rfc_received(pairs(t))) as int,
        ),
        (rfc_recv(id, window, t).state is DataRecvd) <==> has_fin(t) && rfc_contiguous(
            rfc_received(pairs(t)),
        ) == s.len(),
{
    hide(rfc_recv_step);
    lemma_data_trace_ind(id, window, t, s);
    lemma_recv_inv(id, window, t);
    lemma_pairs_consistent(t, s, t.len());
    assert(pairs(t).take(t.len() as int) =~= pairs(t));
    theorem_reassembly_order_free(pairs(t), s);
}

/// When every STREAM input carries bytes of `s` at their offsets, what is received in order (the
/// contiguous prefix, which is `s`'s) and whether all data was received ("Data Recvd") depend
/// only on the multiset of inputs, not their order or duplication. For the frame path's traces, which
/// also deliver: `recv_order::theorem_recv_frame_order_free` (what is delivered is `s`'s prefix).
pub proof fn theorem_recv_order_free(
    id: u64,
    window: u64,
    t1: Seq<SpecRecvIn>,
    t2: Seq<SpecRecvIn>,
    s: Seq<u8>,
)
    requires
        data_only(t1),
        data_only(t2),
        t1.to_multiset() == t2.to_multiset(),
        all_consistent(t1, s),
        all_consistent(t2, s),
        rfc_recv(id, window, t1).err is None,
        rfc_recv(id, window, t2).err is None,
    ensures
        rfc_contiguous(rfc_received(rfc_recv(id, window, t1).ins)) == rfc_contiguous(
            rfc_received(rfc_recv(id, window, t2).ins),
        ),
        rfc_prefix(
            rfc_received(rfc_recv(id, window, t1).ins),
            rfc_contiguous(rfc_received(rfc_recv(id, window, t1).ins)),
        ) == s.take(rfc_contiguous(rfc_received(rfc_recv(id, window, t1).ins)) as int),
        (rfc_recv(id, window, t1).state is DataRecvd) == (rfc_recv(id, window, t2).state is DataRecvd),
{
    hide(rfc_recv_step);
    lemma_data_trace(id, window, t1, s);
    lemma_data_trace(id, window, t2, s);
    lemma_same_ranges(t1, t2, s);
    lemma_same_ranges(t2, t1, s);
    let m1 = rfc_received(pairs(t1));
    let m2 = rfc_received(pairs(t2));
    lemma_contiguous_exists(m1);
    assert forall|j: nat| j < rfc_contiguous(m1) implies m2.contains_key(j) by {
        assert(m1.contains_key(j));
    }
    lemma_contiguous_is(m2, rfc_contiguous(m1));
}

/// An element of `t1` is an element of `t2`.
proof fn lemma_in_both(t1: Seq<SpecRecvIn>, t2: Seq<SpecRecvIn>, j: int)
    requires
        t1.to_multiset() == t2.to_multiset(),
        0 <= j < t1.len(),
    ensures
        exists|q: int| 0 <= q < t2.len() && t2[q] == t1[j],
{
    t1.to_multiset_ensures();
    t2.to_multiset_ensures();
    assert(t1.contains(t1[j]));
    assert(t2.to_multiset().count(t1[j]) > 0);
    assert(t2.contains(t1[j]));
}

/// The offsets a consistent STREAM-only trace received are those its ranges cover (split from
/// `lemma_same_ranges` for the rlimit).
proof fn lemma_pairs_covered(t: Seq<SpecRecvIn>, s: Seq<u8>)
    requires
        data_only(t),
        all_consistent(t, s),
    ensures
        forall|o: nat| #[trigger] rfc_received(pairs(t)).contains_key(o) <==> covered(pairs(t), o),
{
    hide(rfc_recv_step);
    lemma_pairs_consistent(t, s, t.len());
    assert(pairs(t).take(t.len() as int) =~= pairs(t));
    theorem_reassembly_order_free(pairs(t), s);
}

/// Every range and FIN of `t1` is in `t2`.
proof fn lemma_same_ranges(t1: Seq<SpecRecvIn>, t2: Seq<SpecRecvIn>, s: Seq<u8>)
    requires
        data_only(t1),
        data_only(t2),
        t1.to_multiset() == t2.to_multiset(),
        all_consistent(t1, s),
        all_consistent(t2, s),
    ensures
        forall|k: nat| #[trigger] rfc_received(pairs(t1)).contains_key(k) ==> rfc_received(
            pairs(t2),
        ).contains_key(k),
        has_fin(t1) ==> has_fin(t2),
{
    hide(rfc_recv_step);
    lemma_pairs_covered(t1, s);
    lemma_pairs_covered(t2, s);
    assert forall|k: nat| #[trigger] rfc_received(pairs(t1)).contains_key(k) implies rfc_received(
        pairs(t2),
    ).contains_key(k) by {
        let p1 = pairs(t1);
        let j = choose|j: int| #![trigger p1[j]] 0 <= j < p1.len() && p1[j].0 <= k < p1[j].0
            + p1[j].1.len();
        lemma_in_both(t1, t2, j);
        let q = choose|q: int| 0 <= q < t2.len() && t2[q] == t1[j];
        assert(pairs(t2)[q] == p1[j]);
    }
    if has_fin(t1) {
        let j = choose|j: int| 0 <= j < t1.len() && is_fin_in(#[trigger] t1[j]);
        lemma_in_both(t1, t2, j);
        let q = choose|q: int| 0 <= q < t2.len() && t2[q] == t1[j];
        assert(is_fin_in(t2[q]));
    }
}

// ---- Exec ----

pub open spec fn opt_nat(o: Option<u64>) -> Option<nat> {
    match o {
        Some(v) => Some(v as nat),
        None => None,
    }
}

/// The client was told nothing more: an op that sends nothing.
pub open spec fn rx_claims_kept(a: RecvStream, b: RecvStream) -> bool {
    &&& b.claim_stop() is Some ==> b.claim_stop() == a.claim_stop()
    &&& b.claim_credit() is Some ==> b.claim_credit() == a.claim_credit()
}

/// A gap below the largest offset received, of a stream not reset, or bytes delivered that the application has not taken.
/// Where no stream has either, a peer with no credit left was given more (`spent_ok`, `Streams`' `wf_spent`).
pub open spec fn lagging(s: SpecRecv) -> bool {
    unpolled(s) > 0 || !(s.state is ResetRead) && rfc_contiguous(rfc_received(s.ins)) < s.high
}

/// A stream in "Recv", not stopped, not lagging, leaves the peer credit on it: the largest limit it was told or will be
/// is past the largest offset it sent, or is all there is (RFC 9000 §4.2). Opaque: every step of a part keeps it
/// (`RecvStream::lemma_spent_*`), but `on_data`, whose delivery follows it (`lemma_spent_fed`).
#[verifier::opaque]
pub open spec fn spent_ok(r: RecvStream) -> bool {
    r.rfc().state is Recv && r.stop_code() is None && r.rfc().high > 0 && !lagging(r.rfc()) ==> r.rfc().high < r.told_limit()
        || r.told_limit() == VARINT_MAX
}

/// Where the stream has not ended, an event queued for the application carries bytes: a delivery of none pushes only
/// the end.
pub proof fn lemma_queued_bytes(id: u64, window: u64, t: Seq<SpecRecvIn>)
    ensures
        ({
            let s = rfc_recv(id, window, t);
            !terminal(s.state) && s.taken < s.events.len() ==> unpolled(s) > 0
        }),
    decreases t.len(),
{
    if t.len() > 0 {
        let (p, i) = (t.drop_last(), t.last());
        let (s0, s) = (rfc_recv(id, window, p), rfc_recv(id, window, t));
        lemma_queued_bytes(id, window, p);
        lemma_recv_inv(id, window, p);
        lemma_recv_inv(id, window, t);
        assert(p.push(i) =~= t);
        lemma_recv_push(id, window, p, i);
        if s0.err is None && !terminal(s.state) && s.taken < s.events.len() {
            reveal(rfc_recv_step);
            match i {
                SpecRecvIn::Deliver { max } => {
                    lemma_deliver_fields(id, s0, max);
                    if s0.taken >= s0.events.len() && !terminal(s0.state) {
                        lemma_polled_split(id, s0);
                        lemma_polled_split(id, s);
                        assert(s.events.take(s.taken as int) =~= s0.events.take(s0.taken as int));
                    }
                },
                SpecRecvIn::Take => {
                    if s0.taken < s0.events.len() {
                        lemma_unpolled_head(id, s0);
                    }
                },
                _ => {},
            }
        }
    }
}

/// `lemma_fed_lags` on the states alone: after a STREAM frame and its delivery, a stream that neither lags nor
/// handed over a byte had no gap and counts no more.
#[verifier::spinoff_prover]
proof fn lemma_fill_hands_over(id: u64, s0: SpecRecv, s1: SpecRecv, s2: SpecRecv, off: nat, data: Seq<u8>, fin: bool)
    requires
        recv_inv(id, s0),
        recv_inv(id, s1),
        recv_inv(id, s2),
        s1 == recv_data(id, s0, off, data, fin),
        s1.err is None,
        s2 == recv_deliver(id, s1, data.len()),
        !terminal(s1.state) && s1.taken < s1.events.len() ==> unpolled(s1) > 0,
        !lagging(s2),
        credited(s2) <= credited(s0),
        counted(s0) <= counted(s1) <= counted(s2),
        credited(s0) <= credited(s1) <= credited(s2),
    ensures
        !lagging(s0),
        counted(s2) == counted(s0),
{
    lemma_deliver_fields(id, s1, data.len());
    lemma_polled_split(id, s0);
    lemma_polled_split(id, s2);
    if terminal(s0.state) {
        assert(s1 == s0 && s2 == s0);
    } else {
        let (m0, m1) = (rfc_received(s0.ins), rfc_received(s1.ins));
        assert(!m0.contains_key(s0.high));
        lemma_contiguous_le(m0, s0.high);
        assert(!m1.contains_key(s1.high));
        lemma_contiguous_le(m1, s1.high);
        assert(s2.state !is ResetRead);
        assert(unpolled(s0) == 0 && unpolled(s2) == 0 && s2.delivered == s0.delivered);
        assert(s2.high == s1.high && s2.ins == s1.ins);
        // a gap filled, or a byte past the largest offset, would be handed over
        if rfc_contiguous(m0) < s1.high {
            lemma_received_push(s0.ins, off, data);
            assert(s1.ins =~= s0.ins.push((off, data)));
            if data.len() == 0 {
                lemma_contiguous_mono(m1, m0);
            }
            assert(false);
        }
        assert(!lagging(s0));
    }
}

/// The receiving part of one stream.
pub struct RecvStream {
    id: u64,
    state: RecvState,
    re: Option<Reassembly>,
    high: u64,
    final_size: Option<u64>,
    credit: RecvCredit,
    /// The code of our STOP_SENDING, once we sent one.
    stopped: Option<u64>,
    stop_pending: bool,
    /// H34F-R15: the stream's events queued for the application (`recv_queued`), and their bytes (`unpolled`).
    pend: u64,
    unpolled: u64,
    /// EVCAP-R2b: a `StopSending` event of this stream is queued for the application (`stop_ev`).
    stop_ev: bool,
    trace: Ghost<Seq<SpecRecvIn>>,
    emitted: Ghost<Seq<SpecStreamEvent>>,
}

impl RecvStream {
    pub closed spec fn trace(&self) -> Seq<SpecRecvIn> {
        self.trace@
    }

    pub closed spec fn emitted(&self) -> Seq<SpecStreamEvent> {
        self.emitted@
    }

    pub closed spec fn id_spec(&self) -> u64 {
        self.id
    }

    pub closed spec fn window_spec(&self) -> u64 {
        self.credit.window_spec()
    }

    /// The code of our STOP_SENDING, once stopped.
    pub closed spec fn stop_code(&self) -> Option<u64> {
        self.stopped
    }

    /// The largest limit of the stream the peer has been told or will be.
    pub open spec fn told_limit(&self) -> nat {
        match self.pending_credit_spec() {
            Some(v) => v as nat,
            None => self.rfc().limit,
        }
    }

    /// The spec state after the inputs so far.
    pub open spec fn rfc(&self) -> SpecRecv {
        rfc_recv(self.id_spec(), self.window_spec(), self.trace())
    }

    pub closed spec fn buffered_len_spec(&self) -> usize {
        match self.re {
            Some(r) => r.buf_len_spec(),
            None => 0,
        }
    }

    pub closed spec fn pending_credit_spec(&self) -> Option<u64> {
        if self.state is Recv && self.stopped is None {
            self.credit.pending_spec()
        } else {
            None
        }
    }

    /// The positions the reassembly ring's pages hold (`PAGE` each; a position is one byte and one
    /// flag), none once reset.
    pub closed spec fn buffered_phys(&self) -> nat {
        match self.re {
            Some(r) => r.pages() * (PAGE as nat),
            None => 0,
        }
    }

    pub closed spec fn pending_stop_spec(&self) -> Option<u64> {
        if self.stop_pending && (self.state is Recv || self.state is SizeKnown) {
            self.stopped
        } else {
            None
        }
    }

    /// Our STOP_SENDING's code, while it is not pending and the stream may still be cut short: the client was told it.
    pub open spec fn claim_stop(&self) -> Option<u64> {
        if self.rfc().state is Recv && self.pending_stop_spec() is None {
            self.stop_code()
        } else {
            None
        }
    }

    /// The limit we raised, while no update of it is pending: the client was told it.
    pub open spec fn claim_credit(&self) -> Option<u64> {
        if self.rfc().state is Recv && self.stop_code() is None && self.pending_credit_spec() is None && self.rfc().limit > self.window_spec() {
            Some(self.rfc().limit as u64)
        } else {
            None
        }
    }

    pub closed spec fn wf(&self) -> bool {
        let s = self.rfc();
        &&& s.err is None
        &&& s.events == self.emitted@
        &&& recv_inv(self.id, s)
        &&& self.credit.wf()
        &&& self.credit.cap_spec() == VARINT_MAX
        &&& self.credit.window_spec() <= MAX_RECV_WINDOW
        &&& s.state == self.state
        &&& s.high == self.high as nat
        &&& s.final_size == opt_nat(self.final_size)
        &&& s.limit == self.credit.limit_spec() as nat
        // H34F-R15: the stream's credit returns as the application takes the bytes (`polled`), not at delivery.
        &&& polled(s) == self.credit.consumed_spec() as nat
        // More credit is owed only for bytes read.
        &&& self.credit.window_spec() <= self.credit.limit_spec()
        &&& self.credit.pending_spec() is Some ==> self.credit.consumed_spec() > 0
        &&& self.pend as nat + s.taken == s.events.len()
        &&& self.unpolled as nat == unpolled(s)
        &&& self.stop_ev == s.stop_ev
        &&& s.stopped == self.stopped is Some
        &&& s.stop == self.stopped
        &&& self.stop_pending ==> self.stopped is Some
        &&& self.stopped matches Some(c) ==> c <= VARINT_MAX
        &&& (self.re is None <==> s.state is ResetRead)
        &&& self.re matches Some(r) ==> r.wf() && r.inserted() == s.ins && r.base() == s.delivered
            && r.window() == self.credit.window_spec()
        // The per-stream buffer bound, from `insert`'s and `pop`'s high-water ensures.
        &&& self.buffered_len_spec() <= s.limit - s.delivered
        &&& self.buffered_len_spec() <= counted(s) - retired(s)
    }

    /// A frame after which nothing waits to be taken, and no byte is handed over, moves neither the contiguous bytes
    /// nor the largest offset.
    #[verifier::spinoff_prover]
    proof fn lemma_spent_still(r0: RecvStream, off: nat, data: Seq<u8>, fin: bool)
        requires
            r0.wf(),
            ({
                let (id, w) = (r0.id_spec(), r0.window_spec());
                let s0 = r0.rfc();
                let s1 = rfc_recv(id, w, r0.trace().push(SpecRecvIn::Data { off, data, fin }));
                &&& !terminal(s0.state) && !terminal(s1.state) && s1.err is None
                &&& s1 == recv_data(id, s0, off, data, fin)
                &&& s1.delivered == s0.delivered && unpolled(s1) == 0
                // the delivery of the frame's length hands nothing over
                &&& recv_deliver(id, s1, data.len()).delivered == s1.delivered
                &&& rfc_contiguous(rfc_received(s1.ins)) >= s1.high
            }),
        ensures
            ({
                let s0 = r0.rfc();
                let s1 = rfc_recv(r0.id_spec(), r0.window_spec(), r0.trace().push(SpecRecvIn::Data { off, data, fin }));
                &&& rfc_contiguous(rfc_received(s0.ins)) == rfc_contiguous(rfc_received(s1.ins))
                &&& s1.high == s0.high
            }),
    {
        let (id, w) = (r0.id_spec(), r0.window_spec());
        let t1 = r0.trace().push(SpecRecvIn::Data { off, data, fin });
        let (s0, s1) = (r0.rfc(), rfc_recv(id, w, t1));
        r0.lemma_wf();
        lemma_recv_push(id, w, r0.trace(), SpecRecvIn::Data { off, data, fin });
        reveal(rfc_recv_step);
        lemma_recv_inv(id, w, t1);
        lemma_recv_inv(id, w, r0.trace());
        let (m0, m1) = (rfc_received(s0.ins), rfc_received(s1.ins));
        assert(!m0.contains_key(s0.high));
        lemma_contiguous_le(m0, s0.high);
        assert(!m1.contains_key(s1.high));
        lemma_contiguous_le(m1, s1.high);
        lemma_received_push(s0.ins, off, data);
        assert(s1.ins =~= s0.ins.push((off, data)));
        lemma_contiguous_mono(m0, m1);
        if data.len() == 0 {
            lemma_contiguous_mono(m1, m0);
        } else {
            lemma_queued_bytes(id, w, t1);
            assert(s1.taken >= s1.events.len());
            lemma_deliver_fields(id, s1, data.len());
            assert(rfc_contiguous(m1) == s1.delivered);
        }
    }

    /// A STREAM frame and its delivery keep `spent_ok`: the frame raises the largest offset only with a gap, or with
    /// bytes that the delivery hands over.
    #[verifier::spinoff_prover]
    pub proof fn lemma_spent_fed(r0: RecvStream, r2: RecvStream, off: nat, data: Seq<u8>, fin: bool)
        requires
            r0.wf(),
            r2.wf(),
            spent_ok(r0),
            r2.id_spec() == r0.id_spec(),
            r2.window_spec() == r0.window_spec(),
            r2.trace() == r0.trace().push(SpecRecvIn::Data { off, data, fin }).push(SpecRecvIn::Deliver { max: data.len() }),
            r2.stop_code() == r0.stop_code(),
            r2.rfc().state is Recv ==> r2.pending_credit_spec() == r0.pending_credit_spec(),
        ensures
            spent_ok(r2),
    {
        reveal(spent_ok);
        let (id, w) = (r0.id_spec(), r0.window_spec());
        let (i1, i2) = (SpecRecvIn::Data { off, data, fin }, SpecRecvIn::Deliver { max: data.len() });
        let (s0, t1) = (r0.rfc(), r0.trace().push(i1));
        let (s1, s2) = (rfc_recv(id, w, t1), r2.rfc());
        r0.lemma_wf();
        r2.lemma_wf();
        lemma_recv_push(id, w, r0.trace(), i1);
        lemma_recv_push(id, w, t1, i2);
        lemma_recv_inv(id, w, t1);
        if s2.state is Recv && r2.stop_code() is None && s2.high > 0 && !lagging(s2) {
            reveal(rfc_recv_step);
            assert(s1.err is None) by {
                if s1.err is Some {
                    assert(rfc_recv(id, w, t1.push(i2)) == s1) by {
                        assert(t1.push(i2).drop_last() =~= t1);
                    }
                }
            }
            assert(s2 == recv_deliver(id, s1, data.len()));
            assert(s1 == recv_data(id, s0, off, data, fin));
            lemma_deliver_fields(id, s1, data.len());
            assert(!terminal(s0.state));
            // nothing is handed over, or it would wait to be taken
            assert(s2.delivered == s1.delivered) by {
                if s2.delivered > s1.delivered {
                    lemma_polled_split(id, s2);
                    lemma_polled_split(id, s1);
                    assert(s2.events.take(s2.taken as int) =~= s1.events.take(s1.taken as int));
                }
            }
            assert(s2.high == s1.high && s2.ins == s1.ins);
            assert(s2.events =~= s1.events && s2.taken == s1.taken && s1.delivered == s0.delivered && s1.events == s0.events && s1.taken == s0.taken);
            assert(unpolled(s0) == 0);
            RecvStream::lemma_spent_still(r0, off, data, fin);
            assert(!lagging(s0));
        }
    }

    /// A frame after which the stream does not lag retired credit, or found it not lagging and counted no byte more
    /// (`streams::spent`): a gap filled is bytes handed over.
    #[verifier::spinoff_prover]
    pub proof fn lemma_fed_lags(r0: RecvStream, r2: RecvStream, off: nat, data: Seq<u8>, fin: bool)
        requires
            r0.wf(),
            r2.wf(),
            r2.id_spec() == r0.id_spec(),
            r2.window_spec() == r0.window_spec(),
            r2.trace() == r0.trace().push(SpecRecvIn::Data { off, data, fin }).push(SpecRecvIn::Deliver { max: data.len() }),
        ensures
            lagging(r2.rfc()) || credited(r2.rfc()) > credited(r0.rfc()) || !lagging(r0.rfc()) && counted(r2.rfc()) == counted(r0.rfc()),
    {
        let (id, w) = (r0.id_spec(), r0.window_spec());
        let (i1, i2) = (SpecRecvIn::Data { off, data, fin }, SpecRecvIn::Deliver { max: data.len() });
        let (s0, t1) = (r0.rfc(), r0.trace().push(i1));
        let (s1, s2) = (rfc_recv(id, w, t1), r2.rfc());
        r0.lemma_wf();
        r2.lemma_wf();
        lemma_recv_push(id, w, r0.trace(), i1);
        lemma_recv_push(id, w, t1, i2);
        lemma_recv_inv(id, w, t1);
        lemma_counted_monotone(id, w, r0.trace(), i1);
        lemma_counted_monotone(id, w, t1, i2);
        lemma_credited_push(id, w, r0.trace(), i1);
        lemma_credited_push(id, w, t1, i2);
        if !lagging(s2) && credited(s2) <= credited(s0) {
            reveal(rfc_recv_step);
            assert(s1.err is None) by {
                if s1.err is Some {
                    assert(rfc_recv(id, w, t1.push(i2)) == s1) by {
                        assert(t1.push(i2).drop_last() =~= t1);
                    }
                }
            }
            assert(s2 == recv_deliver(id, s1, data.len()));
            assert(s1 == recv_data(id, s0, off, data, fin));
            lemma_queued_bytes(id, w, t1);
            lemma_recv_inv(id, w, r0.trace());
            lemma_fill_hands_over(id, s0, s1, s2, off, data, fin);
        }
    }

    /// The same of a RESET_STREAM.
    #[verifier::spinoff_prover]
    pub proof fn lemma_reset_lags(r0: RecvStream, r2: RecvStream, code: u64, fs: nat)
        requires
            r0.wf(),
            r2.wf(),
            r2.id_spec() == r0.id_spec(),
            r2.window_spec() == r0.window_spec(),
            r2.trace() == r0.trace().push(SpecRecvIn::Reset { code, final_size: fs }),
        ensures
            lagging(r2.rfc()) || credited(r2.rfc()) > credited(r0.rfc()) || !lagging(r0.rfc()) && counted(r2.rfc()) == counted(r0.rfc()),
    {
        let (id, w) = (r0.id_spec(), r0.window_spec());
        let i1 = SpecRecvIn::Reset { code, final_size: fs };
        let (s0, s2) = (r0.rfc(), r2.rfc());
        r0.lemma_wf();
        r2.lemma_wf();
        lemma_recv_push(id, w, r0.trace(), i1);
        lemma_counted_monotone(id, w, r0.trace(), i1);
        lemma_credited_push(id, w, r0.trace(), i1);
        if !lagging(s2) && credited(s2) <= credited(s0) {
            reveal(rfc_recv_step);
            assert(s2 == recv_reset(id, s0, code, fs));
            lemma_polled_split(id, s0);
            lemma_polled_split(id, s2);
            if s2 != s0 {
                let m0 = rfc_received(s0.ins);
                assert(!m0.contains_key(s0.high));
                lemma_contiguous_le(m0, s0.high);
                assert(!lagging(s0));
            }
        }
    }

    /// A delivery leaves a lagging stream lagging.
    #[verifier::spinoff_prover]
    pub proof fn lemma_deliver_lags(r0: RecvStream, r1: RecvStream, max: nat)
        requires
            r0.wf(),
            r1.wf(),
            r1.id_spec() == r0.id_spec(),
            r1.window_spec() == r0.window_spec(),
            r1.trace() == r0.trace().push(SpecRecvIn::Deliver { max }),
        ensures
            lagging(r0.rfc()) ==> lagging(r1.rfc()),
    {
        let (id, w) = (r0.id_spec(), r0.window_spec());
        let i = SpecRecvIn::Deliver { max };
        let (s0, s1) = (r0.rfc(), r1.rfc());
        r0.lemma_wf();
        r1.lemma_wf();
        lemma_recv_push(id, w, r0.trace(), i);
        reveal(rfc_recv_step);
        assert(s1 == recv_deliver(id, s0, max));
        lemma_deliver_fields(id, s0, max);
        lemma_polled_split(id, s0);
        lemma_polled_split(id, s1);
        if s1 != s0 {
            assert(s1.events.take(s1.taken as int) =~= s0.events.take(s0.taken as int));
        }
    }

    /// `spent_ok` with no update pending, of a stream in Recv that sent something: the limit is past it.
    pub proof fn lemma_spent_room(&self)
        requires
            self.wf(),
            spent_ok(*self),
            self.rfc().state is Recv,
            self.rfc().stop is None,
            self.pending_credit_spec() is None,
            self.rfc().high > 0,
            !lagging(self.rfc()),
        ensures
            self.rfc().high < self.rfc().limit || self.rfc().limit >= VARINT_MAX,
    {
        reveal(spent_ok);
    }

    /// In Recv, not stopped and with no update pending: half the window or more is left to the client, or there is no larger limit.
    pub proof fn lemma_part_undue(&self)
        requires
            self.wf(),
            self.rfc().state is Recv,
            self.stop_code() is None,
            self.pending_credit_spec() is None,
        ensures
            2 * (self.rfc().limit - polled(self.rfc())) >= self.window_spec() || self.rfc().limit == VARINT_MAX,
    {
        self.credit.lemma_undue();
    }

    /// The invariant, in terms of the accessors.
    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.rfc().err is None,
            self.rfc().events == self.emitted(),
            recv_inv(self.id_spec(), self.rfc()),
            self.rfc().limit <= VARINT_MAX,
            self.buffered_len_spec() <= self.rfc().limit - self.rfc().delivered,
            self.buffered_len_spec() <= counted(self.rfc()) - retired(self.rfc()),
            self.rfc().state is ResetRead ==> self.buffered_len_spec() == 0,
            self.pending_credit_spec() matches Some(v) ==> self.rfc().limit <= v <= VARINT_MAX,
            self.pending_credit_spec() is Some ==> self.rfc().state is Recv && !self.rfc().stopped && counted(self.rfc()) > 0,
            self.stop_code() is Some <==> self.rfc().stopped,
            self.stop_code() == self.rfc().stop,
            self.stop_code() matches Some(c) ==> c <= VARINT_MAX,
            self.pending_stop_spec() is Some ==> self.pending_stop_spec() == self.stop_code(),
            self.pending_stop_spec() is Some ==> self.rfc().state is Recv
                || self.rfc().state is SizeKnown,
            // Memory follows the bytes held (D11, D12): `pages · PAGE <= span + 2 · PAGE`.
            self.buffered_phys() <= self.buffered_len_spec() + 2 * PAGE,
            self.buffered_len_spec() == 0 ==> self.buffered_phys() == 0,
            self.window_spec() <= MAX_RECV_WINDOW,
            self.rfc().limit <= self.rfc().delivered + self.window_spec(),
            recv_queued(self.rfc()).len() <= 2,
            unpolled(self.rfc()) <= retired(self.rfc()),
            polled(self.rfc()) + unpolled(self.rfc()) == self.rfc().delivered,
    {
        self.credit.lemma_wf();
        lemma_polled_split(self.id, self.rfc());
        if let Some(r) = self.re {
            Reassembly::lemma_wf(&r);
        }
    }

    pub fn new(id: u64, window: u64) -> (r: RecvStream)
        requires
            window <= MAX_RECV_WINDOW,
        ensures
            r.wf(),
            r.id_spec() == id,
            r.window_spec() == window,
            r.trace() == Seq::<SpecRecvIn>::empty(),
            r.emitted() == Seq::<SpecStreamEvent>::empty(),
            r.stop_code() is None,
            r.pending_stop_spec() is None,
            r.pending_credit_spec() is None,
            spent_ok(r),
    {
        proof {
            reveal(spent_ok);
            reveal(rfc_recv);
        }
        let re = Reassembly::new(window);
        let r = RecvStream {
            id,
            state: RecvState::Recv,
            re: Some(re),
            high: 0,
            final_size: None,
            credit: RecvCredit::new(window, VARINT_MAX),
            stopped: None,
            stop_pending: false,
            pend: 0,
            unpolled: 0,
            stop_ev: false,
            trace: Ghost(Seq::empty()),
            emitted: Ghost(Seq::empty()),
        };
        proof {
            lemma_recv_inv(id, window, Seq::empty());
        }
        r
    }

    pub fn state(&self) -> (r: RecvState)
        requires
            self.wf(),
        ensures
            r == self.rfc().state,
    {
        self.state
    }

    pub fn is_terminal(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == terminal(self.rfc().state),
            // ruling POLLC-R1: a terminal part owes no frame.
            r ==> self.pending_stop_spec() is None && self.pending_credit_spec() is None,
    {
        match self.state {
            RecvState::DataRead | RecvState::ResetRead => true,
            _ => false,
        }
    }

    /// Bytes or the FIN are left to deliver (`recv_ready`). O(1).
    pub fn has_ready(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == recv_ready(self.rfc()),
    {
        if self.pend > 0 {
            return false;
        }
        match &self.re {
            Some(re) => match self.state {
                RecvState::DataRead | RecvState::ResetRead => false,
                RecvState::DataRecvd => true,
                _ => re.ready(),
            },
            None => false,
        }
    }

    pub fn counted_exec(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == counted(self.rfc()),
    {
        match self.final_size {
            Some(f) => f,
            None => self.high,
        }
    }

    pub fn unread_exec(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == recv_unread(self.rfc()),
    {
        proof {
            self.lemma_wf();
        }
        self.credit.consumed() == 0 && self.unpolled == 0
    }

    pub fn retired_exec(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == retired(self.rfc()),
    {
        proof {
            self.lemma_wf();
        }
        match self.state {
            RecvState::ResetRead => self.counted_exec(),
            _ => self.credit.consumed() + self.unpolled,
        }
    }

    /// The credit returned so far (`credited`, H34F-R15): what `retired_exec` returns less the bytes still queued.
    pub fn credited_exec(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == credited(self.rfc()),
    {
        proof {
            self.lemma_wf();
            lemma_retired_le_counted(self.id, self.credit.window_spec(), self.trace@);
        }
        match self.state {
            RecvState::ResetRead => self.counted_exec() - self.unpolled,
            _ => self.credit.consumed(),
        }
    }

    /// The stream's events queued for the application (`recv_queued`). O(1).
    pub fn queued_events(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == recv_queued(self.rfc()).len(),
    {
        self.pend
    }

    /// The application took the stream's next queued event, of `k` bytes (H34F-R15): those bytes' stream credit
    /// returns (MAX_STREAM_DATA, RFC 9000 §4.1). The first queued event holds every byte not yet taken
    /// (`lemma_unpolled_head`). O(1).
    pub fn take(&mut self) -> (k: u64)
        requires
            old(self).wf(),
            recv_queued(old(self).rfc()).len() > 0,
        ensures
            spent_ok(*old(self)) ==> spent_ok(*final(self)),
            rx_claims_kept(*old(self), *final(self)),
            final(self).wf(),
            k == ev_len(recv_queued(old(self).rfc())[0]),
            final(self).id_spec() == old(self).id_spec(),
            final(self).window_spec() == old(self).window_spec(),
            final(self).trace() == old(self).trace().push(SpecRecvIn::Take),
            final(self).emitted() == old(self).emitted(),
            final(self).stop_code() == old(self).stop_code(),
            final(self).pending_stop_spec() == old(self).pending_stop_spec(),
            final(self).buffered_len_spec() == old(self).buffered_len_spec(),
            final(self).buffered_phys() == old(self).buffered_phys(),
            final(self).rfc() == recv_take(old(self).rfc()),
            credited(final(self).rfc()) == credited(old(self).rfc()) + k,
    {
        proof {
            reveal(spent_ok);
        }
        let ghost s = self.rfc();
        proof {
            self.lemma_wf();
            lemma_recv_push(self.id, self.credit.window_spec(), self.trace@, SpecRecvIn::Take);
            lemma_take_bytes(self.id, s);
            lemma_unpolled_head(self.id, s);
            lemma_recv_inv(self.id, self.credit.window_spec(), self.trace@.push(SpecRecvIn::Take));
            lemma_polled_split(self.id, recv_take(s));
            lemma_retired_le_counted(self.id, self.credit.window_spec(), self.trace@);
        }
        let k = self.unpolled;
        self.trace = Ghost(self.trace@.push(SpecRecvIn::Take));
        self.pend = self.pend - 1;
        self.unpolled = 0;
        let spent = self.high >= self.credit.limit();
        let ghost cr0 = self.credit;
        let ghost hi = self.high;
        self.credit.on_consumed(k, spent);
        proof {
            RecvCredit::lemma_consumed_room(cr0, self.credit, k, hi);
        }
        k
    }

    /// A `StopSending` event of this stream is queued for the application (`stop_ev`, EVCAP-R2b). O(1).
    pub fn stop_queued(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.rfc().stop_ev,
    {
        self.stop_ev
    }

    /// The peer's STOP_SENDING freshly reset this stream's sending part, and its `StopSending` event went to the
    /// application (`PeerStop`, EVCAP-R2b). O(1).
    pub fn peer_stop(&mut self)
        requires
            old(self).wf(),
        ensures
            spent_ok(*old(self)) ==> spent_ok(*final(self)),
            rx_claims_kept(*old(self), *final(self)),
            final(self).wf(),
            final(self).id_spec() == old(self).id_spec(),
            final(self).window_spec() == old(self).window_spec(),
            final(self).trace() == old(self).trace().push(SpecRecvIn::PeerStop),
            final(self).emitted() == old(self).emitted(),
            final(self).stop_code() == old(self).stop_code(),
            final(self).pending_stop_spec() == old(self).pending_stop_spec(),
            final(self).pending_credit_spec() == old(self).pending_credit_spec(),
            final(self).buffered_len_spec() == old(self).buffered_len_spec(),
            final(self).buffered_phys() == old(self).buffered_phys(),
            final(self).rfc() == (SpecRecv { stop_ev: true, ..old(self).rfc() }),
    {
        proof {
            reveal(spent_ok);
        }
        proof {
            lemma_recv_push(self.id, self.credit.window_spec(), self.trace@, SpecRecvIn::PeerStop);
        }
        self.trace = Ghost(self.trace@.push(SpecRecvIn::PeerStop));
        self.stop_ev = true;
    }

    /// The application took the stream's `StopSending` event (`TakeStop`, EVCAP-R2b). O(1).
    pub fn take_stop(&mut self)
        requires
            old(self).wf(),
        ensures
            spent_ok(*old(self)) ==> spent_ok(*final(self)),
            rx_claims_kept(*old(self), *final(self)),
            final(self).wf(),
            final(self).id_spec() == old(self).id_spec(),
            final(self).window_spec() == old(self).window_spec(),
            final(self).trace() == old(self).trace().push(SpecRecvIn::TakeStop),
            final(self).emitted() == old(self).emitted(),
            final(self).stop_code() == old(self).stop_code(),
            final(self).pending_stop_spec() == old(self).pending_stop_spec(),
            final(self).pending_credit_spec() == old(self).pending_credit_spec(),
            final(self).buffered_len_spec() == old(self).buffered_len_spec(),
            final(self).buffered_phys() == old(self).buffered_phys(),
            final(self).rfc() == (SpecRecv { stop_ev: false, ..old(self).rfc() }),
    {
        proof {
            reveal(spent_ok);
        }
        proof {
            lemma_recv_push(self.id, self.credit.window_spec(), self.trace@, SpecRecvIn::TakeStop);
        }
        self.trace = Ghost(self.trace@.push(SpecRecvIn::TakeStop));
        self.stop_ev = false;
    }

    pub fn buffered_len(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == self.buffered_len_spec(),
    {
        match &self.re {
            Some(r) => r.buf_len(),
            None => 0,
        }
    }

    /// The MAX_STREAM_DATA value to send, if any: only in Recv (§3.3), and never after our
    /// STOP_SENDING.
    pub fn pending_credit(&self) -> (r: Option<u64>)
        ensures
            r == self.pending_credit_spec(),
    {
        match self.state {
            RecvState::Recv => if self.stopped.is_none() {
                self.credit.pending()
            } else {
                None
            },
            _ => None,
        }
    }

    /// The pending MAX_STREAM_DATA was sent: it becomes the enforced limit.
    pub fn commit_credit(&mut self)
        requires
            old(self).wf(),
            old(self).pending_credit_spec() is Some,
        ensures
            spent_ok(*old(self)) ==> spent_ok(*final(self)),
            final(self).claim_stop() == old(self).claim_stop(),
            final(self).claim_credit() matches Some(v) ==> old(self).pending_credit_spec() == Some(v),
            final(self).wf(),
            final(self).id_spec() == old(self).id_spec(),
            final(self).window_spec() == old(self).window_spec(),
            final(self).trace() == old(self).trace().push(
                SpecRecvIn::Credit { limit: old(self).pending_credit_spec()->0 as nat },
            ),
            final(self).emitted() == old(self).emitted(),
            final(self).stop_code() == old(self).stop_code(),
            final(self).pending_stop_spec() == old(self).pending_stop_spec(),
            final(self).pending_credit_spec() is None,
    {
        proof {
            reveal(spent_ok);
        }
        proof {
            self.credit.lemma_wf();
            lemma_recv_push(self.id, self.credit.window_spec(), self.trace@, SpecRecvIn::Credit {
                limit: self.credit.pending_spec()->0 as nat,
            });
        }
        self.trace = Ghost(
            self.trace@.push(SpecRecvIn::Credit { limit: self.credit.pending_spec()->0 as nat }),
        );
        self.credit.commit();
    }

    /// The application has taken bytes of the stream: until then no MAX_STREAM_DATA went for it.
    pub closed spec fn read_any_spec(&self) -> bool {
        self.credit.consumed_spec() > 0
    }

    /// ... so its limit is still the window it began with.
    pub proof fn lemma_unread_unclaimed(&self)
        requires
            self.wf(),
            !self.read_any_spec(),
        ensures
            self.claim_credit() is None,
    {
        self.credit.lemma_wf();
    }

    pub fn read_any(&self) -> (r: bool)
        ensures
            r == self.read_any_spec(),
    {
        self.credit.consumed() > 0
    }

    /// The frame carrying our MAX_STREAM_DATA was lost: send the current value again.
    pub fn credit_lost(&mut self)
        requires
            old(self).wf(),
            old(self).read_any_spec(),
        ensures
            spent_ok(*old(self)) ==> spent_ok(*final(self)),
            final(self).claim_credit() is None,
            rx_claims_kept(*old(self), *final(self)),
            final(self).wf(),
            final(self).id_spec() == old(self).id_spec(),
            final(self).window_spec() == old(self).window_spec(),
            final(self).trace() == old(self).trace(),
            final(self).emitted() == old(self).emitted(),
            final(self).stop_code() == old(self).stop_code(),
            final(self).pending_stop_spec() == old(self).pending_stop_spec(),
            (old(self).rfc().state is Recv && !old(self).rfc().stopped)
                ==> final(self).pending_credit_spec() is Some,
    {
        proof {
            reveal(spent_ok);
        }
        proof {
            self.credit.lemma_wf();
        }
        self.credit.on_lost();
    }

    /// Our STOP_SENDING with `code`: queued only while data may still arrive and if not
    /// already stopped.
    pub fn stop(&mut self, code: u64) -> (queued: bool)
        requires
            old(self).wf(),
            code <= VARINT_MAX,
        ensures
            spent_ok(*old(self)) ==> spent_ok(*final(self)),
            rx_claims_kept(*old(self), *final(self)),
            final(self).wf(),
            final(self).id_spec() == old(self).id_spec(),
            final(self).window_spec() == old(self).window_spec(),
            final(self).emitted() == old(self).emitted(),
            queued == ((old(self).rfc().state is Recv || old(self).rfc().state is SizeKnown)
                && !old(self).rfc().stopped),
            queued ==> final(self).trace() == old(self).trace().push(SpecRecvIn::Stop { code })
                && final(self).stop_code() == Some(code) && final(self).pending_stop_spec() == Some(
                code,
            ),
            !queued ==> *final(self) == *old(self),
    {
        proof {
            reveal(spent_ok);
        }
        let open = match self.state {
            RecvState::Recv | RecvState::SizeKnown => true,
            _ => false,
        };
        if !open || self.stopped.is_some() {
            return false;
        }
        proof {
            lemma_recv_push(self.id, self.credit.window_spec(), self.trace@, SpecRecvIn::Stop { code });
        }
        self.trace = Ghost(self.trace@.push(SpecRecvIn::Stop { code }));
        self.stopped = Some(code);
        self.stop_pending = true;
        true
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-3.5
    //# STOP_SENDING SHOULD only be sent for a stream that has not been reset
    //# by the peer.
    /// Our STOP_SENDING code to send, if any: only while data may still arrive (Recv or Size
    /// Known), so never after the peer's RESET_STREAM.
    pub fn pending_stop(&self) -> (r: Option<u64>)
        ensures
            r == self.pending_stop_spec(),
    {
        match self.state {
            RecvState::Recv | RecvState::SizeKnown => if self.stop_pending {
                self.stopped
            } else {
                None
            },
            _ => None,
        }
    }

    /// The pending STOP_SENDING was sent.
    pub fn commit_stop(&mut self)
        requires
            old(self).wf(),
        ensures
            spent_ok(*old(self)) ==> spent_ok(*final(self)),
            final(self).claim_credit() == old(self).claim_credit(),
            final(self).claim_stop() matches Some(c) ==> old(self).pending_stop_spec() == Some(c) || old(self).claim_stop() == Some(c),
            final(self).wf(),
            final(self).id_spec() == old(self).id_spec(),
            final(self).window_spec() == old(self).window_spec(),
            final(self).trace() == old(self).trace(),
            final(self).emitted() == old(self).emitted(),
            final(self).stop_code() == old(self).stop_code(),
            final(self).pending_credit_spec() == old(self).pending_credit_spec(),
            final(self).pending_stop_spec() is None,
    {
        proof {
            reveal(spent_ok);
        }
        self.stop_pending = false;
    }

    /// The frame carrying our STOP_SENDING was lost: send the same code again while data may
    /// still arrive.
    pub fn stop_lost(&mut self)
        requires
            old(self).wf(),
        ensures
            spent_ok(*old(self)) ==> spent_ok(*final(self)),
            final(self).claim_stop() is None,
            rx_claims_kept(*old(self), *final(self)),
            final(self).wf(),
            final(self).id_spec() == old(self).id_spec(),
            final(self).window_spec() == old(self).window_spec(),
            final(self).trace() == old(self).trace(),
            final(self).emitted() == old(self).emitted(),
            final(self).stop_code() == old(self).stop_code(),
            final(self).pending_credit_spec() == old(self).pending_credit_spec(),
            final(self).pending_stop_spec() == if old(self).rfc().state is Recv
                || old(self).rfc().state is SizeKnown {
                old(self).stop_code()
            } else {
                old(self).pending_stop_spec()
            },
    {
        proof {
            reveal(spent_ok);
        }
        match self.state {
            RecvState::Recv | RecvState::SizeKnown => {
                if self.stopped.is_some() {
                    self.stop_pending = true;
                }
            },
            _ => {},
        }
    }

    /// A STREAM frame's `offset`, `data` and FIN bit, with `conn_room` bytes of connection
    /// credit left: recorded and buffered, nothing delivered (`deliver` hands bytes over, D12).
    /// `Ok(n)`: the stream consumed `n` more bytes of connection credit. Costs the buffer's insert,
    /// `O(d + PAGE)`, plus the ring's slot vector on the stream's first byte.
    pub fn on_data(&mut self, off: u64, data: &[u8], fin: bool, conn_room: u64) -> (r: (
        Result<u64, u64>,
        Ghost<nat>,
    ))
        requires
            old(self).wf(),
            off + data@.len() <= VARINT_MAX,
        ensures
            final(self).rfc().state is Recv ==> final(self).pending_credit_spec() == old(self).pending_credit_spec(),
            rx_claims_kept(*old(self), *final(self)),
            final(self).id_spec() == old(self).id_spec(),
            final(self).window_spec() == old(self).window_spec(),
            final(self).wf(),
            final(self).emitted() == old(self).emitted(),
            ({
                let t2 = old(self).trace().push(
                    SpecRecvIn::Data { off: off as nat, data: data@, fin },
                );
                let s1 = old(self).rfc();
                let s2 = rfc_recv(old(self).id_spec(), old(self).window_spec(), t2);
                &&& s2.err matches Some(c) ==> r.0 == Err::<u64, u64>(c) && *final(self) == *old(self)
                &&& (s2.err is None && counted(s2) - counted(s1) > conn_room) ==> r.0 == Err::<
                    u64,
                    u64,
                >(FLOW_CONTROL_ERROR) && *final(self) == *old(self)
                &&& (s2.err is None && counted(s2) - counted(s1) <= conn_room) ==> {
                    &&& r.0 == Ok::<u64, u64>((counted(s2) - counted(s1)) as u64)
                    &&& final(self).trace() == t2
                }
            }),
            final(self).stop_code() == old(self).stop_code(),
            final(self).pending_stop_spec() == if final(self).rfc().state is DataRecvd {
                None
            } else {
                old(self).pending_stop_spec()
            },
            r.0 matches Err(c) ==> recv_allowed_err(
                old(self).window_spec(),
                old(self).trace(),
                off as nat,
                data@.len(),
                fin,
                conn_room as nat,
                c,
            ),
            final_size_trigger(old(self).trace(), off as nat + data@.len(), fin) ==> r.0 == Err::<u64, u64>(
                FINAL_SIZE_ERROR,
            ),
            (flow_trigger(old(self).window_spec(), old(self).trace(), off as nat + data@.len(), fin, conn_room as nat)
                && !final_size_trigger(old(self).trace(), off as nat + data@.len(), fin)) ==> r.0 == Err::<
                u64,
                u64,
            >(FLOW_CONTROL_ERROR),
            r.1@ <= (c_ri() + 1) * (data@.len() + 2 * PAGE) + NP_MAX,
    {
        let ghost t2 = self.trace@.push(SpecRecvIn::Data { off: off as nat, data: data@, fin });
        proof {
            lemma_recv_push(self.id, self.credit.window_spec(), self.trace@, SpecRecvIn::Data {
                off: off as nat,
                data: data@,
                fin,
            });
        }
        let n_new = match self.data_gate(off, data, fin, conn_room) {
            Ok(n) => n,
            Err(c) => {
                return (Err(c), Ghost(0));
            },
        };
        if self.is_terminal() {
            self.trace = Ghost(t2);
            return (Ok(0), Ghost(0));
        }
        let c = self.data_buffer(off, data, fin);
        (Ok(n_new), c)
    }

    /// `on_data`'s flow-control and final-size half: the error the frame raises, else the
    /// connection credit it consumes (split from `on_data` for the rlimit).
    #[verifier::spinoff_prover]
    fn data_gate(&self, off: u64, data: &[u8], fin: bool, conn_room: u64) -> (r: Result<u64, u64>)
        requires
            self.wf(),
            off + data@.len() <= VARINT_MAX,
        ensures
            ({
                let s1 = self.rfc();
                let s2 = recv_data(self.id_spec(), s1, off as nat, data@, fin);
                &&& s2.err matches Some(c) ==> r == Err::<u64, u64>(c)
                &&& (s2.err is None && counted(s2) - counted(s1) > conn_room) ==> r == Err::<
                    u64,
                    u64,
                >(FLOW_CONTROL_ERROR)
                &&& (s2.err is None && counted(s2) - counted(s1) <= conn_room) ==> r == Ok::<
                    u64,
                    u64,
                >((counted(s2) - counted(s1)) as u64)
            }),
            r matches Err(c) ==> recv_allowed_err(
                self.window_spec(),
                self.trace(),
                off as nat,
                data@.len(),
                fin,
                conn_room as nat,
                c,
            ),
            final_size_trigger(self.trace(), off as nat + data@.len(), fin) ==> r == Err::<u64, u64>(
                FINAL_SIZE_ERROR,
            ),
            (flow_trigger(self.window_spec(), self.trace(), off as nat + data@.len(), fin, conn_room as nat)
                && !final_size_trigger(self.trace(), off as nat + data@.len(), fin)) ==> r == Err::<
                u64,
                u64,
            >(FLOW_CONTROL_ERROR),
    {
        proof {
            self.credit.lemma_wf();
            self.lemma_wf();
            lemma_recv_err_rfc(
                self.id_spec(),
                self.window_spec(),
                self.trace(),
                off as nat,
                data@,
                fin,
                conn_room as nat,
            );
        }
        let end = off + data.len() as u64;
        let bad = match self.final_size {
            //= https://www.rfc-editor.org/rfc/rfc9000#section-4.5
            //# A receiver SHOULD treat receipt of data at or beyond the
            //# final size as an error of type FINAL_SIZE_ERROR, even after a stream
            //# is closed.
            //= https://www.rfc-editor.org/rfc/rfc9000#section-4.5
            //# If a
            //# RESET_STREAM or STREAM frame is received indicating a change in the
            //# final size for the stream, an endpoint SHOULD respond with an error
            //# of type FINAL_SIZE_ERROR; see Section 11 for details on error
            //# handling.
            Some(f) => end > f || (fin && end != f),
            None => fin && end < self.high,
        };
        if bad {
            return Err(FINAL_SIZE_ERROR);
        }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-4.1
        //# A receiver MUST close the connection with an error of type
        //# FLOW_CONTROL_ERROR if the sender violates the advertised connection
        //# or stream data limits; see Section 11 for details on error handling.
        //= https://www.rfc-editor.org/rfc/rfc9000#section-19.10
        //# An endpoint MUST terminate a
        //# connection with an error of type FLOW_CONTROL_ERROR if it receives
        //# more data than the largest maximum stream data that it has sent for
        //# the affected stream.
        //= https://www.rfc-editor.org/rfc/rfc9000#section-3.5
        //# STREAM frames received after sending a STOP_SENDING frame are still
        //# counted toward connection and stream flow control, even though these
        //# frames can be discarded upon receipt.
        if end > self.credit.limit() {
            return Err(FLOW_CONTROL_ERROR);
        }
        if self.is_terminal() {
            return Ok(0);
        }
        let fs = if fin {
            Some(end)
        } else {
            self.final_size
        };
        let high = if end > self.high {
            end
        } else {
            self.high
        };
        let c2 = match fs {
            Some(f) => f,
            None => high,
        };
        let n_new = c2 - self.counted_exec();
        if n_new > conn_room {
            return Err(FLOW_CONTROL_ERROR);
        }
        Ok(n_new)
    }

    /// `on_data`'s buffering half: the frame passed `data_gate` and the stream is not terminal;
    /// its bytes go to the buffer, and the state follows the final size (split from `on_data`
    /// for the rlimit).
    #[verifier::spinoff_prover]
    fn data_buffer(&mut self, off: u64, data: &[u8], fin: bool) -> (c: Ghost<nat>)
        requires
            old(self).wf(),
            off + data@.len() <= VARINT_MAX,
            !terminal(old(self).rfc().state),
            recv_data(old(self).id_spec(), old(self).rfc(), off as nat, data@, fin).err is None,
        ensures
            final(self).credit == old(self).credit,
            final(self).id_spec() == old(self).id_spec(),
            final(self).window_spec() == old(self).window_spec(),
            final(self).wf(),
            final(self).trace() == old(self).trace().push(
                SpecRecvIn::Data { off: off as nat, data: data@, fin },
            ),
            final(self).emitted() == old(self).emitted(),
            final(self).stop_code() == old(self).stop_code(),
            final(self).pending_stop_spec() == if final(self).rfc().state is DataRecvd {
                None
            } else {
                old(self).pending_stop_spec()
            },
            c@ <= (c_ri() + 1) * (data@.len() + 2 * PAGE) + NP_MAX,
    {
        let ghost t2 = self.trace@.push(SpecRecvIn::Data { off: off as nat, data: data@, fin });
        proof {
            lemma_recv_push(self.id, self.credit.window_spec(), self.trace@, SpecRecvIn::Data {
                off: off as nat,
                data: data@,
                fin,
            });
            self.credit.lemma_wf();
            self.lemma_wf();
        }
        let end = off + data.len() as u64;
        let fs = if fin {
            Some(end)
        } else {
            self.final_size
        };
        let high = if end > self.high {
            end
        } else {
            self.high
        };
        let mut re = match self.re.take() {
            Some(r) => r,
            None => Reassembly::new(0),  // unreachable: `re` is Some unless ResetRead
        };
        proof {
            re.lemma_wf();
        }
        let Ghost(c) = re.insert(off, data);
        let ghost s2 = rfc_recv(self.id, self.credit.window_spec(), t2);
        let done = match fs {
            Some(f) => re.complete_to(f),
            None => false,
        };
        let st = if done {
            RecvState::DataRecvd
        } else if fs.is_some() {
            RecvState::SizeKnown
        } else {
            RecvState::Recv
        };
        self.re = Some(re);
        self.state = st;
        self.high = high;
        self.final_size = fs;
        self.trace = Ghost(t2);
        proof {
            assert(self.wf());
        }
        Ghost(c)
    }

    /// Hands at most `max` contiguous bytes to `ev` as one `Data` event, with the FIN once delivery
    /// reaches the final size (D12's `Deliver`); returns the bytes delivered. Nothing while an event of the stream is
    /// queued (EVCAP-R4); the bytes return their credit when the application takes them (`take`). No error path. Costs the buffer's pop, `O(max +
    /// max/PAGE)`, and one event.
    #[verifier::spinoff_prover]
    pub fn deliver(&mut self, max: u64, ev: &mut Vec<StreamEvent>) -> (r: (u64, Ghost<nat>))
        requires
            old(self).wf(),
        ensures
            final(self).rfc().state is Recv ==> final(self).pending_credit_spec() == old(self).pending_credit_spec(),
            spent_ok(*old(self)) ==> spent_ok(*final(self)),
            rx_claims_kept(*old(self), *final(self)),
            final(self).id_spec() == old(self).id_spec(),
            final(self).window_spec() == old(self).window_spec(),
            final(self).wf(),
            ({
                let t2 = old(self).trace().push(SpecRecvIn::Deliver { max: max as nat });
                let s1 = old(self).rfc();
                let s2 = rfc_recv(old(self).id_spec(), old(self).window_spec(), t2);
                &&& final(self).trace() == t2
                &&& event_views(final(ev)@) == event_views(old(ev)@) + s2.events.skip(
                    s1.events.len() as int,
                )
                &&& r.0 == s2.delivered - s1.delivered
            }),
            final(self).stop_code() == old(self).stop_code(),
            final(self).pending_stop_spec() == if terminal(final(self).rfc().state) {
                None
            } else {
                old(self).pending_stop_spec()
            },
            r.1@ <= c_rd() * (max + max as nat / (PAGE as nat) + 2) + 1,
    {
        hide(recv_inv);
        hide(recv_events_ok);
        hide(data_of);
        hide(rfc_received);
        hide(rfc_prefix);
        proof {
            reveal(spent_ok);
        }
        let ghost t2 = self.trace@.push(SpecRecvIn::Deliver { max: max as nat });
        let ghost s1 = self.rfc();
        proof {
            lemma_deliver_fields(self.id, s1, max as nat);
            lemma_recv_push(self.id, self.credit.window_spec(), self.trace@, SpecRecvIn::Deliver {
                max: max as nat,
            });
            self.credit.lemma_wf();
        }
        if self.is_terminal() || self.pend > 0 {
            self.trace = Ghost(t2);
            proof {
                assert(rfc_recv(self.id, self.credit.window_spec(), t2).events.skip(
                    s1.events.len() as int,
                ) =~= Seq::<SpecStreamEvent>::empty());
                assert(event_views(ev@) =~= event_views(ev@) + Seq::<SpecStreamEvent>::empty());
            }
            return (0, Ghost(0));
        }
        let mut re = match self.re.take() {
            Some(r) => r,
            None => Reassembly::new(0),  // unreachable: `re` is Some unless ResetRead
        };
        proof {
            re.lemma_wf();
        }
        let delivered = re.base_exec();
        let (out, Ghost(c)) = re.pop(max);
        let n = re.base_exec();
        let done = match self.state {
            RecvState::DataRecvd => match self.final_size {
                Some(f) => f == n,
                None => false,
            },
            _ => false,
        };
        let ghost s2 = rfc_recv(self.id, self.credit.window_spec(), t2);
        proof {
            let m = rfc_received(s1.ins);
            lemma_contiguous_exists(m);
            lemma_prefix_sub(m, delivered as nat, n as nat, rfc_contiguous(m));
        }
        let ghost old_ev = ev@;
        if n > delivered || done {
            ev.push(StreamEvent::Data { id: self.id, data: out, fin: done });
            self.pend = 1;
            proof {
                assert(ev@ =~= old_ev.push(ev@.last()));
                assert(event_views(ev@) =~= event_views(old_ev).push(ev@.last()@));
                assert(s2.events.skip(s1.events.len() as int) =~= seq![s2.events.last()]);
            }
        } else {
            proof {
                assert(s2.events.skip(s1.events.len() as int) =~= Seq::<SpecStreamEvent>::empty());
                assert(event_views(ev@) =~= event_views(ev@) + Seq::<SpecStreamEvent>::empty());
            }
        }
        proof {
            lemma_polled_split(self.id, s1);
            lemma_recv_inv(self.id, self.credit.window_spec(), t2);
            if s2.events.len() > s1.events.len() {
                assert(s2.events =~= s1.events.push(s2.events.last()));
                lemma_queued_push(s1, s2, s2.events.last());
            }
        }
        // H34F-R15: the bytes return their credit when the application takes them (`take`).
        self.unpolled = self.unpolled + (n - delivered);
        self.re = Some(re);
        if done {
            self.state = RecvState::DataRead;
        }
        self.trace = Ghost(t2);
        self.emitted = Ghost(s2.events);
        proof {
            assert(self.wf());
        }
        (n - delivered, Ghost(c + 1))
    }

    /// A RESET_STREAM frame's error code and final size, with `conn_room` bytes of connection
    /// credit left. `Ok(n)`: the stream consumed `n` more bytes of connection credit. A reset drops
    /// the buffer: at most `c_rfree()` buffers freed.
    pub fn on_reset(
        &mut self,
        code: u64,
        final_size: u64,
        conn_room: u64,
        ev: &mut Vec<StreamEvent>,
    ) -> (r: (Result<u64, u64>, Ghost<nat>))
        requires
            old(self).wf(),
        ensures
            spent_ok(*old(self)) ==> spent_ok(*final(self)),
            rx_claims_kept(*old(self), *final(self)),
            final(self).id_spec() == old(self).id_spec(),
            final(self).window_spec() == old(self).window_spec(),
            final(self).wf(),
            ({
                let t2 = old(self).trace().push(
                    SpecRecvIn::Reset { code, final_size: final_size as nat },
                );
                let s1 = old(self).rfc();
                let s2 = rfc_recv(old(self).id_spec(), old(self).window_spec(), t2);
                &&& s2.err matches Some(c) ==> r.0 == Err::<u64, u64>(c) && *final(self) == *old(self)
                    && final(ev)@ == old(ev)@
                &&& (s2.err is None && counted(s2) - counted(s1) > conn_room) ==> r.0 == Err::<
                    u64,
                    u64,
                >(FLOW_CONTROL_ERROR) && *final(self) == *old(self) && final(ev)@ == old(ev)@
                &&& (s2.err is None && counted(s2) - counted(s1) <= conn_room) ==> {
                    &&& r.0 == Ok::<u64, u64>((counted(s2) - counted(s1)) as u64)
                    &&& final(self).trace() == t2
                    &&& event_views(final(ev)@) == event_views(old(ev)@) + s2.events.skip(
                        s1.events.len() as int,
                    )
                }
            }),
            final(self).stop_code() == old(self).stop_code(),
            final(self).pending_stop_spec() == if terminal(final(self).rfc().state) {
                None
            } else {
                old(self).pending_stop_spec()
            },
            // The errors are RFC 9000's, both ways: a RESET_STREAM is judged as a FIN at its Final Size.
            r.0 matches Err(c) ==> recv_allowed_err(
                old(self).window_spec(),
                old(self).trace(),
                final_size as nat,
                0,
                true,
                conn_room as nat,
                c,
            ),
            final_size_trigger(old(self).trace(), final_size as nat, true) ==> r.0 == Err::<u64, u64>(
                FINAL_SIZE_ERROR,
            ),
            (flow_trigger(old(self).window_spec(), old(self).trace(), final_size as nat, true, conn_room as nat)
                && !final_size_trigger(old(self).trace(), final_size as nat, true)) ==> r.0 == Err::<u64, u64>(
                FLOW_CONTROL_ERROR,
            ),
            // Reset: nothing stays buffered; ignored in "Data Recvd", whose bytes are still delivered.
            r.0 is Ok && !(old(self).rfc().state is DataRecvd) ==> final(self).buffered_len_spec() == 0,
            r.1@ <= c_rfree(),
    {
        proof {
            reveal(spent_ok);
        }
        let ghost t2 = self.trace@.push(
            SpecRecvIn::Reset { code, final_size: final_size as nat },
        );
        let ghost s1 = self.rfc();
        proof {
            lemma_recv_push(self.id, self.credit.window_spec(), self.trace@, SpecRecvIn::Reset {
                code,
                final_size: final_size as nat,
            });
            self.credit.lemma_wf();
            self.lemma_wf();
            lemma_reset_err_rfc(
                self.id_spec(),
                self.window_spec(),
                self.trace(),
                code,
                final_size as nat,
                conn_room as nat,
            );
        }
        let changed = match self.final_size {
            Some(f) => f != final_size,
            None => false,
        };
        // §4.5 (cited at `on_data`): a changed final size, or one below data received.
        if changed || final_size < self.high {
            return (Err(FINAL_SIZE_ERROR), Ghost(0));
        }
        if final_size > self.credit.limit() {
            return (Err(FLOW_CONTROL_ERROR), Ghost(0));
        }
        let ignored = match self.state {
            RecvState::DataRecvd | RecvState::DataRead | RecvState::ResetRead => true,
            _ => false,
        };
        if ignored {
            //= https://www.rfc-editor.org/rfc/rfc9000#section-3.2
            //# A RESET_STREAM signal might be suppressed or withheld
            //# if stream data is completely received and is buffered to be read by
            //# the application.
            self.trace = Ghost(t2);
            proof {
                assert(rfc_recv(self.id, self.credit.window_spec(), t2).events.skip(
                    s1.events.len() as int,
                ) =~= Seq::<SpecStreamEvent>::empty());
                assert(event_views(ev@) =~= event_views(ev@) + Seq::<SpecStreamEvent>::empty());
            }
            return (Ok(0), Ghost(0));
        }
        let n_new = final_size - self.counted_exec();
        if n_new > conn_room {
            return (Err(FLOW_CONTROL_ERROR), Ghost(0));
        }
        let ghost s2 = rfc_recv(self.id, self.credit.window_spec(), t2);
        let ghost old_ev = ev@;
        ev.push(StreamEvent::Reset { id: self.id, code });
        proof {
            lemma_recv_inv(self.id, self.credit.window_spec(), t2);
            lemma_queued_push(s1, s2, StreamEvent::Reset { id: self.id, code }@);
            assert(s2.events == s1.events.push(StreamEvent::Reset { id: self.id, code }@));
        }
        self.pend = self.pend + 1;
        proof {
            assert(ev@ =~= old_ev.push(ev@.last()));
            assert(event_views(ev@) =~= event_views(old_ev).push(ev@.last()@));
            assert(s2.events.skip(s1.events.len() as int) =~= seq![s2.events.last()]);
        }
        self.re = None;
        self.state = RecvState::ResetRead;
        self.high = final_size;
        self.final_size = Some(final_size);
        self.trace = Ghost(t2);
        self.emitted = Ghost(s2.events);
        (Ok(n_new), Ghost(c_rfree()))
    }
}

// ---- The budget forms (FD-7, T17-template.md): each `NAME_b` is `NAME` with its ghost cost replaced by ticks on
// `bud`; the old fns above stay for the callers that have not converted.

impl RecvStream {
    pub fn on_data_b(&mut self, off: u64, data: &[u8], fin: bool, conn_room: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<u64, u64>)
        requires
            old(self).wf(),
            off + data@.len() <= VARINT_MAX,
            old(bud).n() >= (c_ri() + 1) * (data@.len() + 2 * PAGE) + NP_MAX,
        ensures
            final(self).rfc().state is Recv ==> final(self).pending_credit_spec() == old(self).pending_credit_spec(),
            rx_claims_kept(*old(self), *final(self)),
            final(bud).asked() <= old(bud).asked() + m_ring(data@.len(), true),
            final(self).id_spec() == old(self).id_spec(),
            final(self).window_spec() == old(self).window_spec(),
            final(self).wf(),
            final(self).emitted() == old(self).emitted(),
            ({
                let t2 = old(self).trace().push(
                    SpecRecvIn::Data { off: off as nat, data: data@, fin },
                );
                let s1 = old(self).rfc();
                let s2 = rfc_recv(old(self).id_spec(), old(self).window_spec(), t2);
                &&& s2.err matches Some(c) ==> r == Err::<u64, u64>(c) && *final(self) == *old(self)
                &&& (s2.err is None && counted(s2) - counted(s1) > conn_room) ==> r == Err::<
                    u64,
                    u64,
                >(FLOW_CONTROL_ERROR) && *final(self) == *old(self)
                &&& (s2.err is None && counted(s2) - counted(s1) <= conn_room) ==> {
                    &&& r == Ok::<u64, u64>((counted(s2) - counted(s1)) as u64)
                    &&& final(self).trace() == t2
                }
            }),
            final(self).stop_code() == old(self).stop_code(),
            final(self).pending_stop_spec() == if final(self).rfc().state is DataRecvd {
                None
            } else {
                old(self).pending_stop_spec()
            },
            r matches Err(c) ==> recv_allowed_err(
                old(self).window_spec(),
                old(self).trace(),
                off as nat,
                data@.len(),
                fin,
                conn_room as nat,
                c,
            ),
            final_size_trigger(old(self).trace(), off as nat + data@.len(), fin) ==> r == Err::<u64, u64>(
                FINAL_SIZE_ERROR,
            ),
            (flow_trigger(old(self).window_spec(), old(self).trace(), off as nat + data@.len(), fin, conn_room as nat)
                && !final_size_trigger(old(self).trace(), off as nat + data@.len(), fin)) ==> r == Err::<
                u64,
                u64,
            >(FLOW_CONTROL_ERROR),
            old(bud).n() - final(bud).n() <= (c_ri() + 1) * (data@.len() + 2 * PAGE) + NP_MAX,
    {
        let ghost t2 = self.trace@.push(SpecRecvIn::Data { off: off as nat, data: data@, fin });
        proof {
            lemma_recv_push(self.id, self.credit.window_spec(), self.trace@, SpecRecvIn::Data {
                off: off as nat,
                data: data@,
                fin,
            });
        }
        let n_new = match self.data_gate(off, data, fin, conn_room) {
            Ok(n) => n,
            Err(c) => {
                return Err(c);
            },
        };
        if self.is_terminal() {
            self.trace = Ghost(t2);
            return Ok(0);
        }
        self.data_buffer_b(off, data, fin, Tracked(bud));
        Ok(n_new)
    }

    fn data_buffer_b(&mut self, off: u64, data: &[u8], fin: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            off + data@.len() <= VARINT_MAX,
            !terminal(old(self).rfc().state),
            recv_data(old(self).id_spec(), old(self).rfc(), off as nat, data@, fin).err is None,
            old(bud).n() >= (c_ri() + 1) * (data@.len() + 2 * PAGE) + NP_MAX,
        ensures
            final(self).credit == old(self).credit,
            final(bud).asked() <= old(bud).asked() + m_ring(data@.len(), true),
            final(self).id_spec() == old(self).id_spec(),
            final(self).window_spec() == old(self).window_spec(),
            final(self).wf(),
            final(self).trace() == old(self).trace().push(
                SpecRecvIn::Data { off: off as nat, data: data@, fin },
            ),
            final(self).emitted() == old(self).emitted(),
            final(self).stop_code() == old(self).stop_code(),
            final(self).pending_stop_spec() == if final(self).rfc().state is DataRecvd {
                None
            } else {
                old(self).pending_stop_spec()
            },
            old(bud).n() - final(bud).n() <= (c_ri() + 1) * (data@.len() + 2 * PAGE) + NP_MAX,
    {
        let ghost t2 = self.trace@.push(SpecRecvIn::Data { off: off as nat, data: data@, fin });
        proof {
            lemma_recv_push(self.id, self.credit.window_spec(), self.trace@, SpecRecvIn::Data {
                off: off as nat,
                data: data@,
                fin,
            });
            self.credit.lemma_wf();
            self.lemma_wf();
        }
        let end = off + data.len() as u64;
        let fs = if fin {
            Some(end)
        } else {
            self.final_size
        };
        let high = if end > self.high {
            end
        } else {
            self.high
        };
        let mut re = match self.re.take() {
            Some(r) => r,
            None => Reassembly::new(0),  // unreachable: `re` is Some unless ResetRead
        };
        proof {
            re.lemma_wf();
        }
        re.insert_b(off, data, Tracked(bud));
        let ghost s2 = rfc_recv(self.id, self.credit.window_spec(), t2);
        let done = match fs {
            Some(f) => re.complete_to(f),
            None => false,
        };
        let st = if done {
            RecvState::DataRecvd
        } else if fs.is_some() {
            RecvState::SizeKnown
        } else {
            RecvState::Recv
        };
        self.re = Some(re);
        self.state = st;
        self.high = high;
        self.final_size = fs;
        self.trace = Ghost(t2);
        proof {
            assert(self.wf());
        }
    }

    #[verifier::spinoff_prover]
    pub fn deliver_b(&mut self, max: u64, ev: &mut Vec<StreamEvent>, Tracked(bud): Tracked<&mut Budget>) -> (r: u64)
        requires
            old(self).wf(),
            old(bud).n() >= c_rd() * (max + max as nat / (PAGE as nat) + 2) + 1,
        ensures
            final(self).rfc().state is Recv ==> final(self).pending_credit_spec() == old(self).pending_credit_spec(),
            spent_ok(*old(self)) ==> spent_ok(*final(self)),
            rx_claims_kept(*old(self), *final(self)),
            final(bud).asked() <= old(bud).asked() + max,
            final(self).id_spec() == old(self).id_spec(),
            final(self).window_spec() == old(self).window_spec(),
            final(self).wf(),
            ({
                let t2 = old(self).trace().push(SpecRecvIn::Deliver { max: max as nat });
                let s1 = old(self).rfc();
                let s2 = rfc_recv(old(self).id_spec(), old(self).window_spec(), t2);
                &&& final(self).trace() == t2
                &&& event_views(final(ev)@) == event_views(old(ev)@) + s2.events.skip(
                    s1.events.len() as int,
                )
                &&& r == s2.delivered - s1.delivered
            }),
            final(self).stop_code() == old(self).stop_code(),
            final(self).pending_stop_spec() == if terminal(final(self).rfc().state) {
                None
            } else {
                old(self).pending_stop_spec()
            },
            old(bud).n() - final(bud).n() <= c_rd() * (max + max as nat / (PAGE as nat) + 2) + 1,
    {
        hide(recv_inv);
        hide(recv_events_ok);
        hide(data_of);
        hide(rfc_received);
        hide(rfc_prefix);
        proof {
            reveal(spent_ok);
        }
        let ghost t2 = self.trace@.push(SpecRecvIn::Deliver { max: max as nat });
        let ghost s1 = self.rfc();
        proof {
            lemma_deliver_fields(self.id, s1, max as nat);
            lemma_recv_push(self.id, self.credit.window_spec(), self.trace@, SpecRecvIn::Deliver {
                max: max as nat,
            });
            self.credit.lemma_wf();
        }
        if self.is_terminal() || self.pend > 0 {
            self.trace = Ghost(t2);
            proof {
                assert(rfc_recv(self.id, self.credit.window_spec(), t2).events.skip(
                    s1.events.len() as int,
                ) =~= Seq::<SpecStreamEvent>::empty());
                assert(event_views(ev@) =~= event_views(ev@) + Seq::<SpecStreamEvent>::empty());
            }
            return 0;
        }
        tick(Tracked(bud), 1);
        let mut re = match self.re.take() {
            Some(r) => r,
            None => Reassembly::new(0),  // unreachable: `re` is Some unless ResetRead
        };
        proof {
            re.lemma_wf();
        }
        let delivered = re.base_exec();
        let out = re.pop_b(max, Tracked(bud));
        let n = re.base_exec();
        let done = match self.state {
            RecvState::DataRecvd => match self.final_size {
                Some(f) => f == n,
                None => false,
            },
            _ => false,
        };
        let ghost s2 = rfc_recv(self.id, self.credit.window_spec(), t2);
        proof {
            let m = rfc_received(s1.ins);
            lemma_contiguous_exists(m);
            lemma_prefix_sub(m, delivered as nat, n as nat, rfc_contiguous(m));
        }
        let ghost old_ev = ev@;
        if n > delivered || done {
            ev.push(StreamEvent::Data { id: self.id, data: out, fin: done });
            self.pend = 1;
            proof {
                assert(ev@ =~= old_ev.push(ev@.last()));
                assert(event_views(ev@) =~= event_views(old_ev).push(ev@.last()@));
                assert(s2.events.skip(s1.events.len() as int) =~= seq![s2.events.last()]);
            }
        } else {
            proof {
                assert(s2.events.skip(s1.events.len() as int) =~= Seq::<SpecStreamEvent>::empty());
                assert(event_views(ev@) =~= event_views(ev@) + Seq::<SpecStreamEvent>::empty());
            }
        }
        proof {
            lemma_polled_split(self.id, s1);
            lemma_recv_inv(self.id, self.credit.window_spec(), t2);
            if s2.events.len() > s1.events.len() {
                assert(s2.events =~= s1.events.push(s2.events.last()));
                lemma_queued_push(s1, s2, s2.events.last());
            }
        }
        // H34F-R15: the bytes return their credit when the application takes them (`take`).
        self.unpolled = self.unpolled + (n - delivered);
        self.re = Some(re);
        if done {
            self.state = RecvState::DataRead;
        }
        self.trace = Ghost(t2);
        self.emitted = Ghost(s2.events);
        proof {
            assert(self.wf());
        }
        n - delivered
    }

    pub fn on_reset_b(&mut self, code: u64, final_size: u64, conn_room: u64, ev: &mut Vec<StreamEvent>, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<u64, u64>)
        requires
            old(self).wf(),
            old(bud).n() >= c_rfree(),
        ensures
            spent_ok(*old(self)) ==> spent_ok(*final(self)),
            rx_claims_kept(*old(self), *final(self)),
            final(bud).asked() <= old(bud).asked(),
            final(self).id_spec() == old(self).id_spec(),
            final(self).window_spec() == old(self).window_spec(),
            final(self).wf(),
            ({
                let t2 = old(self).trace().push(
                    SpecRecvIn::Reset { code, final_size: final_size as nat },
                );
                let s1 = old(self).rfc();
                let s2 = rfc_recv(old(self).id_spec(), old(self).window_spec(), t2);
                &&& s2.err matches Some(c) ==> r == Err::<u64, u64>(c) && *final(self) == *old(self)
                    && final(ev)@ == old(ev)@
                &&& (s2.err is None && counted(s2) - counted(s1) > conn_room) ==> r == Err::<
                    u64,
                    u64,
                >(FLOW_CONTROL_ERROR) && *final(self) == *old(self) && final(ev)@ == old(ev)@
                &&& (s2.err is None && counted(s2) - counted(s1) <= conn_room) ==> {
                    &&& r == Ok::<u64, u64>((counted(s2) - counted(s1)) as u64)
                    &&& final(self).trace() == t2
                    &&& event_views(final(ev)@) == event_views(old(ev)@) + s2.events.skip(
                        s1.events.len() as int,
                    )
                }
            }),
            final(self).stop_code() == old(self).stop_code(),
            final(self).pending_stop_spec() == if terminal(final(self).rfc().state) {
                None
            } else {
                old(self).pending_stop_spec()
            },
            // The errors are RFC 9000's, both ways: a RESET_STREAM is judged as a FIN at its Final Size.
            r matches Err(c) ==> recv_allowed_err(
                old(self).window_spec(),
                old(self).trace(),
                final_size as nat,
                0,
                true,
                conn_room as nat,
                c,
            ),
            final_size_trigger(old(self).trace(), final_size as nat, true) ==> r == Err::<u64, u64>(
                FINAL_SIZE_ERROR,
            ),
            (flow_trigger(old(self).window_spec(), old(self).trace(), final_size as nat, true, conn_room as nat)
                && !final_size_trigger(old(self).trace(), final_size as nat, true)) ==> r == Err::<u64, u64>(
                FLOW_CONTROL_ERROR,
            ),
            // Reset: nothing stays buffered; ignored in "Data Recvd", whose bytes are still delivered.
            r is Ok && !(old(self).rfc().state is DataRecvd) ==> final(self).buffered_len_spec() == 0,
            old(bud).n() - final(bud).n() <= c_rfree(),
    {
        proof {
            reveal(spent_ok);
        }
        let ghost t2 = self.trace@.push(
            SpecRecvIn::Reset { code, final_size: final_size as nat },
        );
        let ghost s1 = self.rfc();
        proof {
            lemma_recv_push(self.id, self.credit.window_spec(), self.trace@, SpecRecvIn::Reset {
                code,
                final_size: final_size as nat,
            });
            self.credit.lemma_wf();
            self.lemma_wf();
            lemma_reset_err_rfc(
                self.id_spec(),
                self.window_spec(),
                self.trace(),
                code,
                final_size as nat,
                conn_room as nat,
            );
        }
        let changed = match self.final_size {
            Some(f) => f != final_size,
            None => false,
        };
        // §4.5 (cited at `on_data`): a changed final size, or one below data received.
        if changed || final_size < self.high {
            return Err(FINAL_SIZE_ERROR);
        }
        if final_size > self.credit.limit() {
            return Err(FLOW_CONTROL_ERROR);
        }
        let ignored = match self.state {
            RecvState::DataRecvd | RecvState::DataRead | RecvState::ResetRead => true,
            _ => false,
        };
        if ignored {
            //= https://www.rfc-editor.org/rfc/rfc9000#section-3.2
            //# A RESET_STREAM signal might be suppressed or withheld
            //# if stream data is completely received and is buffered to be read by
            //# the application.
            self.trace = Ghost(t2);
            proof {
                assert(rfc_recv(self.id, self.credit.window_spec(), t2).events.skip(
                    s1.events.len() as int,
                ) =~= Seq::<SpecStreamEvent>::empty());
                assert(event_views(ev@) =~= event_views(ev@) + Seq::<SpecStreamEvent>::empty());
            }
            return Ok(0);
        }
        let n_new = final_size - self.counted_exec();
        if n_new > conn_room {
            return Err(FLOW_CONTROL_ERROR);
        }
        let ghost s2 = rfc_recv(self.id, self.credit.window_spec(), t2);
        let ghost old_ev = ev@;
        ev.push(StreamEvent::Reset { id: self.id, code });
        proof {
            lemma_recv_inv(self.id, self.credit.window_spec(), t2);
            lemma_queued_push(s1, s2, StreamEvent::Reset { id: self.id, code }@);
            assert(s2.events == s1.events.push(StreamEvent::Reset { id: self.id, code }@));
        }
        self.pend = self.pend + 1;
        proof {
            assert(ev@ =~= old_ev.push(ev@.last()));
            assert(event_views(ev@) =~= event_views(old_ev).push(ev@.last()@));
            assert(s2.events.skip(s1.events.len() as int) =~= seq![s2.events.last()]);
        }
        self.re = None;
        proof {
            assert(c_rfree() == 4 * NP_MAX as nat + 1);
        }
        tick(Tracked(bud), 4 * NP_MAX as u64 + 1);
        self.state = RecvState::ResetRead;
        self.high = final_size;
        self.final_size = Some(final_size);
        self.trace = Ghost(t2);
        self.emitted = Ghost(s2.events);
        Ok(n_new)
    }
}

impl RecvStream {
    /// T7: the bytes the receiving part holds: its reassembly buffer's, none once reset and read.
    pub closed spec fn heap_bytes(&self) -> nat {
        let RecvStream {
            id: _,
            state: _,
            re,
            high: _,
            final_size: _,
            credit: _,
            stopped: _,
            stop_pending: _,
            pend: _,
            unpolled: _,
            stop_ev: _,
            trace: _,
            emitted: _,
        } = *self;
        match re {
            Some(r) => r.heap_bytes(),
            None => 0,
        }
    }

    /// At most a full slot vector, and `page_bytes()` per `PAGE` of `buffered_phys`.
    pub proof fn lemma_heap_bytes(&self)
        requires
            self.wf(),
        ensures
            (PAGE as nat) * self.heap_bytes() <= (PAGE as nat) * ((NP_MAX * SLOT_BYTES) as nat) + page_bytes()
                * self.buffered_phys(),
    {
        if let Some(r) = self.re {
            Reassembly::lemma_heap_bytes(&r);
            let p = r.pages();
            assert((PAGE as nat) * r.heap_bytes() <= (PAGE as nat) * ((NP_MAX * SLOT_BYTES) as nat) + page_bytes() * (p
                * (PAGE as nat))) by (nonlinear_arith)
                requires
                    r.heap_bytes() <= (NP_MAX * SLOT_BYTES) as nat + p * page_bytes(),
            ;
        }
    }
}

} // verus!

#[cfg(feature = "test-support")]
impl RecvStream {
    /// Test support: the reassembly ring's pages allocated, 0 once reset.
    #[doc(hidden)]
    pub fn page_count(&self) -> usize {
        match &self.re {
            Some(r) => r.page_count(),
            None => 0,
        }
    }
}
