//! The peer's unidirectional streams (RFC 9114 §6.2, RFC 9204 §4.2): an RFC-transcribed spec
//! over every byte a stream has delivered, and an incremental machine proven to agree with it
//! after every call, however the bytes are split into chunks.
//!
//! Proof shape: the machine keeps the unconsumed bytes `buf` and the invariant `split_ok`: for
//! every future suffix `t`, the spec of `all + t` is the events emitted so far followed by the
//! spec of the stream remainder `buf + t`. Consuming a complete frame or instruction from the
//! front of `buf` preserves it (prefix stability), so the spec of exactly the bytes received
//! (`t` empty) is what each call reports.
use vstd::prelude::*;
use vstd::slice::slice_subrange;
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use byteq::queue::ByteQueue;
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use wire::varint::*;
#[allow(unused_imports)]
use crate::qpack::int::PREFIX_INT_MAX_CONT;

use crate::codes::*;
use crate::frame::*;
use crate::limits::*;
use crate::qpack::instructions::*;
use crate::settings_machine::*;

verus! {

/// A stream's role, fixed by its type varint (RFC 9114 §6.2).
pub enum UniKind {
    Undetermined,
    Control,
    QpackEncoder,
    QpackDecoder,
    Ignored,
}

/// An event of the control stream. SETTINGS carries the fold `pairs_fs` of its pairs (`fs`: the last
/// SETTINGS_MAX_FIELD_SECTION_SIZE) and the pairs as ghost only (9b5 D17), so applying it is O(1).
pub enum UniEvent {
    PeerSettings { fs: Option<u64>, pairs: Ghost<Seq<(u64, u64)>> },
    PeerGoaway(u64),
    PeerMaxPushId(u64),
}

impl byteq::capvec::SlotType for UniEvent {

}

pub enum SpecUniEvent {
    PeerSettings(Seq<(u64, u64)>),
    PeerGoaway(u64),
    PeerMaxPushId(u64),
}

impl View for UniEvent {
    type V = SpecUniEvent;

    open spec fn view(&self) -> SpecUniEvent {
        match self {
            UniEvent::PeerSettings { fs: _, pairs } => SpecUniEvent::PeerSettings(pairs@),
            UniEvent::PeerGoaway(id) => SpecUniEvent::PeerGoaway(*id),
            UniEvent::PeerMaxPushId(id) => SpecUniEvent::PeerMaxPushId(*id),
        }
    }
}

/// The critical stream types the peer has opened, shared by all of its uni streams.
pub struct SeenUni {
    pub control: bool,
    pub encoder: bool,
    pub decoder: bool,
}

/// `SeenUni` holds only bools, so it is its own spec value.
pub type SpecSeen = SeenUni;

/// Control-stream state: SETTINGS received, the last MAX_PUSH_ID and the last GOAWAY ID.
pub struct CtrlState {
    pub settings: bool,
    pub max_push_id: Option<u64>,
    pub goaway: Option<u64>,
}

pub open spec fn ctrl_init() -> CtrlState {
    CtrlState { settings: false, max_push_id: None, goaway: None }
}

pub open spec fn views(s: Seq<UniEvent>) -> Seq<SpecUniEvent> {
    s.map_values(|e: UniEvent| e@)
}


pub open spec fn prepend(e: Seq<SpecUniEvent>, r: (Seq<SpecUniEvent>, Option<u64>)) -> (
    Seq<SpecUniEvent>,
    Option<u64>,
) {
    (e + r.0, r.1)
}

// =============================================================================
// RFC 9114 §6.2 / §7.2 and RFC 9204 §4.2 transcription
// =============================================================================

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
//# If either control
//# stream is closed at any point, this MUST be treated as a connection
//# error of type H3_CLOSED_CRITICAL_STREAM.
//= https://www.rfc-editor.org/rfc/rfc9204#section-4.2
//# Closure of either unidirectional stream type MUST be treated as a
//# connection error of type H3_CLOSED_CRITICAL_STREAM.
/// A critical stream's FIN, wherever it lands (including inside a frame or instruction).
/// A FIN inside a frame gets §6.2.1's H3_CLOSED_CRITICAL_STREAM, not §7.1's H3_FRAME_ERROR: both
/// are connection errors, and §6.2.1 is the rule specific to the control stream.
pub open spec fn fin_err(fin: bool) -> Option<u64> {
    if fin {
        Some(H3_CLOSED_CRITICAL_STREAM)
    } else {
        None
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
//# If the first frame of the control stream is any other frame
//# type, this MUST be treated as a connection error of type
//# H3_MISSING_SETTINGS.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.4
//# If an endpoint receives a second SETTINGS
//# frame on the control stream, the endpoint MUST respond with a
//# connection error of type H3_FRAME_UNEXPECTED.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.1
//# If
//# a DATA frame is received on a control stream, the recipient MUST
//# respond with a connection error of type H3_FRAME_UNEXPECTED.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.2
//# If a HEADERS frame is received on a control stream, the recipient
//# MUST respond with a connection error of type H3_FRAME_UNEXPECTED.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.5
//# A server MUST treat the
//# receipt of a PUSH_PROMISE frame as a connection error of type
//# H3_FRAME_UNEXPECTED.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.8
//# These frame
//# types MUST NOT be sent, and their receipt MUST be treated as a
//# connection error of type H3_FRAME_UNEXPECTED.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.3
//# If a server receives a CANCEL_PUSH frame for a push
//# ID that has not yet been mentioned by a PUSH_PROMISE frame, this MUST
//# be treated as a connection error of type H3_ID_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.1
//# A frame payload that contains additional bytes
//# after the identified fields or a frame payload that terminates before
//# the end of the identified fields MUST be treated as a connection
//# error of type H3_FRAME_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9114#section-9
//# Implementations MUST ignore unknown or unsupported values in all
//# extensible protocol elements.
/// The error a control-stream frame earns from its header alone. We never promise a push, so
/// every CANCEL_PUSH names an unmentioned push ID. A one-varint payload (CANCEL_PUSH, GOAWAY,
/// MAX_PUSH_ID) longer than 8 bytes must have extra bytes. The SETTINGS cap is our limit
/// (`h3::limits`). Unknown and grease frames have no length limit: their payload is skipped.
pub open spec fn rfc_control_header_error(st: CtrlState, ty: u64, len: u64) -> Option<u64> {
    if !st.settings && ty != FRAME_SETTINGS {
        Some(H3_MISSING_SETTINGS)
    } else if (ty == FRAME_SETTINGS && st.settings) || ty == FRAME_DATA || ty == FRAME_HEADERS
        || ty == FRAME_PUSH_PROMISE || is_h2_reserved_frame_spec(ty) {
        Some(H3_FRAME_UNEXPECTED)
    } else if (ty == FRAME_CANCEL_PUSH || ty == FRAME_GOAWAY || ty == FRAME_MAX_PUSH_ID) && len > 8 {
        Some(H3_FRAME_ERROR)
    } else if ty == FRAME_CANCEL_PUSH {
        Some(H3_ID_ERROR)
    } else if ty == FRAME_SETTINGS && len > MAX_SETTINGS_FRAME {
        Some(H3_EXCESSIVE_LOAD)
    } else {
        None
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.7
//# A MAX_PUSH_ID frame cannot reduce the maximum push
//# ID; receipt of a MAX_PUSH_ID frame that contains a smaller value than
//# previously received MUST be treated as a connection error of type
//# H3_ID_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
//# Receiving a GOAWAY containing a larger identifier than previously
//# received MUST be treated as a connection error of type H3_ID_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.8
//# Endpoints MUST
//# NOT consider these frames to have any meaning upon receipt.
/// Events and next state for a frame that passed the header checks. Unknown and grease frames
/// (and the types the header check already rejected) change nothing.
pub open spec fn rfc_control_frame(st: CtrlState, f: SpecFrame) -> Result<
    (Seq<SpecUniEvent>, CtrlState),
    u64,
> {
    match f {
        SpecFrame::Settings(s) => Ok(
            (
                seq![SpecUniEvent::PeerSettings(s)],
                CtrlState { settings: true, max_push_id: st.max_push_id, goaway: st.goaway },
            ),
        ),
        SpecFrame::Goaway(id) => if st.goaway is Some && id > st.goaway->0 {
            Err(H3_ID_ERROR)
        } else {
            Ok(
                (
                    seq![SpecUniEvent::PeerGoaway(id)],
                    CtrlState { settings: st.settings, max_push_id: st.max_push_id, goaway: Some(id) },
                ),
            )
        },
        SpecFrame::MaxPushId(id) => if st.max_push_id is Some && id < st.max_push_id->0 {
            Err(H3_ID_ERROR)
        } else {
            Ok(
                (
                    seq![SpecUniEvent::PeerMaxPushId(id)],
                    CtrlState { settings: st.settings, max_push_id: Some(id), goaway: st.goaway },
                ),
            )
        },
        _ => Ok((Seq::empty(), st)),
    }
}

#[verifier::decreases_by]
proof fn control_decreases(b: Seq<u8>, st: CtrlState, fin: bool) {
    lemma_frame_header_bounds(b);
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
//# Data on this
//# stream consists of HTTP/3 frames, as defined in Section 7.2.
/// The control stream after its type byte: events up to the first error, and that error.
/// Payload errors from the frame codec pass through.
pub open spec fn rfc_control(b: Seq<u8>, st: CtrlState, fin: bool) -> (
    Seq<SpecUniEvent>,
    Option<u64>,
)
    decreases b.len(),
    via control_decreases
{
    match rfc_frame_header(b) {
        None => (Seq::empty(), fin_err(fin)),
        Some((h, ty, len)) => if rfc_control_header_error(st, ty, len) is Some {
            (Seq::empty(), rfc_control_header_error(st, ty, len))
        } else if b.len() < h + len {
            (Seq::empty(), fin_err(fin))
        } else {
            match rfc_frame_payload(ty, b.subrange(h as int, h + len)) {
                Err(e) => (Seq::empty(), Some(e)),
                Ok(f) => match rfc_control_frame(st, f) {
                    Err(e) => (Seq::empty(), Some(e)),
                    Ok((evs, st2)) => prepend(evs, rfc_control(b.skip(h + len), st2, fin)),
                },
            }
        },
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
//# A control stream is indicated by a stream type of 0x00.
//= https://www.rfc-editor.org/rfc/rfc9204#section-4.2
//# An encoder stream is a unidirectional stream of type 0x02.
//= https://www.rfc-editor.org/rfc/rfc9204#section-4.2
//# A decoder stream is a unidirectional stream of type 0x03.
pub open spec fn rfc_kind_of(ty: u64) -> UniKind {
    if ty == STREAM_CONTROL {
        UniKind::Control
    } else if ty == STREAM_QPACK_ENCODER {
        UniKind::QpackEncoder
    } else if ty == STREAM_QPACK_DECODER {
        UniKind::QpackDecoder
    } else {
        UniKind::Ignored
    }
}

/// The kind the received bytes give a stream. A push stream (0x01) maps to `Ignored`; it is
/// rejected on arrival, so its kind never matters.
pub open spec fn kind_of_bytes(b: Seq<u8>) -> UniKind {
    match rfc_varint_decode(b) {
        None => UniKind::Undetermined,
        Some((_, ty)) => rfc_kind_of(ty),
    }
}

pub open spec fn qpack_end(r: Result<nat, u64>, fin: bool) -> (Seq<SpecUniEvent>, Option<u64>) {
    match r {
        Ok(_) => (Seq::empty(), fin_err(fin)),
        Err(c) => (Seq::empty(), Some(c)),
    }
}

//= https://www.rfc-editor.org/rfc/rfc9204#section-4.2
//# An endpoint MUST allow its peer to create an encoder stream and a
//# decoder stream even if the connection's settings prevent their use.
/// The stream after its type varint, for a stream of kind `k` in control state `st`.
pub open spec fn rfc_tail(k: UniKind, st: CtrlState, b: Seq<u8>, fin: bool) -> (
    Seq<SpecUniEvent>,
    Option<u64>,
) {
    match k {
        UniKind::Control => rfc_control(b, st, fin),
        UniKind::QpackEncoder => qpack_end(rfc_encoder_stream(b), fin),
        UniKind::QpackDecoder => qpack_end(rfc_decoder_stream(b), fin),
        _ => (Seq::empty(), None),
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
//# Only one control stream per peer is permitted;
//# receipt of a second stream claiming to be a control stream MUST be
//# treated as a connection error of type H3_STREAM_CREATION_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9204#section-4.2
//# Receipt of a second instance of either stream type MUST be
//# treated as a connection error of type H3_STREAM_CREATION_ERROR.
pub open spec fn rfc_duplicate(s: SeenUni, ty: u64) -> bool {
    (ty == STREAM_CONTROL && s.control) || (ty == STREAM_QPACK_ENCODER && s.encoder) || (ty
        == STREAM_QPACK_DECODER && s.decoder)
}

pub open spec fn seen_mark(s: SeenUni, ty: u64) -> SeenUni {
    SeenUni {
        control: s.control || ty == STREAM_CONTROL,
        encoder: s.encoder || ty == STREAM_QPACK_ENCODER,
        decoder: s.decoder || ty == STREAM_QPACK_DECODER,
    }
}

/// `seen` once `b` has been received on a stream whose type was unknown before.
pub open spec fn seen_after(s: SeenUni, b: Seq<u8>) -> SeenUni {
    match rfc_varint_decode(b) {
        None => s,
        Some((_, ty)) => seen_mark(s, ty),
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2
//# The purpose is indicated by a stream type, which is sent
//# as a variable-length integer at the start of the stream.
//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2
//# Recipients of unknown stream types MUST
//# either abort reading of the stream or discard incoming data without
//# further processing.
//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2
//# The recipient MUST NOT consider unknown stream types
//# to be a connection error of any kind.
//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2
//# A receiver MUST tolerate unidirectional streams being
//# closed or reset prior to the reception of the unidirectional stream
//# header.
//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.2
//# Only servers can push; if a server receives a client-initiated push
//# stream, this MUST be treated as a connection error of type
//# H3_STREAM_CREATION_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.3
//# Endpoints MUST NOT consider these streams to have any meaning upon
//# receipt.
/// Events and connection error for the `bytes` a peer uni stream has delivered so far (`fin`:
/// they are all of it). `seen_before` is the shared `SeenUni` when the type arrived. The type
/// varint may use any encoding length. Unknown and reserved types are discarded, never an error.
pub open spec fn rfc_uni_stream(bytes: Seq<u8>, fin: bool, seen_before: SpecSeen) -> (
    Seq<SpecUniEvent>,
    Option<u64>,
) {
    match rfc_varint_decode(bytes) {
        None => (Seq::empty(), None),
        Some((n, ty)) => if ty == STREAM_PUSH || rfc_duplicate(seen_before, ty) {
            (Seq::empty(), Some(H3_STREAM_CREATION_ERROR))
        } else {
            rfc_tail(rfc_kind_of(ty), ctrl_init(), bytes.skip(n as int), fin)
        },
    }
}

pub open spec fn err_of(r: Result<(), u64>) -> Option<u64> {
    match r {
        Ok(_) => None,
        Err(c) => Some(c),
    }
}

// =============================================================================
// Machine invariants and lemmas
// =============================================================================

/// Bound on a live stream's unconsumed bytes, as the spec's invariants see them (`held`): a frame header (at most 16
/// bytes) plus its payload so far. Only SETTINGS, GOAWAY and MAX_PUSH_ID payloads are ever held, and the header check
/// caps them at MAX_SETTINGS_FRAME; unknown payloads are skipped as they arrive. Equal to `16 + MAX_SETTINGS_FRAME`.
/// Nothing is stored at this size: a SETTINGS payload is folded as it arrives (`SetsExec`), so the stream's only buffer
/// is the token queue of `UNI_TOK_CAP` bytes.
pub const UNI_BUF_CAP: usize = 1040;

/// The token queue's capacity (a ByteQueue of `2 * 24` bytes): a type varint (under 8 bytes), a frame header (16)
/// with a GOAWAY or MAX_PUSH_ID payload (at most 8), or a QPACK instruction (at most 11).
pub const UNI_TOK_CAP: usize = 24;

/// Frame types the control stream buffers and parses; every other type that passes the header
/// check is unknown, and its payload is skipped.
pub open spec fn is_buffered_control_frame(ty: u64) -> bool {
    ty == FRAME_SETTINGS || ty == FRAME_GOAWAY || ty == FRAME_MAX_PUSH_ID
}

/// 1 until the peer's SETTINGS arrives: an empty SETTINGS frame is the one event-bearing control frame shorter than 3
/// bytes, and only the stream's first frame can be one.
spec fn tok(st: CtrlState) -> nat {
    if st.settings {
        0
    } else {
        1
    }
}

/// The control buffer between steps: an incomplete frame header, or an incomplete frame that passed its header
/// checks.
spec fn one_frame(b: Seq<u8>) -> bool {
    match rfc_frame_header(b) {
        None => true,
        Some((h, _, len)) => b.len() < h + len && h + len <= UNI_BUF_CAP,
    }
}

/// After a top-up: at most one frame, so a frame `settle` completes ends the buffer.
spec fn at_most_one(b: Seq<u8>) -> bool {
    match rfc_frame_header(b) {
        None => true,
        Some((h, _, len)) => b.len() <= h + len,
    }
}





/// `UniStream::new`'s cost: its two token queues' allocations and `2 * (24 + 16)` zero-filled bytes (ruling R8), the
/// empty set and the fields, charged by the caller that opens the stream.
pub open spec fn c_uni_new() -> nat {
    2 * (UNI_TOK_CAP as nat) + 2 * (SETS_TOK_CAP as nat) + 20
}

/// `on_data`'s cost per byte given: the control machine's byte (a SETTINGS byte pays `c_sbyte()` = 240 of it, the pair
/// potential released included; a header byte a push, a header parse and a payload parse at most 130) and its loop
/// tick, or a QPACK byte (at most 247). The per-byte constant of the entry's input cost (ruling H3-3-2: 0xFA).
#[verifier::inline]
pub open spec fn c_uni() -> nat {
    250
}

/// `on_data`'s cost constant: `determine` (`c_det()`), the call's tick and the SETTINGS pair potential a call starts
/// with (220, at most `c_uni()`): `on_data` costs at most `c_uni() * (d + 1) + c_uni_k()`.
#[verifier::inline]
pub open spec fn c_uni_k() -> nat {
    136
}

/// `determine`'s cost: its push of at most 8 bytes (16; the 124 a migrating queue's push could take, its new buffer's
/// zero-fill included, is kept as slack since the byteq fill), the varint parse (8), `drop_front` (now 0) and 1.
#[verifier::inline]
spec fn c_det() -> nat {
    135
}







/// The control stream after `skip` more payload bytes of an unknown frame are discarded.
pub open spec fn skipping(skip: u64, st: CtrlState, b: Seq<u8>, fin: bool) -> (
    Seq<SpecUniEvent>,
    Option<u64>,
) {
    if b.len() < skip {
        (Seq::empty(), fin_err(fin))
    } else {
        rfc_control(b.skip(skip as int), st, fin)
    }
}

/// What follows the consumed bytes, as the machine tracks it.
pub open spec fn tail_of(k: UniKind, st: CtrlState, skip: u64, b: Seq<u8>, fin: bool) -> (
    Seq<SpecUniEvent>,
    Option<u64>,
) {
    if k is Control {
        skipping(skip, st, b, fin)
    } else {
        rfc_tail(k, st, b, fin)
    }
}

/// For every suffix `t`, the spec of `all + t` is `emitted` followed by the tail spec of
/// `buf + t`: the invariant that makes the result independent of chunking.
pub open spec fn split_ok(
    all: Seq<u8>,
    seen0: SeenUni,
    emitted: Seq<SpecUniEvent>,
    k: UniKind,
    st: CtrlState,
    skip: u64,
    buf: Seq<u8>,
) -> bool {
    forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_uni_stream(all + t, f, seen0) == prepend(emitted, tail_of(k, st, skip, buf + t, f))
}

/// `buf` completes nothing: without more bytes, only a FIN could still change the result.
pub open spec fn settled(k: UniKind, st: CtrlState, skip: u64, buf: Seq<u8>) -> bool {
    forall|f: bool| #[trigger]
        tail_of(k, st, skip, buf, f) == (Seq::<SpecUniEvent>::empty(), fin_err(f))
}

/// A critical stream between steps: `split_ok`, a bounded buffer that is empty while skipping,
/// and skipping only on the control stream.
pub open spec fn live(
    all: Seq<u8>,
    seen0: SeenUni,
    emitted: Seq<SpecUniEvent>,
    k: UniKind,
    st: CtrlState,
    skip: u64,
    buf: Seq<u8>,
) -> bool {
    &&& k is Control || k is QpackEncoder || k is QpackDecoder
    &&& split_ok(all, seen0, emitted, k, st, skip, buf)
    &&& buf.len() <= UNI_BUF_CAP
    &&& skip > 0 ==> buf.len() == 0
    &&& !(k is Control) ==> skip == 0
}

/// The control-stream analogue of `split_ok`, relative to a buffer `b`.
pub open spec fn ctrl_split(
    b: Seq<u8>,
    st: CtrlState,
    evs: Seq<SpecUniEvent>,
    rest: Seq<u8>,
    st2: CtrlState,
) -> bool {
    forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_control(b + t, st, f) == prepend(evs, rfc_control(rest + t, st2, f))
}

/// One control frame whose header is complete: with the header in hand, an error is decided
/// for every extension; with the payload too, the rest of the stream continues after it.
proof fn lemma_control_frame(
    b: Seq<u8>,
    st: CtrlState,
    h: nat,
    ty: u64,
    len: u64,
    t: Seq<u8>,
    f: bool,
)
    requires
        rfc_frame_header(b) == Some((h, ty, len)),
    ensures
        rfc_control_header_error(st, ty, len) is Some ==> rfc_control(b + t, st, f) == (
            Seq::<SpecUniEvent>::empty(),
            rfc_control_header_error(st, ty, len),
        ),
        rfc_control_header_error(st, ty, len) is None && h + len <= b.len() ==> rfc_control(
            b + t,
            st,
            f,
        ) == match rfc_frame_payload(ty, b.subrange(h as int, h + len)) {
            Err(e) => (Seq::<SpecUniEvent>::empty(), Some(e)),
            Ok(fr) => match rfc_control_frame(st, fr) {
                Err(e) => (Seq::<SpecUniEvent>::empty(), Some(e)),
                Ok((evs, st2)) => prepend(evs, rfc_control(b.skip(h + len) + t, st2, f)),
            },
        },
{
    lemma_frame_header_prefix(b, t);
    if h + len <= b.len() {
        assert((b + t).subrange(h as int, h + len) =~= b.subrange(h as int, h + len));
        assert((b + t).skip(h + len) =~= b.skip(h + len) + t);
    }
}

/// An unknown frame whose header is complete: the stream continues after its payload,
/// wherever that payload ends.
proof fn lemma_unknown_frame(
    b: Seq<u8>,
    st: CtrlState,
    h: nat,
    ty: u64,
    len: u64,
    t: Seq<u8>,
    f: bool,
)
    requires
        rfc_frame_header(b) == Some((h, ty, len)),
        rfc_control_header_error(st, ty, len) is None,
        !is_buffered_control_frame(ty),
    ensures
        rfc_control(b + t, st, f) == skipping(len, st, b.skip(h as int) + t, f),
{
    lemma_frame_header_prefix(b, t);
    lemma_frame_header_bounds(b);
    let bt = b + t;
    let r = b.skip(h as int) + t;
    assert(bt.skip(h as int) =~= r);
    if bt.len() >= h + len {
        assert(bt.skip(h + len) =~= r.skip(len as int));
        let x = rfc_control(r.skip(len as int), st, f);
        assert(Seq::<SpecUniEvent>::empty() + x.0 =~= x.0);
    }
}

/// Discarding `d` bytes of a pending skip.
proof fn lemma_skip_discard(skip: u64, st: CtrlState, b: Seq<u8>, d: nat, t: Seq<u8>, f: bool)
    requires
        d <= skip,
        d <= b.len(),
    ensures
        skipping(skip, st, b + t, f) == skipping((skip - d) as u64, st, b.skip(d as int) + t, f),
{
    let r = b.skip(d as int) + t;
    if (b + t).len() >= skip {
        assert((b + t).skip(skip as int) =~= r.skip(skip - d));
    }
}

/// A type varint that decodes from `b` is all in `b.take(n)`, and is longer than any prefix `b.take(bl)` that did not
/// decode (split out of `determine` for the rlimit).
proof fn lemma_decode_take(b: Seq<u8>, n: nat, ty: u64, bl: nat)
    requires
        rfc_varint_decode(b) == Some((n, ty)),
        bl <= b.len(),
        rfc_varint_decode(b.take(bl as int)) is None,
    ensures
        bl < n <= b.len(),
        forall|t: Seq<u8>| #[trigger] rfc_varint_decode(b.take(n as int) + t) == Some((n, ty)),
{
    lemma_decode_len_bounds(b);
    let q = b.take(n as int);
    assert(q[0] == b[0]);
    assert(q.subrange(1, n as int) =~= b.subrange(1, n as int));
    assert(rfc_varint_decode(q) == rfc_varint_decode(b));
    if n <= bl {
        let p = b.take(bl as int);
        assert(q + p.skip(n as int) =~= p);
        lemma_decode_prefix(q, p.skip(n as int));
    }
    assert forall|t: Seq<u8>| #[trigger] rfc_varint_decode(b.take(n as int) + t) == Some((n, ty)) by {
        lemma_decode_prefix(q, t);
    }
}

/// A stream whose type varint decodes from `b`, with `b[n..]` still to feed (split out of
/// `determine` for the rlimit).
proof fn lemma_determined(b: Seq<u8>, n: nat, ty: u64, seen0: SeenUni)
    requires
        n <= b.len(),
        forall|t: Seq<u8>| #[trigger] rfc_varint_decode(b + t) == Some((n, ty)),
        ty != STREAM_PUSH,
        !rfc_duplicate(seen0, ty),
    ensures
        split_ok(b, seen0, Seq::empty(), rfc_kind_of(ty), ctrl_init(), 0, b.skip(n as int)),
{
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_uni_stream(b + t, f, seen0) == prepend(
            Seq::empty(),
            tail_of(rfc_kind_of(ty), ctrl_init(), 0, b.skip(n as int) + t, f),
        ) by {
        assert(rfc_varint_decode(b + t) == Some((n, ty)));
        assert((b + t).skip(n as int) =~= b.skip(n as int) + t);
        lemma_skipping_zero(ctrl_init(), b.skip(n as int) + t, f);
        let x = tail_of(rfc_kind_of(ty), ctrl_init(), 0, b.skip(n as int) + t, f);
        assert(Seq::<SpecUniEvent>::empty() + x.0 =~= x.0);
    }
}

proof fn lemma_empty_events(e: Seq<SpecUniEvent>)
    requires
        e.len() == 0,
    ensures
        e == Seq::<SpecUniEvent>::empty(),
{
    assert(e =~= Seq::<SpecUniEvent>::empty());
}

proof fn lemma_empty_bytes(e: Seq<u8>)
    requires
        e.len() == 0,
    ensures
        e == Seq::<u8>::empty(),
{
    assert(e =~= Seq::<u8>::empty());
}

/// A push stream or a second critical stream of one type (split out of `determine` for the rlimit).
proof fn lemma_creation_err(b: Seq<u8>, n: nat, ty: u64, seen0: SeenUni)
    requires
        rfc_varint_decode(b) == Some((n, ty)),
        ty == STREAM_PUSH || rfc_duplicate(seen0, ty),
    ensures
        forall|f: bool| #[trigger]
            rfc_uni_stream(b, f, seen0) == (Seq::<SpecUniEvent>::empty(), Some(H3_STREAM_CREATION_ERROR)),
{
}

/// `wf_live` of a stream whose type has not arrived (for callers that hide `wf_live`).
proof fn lemma_undetermined_def(s: UniStream)
    requires
        s.kind is Undetermined,
    ensures
        wf_live(s) == (s.buf.wf() && s.buf.cap() == UNI_TOK_CAP && s.sets.wf() && s.sets.used() <= MAX_SETTINGS_FRAME
            && s.all@ == s.buf@ && s.buf@.len() < 8 && s.emitted@.len() == 0 && s.ctrl == ctrl_init() && s.skip == 0
            && s.rem == 0 && s.sets@ == set_init() && s.sets.used() == 0),
{
}

/// `wf_live` of a stream of an unknown type (for callers that hide `wf_live`).
proof fn lemma_ignored_def(s: UniStream)
    requires
        s.kind is Ignored,
    ensures
        wf_live(s) == (s.buf.wf() && s.buf.cap() == UNI_TOK_CAP && s.sets.wf() && s.sets.used() <= MAX_SETTINGS_FRAME
            && s.buf@.len() == 0 && s.rem == 0 && split_ok(
            s.all@,
            s.seen0@,
            s.emitted@,
            s.kind,
            s.ctrl,
            s.skip,
            s.buf@,
        )),
{
}

/// A critical stream whose type varint is all of `q`: live with nothing held (split out of `determine` for the
/// rlimit).
proof fn lemma_determined_live(s: UniStream, q: Seq<u8>, n: nat, ty: u64)
    requires
        s.all@ == q,
        n == q.len(),
        forall|t: Seq<u8>| #[trigger] rfc_varint_decode(q + t) == Some((n, ty)),
        ty != STREAM_PUSH,
        !rfc_duplicate(s.seen0@, ty),
        s.kind == rfc_kind_of(ty),
        s.kind is Control || s.kind is QpackEncoder || s.kind is QpackDecoder,
        s.buf.wf(),
        s.buf.cap() == UNI_TOK_CAP,
        s.buf@.len() == 0,
        s.ctrl == ctrl_init(),
        s.skip == 0,
        s.rem == 0,
        s.emitted@ == Seq::<SpecUniEvent>::empty(),
    ensures
        live_s(s),
{
    lemma_determined(q, n, ty, s.seen0@);
    assert(q.skip(n as int) =~= s.buf@);
}

/// No stream type yet: nothing happens (split out of `determine` for the rlimit).
proof fn lemma_undetermined(b: Seq<u8>, seen0: SeenUni)
    requires
        rfc_varint_decode(b) is None,
    ensures
        forall|f: bool| #[trigger]
            rfc_uni_stream(b, f, seen0) == (Seq::<SpecUniEvent>::empty(), None::<u64>),
{
}

/// An ignored stream type with `rest` after `b`: the stream is discarded (split out of
/// `determine` for the rlimit).
proof fn lemma_determined_ignored(b: Seq<u8>, n: nat, ty: u64, seen0: SeenUni, rest: Seq<u8>)
    requires
        rfc_varint_decode(b) == Some((n, ty)),
        ty != STREAM_PUSH,
        !rfc_duplicate(seen0, ty),
        rfc_kind_of(ty) is Ignored,
    ensures
        split_ok(b + rest, seen0, Seq::empty(), UniKind::Ignored, ctrl_init(), 0, Seq::empty()),
        forall|f: bool| #[trigger]
            rfc_uni_stream(b + rest, f, seen0) == (Seq::<SpecUniEvent>::empty(), None::<u64>),
{
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_uni_stream((b + rest) + t, f, seen0) == prepend(
            Seq::empty(),
            tail_of(UniKind::Ignored, ctrl_init(), 0, Seq::<u8>::empty() + t, f),
        ) by {
        assert(b + (rest + t) =~= (b + rest) + t);
        lemma_decode_prefix(b, rest + t);
        assert(Seq::<SpecUniEvent>::empty() + Seq::<SpecUniEvent>::empty() =~= Seq::<
            SpecUniEvent,
        >::empty());
    }
    assert forall|f: bool| #[trigger]
        rfc_uni_stream(b + rest, f, seen0) == (Seq::<SpecUniEvent>::empty(), None::<u64>) by {
        assert(b + (rest + Seq::empty()) =~= b + rest);
        lemma_decode_prefix(b, rest + Seq::empty());
        assert(Seq::<SpecUniEvent>::empty() + Seq::<SpecUniEvent>::empty() =~= Seq::<
            SpecUniEvent,
        >::empty());
    }
}

/// Data on an ignored stream changes nothing (split out of `on_data` for the rlimit).
proof fn lemma_ignored_data(
    all0: Seq<u8>,
    seen0: SeenUni,
    em0: Seq<SpecUniEvent>,
    st: CtrlState,
    skip: u64,
    buf: Seq<u8>,
    data: Seq<u8>,
    fin: bool,
)
    requires
        rfc_varint_decode(all0) is Some,
        split_ok(all0, seen0, em0, UniKind::Ignored, st, skip, buf),
    ensures
        rfc_varint_decode(all0 + data) == rfc_varint_decode(all0),
        split_ok(all0 + data, seen0, em0, UniKind::Ignored, st, skip, buf),
        rfc_uni_stream(all0 + data, fin, seen0) == (em0, None::<u64>),
{
    lemma_decode_prefix(all0, data);
    lemma_split_append(all0, seen0, em0, UniKind::Ignored, st, skip, buf, data);
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_uni_stream((all0 + data) + t, f, seen0) == prepend(
            em0,
            tail_of(UniKind::Ignored, st, skip, buf + t, f),
        ) by {
        assert(rfc_uni_stream((all0 + data) + t, f, seen0) == prepend(
            em0,
            tail_of(UniKind::Ignored, st, skip, (buf + data) + t, f),
        ));
    }
    assert((all0 + data) + Seq::<u8>::empty() =~= all0 + data);
    assert(buf + Seq::<u8>::empty() =~= buf);
    assert(rfc_uni_stream((all0 + data) + Seq::empty(), fin, seen0) == prepend(
        em0,
        tail_of(UniKind::Ignored, st, skip, buf + Seq::empty(), fin),
    ));
    assert(em0 + Seq::<SpecUniEvent>::empty() =~= em0);
}

proof fn lemma_skipping_zero(st: CtrlState, b: Seq<u8>, f: bool)
    ensures
        skipping(0, st, b, f) == rfc_control(b, st, f),
{
    assert(b.skip(0) =~= b);
}

proof fn lemma_views_push(s: Seq<UniEvent>, k: int, x: UniEvent)
    requires
        0 <= k <= s.len(),
    ensures
        views(s.push(x).skip(k)) == views(s.skip(k)) + seq![x@],
        s.push(x).take(k) == s.take(k),
{
    assert(views(s.push(x).skip(k)) =~= views(s.skip(k)) + seq![x@]);
    assert(s.push(x).take(k) =~= s.take(k));
}

proof fn lemma_views_split(s1: Seq<UniEvent>, s2: Seq<UniEvent>, a: int)
    requires
        0 <= a <= s1.len() <= s2.len(),
        s2.take(s1.len() as int) == s1,
    ensures
        views(s2.skip(a)) == views(s1.skip(a)) + views(s2.skip(s1.len() as int)),
        s2.take(a) == s1.take(a),
{
    assert forall|i: int| 0 <= i < s1.len() implies s2[i] == s1[i] by {
        assert(s2.take(s1.len() as int)[i] == s2[i]);
    }
    assert(views(s2.skip(a)) =~= views(s1.skip(a)) + views(s2.skip(s1.len() as int)));
    assert(s2.take(a) =~= s1.take(a));
}





/// Appending `p` to both the received bytes and the buffer preserves `split_ok`.
proof fn lemma_split_append(
    all: Seq<u8>,
    seen0: SeenUni,
    emitted: Seq<SpecUniEvent>,
    k: UniKind,
    st: CtrlState,
    skip: u64,
    buf: Seq<u8>,
    p: Seq<u8>,
)
    requires
        split_ok(all, seen0, emitted, k, st, skip, buf),
    ensures
        split_ok(all + p, seen0, emitted, k, st, skip, buf + p),
{
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_uni_stream((all + p) + t, f, seen0) == prepend(
            emitted,
            tail_of(k, st, skip, (buf + p) + t, f),
        ) by {
        assert(all + (p + t) =~= (all + p) + t);
        assert(buf + (p + t) =~= (buf + p) + t);
        assert(rfc_uni_stream(all + (p + t), f, seen0) == prepend(
            emitted,
            tail_of(k, st, skip, buf + (p + t), f),
        ));
    }
}

// =============================================================================
// Executable machine
// =============================================================================

fn kind_of(ty: u64) -> (k: UniKind)
    ensures
        k == rfc_kind_of(ty),
{
    if ty == STREAM_CONTROL {
        UniKind::Control
    } else if ty == STREAM_QPACK_ENCODER {
        UniKind::QpackEncoder
    } else if ty == STREAM_QPACK_DECODER {
        UniKind::QpackDecoder
    } else {
        UniKind::Ignored
    }
}

fn control_header_error(st: &CtrlState, ty: u64, len: u64) -> (r: Option<u64>)
    ensures
        r == rfc_control_header_error(*st, ty, len),
{
    if !st.settings && ty != FRAME_SETTINGS {
        Some(H3_MISSING_SETTINGS)
    } else if (ty == FRAME_SETTINGS && st.settings) || ty == FRAME_DATA || ty == FRAME_HEADERS
        || ty == FRAME_PUSH_PROMISE || is_h2_reserved_frame(ty) {
        Some(H3_FRAME_UNEXPECTED)
    } else if (ty == FRAME_CANCEL_PUSH || ty == FRAME_GOAWAY || ty == FRAME_MAX_PUSH_ID) && len > 8 {
        Some(H3_FRAME_ERROR)
    } else if ty == FRAME_CANCEL_PUSH {
        Some(H3_ID_ERROR)
    } else if ty == FRAME_SETTINGS && len > MAX_SETTINGS_FRAME {
        Some(H3_EXCESSIVE_LOAD)
    } else {
        None
    }
}


/// A control buffer that completes no frame: an incomplete header, or a frame that passed its header checks and whose
/// payload has not all arrived (split out of `control_frame` for the rlimit).
proof fn lemma_control_incomplete(b: Seq<u8>, st: CtrlState)
    requires
        rfc_frame_header(b) matches Some((h, ty, len)) ==> rfc_control_header_error(st, ty, len) is None && b.len()
            < h + len,
    ensures
        forall|f: bool| #[trigger] rfc_control(b, st, f) == (Seq::<SpecUniEvent>::empty(), fin_err(f)),
{
}

/// The frame types that return an event, and a GOAWAY or MAX_PUSH_ID payload is a varint, so at least one byte (split
/// out of `control_frame` for the rlimit).
proof fn lemma_event_frame_len(ty: u64, p: Seq<u8>, fv: SpecFrame)
    requires
        rfc_frame_payload(ty, p) == Ok::<SpecFrame, u64>(fv),
    ensures
        fv is Goaway || fv is MaxPushId ==> p.len() >= 1,
        fv is Settings ==> ty == FRAME_SETTINGS,
        fv is Goaway ==> ty == FRAME_GOAWAY,
        fv is MaxPushId ==> ty == FRAME_MAX_PUSH_ID,
{
    lemma_decode_len_bounds(p);
}



/// One peer-initiated unidirectional stream.
pub struct UniStream {
    kind: UniKind,
    /// Received bytes not yet consumed: part of the type varint, or one incomplete frame header (with a GOAWAY or
    /// MAX_PUSH_ID payload) or QPACK instruction. A SETTINGS frame holds only its header here: its payload is folded
    /// as it arrives (`sets`). Capacity `UNI_TOK_CAP`.
    buf: ByteQueue,
    ctrl: CtrlState,
    /// Payload bytes of an unknown control frame still to discard as they arrive.
    skip: u64,
    /// SETTINGS payload bytes still to come (0: no SETTINGS payload is under way).
    rem: u64,
    /// The SETTINGS pair machine and the identifiers seen.
    sets: SetsExec,
    done: bool,
    all: Ghost<Seq<u8>>,
    seen0: Ghost<SeenUni>,
    emitted: Ghost<Seq<SpecUniEvent>>,
    /// The SETTINGS payload bytes consumed so far (`held` is `buf` and these while `rem > 0`).
    pay: Ghost<Seq<u8>>,
}

/// The bytes the stream has received and not yet consumed: what the spec invariants call the buffer. Physically the
/// SETTINGS payload part is not stored (`sets` has folded it).
spec fn held(s: UniStream) -> Seq<u8> {
    if s.rem > 0 {
        s.buf@ + s.pay@
    } else {
        s.buf@
    }
}

/// The most bytes a `UniStream` requests, its set at 512 identifiers: the two queues (`2 * 24 + 2 * 16`) and 40 bytes
/// per set node. At most 514 allocations (two queues, 512 nodes); the control stream's set is dropped with the
/// connection (R2), any other stream's state in constant time.
pub open spec fn uni_bytes_max() -> nat {
    2 * 24 + 2 * 16 + 40 * 512
}

impl UniStream {
    /// Every byte received on this stream.
    pub closed spec fn all(&self) -> Seq<u8> {
        self.all@
    }

    /// The shared `SeenUni` at the call that determined the stream type.
    pub closed spec fn seen_before(&self) -> SeenUni {
        self.seen0@
    }

    /// Every event this stream has returned.
    pub closed spec fn emitted(&self) -> Seq<SpecUniEvent> {
        self.emitted@
    }

    /// The stream has returned an error or seen its FIN; it takes no more data.
    pub closed spec fn done(&self) -> bool {
        self.done
    }

    /// How many received bytes the stream holds unconsumed (in `held`, not all stored).
    pub closed spec fn buffered(&self) -> nat {
        held(*self).len()
    }

    /// The bytes requested: the token queue, the SETTINGS machine's token queue and its identifier set.
    pub closed spec fn bytes(&self) -> nat {
        self.buf.requested() + self.sets.bytes()
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.buf.wf()
        &&& self.kind == kind_of_bytes(self.all@)
        &&& !self.done ==> wf_live(*self)
    }

    /// A stream still taking data holds fewer than UNI_BUF_CAP bytes (the spec's `held`, of which only the token queue
    /// is stored).
    pub proof fn lemma_buffered(&self)
        requires
            self.wf(),
            !self.done(),
        ensures
            self.buffered() < UNI_BUF_CAP,
    {
        reveal(wf_live);
        reveal(ready);
        reveal(live_s);
        reveal(live);
    }

    /// The stream's memory is a constant while it takes data (`uni_bytes_max()`).
    pub proof fn lemma_bytes(&self)
        requires
            self.wf(),
            !self.done(),
        ensures
            self.bytes() <= uni_bytes_max(),
    {
        self.buf.lemma_wf();
        lemma_wf_unfold(*self);
        self.sets.lemma_bytes();
    }

    /// Two allocations (the token queues, `2 * 24 + 2 * 16` zero-filled bytes) and `UniStream`'s own fields (cost
    /// `c_uni_new()`, constant, charged by the caller).
    pub fn new() -> (r: Self)
        ensures
            r.wf(),
            r.all() == Seq::<u8>::empty(),
            r.emitted() == Seq::<SpecUniEvent>::empty(),
            !r.done(),
            r.buffered() == 0,
            r.bytes() == 2 * UNI_TOK_CAP + 2 * SETS_TOK_CAP,
    {
        assert(UNI_TOK_CAP <= byteq::queue::MAX_QUEUE) by (compute);
        let r = UniStream {
            kind: UniKind::Undetermined,
            buf: ByteQueue::new(UNI_TOK_CAP),
            ctrl: CtrlState { settings: false, max_push_id: None, goaway: None },
            skip: 0,
            rem: 0,
            sets: SetsExec::new(),
            done: false,
            all: Ghost(Seq::empty()),
            seen0: Ghost(SeenUni { control: false, encoder: false, decoder: false }),
            emitted: Ghost(Seq::empty()),
            pay: Ghost(Seq::empty()),
        };
        proof {
            assert(rfc_varint_decode(Seq::<u8>::empty()) is None);
        }
        r
    }

    pub fn is_done(&self) -> (r: bool)
        ensures
            r == self.done(),
    {
        self.done
    }

    pub fn kind(&self) -> (k: UniKind)
        requires
            self.wf(),
        ensures
            k == kind_of_bytes(self.all()),
    {
        match self.kind {
            UniKind::Undetermined => UniKind::Undetermined,
            UniKind::Control => UniKind::Control,
            UniKind::QpackEncoder => UniKind::QpackEncoder,
            UniKind::QpackDecoder => UniKind::QpackDecoder,
            UniKind::Ignored => UniKind::Ignored,
        }
    }
}

/// The QPACK tail spec ignores the complete instructions at the front of the buffer, and what
/// remains is at most one incomplete instruction.
proof fn lemma_qpack_split(k: UniKind, st: CtrlState, b: Seq<u8>, n: nat)
    requires
        k is QpackEncoder ==> rfc_encoder_stream(b) == Ok::<nat, u64>(n),
        k is QpackDecoder ==> rfc_decoder_stream(b) == Ok::<nat, u64>(n),
        k is QpackEncoder || k is QpackDecoder,
    ensures
        n <= b.len(),
        b.len() - n <= 1 + PREFIX_INT_MAX_CONT,
        forall|t: Seq<u8>, f: bool| #[trigger]
            rfc_tail(k, st, b + t, f) == rfc_tail(k, st, b.skip(n as int) + t, f),
        forall|f: bool| #[trigger]
            rfc_tail(k, st, b, f) == (Seq::<SpecUniEvent>::empty(), fin_err(f)),
        forall|f: bool| #[trigger]
            rfc_tail(k, st, b.skip(n as int), f) == (Seq::<SpecUniEvent>::empty(), fin_err(f)),
{
    assert(b + Seq::<u8>::empty() =~= b);
    assert(b.skip(n as int) + Seq::<u8>::empty() =~= b.skip(n as int));
    if k is QpackEncoder {
        lemma_encoder_stream_split(b, Seq::empty());
        assert forall|t: Seq<u8>, f: bool| #[trigger]
            rfc_tail(k, st, b + t, f) == rfc_tail(k, st, b.skip(n as int) + t, f) by {
            lemma_encoder_stream_split(b, t);
        }
    } else {
        lemma_decoder_stream_split(b, Seq::empty());
        assert forall|t: Seq<u8>, f: bool| #[trigger]
            rfc_tail(k, st, b + t, f) == rfc_tail(k, st, b.skip(n as int) + t, f) by {
            lemma_decoder_stream_split(b, t);
        }
    }
}




/// What `determine` guarantees, from `s0` (shared `seen0`) to `s1` (`seen1`), having read `data`.
spec fn determined(
    s0: UniStream,
    s1: UniStream,
    data: Seq<u8>,
    seen0: SeenUni,
    seen1: SeenUni,
    r: Result<Option<usize>, u64>,
    w: nat,
) -> bool {
    &&& s1.buf.wf()
    &&& s1.seen0@ == seen0
    &&& seen1 == seen_after(seen0, s0.all@ + data)
    &&& s1.done == s0.done
    &&& s1.emitted@ == s0.emitted@
    &&& s1.kind == kind_of_bytes(s0.all@ + data)
    &&& w <= c_det()
    &&& match r {
        Err(e) => {
            &&& s1.all@ == s0.all@ + data
            &&& forall|f: bool| #[trigger] rfc_uni_stream(s1.all@, f, s1.seen0@) == (s1.emitted@, Some(e))
        },
        Ok(None) => {
            &&& s1.all@ == s0.all@ + data
            &&& s1.buf@.len() < 8
            &&& s1.kind is Undetermined || s1.kind is Ignored
            &&& wf_live(s1)
            &&& forall|f: bool| #[trigger] rfc_uni_stream(s1.all@, f, s1.seen0@) == (s1.emitted@, None::<u64>)
        },
        Ok(Some(i)) => {
            &&& i <= data.len()
            &&& s1.all@ == s0.all@ + data.take(i as int)
            &&& s1.kind is Control || s1.kind is QpackEncoder || s1.kind is QpackDecoder
            &&& live_s(s1)
            &&& s1.buf@.len() == 0
            &&& s1.rem == 0
            &&& s1.sets == s0.sets
        },
    }
}

/// What every path of `determine` starts from: `s0` holds part of a type varint, and `head`, the first `i` bytes of
/// `data` (as many as fill 8 with it), is pushed after it.
spec fn det_start(s0: UniStream, data: Seq<u8>, i: nat, head: Seq<u8>) -> bool {
    &&& s0.kind is Undetermined
    &&& s0.kind == kind_of_bytes(s0.all@)
    &&& wf_live(s0)
    &&& i <= data.len()
    &&& (i == data.len() || s0.buf@.len() + i == 8)
    &&& head == data.subrange(0, i as int)
}

/// The fields `determine` leaves alone, and the new `seen0`.
spec fn det_frame(s0: UniStream, s1: UniStream, seen0: SeenUni) -> bool {
    &&& s1.buf.wf()
    &&& s1.buf.cap() == UNI_TOK_CAP
    &&& s1.seen0@ == seen0
    &&& s1.emitted@ == s0.emitted@
    &&& s1.ctrl == s0.ctrl
    &&& s1.skip == s0.skip
    &&& s1.done == s0.done
    &&& s1.rem == s0.rem
    &&& s1.sets == s0.sets
    &&& s1.pay == s0.pay
}

/// A decoded type varint of `n` bytes from `b = s0.buf + head`: what it says about all of `s0.all + data`.
proof fn lemma_det_decoded(s0: UniStream, data: Seq<u8>, i: nat, head: Seq<u8>, b: Seq<u8>, n: nat, ty: u64)
    requires
        det_start(s0, data, i, head),
        b == s0.buf@ + head,
        rfc_varint_decode(b) == Some((n, ty)),
    ensures
        s0.buf@.len() < n <= b.len(),
        rfc_varint_decode(s0.all@ + data) == Some((n, ty)),
        kind_of_bytes(s0.all@ + data) == rfc_kind_of(ty),
        forall|x: SeenUni| #[trigger] seen_after(x, s0.all@ + data) == seen_mark(x, ty),
        b.take(n as int) == s0.all@ + data.take(n - s0.buf@.len()),
        forall|t: Seq<u8>| #[trigger] rfc_varint_decode(b.take(n as int) + t) == Some((n, ty)),
        b + data.skip(i as int) == s0.all@ + data,
{
    lemma_undetermined_def(s0);
    let bl = s0.buf@.len();
    assert(b.take(bl as int) =~= s0.buf@);
    lemma_decode_take(b, n, ty, bl);
    assert(b + data.skip(i as int) =~= s0.all@ + data);
    lemma_decode_prefix(b, data.skip(i as int));
    assert(b.take(n as int) =~= s0.all@ + data.take(n - bl));
}

proof fn lemma_det_none(s0: UniStream, s1: UniStream, data: Seq<u8>, i: nat, head: Seq<u8>, seen0: SeenUni, w: nat)
    requires
        det_start(s0, data, i, head),
        det_frame(s0, s1, seen0),
        s1.kind == s0.kind,
        s1.buf@ == s0.buf@ + head,
        rfc_varint_decode(s1.buf@) is None,
        s1.all@ == s0.all@ + data,
        w <= c_det(),
    ensures
        determined(s0, s1, data, seen0, seen0, Ok(None), w),
{
    lemma_undetermined_def(s0);
    lemma_undetermined_def(s1);
    lemma_decode_none_short(s1.buf@);
    assert(data.subrange(0, i as int) =~= data);
    lemma_undetermined(s1.buf@, seen0);
    lemma_empty_events(s0.emitted@);
}

proof fn lemma_det_err(
    s0: UniStream,
    s1: UniStream,
    data: Seq<u8>,
    i: nat,
    head: Seq<u8>,
    n: nat,
    ty: u64,
    seen0: SeenUni,
    w: nat,
)
    requires
        det_start(s0, data, i, head),
        det_frame(s0, s1, seen0),
        rfc_varint_decode(s0.buf@ + head) == Some((n, ty)),
        s1.kind == rfc_kind_of(ty),
        ty == STREAM_PUSH || rfc_duplicate(seen0, ty),
        s1.all@ == s0.all@ + data,
        w <= c_det(),
    ensures
        determined(s0, s1, data, seen0, seen0, Err(H3_STREAM_CREATION_ERROR), w),
{
    lemma_det_decoded(s0, data, i, head, s0.buf@ + head, n, ty);
    assert(seen_mark(seen0, ty) == seen0);
    lemma_creation_err(s0.all@ + data, n, ty, seen0);
    lemma_undetermined_def(s0);
    lemma_empty_events(s0.emitted@);
}

proof fn lemma_det_ignored(
    s0: UniStream,
    s1: UniStream,
    data: Seq<u8>,
    i: nat,
    head: Seq<u8>,
    b: Seq<u8>,
    n: nat,
    ty: u64,
    seen0: SeenUni,
    seen1: SeenUni,
    w: nat,
)
    requires
        det_start(s0, data, i, head),
        det_frame(s0, s1, seen0),
        b == s0.buf@ + head,
        rfc_varint_decode(b) == Some((n, ty)),
        s1.kind == rfc_kind_of(ty),
        s1.kind is Ignored,
        ty != STREAM_PUSH,
        !rfc_duplicate(seen0, ty),
        seen1 == seen_mark(seen0, ty),
        s1.buf@.len() == 0,
        s1.all@ == s0.all@ + data,
        w <= c_det(),
    ensures
        determined(s0, s1, data, seen0, seen1, Ok(None), w),
{
    lemma_det_decoded(s0, data, i, head, b, n, ty);
    lemma_undetermined_def(s0);
    lemma_empty_events(s0.emitted@);
    lemma_empty_bytes(s1.buf@);
    lemma_determined_ignored(b, n, ty, seen0, data.skip(i as int));
    lemma_ignored_def(s1);
}

proof fn lemma_det_some(
    s0: UniStream,
    s1: UniStream,
    data: Seq<u8>,
    i: nat,
    head: Seq<u8>,
    b: Seq<u8>,
    n: nat,
    ty: u64,
    seen0: SeenUni,
    seen1: SeenUni,
    w: nat,
)
    requires
        det_start(s0, data, i, head),
        det_frame(s0, s1, seen0),
        b == s0.buf@ + head,
        rfc_varint_decode(b) == Some((n, ty)),
        s1.kind == rfc_kind_of(ty),
        !(s1.kind is Ignored),
        ty != STREAM_PUSH,
        !rfc_duplicate(seen0, ty),
        seen1 == seen_mark(seen0, ty),
        s1.buf@.len() == 0,
        n >= s0.buf@.len(),
        s1.all@ == s0.all@ + data.take(n - s0.buf@.len()),
        w <= c_det(),
    ensures
        n - s0.buf@.len() <= i,
        determined(s0, s1, data, seen0, seen1, Ok(Some((n - s0.buf@.len()) as usize)), w),
{
    lemma_det_decoded(s0, data, i, head, b, n, ty);
    lemma_undetermined_def(s0);
    lemma_empty_events(s0.emitted@);
    lemma_determined_live(s1, b.take(n as int), n, ty);
}

/// What `UniStream::on_data` guarantees, from `s0` (events `e0`, shared `seen0`) to `s1` (`e1`, `seen1`), having fed
/// `data` and returned `r` at `cost`.
pub open spec fn fed(
    s0: UniStream,
    s1: UniStream,
    data: Seq<u8>,
    fin: bool,
    seen0: SeenUni,
    seen1: SeenUni,
    e0: CapVec<UniEvent>,
    e1: CapVec<UniEvent>,
    r: Result<(), u64>,
    cost: nat,
) -> bool {
    &&& s1.wf()
    &&& s1.all() == s0.all() + data
    &&& s1.done() == (r is Err || fin)
    &&& !s1.done() ==> s1.buffered() < UNI_BUF_CAP
    &&& e1.wf()
    &&& e1.cap() == e0.cap()
    &&& e1@.len() >= e0@.len()
    &&& e1@.take(e0@.len() as int) == e0@
    &&& s1.emitted() == s0.emitted() + views(e1@.skip(e0@.len() as int))
    &&& rfc_uni_stream(s1.all(), fin, s1.seen_before()) == (s1.emitted(), err_of(r))
    &&& kind_of_bytes(s0.all()) is Undetermined ==> s1.seen_before() == seen0 && seen1 == seen_after(seen0, s1.all())
    &&& !(kind_of_bytes(s0.all()) is Undetermined) ==> s1.seen_before() == s0.seen_before() && seen1 == seen0
    &&& ev_fs(e1@.skip(e0@.len() as int))
    &&& cost <= c_uni() * (data.len() + 1) + c_uni_k()
}

/// Every SETTINGS event carries the fold of its pairs: the last SETTINGS_MAX_FIELD_SECTION_SIZE (9b5 D17).
pub open spec fn ev_fs(e: Seq<UniEvent>) -> bool {
    forall|i: int|
        0 <= i < e.len() ==> ((#[trigger] e[i]) matches UniEvent::PeerSettings { fs, pairs } ==> fs == crate::conn::pairs_fs(
            pairs@,
            None,
        ))
}

/// The last SETTINGS_MAX_FIELD_SECTION_SIZE of `p` from `cur`: the fold from `None`, else `cur`.
pub proof fn lemma_pairs_fs_or(p: Seq<(u64, u64)>, cur: Option<u64>)
    ensures
        crate::conn::pairs_fs(p, cur) == if crate::conn::pairs_fs(p, None) is Some {
            crate::conn::pairs_fs(p, None)
        } else {
            cur
        },
    decreases p.len(),
{
    if p.len() > 0 && p.last().0 != SETTINGS_MAX_FIELD_SECTION_SIZE {
        lemma_pairs_fs_or(p.drop_last(), cur);
    }
}

/// `wf` with its parts named (for callers that hide them).
proof fn lemma_wf_unfold(s: UniStream)
    requires
        s.wf(),
    ensures
        s.buf.wf(),
        s.kind == kind_of_bytes(s.all@),
        !s.done ==> wf_live(s),
        s.kind is Undetermined <==> rfc_varint_decode(s.all@) is None,
{
}

/// A stream whose type has not arrived, marked done for the call: still `wf_live` (split out of `on_data`).
proof fn lemma_undetermined_done(s0: UniStream, s: UniStream)
    requires
        s0.wf(),
        !s0.done,
        s0.kind is Undetermined,
        s == (UniStream { done: true, ..s0 }),
    ensures
        wf_live(s),
        s.kind == kind_of_bytes(s.all@),
{
}

/// `on_data` on an ignored stream.
proof fn lemma_fed_ignored(s0: UniStream, s1: UniStream, data: Seq<u8>, fin: bool, seen0: SeenUni, e0: CapVec<UniEvent>)
    requires
        s0.wf(),
        !s0.done,
        s0.kind is Ignored,
        s1 == (UniStream { all: Ghost(s0.all@ + data), done: fin, ..s0 }),
        e0.wf(),
    ensures
        fed(s0, s1, data, fin, seen0, seen0, e0, e0, Ok(()), 1),
{
    lemma_ignored_data(s0.all@, s0.seen0@, s0.emitted@, s0.ctrl, s0.skip, s0.buf@, data, fin);
    assert(e0@.take(e0@.len() as int) =~= e0@);
    assert(views(e0@.skip(e0@.len() as int)) =~= Seq::<SpecUniEvent>::empty());
    assert(s0.emitted@ + Seq::<SpecUniEvent>::empty() =~= s0.emitted@);
}

/// `on_data` when the type varint is a push stream or a second critical stream.
proof fn lemma_fed_det_err(
    s0: UniStream,
    s1: UniStream,
    data: Seq<u8>,
    fin: bool,
    seen0: SeenUni,
    seen1: SeenUni,
    e0: CapVec<UniEvent>,
    e: u64,
    w: nat,
)
    requires
        s0.wf(),
        !s0.done,
        s0.kind is Undetermined,
        s1.done,
        s1.buf.wf(),
        s1.seen0@ == seen0,
        seen1 == seen_after(seen0, s0.all@ + data),
        s1.emitted@ == s0.emitted@,
        s1.kind == kind_of_bytes(s0.all@ + data),
        s1.all@ == s0.all@ + data,
        forall|f: bool| #[trigger] rfc_uni_stream(s1.all@, f, s1.seen0@) == (s1.emitted@, Some(e)),
        w <= c_det(),
        e0.wf(),
    ensures
        fed(s0, s1, data, fin, seen0, seen1, e0, e0, Err(e), w + 1),
{
    assert(e0@.take(e0@.len() as int) =~= e0@);
    assert(views(e0@.skip(e0@.len() as int)) =~= Seq::<SpecUniEvent>::empty());
    assert(s0.emitted@ + Seq::<SpecUniEvent>::empty() =~= s0.emitted@);
    assert(rfc_uni_stream(s1.all@, fin, s1.seen0@) == (s1.emitted@, Some(e)));
}

/// `on_data` when the type has not arrived or is unknown: all of `data` consumed, no event.
proof fn lemma_fed_det_none(
    s0: UniStream,
    s1: UniStream,
    s2: UniStream,
    data: Seq<u8>,
    fin: bool,
    seen0: SeenUni,
    seen1: SeenUni,
    e0: CapVec<UniEvent>,
    w: nat,
)
    requires
        s0.wf(),
        !s0.done,
        s0.kind is Undetermined,
        s1.buf.wf(),
        s1.seen0@ == seen0,
        seen1 == seen_after(seen0, s0.all@ + data),
        s1.emitted@ == s0.emitted@,
        s1.kind == kind_of_bytes(s0.all@ + data),
        s1.all@ == s0.all@ + data,
        s1.buf@.len() < 8,
        wf_live(s1),
        forall|f: bool| #[trigger] rfc_uni_stream(s1.all@, f, s1.seen0@) == (s1.emitted@, None::<u64>),
        s2 == (UniStream { done: fin, ..s1 }),
        w <= c_det(),
        e0.wf(),
    ensures
        fed(s0, s2, data, fin, seen0, seen1, e0, e0, Ok(()), w + 1),
{
    lemma_set_done(s1, fin);
    assert(e0@.take(e0@.len() as int) =~= e0@);
    assert(views(e0@.skip(e0@.len() as int)) =~= Seq::<SpecUniEvent>::empty());
    assert(s0.emitted@ + Seq::<SpecUniEvent>::empty() =~= s0.emitted@);
    assert(rfc_uni_stream(s1.all@, fin, s1.seen0@) == (s1.emitted@, None::<u64>));
}

/// `on_data` once the type is known: `consume` fed `data[i..]` from `sm` to `sc`; `s1` is `sc`, live again on `Ok`.
proof fn lemma_fed_consume(
    s0: UniStream,
    sm: UniStream,
    sc: UniStream,
    s1: UniStream,
    data: Seq<u8>,
    i: nat,
    rest: Seq<u8>,
    fin: bool,
    seen0: SeenUni,
    seen1: SeenUni,
    e0: CapVec<UniEvent>,
    e1: CapVec<UniEvent>,
    r: Result<(), u64>,
    wd: nat,
    wc: nat,
)
    requires
        s0.wf(),
        !s0.done,
        !(s0.kind is Ignored),
        i <= data.len(),
        sm.all@ == s0.all@ + data.take(i as int),
        s0.kind is Undetermined ==> {
            &&& sm.seen0@ == seen0
            &&& seen1 == seen_after(seen0, s0.all@ + data)
            &&& sm.emitted@ == s0.emitted@
            &&& sm.kind == kind_of_bytes(s0.all@ + data)
            &&& sm.buf@.len() == 0
            &&& wd <= c_det()
        },
        !(s0.kind is Undetermined) ==> sm == (UniStream { done: true, ..s0 }) && i == 0 && seen1 == seen0 && wd == 0,
        rest == data.subrange(i as int, data.len() as int),
        consumed(sm, sc, rest, e0@, e1@, fin, r),
        wc <= c_uni() * ((data.len() - i) as nat + 1),
        e1.wf(),
        e1.cap() == e0.cap(),
        sm.done,
        s1 == (if r is Ok {
            UniStream { done: false, ..sc }
        } else {
            sc
        }),
    ensures
        fed(s0, s1, data, fin, seen0, seen1, e0, e1, r, wd + wc + 1),
{
    hide(rfc_uni_stream);
    hide(tail_of);
    assert(data.take(i as int) + rest =~= data);
    assert(sm.all@ + rest =~= s0.all@ + data);
    if !(s0.kind is Undetermined) {
        assert(data.take(0) =~= Seq::<u8>::empty());
        assert(s0.all@ + Seq::<u8>::empty() =~= s0.all@);
        lemma_decode_prefix(s0.all@, data);
    }
    if r is Ok {
        lemma_set_done(sc, false);
    }
}

/// What `consume` guarantees, from `s0`/`e0` to `s1`/`e1`, having fed `seg`.
spec fn consumed(
    s0: UniStream,
    s1: UniStream,
    seg: Seq<u8>,
    e0: Seq<UniEvent>,
    e1: Seq<UniEvent>,
    fin: bool,
    r: Result<(), u64>,
) -> bool {
    &&& s1.all@ == s0.all@ + seg
    &&& s1.seen0@ == s0.seen0@
    &&& s1.kind == s0.kind
    &&& s1.done == s0.done
    &&& s1.buf.wf()
    &&& e1.len() >= e0.len()
    &&& e1.take(e0.len() as int) == e0
    &&& s1.emitted@ == s0.emitted@ + views(e1.skip(e0.len() as int))
    &&& rfc_uni_stream(s1.all@, fin, s1.seen0@) == (s1.emitted@, err_of(r))
    &&& r is Ok ==> !fin && wf_live(s1) && held(s1).len() < UNI_BUF_CAP
    &&& ev_fs(e1.skip(e0.len() as int))
}

/// The control stream's token state, by mode. Between frames (no SETTINGS payload under way) the token queue holds an
/// incomplete header, or the incomplete frame of a GOAWAY or MAX_PUSH_ID whose header passed its checks (the other
/// types leave the queue at their header: SETTINGS into payload mode, the rest into `skip`), and a SETTINGS pair
/// machine that has not been started is fresh. In payload mode the queue holds exactly the SETTINGS header, and
/// `sets` has folded the `pay` bytes that arrived.
spec fn ctl_rep(s: UniStream) -> bool {
    if s.rem == 0 {
        &&& s.buf@.len() < UNI_TOK_CAP
        &&& !s.ctrl.settings ==> s.sets@ == set_init() && s.sets.used() == 0
        &&& match rfc_frame_header(s.buf@) {
            Some((_, ty, _)) => ty == FRAME_GOAWAY || ty == FRAME_MAX_PUSH_ID,
            None => true,
        }
    } else {
        &&& s.skip == 0
        &&& !s.ctrl.settings
        &&& match rfc_frame_header(s.buf@) {
            Some((h, ty, len)) => h == s.buf@.len() && ty == FRAME_SETTINGS && len == s.pay@.len() + s.rem
                && len <= MAX_SETTINGS_FRAME && rfc_control_header_error(s.ctrl, ty, len) is None,
            None => false,
        }
        &&& s.sets@ == set_run(set_init(), s.pay@)
        &&& s.sets.used() == s.pay@.len()
    }
}

/// The part of `wf` that holds while the stream takes data: a control stream holds at most one incomplete frame
/// (`held`: its header in the token queue, and a SETTINGS payload folded as it arrived), a QPACK stream at most one
/// incomplete instruction.
spec fn wf_live(s: UniStream) -> bool {
    &&& s.buf.wf()
    &&& s.buf.cap() == UNI_TOK_CAP
    &&& s.sets.wf()
    &&& s.sets.used() <= MAX_SETTINGS_FRAME
    &&& match s.kind {
        UniKind::Undetermined => {
            &&& s.all@ == s.buf@
            &&& s.buf@.len() < 8
            &&& s.emitted@.len() == 0
            &&& s.ctrl == ctrl_init()
            &&& s.skip == 0
            &&& s.rem == 0
            &&& s.sets@ == set_init()
            &&& s.sets.used() == 0
        },
        UniKind::Ignored => {
            &&& s.buf@.len() == 0
            &&& s.rem == 0
            &&& split_ok(s.all@, s.seen0@, s.emitted@, s.kind, s.ctrl, s.skip, s.buf@)
        },
        UniKind::Control => ready(s) && one_frame(held(s)) && ctl_rep(s),
        _ => ready(s) && s.buf@.len() <= 1 + PREFIX_INT_MAX_CONT && s.rem == 0,
    }
}

spec fn live_s(s: UniStream) -> bool {
    &&& s.buf.wf()
    &&& s.buf.cap() == UNI_TOK_CAP
    &&& live(s.all@, s.seen0@, s.emitted@, s.kind, s.ctrl, s.skip, held(s))
}

/// Live, under the cap, and nothing left in `held` to consume.
spec fn ready(s: UniStream) -> bool {
    &&& live_s(s)
    &&& held(s).len() < UNI_BUF_CAP
    &&& settled(s.kind, s.ctrl, s.skip, held(s))
}

spec fn same_id(s0: UniStream, s1: UniStream) -> bool {
    &&& s1.seen0@ == s0.seen0@
    &&& s1.kind == s0.kind
    &&& s1.done == s0.done
}

/// `e1` extends `e0`, and `s1` records exactly the added events.
spec fn grew(s0: UniStream, s1: UniStream, e0: Seq<UniEvent>, e1: Seq<UniEvent>) -> bool {
    &&& e1.len() >= e0.len()
    &&& e1.take(e0.len() as int) == e0
    &&& s1.emitted@ == s0.emitted@ + views(e1.skip(e0.len() as int))
}

/// Every extension of what `s` received ends in error `e` after `s`'s events.
spec fn dead_with(s: UniStream, e: u64) -> bool {
    forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_uni_stream(s.all@ + t, f, s.seen0@) == (s.emitted@, Some(e))
}

proof fn lemma_settled_empty(st: CtrlState, skip: u64)
    ensures
        settled(UniKind::Control, st, skip, Seq::empty()),
{
    assert forall|f: bool| #[trigger]
        tail_of(UniKind::Control, st, skip, Seq::empty(), f) == (
            Seq::<SpecUniEvent>::empty(),
            fin_err(f),
        ) by {
        lemma_skipping_zero(st, Seq::empty(), f);
        lemma_frame_header_bounds(Seq::<u8>::empty());
    }
}

/// Consuming what `control_frames` reports moves `split_ok` past those frames.
proof fn lemma_settle(
    all: Seq<u8>,
    seen0: SeenUni,
    e1: Seq<SpecUniEvent>,
    st1: CtrlState,
    b: Seq<u8>,
    mine: Seq<SpecUniEvent>,
    st2: CtrlState,
    s: u64,
    n: nat,
)
    requires
        split_ok(all, seen0, e1, UniKind::Control, st1, 0, b),
        n <= b.len(),
        forall|t: Seq<u8>, f: bool| #[trigger]
            rfc_control(b + t, st1, f) == prepend(mine, skipping(s, st2, b.skip(n as int) + t, f)),
    ensures
        split_ok(all, seen0, e1 + mine, UniKind::Control, st2, s, b.skip(n as int)),
{
    hide(rfc_uni_stream);
    hide(rfc_control);
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_uni_stream(all + t, f, seen0) == prepend(
            e1 + mine,
            tail_of(UniKind::Control, st2, s, b.skip(n as int) + t, f),
        ) by {
        assert(rfc_uni_stream(all + t, f, seen0) == prepend(
            e1,
            tail_of(UniKind::Control, st1, 0, b + t, f),
        ));
        lemma_skipping_zero(st1, b + t, f);
        let x = skipping(s, st2, b.skip(n as int) + t, f);
        assert(rfc_control(b + t, st1, f) == prepend(mine, x));
        assert(e1 + (mine + x.0) =~= (e1 + mine) + x.0);
    }
}

proof fn lemma_settle_err(
    all: Seq<u8>,
    seen0: SeenUni,
    e1: Seq<SpecUniEvent>,
    st1: CtrlState,
    b: Seq<u8>,
    mine: Seq<SpecUniEvent>,
    e: u64,
)
    requires
        split_ok(all, seen0, e1, UniKind::Control, st1, 0, b),
        forall|t: Seq<u8>, f: bool| #[trigger] rfc_control(b + t, st1, f) == (mine, Some(e)),
    ensures
        forall|t: Seq<u8>, f: bool| #[trigger]
            rfc_uni_stream(all + t, f, seen0) == (e1 + mine, Some(e)),
{
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_uni_stream(all + t, f, seen0) == (e1 + mine, Some(e)) by {
        assert(rfc_uni_stream(all + t, f, seen0) == prepend(
            e1,
            tail_of(UniKind::Control, st1, 0, b + t, f),
        ));
        lemma_skipping_zero(st1, b + t, f);
        assert(rfc_control(b + t, st1, f) == (mine, Some(e)));
    }
}

proof fn lemma_grew_refl(s: UniStream, e: Seq<UniEvent>)
    ensures
        grew(s, s, e, e),
{
    assert(e.take(e.len() as int) =~= e);
    assert(e.skip(e.len() as int) =~= Seq::<UniEvent>::empty());
    assert(views(Seq::<UniEvent>::empty()) =~= Seq::<SpecUniEvent>::empty());
    assert(s.emitted@ + Seq::<SpecUniEvent>::empty() =~= s.emitted@);
}

proof fn lemma_grew_trans(
    s0: UniStream,
    s1: UniStream,
    s2: UniStream,
    e0: Seq<UniEvent>,
    e1: Seq<UniEvent>,
    e2: Seq<UniEvent>,
)
    requires
        grew(s0, s1, e0, e1),
        grew(s1, s2, e1, e2),
    ensures
        grew(s0, s2, e0, e2),
{
    lemma_views_split(e1, e2, e0.len() as int);
    assert(s0.emitted@ + views(e1.skip(e0.len() as int)) + views(e2.skip(e1.len() as int))
        =~= s0.emitted@ + views(e2.skip(e0.len() as int)));
}

/// `wf_live` and the buffer bound do not read `done` (for callers that hide `ready`).
proof fn lemma_set_done(s: UniStream, d: bool)
    ensures
        wf_live(s) == wf_live(UniStream { done: d, ..s }),
{
}

/// A held frame or instruction gone: a live critical stream with nothing held is ready (split out for the rlimit).
proof fn lemma_live_empty(s: UniStream)
    requires
        live_s(s),
        s.buf@.len() == 0,
        s.kind is Control || s.kind is QpackEncoder || s.kind is QpackDecoder,
        s.rem == 0,
        s.sets.wf(),
        s.sets.used() <= MAX_SETTINGS_FRAME,
        s.sets@ == set_init(),
        s.sets.used() == 0,
    ensures
        wf_live(s),
{
    lemma_frame_header_bounds(s.buf@);
    assert(s.buf@ =~= Seq::<u8>::empty());
    assert(rfc_varint_decode(Seq::<u8>::empty()) is None);
    assert(rfc_frame_header(Seq::<u8>::empty()) is None);
    assert(held(s) == s.buf@);
    if s.kind is Control {
        lemma_settled_empty(s.ctrl, s.skip);
    } else {
        assert(rfc_encoder_stream(Seq::<u8>::empty()) == Ok::<nat, u64>(0));
        assert(rfc_decoder_stream(Seq::<u8>::empty()) == Ok::<nat, u64>(0));
    }
}



/// One `control_frame` over the held bytes, which hold at most one frame: what it consumed is all of them or none,
/// and `split_ok` moves past it (split out of `settle` for the rlimit).
proof fn lemma_settle_one(
    all: Seq<u8>,
    seen0: SeenUni,
    e1: Seq<SpecUniEvent>,
    st1: CtrlState,
    b: Seq<u8>,
    mine: Seq<SpecUniEvent>,
    st2: CtrlState,
    k: nat,
    s: u64,
)
    requires
        split_ok(all, seen0, e1, UniKind::Control, st1, 0, b),
        at_most_one(b),
        k <= b.len(),
        k == 0 ==> {
            &&& s == 0
            &&& mine == Seq::<SpecUniEvent>::empty()
            &&& st2 == st1
            &&& one_frame(b)
            &&& b.len() < UNI_BUF_CAP
            &&& forall|f: bool| #[trigger] rfc_control(b, st1, f) == (Seq::<SpecUniEvent>::empty(), fin_err(f))
        },
        k > 0 && s == 0 ==> ctrl_split(b, st1, mine, b.skip(k as int), st2),
        k > 0 && s == 0 ==> (rfc_frame_header(b) matches Some((h, _, len)) && k == h + len),
        s > 0 ==> {
            &&& k == b.len()
            &&& mine == Seq::<SpecUniEvent>::empty()
            &&& st2 == st1
            &&& forall|t: Seq<u8>, f: bool| #[trigger] rfc_control(b + t, st1, f) == skipping(s, st1, t, f)
        },
    ensures
        k > 0 ==> k == b.len(),
        split_ok(all, seen0, e1 + mine, UniKind::Control, st2, s, b.skip(k as int)),
        settled(UniKind::Control, st2, s, b.skip(k as int)),
        one_frame(b.skip(k as int)),
        b.skip(k as int).len() < UNI_BUF_CAP,
        s > 0 ==> b.skip(k as int).len() == 0,
{
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_control(b + t, st1, f) == prepend(mine, skipping(s, st2, b.skip(k as int) + t, f)) by {
        if k == 0 {
            assert(b.skip(0) =~= b);
            lemma_skipping_zero(st1, b + t, f);
            let x = rfc_control(b + t, st1, f);
            assert(Seq::<SpecUniEvent>::empty() + x.0 =~= x.0);
        } else if s == 0 {
            lemma_skipping_zero(st2, b.skip(k as int) + t, f);
        } else {
            assert(b.skip(k as int) + t =~= t);
            let x = skipping(s, st1, t, f);
            assert(Seq::<SpecUniEvent>::empty() + x.0 =~= x.0);
        }
    }
    lemma_settle(all, seen0, e1, st1, b, mine, st2, s, k);
    if k == 0 {
        assert(b.skip(0) =~= b);
        assert forall|f: bool| #[trigger]
            tail_of(UniKind::Control, st2, s, b.skip(k as int), f) == (Seq::<SpecUniEvent>::empty(), fin_err(f)) by {
            lemma_skipping_zero(st2, b, f);
        }
    } else {
        assert(b.skip(k as int) =~= Seq::<u8>::empty());
        lemma_settled_empty(st2, s);
        lemma_frame_header_bounds(Seq::<u8>::empty());
    }
}


/// A QPACK scan of the held bytes `b` that consumed `n`: `split_ok` moves past the complete instructions, and at most
/// one incomplete one (11 bytes) stays held.
proof fn lemma_qpack_keep(
    all: Seq<u8>,
    seen0: SeenUni,
    em: Seq<SpecUniEvent>,
    k: UniKind,
    st: CtrlState,
    b: Seq<u8>,
    n: nat,
)
    requires
        split_ok(all, seen0, em, k, st, 0, b),
        k is QpackEncoder || k is QpackDecoder,
        k is QpackEncoder ==> rfc_encoder_stream(b) == Ok::<nat, u64>(n),
        k is QpackDecoder ==> rfc_decoder_stream(b) == Ok::<nat, u64>(n),
    ensures
        n <= b.len(),
        b.len() - n <= 1 + PREFIX_INT_MAX_CONT,
        split_ok(all, seen0, em, k, st, 0, b.skip(n as int)),
        settled(k, st, 0, b.skip(n as int)),
{
    lemma_qpack_split(k, st, b, n);
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_uni_stream(all + t, f, seen0) == prepend(em, tail_of(k, st, 0, b.skip(n as int) + t, f)) by {
        assert(rfc_uni_stream(all + t, f, seen0) == prepend(em, tail_of(k, st, 0, b + t, f)));
    }
}

/// A QPACK scan of the held bytes `b` that failed: the stream fails with that error whatever follows (split out of
/// `consume_qpack` for the rlimit).
proof fn lemma_qpack_dead(
    all: Seq<u8>,
    seen0: SeenUni,
    em: Seq<SpecUniEvent>,
    k: UniKind,
    st: CtrlState,
    b: Seq<u8>,
    e: u64,
    t: Seq<u8>,
)
    requires
        split_ok(all, seen0, em, k, st, 0, b),
        k is QpackEncoder || k is QpackDecoder,
        k is QpackEncoder ==> rfc_encoder_stream(b) == Err::<nat, u64>(e),
        k is QpackDecoder ==> rfc_decoder_stream(b) == Err::<nat, u64>(e),
    ensures
        forall|f: bool| #[trigger] rfc_uni_stream(all + t, f, seen0) == (em, Some(e)),
{
    if k is QpackEncoder {
        lemma_encoder_stream_err(b, t);
    } else {
        lemma_decoder_stream_err(b, t);
    }
    assert forall|f: bool| #[trigger] rfc_uni_stream(all + t, f, seen0) == (em, Some(e)) by {
        assert(rfc_uni_stream(all + t, f, seen0) == prepend(em, tail_of(k, st, 0, b + t, f)));
        assert(em + Seq::<SpecUniEvent>::empty() =~= em);
    }
}

/// A ready stream's bytes so far: its events, and the error a FIN gives.
proof fn lemma_qpack_end(s: UniStream, fin: bool)
    requires
        ready(s),
    ensures
        rfc_uni_stream(s.all@, fin, s.seen0@) == (s.emitted@, fin_err(fin)),
{
    assert(s.all@ + Seq::<u8>::empty() =~= s.all@);
    assert(held(s) + Seq::<u8>::empty() =~= held(s));
    assert(rfc_uni_stream(s.all@ + Seq::empty(), fin, s.seen0@) == prepend(
        s.emitted@,
        tail_of(s.kind, s.ctrl, s.skip, held(s) + Seq::empty(), fin),
    ));
    assert(s.emitted@ + Seq::<SpecUniEvent>::empty() =~= s.emitted@);
}

// =============================================================================
// The budget forms (FD-7): each fn above that returns a `Ghost<nat>` cost, with its cost taken from the budget. A
// spend is the int `old(bud).n() - final(bud).n()`; the lemmas that take a nat cost are called with the spend
// clamped at 0 (their cost preconditions are upper bounds), and `fed` and `determined` are stated at cost 0 beside
// the spend's own bound.
// =============================================================================



/// A spend clamped at 0, for the lemmas that take a nat cost.
spec fn clamp(w: int) -> nat {
    if w > 0 {
        w as nat
    } else {
        0
    }
}

proof fn lemma_determined_free(s0: UniStream, s1: UniStream, data: Seq<u8>, seen0: SeenUni, seen1: SeenUni, r: Result<Option<usize>, u64>, w: nat)
    requires
        determined(s0, s1, data, seen0, seen1, r, w),
    ensures
        determined(s0, s1, data, seen0, seen1, r, 0),
{
}

proof fn lemma_fed_free(
    s0: UniStream,
    s1: UniStream,
    data: Seq<u8>,
    fin: bool,
    seen0: SeenUni,
    seen1: SeenUni,
    e0: CapVec<UniEvent>,
    e1: CapVec<UniEvent>,
    r: Result<(), u64>,
    w: nat,
)
    requires
        fed(s0, s1, data, fin, seen0, seen1, e0, e1, r, w),
    ensures
        fed(s0, s1, data, fin, seen0, seen1, e0, e1, r, 0),
{
}






// =============================================================================
// The control stream on a token (9b5 P8, P11): frames folded as their bytes arrive
// =============================================================================

/// The SETTINGS pair machine's potential in a stream: the first byte of a pair pays half of its completion.
spec fn pot(s: UniStream) -> nat {
    if s.rem > 0 {
        sets_pot(s.sets@)
    } else {
        0
    }
}

/// One control byte `c` consumed, from `s0` to `s1`, the events `e0` to `e1` (at most one more), and `r`: a live stream
/// with the byte in `all`, whose held bytes grew by it or, when a frame completed, are none (an event only for a frame
/// of at least 2 bytes), or an error that every extension repeats.
spec fn byte_ok(s0: UniStream, s1: UniStream, c: u8, e0: Seq<UniEvent>, e1: Seq<UniEvent>, r: Result<(), u64>) -> bool {
    &&& same_id(s0, s1)
    &&& s1.all@ == s0.all@.push(c)
    &&& s1.buf.wf()
    &&& grew(s0, s1, e0, e1)
    &&& ev_fs(e1.skip(e0.len() as int))
    &&& e1.len() <= e0.len() + 1
    &&& match r {
        Ok(_) => {
            &&& wf_live(s1)
            &&& s1.kind is Control
            &&& held(s1).len() == 0 || held(s1).len() == held(s0).len() + 1
            &&& e1.len() > e0.len() ==> held(s1).len() == 0 && held(s0).len() >= 1
        },
        Err(e) => dead_with(s1, e),
    }
}

/// A header that was incomplete before `c` and is complete after it ends exactly at `c`.
proof fn lemma_header_just_done(b: Seq<u8>, c: u8)
    requires
        rfc_frame_header(b) is None,
        rfc_frame_header(b.push(c)) is Some,
    ensures
        rfc_frame_header(b.push(c)) matches Some((h, _, _)) && h == b.len() + 1,
{
    let b2 = b.push(c);
    lemma_frame_header_bounds(b2);
    let h = rfc_frame_header(b2).unwrap().0;
    if h <= b.len() {
        crate::request::lemma_header_cover(b2, b.len() as int);
        assert(b2.take(b.len() as int) =~= b);
    }
}

/// A frame header with an error: every extension of the stream fails with it.
proof fn lemma_hdr_err(
    all: Seq<u8>,
    seen0: SeenUni,
    em: Seq<SpecUniEvent>,
    st: CtrlState,
    b: Seq<u8>,
    h: nat,
    ty: u64,
    len: u64,
    e: u64,
)
    requires
        split_ok(all, seen0, em, UniKind::Control, st, 0, b),
        rfc_frame_header(b) == Some((h, ty, len)),
        rfc_control_header_error(st, ty, len) == Some(e),
    ensures
        forall|t: Seq<u8>, f: bool| #[trigger] rfc_uni_stream(all + t, f, seen0) == (em, Some(e)),
{
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_control(b + t, st, f) == (Seq::<SpecUniEvent>::empty(), Some(e)) by {
        lemma_control_frame(b, st, h, ty, len, t, f);
    }
    lemma_settle_err(all, seen0, em, st, b, Seq::empty(), e);
    assert forall|t: Seq<u8>, f: bool| #[trigger] rfc_uni_stream(all + t, f, seen0) == (em, Some(e)) by {
        assert(em + Seq::<SpecUniEvent>::empty() =~= em);
    }
}

/// A complete frame whose payload is an error `e`, or whose frame is one `rfc_control_frame` rejects.
proof fn lemma_frame_err(
    all: Seq<u8>,
    seen0: SeenUni,
    em: Seq<SpecUniEvent>,
    st: CtrlState,
    b: Seq<u8>,
    h: nat,
    ty: u64,
    len: u64,
    e: u64,
)
    requires
        split_ok(all, seen0, em, UniKind::Control, st, 0, b),
        rfc_frame_header(b) == Some((h, ty, len)),
        b.len() == h + len,
        rfc_control_header_error(st, ty, len) is None,
        match rfc_frame_payload(ty, b.subrange(h as int, (h + len) as int)) {
            Err(c) => c == e,
            Ok(fv) => rfc_control_frame(st, fv) == Err::<(Seq<SpecUniEvent>, CtrlState), u64>(e),
        },
    ensures
        forall|t: Seq<u8>, f: bool| #[trigger] rfc_uni_stream(all + t, f, seen0) == (em, Some(e)),
{
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_control(b + t, st, f) == (Seq::<SpecUniEvent>::empty(), Some(e)) by {
        lemma_control_frame(b, st, h, ty, len, t, f);
    }
    lemma_settle_err(all, seen0, em, st, b, Seq::empty(), e);
    assert forall|t: Seq<u8>, f: bool| #[trigger] rfc_uni_stream(all + t, f, seen0) == (em, Some(e)) by {
        assert(em + Seq::<SpecUniEvent>::empty() =~= em);
    }
}

/// A complete frame that earns `mine` and moves the control state to `st2`: nothing is held afterwards.
proof fn lemma_frame_done(
    all: Seq<u8>,
    seen0: SeenUni,
    em: Seq<SpecUniEvent>,
    st1: CtrlState,
    b: Seq<u8>,
    h: nat,
    ty: u64,
    len: u64,
    fv: SpecFrame,
    mine: Seq<SpecUniEvent>,
    st2: CtrlState,
)
    requires
        split_ok(all, seen0, em, UniKind::Control, st1, 0, b),
        rfc_frame_header(b) == Some((h, ty, len)),
        b.len() == h + len,
        rfc_control_header_error(st1, ty, len) is None,
        rfc_frame_payload(ty, b.subrange(h as int, (h + len) as int)) == Ok::<SpecFrame, u64>(fv),
        rfc_control_frame(st1, fv) == Ok::<(Seq<SpecUniEvent>, CtrlState), u64>((mine, st2)),
    ensures
        split_ok(all, seen0, em + mine, UniKind::Control, st2, 0, Seq::empty()),
        settled(UniKind::Control, st2, 0, Seq::empty()),
{
    lemma_frame_header_bounds(b);
    assert(b.skip(b.len() as int) =~= Seq::<u8>::empty());
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_control(b + t, st1, f) == prepend(mine, rfc_control(b.skip(b.len() as int) + t, st2, f)) by {
        lemma_control_frame(b, st1, h, ty, len, t, f);
    }
    lemma_settle_one(all, seen0, em, st1, b, mine, st2, b.len(), 0);
    assert(b.skip(b.len() as int) =~= Seq::<u8>::empty());
}

/// The SETTINGS payload folded to `ss` after all of `pay`, which fills the frame `b` (header `h`): an error, or the one
/// event and `settings` set.
proof fn lemma_settings_end(
    all: Seq<u8>,
    seen0: SeenUni,
    em: Seq<SpecUniEvent>,
    st: CtrlState,
    hdr: Seq<u8>,
    pay: Seq<u8>,
    h: nat,
    len: u64,
)
    requires
        split_ok(all, seen0, em, UniKind::Control, st, 0, hdr + pay),
        rfc_frame_header(hdr) == Some((h, FRAME_SETTINGS, len)),
        h == hdr.len(),
        pay.len() == len,
        rfc_control_header_error(st, FRAME_SETTINGS, len) is None,
    ensures
        ({
            let ss = set_run(set_init(), pay);
            match set_result(ss) {
                Err(e) => forall|t: Seq<u8>, f: bool| #[trigger] rfc_uni_stream(all + t, f, seen0) == (em, Some(e)),
                Ok(_) => {
                    let st2 = CtrlState { settings: true, max_push_id: st.max_push_id, goaway: st.goaway };
                    &&& split_ok(all, seen0, em + seq![SpecUniEvent::PeerSettings(ss.ps)], UniKind::Control, st2, 0, Seq::empty())
                    &&& settled(UniKind::Control, st2, 0, Seq::empty())
                    &&& ss.fold == crate::conn::pairs_fs(ss.ps, None)
                },
            }
        }),
{
    let b = hdr + pay;
    lemma_frame_header_prefix(hdr, pay);
    assert(rfc_frame_header(b) == Some((h, FRAME_SETTINGS, len)));
    assert(b.subrange(h as int, (h + len) as int) =~= pay);
    theorem_settings(pay);
    let ss = set_run(set_init(), pay);
    lemma_set_inv(pay);
    match set_result(ss) {
        Err(e) => {
            lemma_frame_err(all, seen0, em, st, b, h, FRAME_SETTINGS, len, e);
        },
        Ok(fv) => {
            let st2 = CtrlState { settings: true, max_push_id: st.max_push_id, goaway: st.goaway };
            assert(rfc_frame_payload(FRAME_SETTINGS, pay) == Ok::<SpecFrame, u64>(SpecFrame::Settings(ss.ps)));
            assert(rfc_control_frame(st, SpecFrame::Settings(ss.ps)) == Ok::<(Seq<SpecUniEvent>, CtrlState), u64>(
                (seq![SpecUniEvent::PeerSettings(ss.ps)], st2),
            ));
            lemma_frame_done(
                all,
                seen0,
                em,
                st,
                b,
                h,
                FRAME_SETTINGS,
                len,
                SpecFrame::Settings(ss.ps),
                seq![SpecUniEvent::PeerSettings(ss.ps)],
                st2,
            );
            assert(rfc_settings_pairs(pay) == Some(ss.ps));
        },
    }
}

/// What `wf_live` gives a control stream between frames.
proof fn lemma_wf_ctl(s: UniStream)
    requires
        wf_live(s),
        s.kind is Control,
        s.rem == 0,
    ensures
        s.buf.wf(),
        s.buf.cap() == UNI_TOK_CAP,
        s.sets.wf(),
        s.sets.used() <= MAX_SETTINGS_FRAME,
        ready(s),
        live_s(s),
        one_frame(s.buf@),
        held(s) == s.buf@,
        s.buf@.len() < UNI_TOK_CAP,
        !s.ctrl.settings ==> s.sets@ == set_init() && s.sets.used() == 0,
        rfc_frame_header(s.buf@) matches Some((_, ty, _)) ==> ty == FRAME_GOAWAY || ty == FRAME_MAX_PUSH_ID,
        split_ok(s.all@, s.seen0@, s.emitted@, s.kind, s.ctrl, s.skip, s.buf@),
        s.skip > 0 ==> s.buf@.len() == 0,
{
    reveal(wf_live);
    reveal(ready);
    reveal(live_s);
    reveal(live);
}

/// A byte that leaves the control stream still waiting: an incomplete header, or the incomplete frame of a GOAWAY or
/// MAX_PUSH_ID.
proof fn lemma_ctl_wait(s0: UniStream, s1: UniStream, c: u8, e: Seq<UniEvent>)
    requires
        wf_live(s0),
        s0.kind is Control,
        s0.rem == 0,
        s0.skip == 0,
        s1.kind == s0.kind,
        s1.seen0 == s0.seen0,
        s1.done == s0.done,
        s1.ctrl == s0.ctrl,
        s1.skip == 0,
        s1.rem == 0,
        s1.sets == s0.sets,
        s1.emitted == s0.emitted,
        s1.all@ == s0.all@.push(c),
        s1.buf@ == s0.buf@.push(c),
        s1.buf.wf(),
        s1.buf.cap() == UNI_TOK_CAP,
        rfc_frame_header(s1.buf@) matches Some((h, ty, len)) ==> (ty == FRAME_GOAWAY || ty == FRAME_MAX_PUSH_ID)
            && rfc_control_header_error(s1.ctrl, ty, len) is None && s1.buf@.len() < h + len,
        s1.buf@.len() < UNI_TOK_CAP,
    ensures
        byte_ok(s0, s1, c, e, e, Ok(())),
        pot(s1) == 0,
{
    lemma_wf_ctl(s0);
    let b2 = s1.buf@;
    lemma_split_append(s0.all@, s0.seen0@, s0.emitted@, s0.kind, s0.ctrl, 0, s0.buf@, seq![c]);
    assert(s0.all@ + seq![c] =~= s1.all@);
    assert(s0.buf@ + seq![c] =~= b2);
    lemma_frame_header_bounds(b2);
    lemma_control_incomplete(b2, s1.ctrl);
    assert(held(s1) == b2);
    assert forall|f: bool| #[trigger] tail_of(s1.kind, s1.ctrl, s1.skip, b2, f) == (Seq::<SpecUniEvent>::empty(), fin_err(f)) by {
        lemma_skipping_zero(s1.ctrl, b2, f);
    }
    assert(settled(s1.kind, s1.ctrl, s1.skip, b2));
    if let Some((h, ty, len)) = rfc_frame_header(b2) {
        assert(h + len <= 24);
    }
    assert(one_frame(b2));
    assert(live_s(s1)) by {
        reveal(live_s);
        reveal(live);
    }
    assert(ready(s1)) by {
        reveal(ready);
    }
    assert(wf_live(s1)) by {
        reveal(wf_live);
    }
    assert(grew(s0, s1, e, e)) by {
        lemma_grew_refl(s0, e);
        assert(s1.emitted@ == s0.emitted@);
    }
    assert(e.skip(e.len() as int) =~= Seq::<UniEvent>::empty());
}

/// The header of a SETTINGS frame with a payload: the machine goes into payload mode, the header held in the queue.
proof fn lemma_ctl_settings_start(s0: UniStream, s1: UniStream, c: u8, e: Seq<UniEvent>, h: nat, len: u64)
    requires
        wf_live(s0),
        s0.kind is Control,
        s0.rem == 0,
        s0.skip == 0,
        s1.kind == s0.kind,
        s1.seen0 == s0.seen0,
        s1.done == s0.done,
        s1.ctrl == s0.ctrl,
        s1.skip == 0,
        s1.rem == len,
        s1.pay@ == Seq::<u8>::empty(),
        s1.sets == s0.sets,
        s1.emitted == s0.emitted,
        s1.all@ == s0.all@.push(c),
        s1.buf@ == s0.buf@.push(c),
        s1.buf.wf(),
        s1.buf.cap() == UNI_TOK_CAP,
        rfc_frame_header(s1.buf@) == Some((h, FRAME_SETTINGS, len)),
        h == s1.buf@.len(),
        len > 0,
        rfc_control_header_error(s1.ctrl, FRAME_SETTINGS, len) is None,
    ensures
        byte_ok(s0, s1, c, e, e, Ok(())),
        pot(s1) == 0,
{
    lemma_wf_ctl(s0);
    let b2 = s1.buf@;
    lemma_split_append(s0.all@, s0.seen0@, s0.emitted@, s0.kind, s0.ctrl, 0, s0.buf@, seq![c]);
    assert(s0.all@ + seq![c] =~= s1.all@);
    assert(s0.buf@ + seq![c] =~= b2);
    lemma_frame_header_bounds(b2);
    lemma_control_incomplete(b2, s1.ctrl);
    assert(held(s1) == b2 + s1.pay@);
    assert(b2 + s1.pay@ =~= b2);
    assert(len <= MAX_SETTINGS_FRAME);
    assert forall|f: bool| #[trigger] tail_of(s1.kind, s1.ctrl, s1.skip, b2, f) == (Seq::<SpecUniEvent>::empty(), fin_err(f)) by {
        lemma_skipping_zero(s1.ctrl, b2, f);
    }
    assert(one_frame(b2));
    assert(!s1.ctrl.settings);
    assert(set_run(set_init(), Seq::<u8>::empty()) == set_init());
    assert(live_s(s1)) by {
        reveal(live_s);
        reveal(live);
    }
    assert(ready(s1)) by {
        reveal(ready);
    }
    assert(wf_live(s1)) by {
        reveal(wf_live);
    }
    assert(grew(s0, s1, e, e)) by {
        lemma_grew_refl(s0, e);
    }
    assert(e.skip(e.len() as int) =~= Seq::<UniEvent>::empty());
}

/// A frame of an unknown type: its header is consumed and its payload is skipped as it arrives.
proof fn lemma_ctl_unknown(s0: UniStream, s1: UniStream, c: u8, e: Seq<UniEvent>, h: nat, ty: u64, len: u64)
    requires
        wf_live(s0),
        s0.kind is Control,
        s0.rem == 0,
        s0.skip == 0,
        s1.kind == s0.kind,
        s1.seen0 == s0.seen0,
        s1.done == s0.done,
        s1.ctrl == s0.ctrl,
        s1.skip == len,
        s1.rem == 0,
        s1.sets == s0.sets,
        s1.emitted == s0.emitted,
        s1.all@ == s0.all@.push(c),
        s1.buf@ == Seq::<u8>::empty(),
        s1.buf.wf(),
        s1.buf.cap() == UNI_TOK_CAP,
        rfc_frame_header(s0.buf@.push(c)) == Some((h, ty, len)),
        h == s0.buf@.len() + 1,
        !is_buffered_control_frame(ty),
        rfc_control_header_error(s0.ctrl, ty, len) is None,
    ensures
        byte_ok(s0, s1, c, e, e, Ok(())),
        pot(s1) == 0,
{
    lemma_wf_ctl(s0);
    let b2 = s0.buf@.push(c);
    lemma_split_append(s0.all@, s0.seen0@, s0.emitted@, s0.kind, s0.ctrl, 0, s0.buf@, seq![c]);
    assert(s0.all@ + seq![c] =~= s1.all@);
    assert(s0.buf@ + seq![c] =~= b2);
    lemma_frame_header_bounds(b2);
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_control(b2 + t, s0.ctrl, f) == prepend(
            Seq::<SpecUniEvent>::empty(),
            skipping(len, s0.ctrl, b2.skip(b2.len() as int) + t, f),
        ) by {
        lemma_unknown_frame(b2, s0.ctrl, h, ty, len, t, f);
        assert(b2.skip(h as int) =~= Seq::<u8>::empty());
        assert(b2.skip(b2.len() as int) =~= Seq::<u8>::empty());
        let x = skipping(len, s0.ctrl, t, f);
        assert(Seq::<SpecUniEvent>::empty() + x.0 =~= x.0);
    }
    lemma_settle(s1.all@, s0.seen0@, s0.emitted@, s0.ctrl, b2, Seq::empty(), s0.ctrl, len, b2.len());
    lemma_settled_empty(s0.ctrl, len);
    lemma_frame_header_bounds(Seq::<u8>::empty());
    assert(held(s1) == Seq::<u8>::empty());
    assert(s1.emitted@ + Seq::<SpecUniEvent>::empty() =~= s1.emitted@);
    assert(live_s(s1)) by {
        reveal(live_s);
        reveal(live);
    }
    assert(ready(s1)) by {
        reveal(ready);
    }
    assert(one_frame(Seq::<u8>::empty()));
    assert(wf_live(s1)) by {
        reveal(wf_live);
    }
    assert(grew(s0, s1, e, e)) by {
        lemma_grew_refl(s0, e);
    }
    assert(e.skip(e.len() as int) =~= Seq::<UniEvent>::empty());
}

/// A frame completes at byte `c` and earns one event: nothing is held afterwards, the control state is `st2` (`settings`
/// is set: only the frames that pass the header check after SETTINGS, or SETTINGS itself).
proof fn lemma_ctl_done(
    s0: UniStream,
    s1: UniStream,
    c: u8,
    e0: Seq<UniEvent>,
    e1: Seq<UniEvent>,
    mine: Seq<SpecUniEvent>,
    st2: CtrlState,
)
    requires
        wf_live(s0),
        s0.kind is Control,
        s1.kind == s0.kind,
        s1.seen0 == s0.seen0,
        s1.done == s0.done,
        s1.ctrl == st2,
        st2.settings,
        s1.skip == 0,
        s1.rem == 0,
        s1.sets.wf(),
        s1.sets.used() <= MAX_SETTINGS_FRAME,
        s1.emitted@ == s0.emitted@ + mine,
        s1.all@ == s0.all@.push(c),
        s1.buf@ == Seq::<u8>::empty(),
        s1.buf.wf(),
        s1.buf.cap() == UNI_TOK_CAP,
        held(s0).len() >= 1,
        split_ok(s1.all@, s0.seen0@, s0.emitted@ + mine, UniKind::Control, st2, 0, Seq::empty()),
        settled(UniKind::Control, st2, 0, Seq::empty()),
        mine.len() == 1,
        e1.len() == e0.len() + 1,
        e1.take(e0.len() as int) == e0,
        views(e1.skip(e0.len() as int)) == mine,
        ev_fs(e1.skip(e0.len() as int)),
    ensures
        byte_ok(s0, s1, c, e0, e1, Ok(())),
{
    lemma_frame_header_bounds(Seq::<u8>::empty());
    assert(held(s1) == Seq::<u8>::empty());
    assert(live_s(s1)) by {
        reveal(live_s);
        reveal(live);
    }
    assert(ready(s1)) by {
        reveal(ready);
    }
    assert(one_frame(Seq::<u8>::empty()));
    assert(wf_live(s1)) by {
        reveal(wf_live);
    }
    assert(grew(s0, s1, e0, e1));
}

/// A byte that ends the stream in error `e` with the events it had: every extension of what it has received repeats it.
proof fn lemma_byte_err(s0: UniStream, s1: UniStream, c: u8, e0: Seq<UniEvent>, e: u64)
    requires
        same_id(s0, s1),
        s1.emitted@ == s0.emitted@,
        s1.all@ == s0.all@.push(c),
        s1.buf.wf(),
        dead_with(s1, e),
    ensures
        byte_ok(s0, s1, c, e0, e0, Err(e)),
{
    lemma_grew_refl(s0, e0);
    assert(s1.emitted@ == s0.emitted@);
    assert(e0.skip(e0.len() as int) =~= Seq::<UniEvent>::empty());
}

/// A SETTINGS payload byte that leaves the frame open: the byte is folded and joins `pay`.
proof fn lemma_set_cont(s0: UniStream, s1: UniStream, c: u8, e: Seq<UniEvent>)
    requires
        wf_live(s0),
        s0.kind is Control,
        s0.rem > 1,
        s1.kind == s0.kind,
        s1.seen0 == s0.seen0,
        s1.done == s0.done,
        s1.ctrl == s0.ctrl,
        s1.skip == 0,
        s1.rem == s0.rem - 1,
        s1.pay@ == s0.pay@.push(c),
        s1.sets@ == set_step(s0.sets@, c),
        s1.sets.wf(),
        s1.sets.used() == s0.sets.used() + 1,
        s1.emitted == s0.emitted,
        s1.all@ == s0.all@.push(c),
        s1.buf == s0.buf,
    ensures
        byte_ok(s0, s1, c, e, e, Ok(())),
{
    reveal(wf_live);
    reveal(ready);
    reveal(live_s);
    reveal(live);
    let h0 = s0.buf@ + s0.pay@;
    let h1 = s0.buf@ + s1.pay@;
    assert(s1.pay@ =~= s0.pay@ + seq![c]);
    assert(h1 =~= h0 + seq![c]);
    assert(held(s1) == h1);
    lemma_split_append(s0.all@, s0.seen0@, s0.emitted@, s0.kind, s0.ctrl, 0, h0, seq![c]);
    assert(s0.all@ + seq![c] =~= s1.all@);
    let (h, ty, len) = rfc_frame_header(s0.buf@).unwrap();
    lemma_frame_header_prefix(s0.buf@, s1.pay@);
    lemma_frame_header_bounds(s0.buf@);
    lemma_set_used(s0);
    assert(rfc_frame_header(h1) == Some((h, ty, len)));
    assert(h1.len() < h + len);
    lemma_control_incomplete(h1, s1.ctrl);
    assert forall|f: bool| #[trigger] tail_of(s1.kind, s1.ctrl, s1.skip, h1, f) == (Seq::<SpecUniEvent>::empty(), fin_err(f)) by {
        lemma_skipping_zero(s1.ctrl, h1, f);
    }
    assert(s1.sets@ == set_run(set_init(), s1.pay@)) by {
        assert(s1.pay@.drop_last() =~= s0.pay@);
        assert(s1.pay@.last() == c);
    }
    assert(s1.sets.used() <= MAX_SETTINGS_FRAME);
    assert(live(s1.all@, s1.seen0@, s1.emitted@, s1.kind, s1.ctrl, s1.skip, h1));
    assert(live_s(s1));
    assert(settled(s1.kind, s1.ctrl, s1.skip, h1));
    assert(ready(s1));
    assert(one_frame(h1));
    assert(ctl_rep(s1));
    assert(wf_live(s1));
    assert(held(s1).len() == held(s0).len() + 1);
    assert(grew(s0, s1, e, e)) by {
        lemma_grew_refl(s0, e);
    }
    assert(e.skip(e.len() as int) =~= Seq::<UniEvent>::empty());
}

/// `ev_fs` over a call's events is that of its parts.
proof fn lemma_ev_fs_trans(e0: Seq<UniEvent>, e1: Seq<UniEvent>, e2: Seq<UniEvent>)
    requires
        e0.len() <= e1.len() <= e2.len(),
        e2.take(e1.len() as int) == e1,
        ev_fs(e1.skip(e0.len() as int)),
        ev_fs(e2.skip(e1.len() as int)),
    ensures
        ev_fs(e2.skip(e0.len() as int)),
{
    assert forall|i: int|
        0 <= i < e2.skip(e0.len() as int).len() implies ((#[trigger] e2.skip(e0.len() as int)[i]) matches UniEvent::PeerSettings {
        fs,
        pairs,
    } ==> fs == crate::conn::pairs_fs(pairs@, None)) by {
        let k = e0.len() + i;
        if k < e1.len() {
            assert(e2[k] == e1[k]) by {
                assert(e2.take(e1.len() as int)[k] == e2[k]);
            }
            assert(e1.skip(e0.len() as int)[i] == e1[k]);
        } else {
            assert(e2.skip(e1.len() as int)[k - e1.len()] == e2[k]);
        }
    }
}

impl UniStream {
    /// `on_data` on the Budget API: feeds the next `data` (`fin`: the stream ends after it). `Err(code)` is a connection
    /// error. Afterwards the cumulative events and error are exactly `rfc_uni_stream` of every
    /// byte received, so they don't depend on how the bytes were chunked. A call returns at most `data.len() / 2 + 1`
    /// events (a frame is at least 2 bytes) and costs at most `c_uni() * (d + 1) + c_uni_k()`, whatever the stream holds:
    /// no held bytes are re-read (9b5 P11).
    #[verifier::spinoff_prover]
    pub fn on_data_b(
        &mut self,
        data: &[u8],
        fin: bool,
        seen: &mut SeenUni,
        events: &mut CapVec<UniEvent>,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (r: Result<(), u64>)
        requires
            old(bud).n() >= c_uni() * (data@.len() + 1) + c_uni_k(),
            old(self).wf(),
            !old(self).done(),
            old(events).wf(),
            old(events)@.len() + data@.len() / 2 + 1 <= old(events).cap(),
        ensures
            fed(*old(self), *final(self), data@, fin, *old(seen), *final(seen), *old(events), *final(events), r, 0),
            old(bud).n() - final(bud).n() <= c_uni() * (data@.len() + 1) + c_uni_k(),
    {
        hide(fed);
        hide(rfc_uni_stream);
        hide(tail_of);
        hide(ready);
        hide(live_s);
        hide(split_ok);
        hide(one_frame);
        hide(rfc_varint_decode);
        hide(kind_of_bytes);
        hide(consumed);
        hide(wf_live);
        let ghost bs0 = bud.n();
        let ghost s0 = *self;
        let ghost seen0 = *seen;
        let ghost e0 = *events;
        proof {
            lemma_wf_unfold(s0);
        }
        if let UniKind::Ignored = self.kind {
            self.all = Ghost(s0.all@ + data@);
            self.done = fin;
            proof {
                lemma_fed_ignored(s0, *self, data@, fin, seen0, e0);
            }
            tick(Tracked(bud), 1);
            proof {
                lemma_fed_free(s0, *self, data@, fin, seen0, seen0, e0, *events, Ok(()), 1);
            }
            return Ok(());
        }
        self.done = true;
        let mut i: usize = 0;
        let ghost mut wd: int = 0;
        if let UniKind::Undetermined = self.kind {
            proof {
                lemma_undetermined_done(s0, *self);
            }
            let ghost bd0 = bud.n();
            let dr = self.determine_b(data, seen, Tracked(bud));
            let ghost w: int = bd0 - bud.n();
            match dr {
                Err(e) => {
                    tick(Tracked(bud), 1);
                    proof {
                        lemma_fed_det_err(s0, *self, data@, fin, seen0, *seen, e0, e, clamp(w));
                        lemma_fed_free(s0, *self, data@, fin, seen0, *seen, e0, *events, Err(e), (clamp(w) + 1) as nat);
                    }
                    return Err(e);
                },
                Ok(None) => {
                    let ghost s1 = *self;
                    self.done = fin;
                    tick(Tracked(bud), 1);
                    proof {
                        lemma_fed_det_none(s0, s1, *self, data@, fin, seen0, *seen, e0, clamp(w));
                        lemma_fed_free(s0, *self, data@, fin, seen0, *seen, e0, *events, Ok(()), (clamp(w) + 1) as nat);
                    }
                    return Ok(());
                },
                Ok(Some(k)) => {
                    proof {
                        wd = w;
                        reveal(determined);
                        lemma_undetermined_def(s0);
                        lemma_live_empty(*self);
                    }
                    i = k;
                },
            }
        } else {
            proof {
                lemma_set_done(s0, true);
            }
        }
        let ghost sm = *self;
        let ghost seen1 = *seen;
        let rest = slice_subrange(data, i, data.len());
        let ghost bc0 = bud.n();
        let r = self.consume_b(rest, fin, events, Tracked(bud));
        let ghost wc: int = bc0 - bud.n();
        let ghost sc = *self;
        if r.is_ok() {
            self.done = false;
        }
        proof {
            lemma_fed_consume(s0, sm, sc, *self, data@, i as nat, rest@, fin, seen0, seen1, e0, *events, r, clamp(wd), clamp(wc));
            lemma_fed_free(s0, *self, data@, fin, seen0, seen1, e0, *events, r, (clamp(wd) + clamp(wc) + 1) as nat);
        }
        tick(Tracked(bud), 1);
        r
    }

    /// `determine` on the Budget API: reads the stream type from at most the 8 bytes a varint can take. `Ok(Some(i))`: a
    /// critical stream, with `data[i..]` still to feed and nothing held (bytes after the varint stay in `data`);
    /// `Ok(None)`: all of `data` is consumed (`determined`).
    #[verifier::spinoff_prover]
    fn determine_b(&mut self, data: &[u8], seen: &mut SeenUni, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<Option<usize>, u64>)
        requires
            old(bud).n() >= c_det(),
            old(self).kind is Undetermined,
            old(self).kind == kind_of_bytes(old(self).all@),
            wf_live(*old(self)),
        ensures
            determined(*old(self), *final(self), data@, *old(seen), *final(seen), r, 0),
            old(bud).n() - final(bud).n() <= c_det(),
    {
        hide(determined);
        hide(rfc_varint_decode);
        hide(live_s);
        hide(wf_live);
        hide(rfc_uni_stream);
        hide(kind_of_bytes);
        hide(seen_after);
        let ghost bs0 = bud.n();
        let ghost s0 = *self;
        let ghost seen0 = *seen;
        proof {
            lemma_undetermined_def(s0);
        }
        self.seen0 = Ghost(*seen);
        let bl = self.buf.len();
        let room = 8 - bl;
        let i = if data.len() < room {
            data.len()
        } else {
            room
        };
        let head = slice_subrange(data, 0, i);
        let ghost bp0 = bud.n();
        let Ghost(wp0) = self.buf.push_slice_b(head, Tracked(bud));
        let ghost wp: int = bp0 - bud.n();
        proof {
        }
        let ghost b = self.buf@;
        // The varint parse's proved cost (at most c_varint(), 8), and 1 for this fn's own steps (the head slice, the
        // kind and `seen` checks).
        let ghost bv0 = bud.n();
        let pv = parse_varint_w_b(self.buf.as_slice(), Tracked(bud));
        let ghost cv: int = bv0 - bud.n();
        tick(Tracked(bud), 1);
        let (n, ty) = match pv {
            None => {
                self.all = Ghost(s0.all@ + data@);
                proof {
                    lemma_det_none(s0, *self, data@, i as nat, head@, seen0, clamp(wp + cv + 1));
                    lemma_determined_free(s0, *self, data@, seen0, *seen, Ok(None), clamp(wp + cv + 1));
                }
                return Ok(None);
            },
            Some(x) => x,
        };
        self.kind = kind_of(ty);
        if ty == STREAM_PUSH || (ty == STREAM_CONTROL && seen.control) || (ty
            == STREAM_QPACK_ENCODER && seen.encoder) || (ty == STREAM_QPACK_DECODER
            && seen.decoder) {
            self.all = Ghost(s0.all@ + data@);
            proof {
                lemma_det_err(s0, *self, data@, i as nat, head@, n as nat, ty, seen0, clamp(wp + cv + 1));
                lemma_determined_free(s0, *self, data@, seen0, *seen, Err(H3_STREAM_CREATION_ERROR), clamp(wp + cv + 1));
            }
            return Err(H3_STREAM_CREATION_ERROR);
        }
        seen.control = seen.control || ty == STREAM_CONTROL;
        seen.encoder = seen.encoder || ty == STREAM_QPACK_ENCODER;
        seen.decoder = seen.decoder || ty == STREAM_QPACK_DECODER;
        let ghost bd1 = bud.n();
        let Ghost(_wd0) = self.buf.drop_front_b(self.buf.len(), Tracked(bud));
        let ghost wd: int = bd1 - bud.n();
        if let UniKind::Ignored = self.kind {
            self.all = Ghost(s0.all@ + data@);
            proof {
                lemma_det_ignored(s0, *self, data@, i as nat, head@, b, n as nat, ty, seen0, *seen, clamp(wp + wd + cv + 1));
                lemma_determined_free(s0, *self, data@, seen0, *seen, Ok(None), clamp(wp + wd + cv + 1));
            }
            return Ok(None);
        }
        proof {
            lemma_det_decoded(s0, data@, i as nat, head@, b, n as nat, ty);
        }
        let k = n - bl;
        self.all = Ghost(s0.all@ + data@.take(k as int));
        proof {
            lemma_det_some(s0, *self, data@, i as nat, head@, b, n as nat, ty, seen0, *seen, clamp(wp + wd + cv + 1));
            lemma_determined_free(s0, *self, data@, seen0, *seen, Ok(Some(k)), clamp(wp + wd + cv + 1));
        }
        Ok(Some(k))
    }

    /// `consume` on the Budget API: feeds `seg` to a critical stream; then a FIN is H3_CLOSED_CRITICAL_STREAM.
    fn consume_b(&mut self, seg: &[u8], fin: bool, events: &mut CapVec<UniEvent>, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<
        (),
        u64,
    >)
        requires
            old(bud).n() >= c_uni() * (seg@.len() + 1),
            wf_live(*old(self)),
            old(self).kind is Control || old(self).kind is QpackEncoder || old(self).kind is QpackDecoder,
            old(events).wf(),
            old(events)@.len() + seg@.len() / 2 + 1 <= old(events).cap(),
        ensures
            consumed(*old(self), *final(self), seg@, old(events)@, final(events)@, fin, r),
            final(events).wf(),
            final(events).cap() == old(events).cap(),
            old(bud).n() - final(bud).n() <= c_uni() * (seg@.len() + 1),
    {
        if let UniKind::Control = self.kind {
            self.consume_control_b(seg, fin, events, Tracked(bud))
        } else {
            let r = self.consume_qpack_b(seg, fin, Tracked(bud));
            proof {
                assert(events@.take(events@.len() as int) =~= events@);
                assert(events@.skip(events@.len() as int) =~= Seq::<UniEvent>::empty());
                assert(views(Seq::<UniEvent>::empty()) =~= Seq::<SpecUniEvent>::empty());
                assert(self.emitted@ + Seq::<SpecUniEvent>::empty() =~= self.emitted@);
            }
            r
        }
    }








    /// QPACK streams emit no events, so only `buf` and the result change. While an instruction is held, one byte at a
    /// time completes it (at most 11 held); then the rest is scanned in place and only its incomplete tail is kept.
    /// `consume_qpack` on the Budget API.
    fn consume_qpack_b(&mut self, seg: &[u8], fin: bool, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), u64>)
        requires
            old(bud).n() >= c_uni() * (seg@.len() + 1),
            wf_live(*old(self)),
            old(self).kind is QpackEncoder || old(self).kind is QpackDecoder,
        ensures
            final(self).all@ == old(self).all@ + seg@,
            final(self).seen0@ == old(self).seen0@,
            final(self).kind == old(self).kind,
            final(self).done == old(self).done,
            final(self).emitted@ == old(self).emitted@,
            final(self).ctrl == old(self).ctrl,
            final(self).skip == old(self).skip,
            final(self).buf.wf(),
            rfc_uni_stream(final(self).all@, fin, final(self).seen0@) == (
                final(self).emitted@,
                err_of(r),
            ),
            r is Ok ==> !fin && wf_live(*final(self)),
            old(bud).n() - final(bud).n() <= c_uni() * (seg@.len() + 1),
    {
        let ghost all0 = self.all@;
        let ghost bs0 = bud.n();
        let mut j: usize = 0;
        proof {
            assert(all0 + seg@.take(0) =~= all0);
        }
        while j < seg.len() && self.buf.len() > 0
            invariant
                j <= seg@.len(),
                all0 == old(self).all@,
                self.kind == old(self).kind,
                self.seen0@ == old(self).seen0@,
                self.done == old(self).done,
                self.emitted@ == old(self).emitted@,
                self.ctrl == old(self).ctrl,
                self.skip == old(self).skip,
                self.kind is QpackEncoder || self.kind is QpackDecoder,
                self.all@ == all0 + seg@.take(j as int),
                wf_live(*self),
                // per byte held: a 1-byte push (2; 75 allowed, the rest slack since the byteq fill), a scan of at
                // most 12 bytes (13 * 13), `drop_front` (0; 2 allowed) and 1
                bs0 == old(bud).n(),
                bs0 >= c_uni() * (seg@.len() + 1),
                bs0 - bud.n() <= 247 * j,
            decreases seg@.len() - j,
        {
            let piece = slice_subrange(seg, j, j + 1);
            let ghost all1 = self.all@;
            let ghost b0 = self.buf@;
            // It fits: `buf` plus `piece` is at most one frame (UNI_BUF_CAP); 2 per byte.
            tick(Tracked(bud), 1);
            let Ghost(_wp) = self.buf.push_slice_b(piece, Tracked(bud));
            proof {
            }
            self.all = Ghost(all1 + piece@);
            let ghost b = self.buf@;
            proof {
                lemma_split_append(all1, self.seen0@, self.emitted@, self.kind, self.ctrl, self.skip, b0, piece@);
                assert(piece@ =~= seg@.subrange(j as int, j + 1));
                assert(all0 + seg@.take(j as int) + seg@.subrange(j as int, j + 1) =~= all0 + seg@.take(j + 1));
            }
            let scanned = if let UniKind::QpackEncoder = self.kind {
                process_encoder_stream_b(self.buf.as_slice(), Tracked(bud))
            } else {
                process_decoder_stream_b(self.buf.as_slice(), Tracked(bud))
            };
            match scanned {
                Ok(n) => {
                    proof {
                        lemma_qpack_keep(self.all@, self.seen0@, self.emitted@, self.kind, self.ctrl, b, n as nat);
                    }
                    let Ghost(_wd) = self.buf.drop_front_b(n, Tracked(bud));
                    j = j + 1;
                },
                Err(e) => {
                    let ghost t = seg@.skip(j + 1);
                    self.all = Ghost(all0 + seg@);
                    proof {
                        assert(all1 + piece@ + t =~= all0 + seg@);
                        lemma_qpack_dead(all1 + piece@, self.seen0@, self.emitted@, self.kind, self.ctrl, b, e, t);
                    }
                    return Err(e);
                },
            }
        }
        if j < seg.len() {
            // Nothing held: scan the rest in place and keep only its incomplete tail.
            let s = slice_subrange(seg, j, seg.len());
            let ghost all1 = self.all@;
            proof {
                assert(s@ =~= seg@.skip(j as int));
                assert(all1 + s@ =~= all0 + seg@);
                lemma_split_append(all1, self.seen0@, self.emitted@, self.kind, self.ctrl, self.skip, self.buf@, s@);
                assert(self.buf@ + s@ =~= s@);
            }
            self.all = Ghost(all0 + seg@);
            tick(Tracked(bud), 1);
            let scanned = if let UniKind::QpackEncoder = self.kind {
                process_encoder_stream_b(s, Tracked(bud))
            } else {
                process_decoder_stream_b(s, Tracked(bud))
            };
            match scanned {
                Ok(n) => {
                    proof {
                        lemma_qpack_keep(self.all@, self.seen0@, self.emitted@, self.kind, self.ctrl, s@, n as nat);
                    }
                    let tail = slice_subrange(s, n, s.len());
                    // It fits: the unscanned tail of an instruction (UNI_BUF_CAP); 2 per byte.
                    let Ghost(_wp) = self.buf.push_slice_b(tail, Tracked(bud));
                    proof {
                    }
                    proof {
                        assert(self.buf@ =~= s@.skip(n as int));
                    }
                },
                Err(e) => {
                    proof {
                        assert(self.all@ + Seq::<u8>::empty() =~= self.all@);
                        lemma_qpack_dead(self.all@, self.seen0@, self.emitted@, self.kind, self.ctrl, s@, e, Seq::empty());
                    }
                    return Err(e);
                },
            }
        } else {
            proof {
                assert(seg@.take(j as int) =~= seg@);
            }
        }
        proof {
            lemma_qpack_end(*self, fin);
        }
        if fin {
            return Err(H3_CLOSED_CRITICAL_STREAM);
        }
        Ok(())
    }
}



/// The control stream `s1` is `s0` with byte `c` pushed on its token queue, whose header is complete and passed its
/// checks (`ctl_tok_b`, before it dispatches on the frame's type).
spec fn pushed(s0: UniStream, s1: UniStream, c: u8, h: nat, ty: u64, len: u64) -> bool {
    &&& wf_live(s0)
    &&& s0.kind is Control
    &&& s0.rem == 0
    &&& s0.skip == 0
    &&& s1.kind == s0.kind
    &&& s1.seen0 == s0.seen0
    &&& s1.done == s0.done
    &&& s1.ctrl == s0.ctrl
    &&& s1.skip == 0
    &&& s1.rem == 0
    &&& s1.sets == s0.sets
    &&& s1.emitted == s0.emitted
    &&& s1.pay == s0.pay
    &&& s1.all@ == s0.all@.push(c)
    &&& s1.buf@ == s0.buf@.push(c)
    &&& s1.buf.wf()
    &&& s1.buf.cap() == UNI_TOK_CAP
    &&& rfc_frame_header(s1.buf@) == Some((h, ty, len))
    &&& rfc_control_header_error(s1.ctrl, ty, len) is None
    &&& split_ok(s1.all@, s1.seen0@, s1.emitted@, UniKind::Control, s1.ctrl, 0, s1.buf@)
}

impl UniStream {
    /// One byte `c` of a control stream between frames (no SETTINGS payload under way, nothing to skip): it joins the
    /// token queue, and the frame header is parsed when it completes. A complete header decides the frame: an error; a
    /// SETTINGS frame starts its payload (`rem`, folded by `set_byte_b`) or, with no payload, completes; a GOAWAY or
    /// MAX_PUSH_ID frame waits for its payload (at most 8 bytes) and then completes; any other frame's payload is
    /// skipped. At most one event.
    #[verifier::spinoff_prover]
    fn ctl_tok_b(&mut self, c: u8, events: &mut CapVec<UniEvent>, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), u64>)
        requires
            old(bud).n() >= c_uni(),
            wf_live(*old(self)),
            old(self).kind is Control,
            old(self).rem == 0,
            old(self).skip == 0,
            old(events).wf(),
            old(events)@.len() < old(events).cap(),
        ensures
            byte_ok(*old(self), *final(self), c, old(events)@, final(events)@, r),
            final(events).wf(),
            final(events).cap() == old(events).cap(),
            old(bud).n() - final(bud).n() <= c_uni(),
            r is Ok ==> pot(*final(self)) == 0,
    {
        hide(rfc_control);
        hide(rfc_tail);
        hide(rfc_frame_payload);
        hide(rfc_frame_header);
        hide(rfc_varint_decode);
        hide(skipping);
        hide(wf_live);
        hide(ready);
        hide(live_s);
        hide(live);
        hide(split_ok);
        let ghost s0 = *self;
        let ghost e0 = events@;
        proof {
            lemma_wf_ctl(s0);
            assert(held(s0) == s0.buf@);
            assert(e0.take(e0.len() as int) =~= e0);
        }
        tick(Tracked(bud), 1);
        let one = [c];
        let Ghost(_w) = self.buf.push_slice_b(&one, Tracked(bud));
        self.all = Ghost(s0.all@.push(c));
        let ghost b2 = s0.buf@.push(c);
        proof {
            assert(one@ =~= seq![c]);
            assert(self.buf@ =~= b2);
            assert(self.all@ =~= s0.all@ + seq![c]);
            assert(b2 =~= s0.buf@ + seq![c]);
            lemma_split_append(s0.all@, s0.seen0@, s0.emitted@, s0.kind, s0.ctrl, 0, s0.buf@, seq![c]);
        }
        let m = if self.buf.len() < 16 {
            self.buf.len()
        } else {
            16
        };
        let hp = slice_subrange(self.buf.as_slice(), 0, m);
        proof {
            assert(hp@ =~= b2.take(m as int));
            crate::request::lemma_header_take(b2, m as int);
            lemma_frame_header_bounds(b2);
        }
        let fh = parse_frame_header_w_b(hp, Tracked(bud));
        let (ty, len, hdr_len) = match fh {
            FrameHeader::Incomplete => {
                proof {
                    lemma_ctl_wait(s0, *self, c, e0);
                }
                return Ok(());
            },
            FrameHeader::Complete { ty, len, hdr_len } => (ty, len, hdr_len),
        };
        tick(Tracked(bud), 1);
        if let Some(e) = control_header_error(&self.ctrl, ty, len) {
            proof {
                lemma_hdr_err(self.all@, self.seen0@, self.emitted@, self.ctrl, b2, hdr_len as nat, ty, len, e);
                lemma_byte_err(s0, *self, c, e0, e);
            }
            return Err(e);
        }
        proof {
            assert(pushed(s0, *self, c, hdr_len as nat, ty, len));
        }
        if ty == FRAME_SETTINGS {
            return self.ctl_settings_b(c, ty, len, hdr_len, Ghost(s0), events, Tracked(bud));
        }
        if ty == FRAME_GOAWAY || ty == FRAME_MAX_PUSH_ID {
            return self.ctl_small_b(c, ty, len, hdr_len, Ghost(s0), events, Tracked(bud));
        }
        // Any other frame: its payload is skipped as it arrives.
        proof {
            if rfc_frame_header(s0.buf@) is Some {
                lemma_frame_header_prefix(s0.buf@, seq![c]);
                assert(b2 =~= s0.buf@ + seq![c]);
                assert(false);
            }
            lemma_header_just_done(s0.buf@, c);
        }
        let Ghost(_d) = self.buf.drop_front_b(self.buf.len(), Tracked(bud));
        self.skip = len;
        proof {
            assert(self.buf@ =~= Seq::<u8>::empty());
            lemma_ctl_unknown(s0, *self, c, e0, hdr_len as nat, ty, len);
        }
        Ok(())
    }

    /// A complete header of type SETTINGS (`pushed`): an empty payload completes the frame; any other starts the
    /// payload mode.
    #[verifier::spinoff_prover]
    fn ctl_settings_b(&mut self, c: u8, ty: u64, len: u64, hdr_len: usize, Ghost(s0): Ghost<UniStream>, events: &mut CapVec<UniEvent>, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), u64>)
        requires
            old(bud).n() >= c_uni() - 22,
            pushed(s0, *old(self), c, hdr_len as nat, ty, len),
            ty == FRAME_SETTINGS,
            old(events).wf(),
            old(events)@.len() < old(events).cap(),
        ensures
            byte_ok(s0, *final(self), c, old(events)@, final(events)@, r),
            final(events).wf(),
            final(events).cap() == old(events).cap(),
            old(bud).n() - final(bud).n() <= c_uni() - 22,
            r is Ok ==> pot(*final(self)) == 0,
    {
        hide(rfc_control);
        hide(rfc_tail);
        hide(rfc_frame_payload);
        hide(rfc_frame_header);
        hide(rfc_varint_decode);
        hide(skipping);
        hide(wf_live);
        hide(ready);
        hide(live_s);
        hide(live);
        hide(split_ok);
        let ghost e0 = events@;
        let ghost b2 = s0.buf@.push(c);
        proof {
            lemma_wf_ctl(s0);
            assert(e0.take(e0.len() as int) =~= e0);
            // a SETTINGS header completes where it ends: an earlier complete header was GOAWAY or MAX_PUSH_ID
            if rfc_frame_header(s0.buf@) is Some {
                lemma_frame_header_prefix(s0.buf@, seq![c]);
                assert(b2 =~= s0.buf@ + seq![c]);
                assert(false);
            }
            lemma_header_just_done(s0.buf@, c);
            assert(self.buf@.len() == hdr_len);
        }
        if len == 0 {
            let ghost fv0 = SpecFrame::Settings(Seq::empty());
            let ghost mine = seq![SpecUniEvent::PeerSettings(Seq::empty())];
            events.push(UniEvent::PeerSettings { fs: None, pairs: Ghost(Seq::empty()) });
            self.ctrl.settings = true;
            self.emitted = Ghost(self.emitted@ + mine);
            let Ghost(_d) = self.buf.drop_front_b(self.buf.len(), Tracked(bud));
            tick(Tracked(bud), 2);
            proof {
                let st2 = self.ctrl;
                assert(self.buf@ =~= Seq::<u8>::empty());
                assert(b2.subrange(hdr_len as int, hdr_len as int) =~= Seq::<u8>::empty());
                theorem_settings(Seq::empty());
                assert(set_run(set_init(), Seq::<u8>::empty()) == set_init());
                assert(rfc_frame_payload(FRAME_SETTINGS, Seq::<u8>::empty()) == Ok::<SpecFrame, u64>(fv0));
                assert(rfc_control_frame(s0.ctrl, fv0) == Ok::<(Seq<SpecUniEvent>, CtrlState), u64>((mine, st2)));
                lemma_frame_done(self.all@, s0.seen0@, s0.emitted@, s0.ctrl, b2, hdr_len as nat, ty, len, fv0, mine, st2);
                lemma_views_push(e0, e0.len() as int, events@.last());
                assert(events@ == e0.push(events@.last()));
                assert(e0.skip(e0.len() as int) =~= Seq::<UniEvent>::empty());
                assert(events@.skip(e0.len() as int) =~= seq![events@.last()]);
                assert(views(events@.skip(e0.len() as int)) =~= mine);
                lemma_frame_header_bounds(b2);
                assert(held(s0).len() >= 1);
                lemma_ctl_done(s0, *self, c, e0, events@, mine, st2);
            }
            return Ok(());
        }
        self.rem = len;
        self.pay = Ghost(Seq::empty());
        proof {
            lemma_ctl_settings_start(s0, *self, c, e0, hdr_len as nat, len);
        }
        Ok(())
    }

    /// A complete header of type GOAWAY or MAX_PUSH_ID (`pushed`): the frame completes with its payload (at most 8
    /// bytes), which is parsed and applied, one event.
    #[verifier::spinoff_prover]
    fn ctl_small_b(&mut self, c: u8, ty: u64, len: u64, hdr_len: usize, Ghost(s0): Ghost<UniStream>, events: &mut CapVec<UniEvent>, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), u64>)
        requires
            old(bud).n() >= c_uni() - 22,
            pushed(s0, *old(self), c, hdr_len as nat, ty, len),
            ty == FRAME_GOAWAY || ty == FRAME_MAX_PUSH_ID,
            old(events).wf(),
            old(events)@.len() < old(events).cap(),
        ensures
            byte_ok(s0, *final(self), c, old(events)@, final(events)@, r),
            final(events).wf(),
            final(events).cap() == old(events).cap(),
            old(bud).n() - final(bud).n() <= c_uni() - 22,
            r is Ok ==> pot(*final(self)) == 0,
    {
        hide(rfc_control);
        hide(rfc_tail);
        hide(rfc_frame_payload);
        hide(rfc_frame_header);
        hide(rfc_varint_decode);
        hide(skipping);
        hide(wf_live);
        hide(ready);
        hide(live_s);
        hide(live);
        hide(split_ok);
        let ghost e0 = events@;
        let ghost b2 = s0.buf@.push(c);
        proof {
            lemma_wf_ctl(s0);
            assert(e0.take(e0.len() as int) =~= e0);
        }
        proof {
            lemma_frame_header_bounds(b2);
            assert(len <= 8);
            assert(hdr_len <= 16);
        }
        let flen = hdr_len + len as usize;
        if self.buf.len() < flen {
            proof {
                lemma_ctl_wait(s0, *self, c, e0);
            }
            return Ok(());
        }
        // The frame is complete: `len <= 8`, so `flen <= 24`.
        let payload = slice_subrange(self.buf.as_slice(), hdr_len, flen);
        proof {
            if rfc_frame_header(s0.buf@) is Some {
                lemma_frame_header_prefix(s0.buf@, seq![c]);
                assert(b2 =~= s0.buf@ + seq![c]);
            } else {
                lemma_header_just_done(s0.buf@, c);
            }
            assert(b2.len() == flen);
            assert(payload@ =~= b2.subrange(hdr_len as int, flen as int));
            assert(c_pfp() == 10);
        }
        let pr = parse_frame_payload_b(ty, payload, Tracked(bud));
        let frame = match pr {
            Ok(f) => f,
            Err(e) => {
                proof {
                    lemma_frame_err(self.all@, self.seen0@, self.emitted@, self.ctrl, b2, hdr_len as nat, ty, len, e);
                    lemma_byte_err(s0, *self, c, e0, e);
                }
                return Err(e);
            },
        };
        let ghost fv = frame@;
        proof {
            lemma_event_frame_len(ty, payload@, fv);
        }
        let id_err = match frame {
            Frame::Goaway(id) => if self.ctrl.goaway.is_some() && id > self.ctrl.goaway.unwrap() {
                true
            } else {
                self.ctrl.goaway = Some(id);
                events.push(UniEvent::PeerGoaway(id));
                false
            },
            Frame::MaxPushId(id) => if self.ctrl.max_push_id.is_some() && id < self.ctrl.max_push_id.unwrap() {
                true
            } else {
                self.ctrl.max_push_id = Some(id);
                events.push(UniEvent::PeerMaxPushId(id));
                false
            },
            _ => {
                proof {
                    reveal(rfc_frame_payload);
                    assert(false);
                }
                false
            },
        };
        if id_err {
            proof {
                lemma_frame_err(self.all@, self.seen0@, self.emitted@, s0.ctrl, b2, hdr_len as nat, ty, len, H3_ID_ERROR);
                lemma_byte_err(s0, *self, c, e0, H3_ID_ERROR);
            }
            return Err(H3_ID_ERROR);
        }
        let Ghost(_d) = self.buf.drop_front_b(self.buf.len(), Tracked(bud));
        tick(Tracked(bud), 2);
        let ghost mine = rfc_control_frame(s0.ctrl, fv)->Ok_0.0;
        self.emitted = Ghost(self.emitted@ + mine);
        proof {
            assert(self.buf@ =~= Seq::<u8>::empty());
            let st2 = rfc_control_frame(s0.ctrl, fv)->Ok_0.1;
            assert(self.ctrl == st2);
            let x = events@.last();
            assert(events@ == e0.push(x));
            lemma_views_push(e0, e0.len() as int, x);
            assert(e0.skip(e0.len() as int) =~= Seq::<UniEvent>::empty());
            assert(events@.skip(e0.len() as int) =~= seq![x]);
            assert(views(events@.skip(e0.len() as int)) =~= mine);
            lemma_frame_done(self.all@, s0.seen0@, s0.emitted@, s0.ctrl, b2, hdr_len as nat, ty, len, fv, mine, st2);
            lemma_frame_header_bounds(b2);
            assert(held(s0).len() >= 1);
            assert(events@.take(e0.len() as int) =~= e0);
            lemma_ctl_done(s0, *self, c, e0, events@, mine, st2);
        }
        Ok(())
    }
}

impl UniStream {
    /// One byte `c` of the payload of a SETTINGS frame under way (`rem > 0`): folded into the pair machine, never
    /// stored. The last byte completes the frame: the payload's error, or the one event, its fold and pairs.
    #[verifier::spinoff_prover]
    fn set_byte_b(&mut self, c: u8, events: &mut CapVec<UniEvent>, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), u64>)
        requires
            old(bud).n() >= c_uni() + pot(*old(self)),
            wf_live(*old(self)),
            old(self).kind is Control,
            old(self).rem > 0,
            old(events).wf(),
            old(events)@.len() < old(events).cap(),
        ensures
            byte_ok(*old(self), *final(self), c, old(events)@, final(events)@, r),
            final(events).wf(),
            final(events).cap() == old(events).cap(),
            old(bud).n() - final(bud).n() + pot(*final(self)) <= pot(*old(self)) + c_uni(),
    {
        hide(wf_live);
        let ghost s0 = *self;
        let ghost e0 = events@;
        proof {
            lemma_set_used(s0);
            assert(c_sbyte() == 240 && c_uni() == 250);
            assert(self.buf.wf());
        }
        tick(Tracked(bud), 1);
        self.sets.step_b(c, Tracked(bud));
        self.all = Ghost(s0.all@.push(c));
        self.pay = Ghost(s0.pay@.push(c));
        self.rem = self.rem - 1;
        proof {
            assert(self.sets@ == set_step(s0.sets@, c));
        }
        if self.rem > 0 {
            proof {
                lemma_set_cont(s0, *self, c, e0);
                assert(events@ == e0);
            }
            return Ok(());
        }
        // The frame is complete.
        let hdr_len = self.buf.len();
        let ghost len = self.pay@.len() as u64;
        proof {
            let hdr = s0.buf@;
            let pay = self.pay@;
            let (h, ty, ln) = rfc_frame_header(hdr).unwrap();
            assert(ln == len && ty == FRAME_SETTINGS && h == hdr.len());
            lemma_split_append(s0.all@, s0.seen0@, s0.emitted@, s0.kind, s0.ctrl, 0, hdr + s0.pay@, seq![c]);
            assert(hdr + s0.pay@ + seq![c] =~= hdr + pay);
            assert(s0.all@ + seq![c] =~= self.all@);
            assert(pay =~= s0.pay@ + seq![c]);
            assert(self.sets@ == set_run(set_init(), pay)) by {
                assert(pay.drop_last() =~= s0.pay@);
            }
            lemma_settings_end(self.all@, s0.seen0@, s0.emitted@, s0.ctrl, hdr, pay, h, ln);
        }
        if self.sets.pending() {
            proof {
                assert(set_result(self.sets@) == Err::<SpecFrame, u64>(H3_FRAME_ERROR));
                lemma_byte_err(s0, *self, c, e0, H3_FRAME_ERROR);
            }
            return Err(H3_FRAME_ERROR);
        }
        if self.sets.flags() != 0 {
            proof {
                assert(set_result(self.sets@) == Err::<SpecFrame, u64>(H3_SETTINGS_ERROR));
                lemma_byte_err(s0, *self, c, e0, H3_SETTINGS_ERROR);
            }
            return Err(H3_SETTINGS_ERROR);
        }
        let fs = self.sets.fold();
        let ghost ps = self.sets@.ps;
        let ghost mine = seq![SpecUniEvent::PeerSettings(ps)];
        events.push(UniEvent::PeerSettings { fs, pairs: Ghost(ps) });
        self.ctrl.settings = true;
        self.emitted = Ghost(self.emitted@ + mine);
        let Ghost(_d) = self.buf.drop_front_b(self.buf.len(), Tracked(bud));
        tick(Tracked(bud), 2);
        self.pay = Ghost(Seq::empty());
        proof {
            let st2 = self.ctrl;
            assert(self.buf@ =~= Seq::<u8>::empty());
            assert(events@.take(e0.len() as int) =~= e0);
            assert(st2 == CtrlState { settings: true, max_push_id: s0.ctrl.max_push_id, goaway: s0.ctrl.goaway });
            assert(set_result(self.sets@) is Ok);
            assert(self.sets@.fold == crate::conn::pairs_fs(ps, None));
            let x = events@.last();
            assert(events@ == e0.push(x));
            lemma_views_push(e0, e0.len() as int, x);
            assert(e0.skip(e0.len() as int) =~= Seq::<UniEvent>::empty());
            assert(events@.skip(e0.len() as int) =~= seq![x]);
            assert(views(events@.skip(e0.len() as int)) =~= mine);
            lemma_ctl_done(s0, *self, c, e0, events@, mine, st2);
        }
        Ok(())
    }

    /// Discards up to `seg.len() - j` bytes of an unknown frame's payload (`skip > 0`).
    fn discard_ctl_b(&mut self, seg: &[u8], j: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: usize)
        requires
            old(bud).n() >= 1,
            live_s(*old(self)),
            old(self).kind is Control,
            old(self).skip > 0,
            old(self).rem == 0,
            j < seg@.len(),
        ensures
            same_id(*old(self), *final(self)),
            final(self).emitted@ == old(self).emitted@,
            final(self).buf == old(self).buf,
            final(self).ctrl == old(self).ctrl,
            final(self).rem == old(self).rem,
            final(self).sets == old(self).sets,
            final(self).pay == old(self).pay,
            j < r <= seg@.len(),
            final(self).all@ == old(self).all@ + seg@.subrange(j as int, r as int),
            live_s(*final(self)),
            old(bud).n() - final(bud).n() <= 1,
    {
        tick(Tracked(bud), 1);
        let avail = seg.len() - j;
        let d: usize = if self.skip < avail as u64 {
            self.skip as usize
        } else {
            avail
        };
        let ghost p = seg@.subrange(j as int, j + d);
        let ghost all1 = self.all@;
        let ghost buf1 = self.buf@;
        let ghost skip1 = self.skip;
        self.skip = self.skip - d as u64;
        self.all = Ghost(self.all@ + p);
        proof {
            assert(held(*self) == self.buf@);
            assert(p.skip(d as int) =~= Seq::<u8>::empty());
            assert forall|t: Seq<u8>, f: bool| #[trigger]
                rfc_uni_stream(self.all@ + t, f, self.seen0@) == prepend(
                    self.emitted@,
                    tail_of(self.kind, self.ctrl, self.skip, self.buf@ + t, f),
                ) by {
                assert(all1 + (p + t) =~= self.all@ + t);
                assert(buf1 + (p + t) =~= p + t);
                assert(self.buf@ + t =~= p.skip(d as int) + t);
                assert(rfc_uni_stream(all1 + (p + t), f, self.seen0@) == prepend(
                    self.emitted@,
                    tail_of(self.kind, self.ctrl, skip1, buf1 + (p + t), f),
                ));
                lemma_skip_discard(skip1, self.ctrl, p, d as nat, t, f);
            }
        }
        j + d
    }
}

/// What `wf_live` gives a control stream with a SETTINGS payload under way.
proof fn lemma_set_used(s: UniStream)
    requires
        wf_live(s),
        s.kind is Control,
        s.rem > 0,
    ensures
        s.buf.wf(),
        s.buf.cap() == UNI_TOK_CAP,
        s.sets.wf(),
        s.sets.used() < MAX_SETTINGS_FRAME,
        s.skip == 0,
        s.sets.used() == s.pay@.len(),
        s.sets@ == set_run(set_init(), s.pay@),
        rfc_frame_header(s.buf@) matches Some((h, ty, len)) && h == s.buf@.len() && ty == FRAME_SETTINGS && len
            == s.pay@.len() + s.rem && len <= MAX_SETTINGS_FRAME && rfc_control_header_error(s.ctrl, ty, len) is None,
        split_ok(s.all@, s.seen0@, s.emitted@, s.kind, s.ctrl, 0, s.buf@ + s.pay@),
{
    reveal(wf_live);
    reveal(ready);
    reveal(live_s);
}

/// A live control stream is ready (nothing in `held` completes a frame).
proof fn lemma_ctl_ready(s: UniStream)
    requires
        wf_live(s),
        s.kind is Control,
    ensures
        ready(s),
        s.buf.wf(),
        held(s).len() < UNI_BUF_CAP,
{
    reveal(wf_live);
    reveal(ready);
    reveal(live_s);
}

/// A control stream with bytes to skip holds none, and no SETTINGS payload is under way.
proof fn lemma_skip_rem(s: UniStream)
    requires
        wf_live(s),
        s.kind is Control,
        s.skip > 0,
    ensures
        s.rem == 0,
        live_s(s),
        held(s) == s.buf@,
        s.buf@.len() == 0,
{
    reveal(wf_live);
    reveal(ready);
    reveal(live_s);
    reveal(live);
}

/// After a discard (`skip` smaller, nothing held, the rest unchanged) the stream is still live.
proof fn lemma_discard_wf(s0: UniStream, s1: UniStream)
    requires
        wf_live(s0),
        s0.kind is Control,
        s0.skip > 0,
        same_id(s0, s1),
        s1.emitted == s0.emitted,
        s1.buf == s0.buf,
        s1.ctrl == s0.ctrl,
        s1.rem == s0.rem,
        s1.sets == s0.sets,
        s1.pay == s0.pay,
        live_s(s1),
    ensures
        wf_live(s1),
{
    lemma_skip_rem(s0);
    reveal(wf_live);
    reveal(ready);
    reveal(live_s);
    reveal(live);
    lemma_settled_empty(s1.ctrl, s1.skip);
    lemma_frame_header_bounds(Seq::<u8>::empty());
    assert(s0.buf@.len() == 0);
    assert(s0.buf@ =~= Seq::<u8>::empty());
    assert(held(s1) == s1.buf@);
    assert(one_frame(held(s1)));
}

impl UniStream {
    /// `consume_control` on the token machine: every byte of `seg` is one step (a token byte, a SETTINGS payload byte,
    /// or a bulk discard of an unknown frame's payload). Per byte constant cost; the bytes held before the call are
    /// never re-read.
    #[verifier::spinoff_prover]
    fn consume_control_b(&mut self, seg: &[u8], fin: bool, events: &mut CapVec<UniEvent>, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), u64>)
        requires
            old(bud).n() >= c_uni() * (seg@.len() + 1),
            wf_live(*old(self)),
            old(self).kind is Control,
            old(events).wf(),
            old(events)@.len() + seg@.len() / 2 + 1 <= old(events).cap(),
        ensures
            consumed(*old(self), *final(self), seg@, old(events)@, final(events)@, fin, r),
            final(events).wf(),
            final(events).cap() == old(events).cap(),
            old(bud).n() - final(bud).n() <= c_uni() * (seg@.len() + 1),
    {
        hide(rfc_control);
        hide(rfc_tail);
        hide(rfc_frame_payload);
        hide(rfc_frame_header);
        hide(rfc_varint_decode);
        hide(wf_live);
        hide(ready);
        hide(live_s);
        hide(live);
        hide(split_ok);
        let ghost s0 = *old(self);
        let ghost bs0 = bud.n();
        let ghost pot0 = pot(s0);
        let ghost mut sj: nat = 0;
        let ghost mut fb: nat = held(s0).len();
        let mut j: usize = 0;
        proof {
            lemma_grew_refl(s0, events@);
            assert(s0.all@ + seg@.take(0) =~= s0.all@);
            assert(events@.skip(events@.len() as int) =~= Seq::<UniEvent>::empty());
            assert(pot0 <= 220);
        }
        while j < seg.len()
            invariant
                s0 == *old(self),
                j <= seg@.len(),
                self.kind is Control,
                same_id(s0, *self),
                grew(s0, *self, old(events)@, events@),
                ev_fs(events@.skip(old(events)@.len() as int)),
                self.all@ == s0.all@ + seg@.take(j as int),
                wf_live(*self),
                events.wf(),
                events.cap() == old(events).cap(),
                old(events)@.len() + seg@.len() / 2 + 1 <= events.cap(),
                bs0 == old(bud).n(),
                bs0 >= c_uni() * (seg@.len() + 1),
                pot0 <= 220,
                bs0 - bud.n() + pot(*self) <= pot0 + c_uni() * j,
                2 * (events@.len() - old(events)@.len()) <= sj + 1,
                sj <= j,
                held(*self).len() + sj == j + fb,
                fb > 0 ==> sj == 0 && events@.len() == old(events)@.len(),
                events@.len() >= old(events)@.len(),
            decreases seg@.len() - j,
        {
            let ghost sa = *self;
            let ghost ea = events@;
            proof {
                assert(2 * (events@.len() - old(events)@.len()) <= seg@.len());
                assert(events@.len() < events.cap());
                assert(pot(*self) <= 220);
                assert(bud.n() >= c_uni() + pot(*self)) by {
                    assert(bs0 - bud.n() + pot(*self) <= pot0 + c_uni() * j);
                    assert(c_uni() * (seg@.len() + 1) >= c_uni() * (j + 1)) by (nonlinear_arith)
                        requires
                            j < seg@.len(),
                    ;
                }
            }
            if self.skip > 0 {
                proof {
                    lemma_skip_rem(*self);
                }
                let j2 = self.discard_ctl_b(seg, j, Tracked(bud));
                proof {
                    lemma_discard_wf(sa, *self);
                    assert(seg@.take(j as int) + seg@.subrange(j as int, j2 as int) =~= seg@.take(j2 as int));
                    assert(s0.all@ + seg@.take(j as int) + seg@.subrange(j as int, j2 as int) =~= s0.all@ + seg@.take(j2 as int));
                    lemma_grew_refl(sa, ea);
                    lemma_grew_trans(s0, sa, *self, old(events)@, ea, events@);
                    assert(held(*self).len() == 0);
                    sj = j2 as nat;
                    fb = 0;
                }
                j = j2;
            } else {
                let c = seg[j];
                let r = if self.rem > 0 {
                    self.set_byte_b(c, events, Tracked(bud))
                } else {
                    self.ctl_tok_b(c, events, Tracked(bud))
                };
                proof {
                    lemma_grew_trans(s0, sa, *self, old(events)@, ea, events@);
                    lemma_ev_fs_trans(old(events)@, ea, events@);
                }
                match r {
                    Err(e) => {
                        let ghost a1 = self.all@;
                        self.all = Ghost(s0.all@ + seg@);
                        proof {
                            assert(a1 + seg@.skip(j as int + 1) =~= s0.all@ + seg@) by {
                                assert(seg@.take(j as int).push(c) + seg@.skip(j as int + 1) =~= seg@);
                                assert(a1 =~= s0.all@ + seg@.take(j as int).push(c));
                            }
                            assert(rfc_uni_stream(a1 + seg@.skip(j as int + 1), fin, self.seen0@) == (self.emitted@, Some(e)));
                            assert(self.all@ == s0.all@ + seg@);
                            assert(self.buf.wf());
                            assert(grew(s0, *self, old(events)@, events@));
                            assert(ev_fs(events@.skip(old(events)@.len() as int)));
                            assert(same_id(s0, *self));
                            assert(self.seen0@ == s0.seen0@ && self.kind == s0.kind && self.done == s0.done);
                            assert(events@.len() >= old(events)@.len());
                            assert(events@.take(old(events)@.len() as int) == old(events)@);
                            assert(self.emitted@ == s0.emitted@ + views(events@.skip(old(events)@.len() as int)));
                            assert(rfc_uni_stream(self.all@, fin, self.seen0@) == (self.emitted@, err_of(Err::<(), u64>(e))));
                        }
                        return Err(e);
                    },
                    Ok(_) => {},
                }
                proof {
                    assert(seg@.take(j as int).push(c) =~= seg@.take(j as int + 1));
                    assert(s0.all@ + seg@.take(j as int) + seq![c] =~= s0.all@ + seg@.take(j as int + 1));
                    if events@.len() > ea.len() {
                        sj = (j + 1) as nat;
                        fb = 0;
                    } else if held(*self).len() == 0 {
                        sj = (j + 1) as nat;
                        fb = 0;
                    }
                }
                j = j + 1;
            }
        }
        proof {
            assert(seg@.take(seg@.len() as int) =~= seg@);
            lemma_ctl_ready(*self);
            lemma_qpack_end(*self, fin);
            reveal(consumed);
        }
        if fin {
            return Err(H3_CLOSED_CRITICAL_STREAM);
        }
        Ok(())
    }
}

} // verus!

// A test oracle: the pairs of a SETTINGS event are ghost, so the events compare on the fold only.
#[cfg(feature = "test-support")]
impl std::fmt::Debug for UniEvent {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            UniEvent::PeerSettings { fs, .. } => write!(f, "PeerSettings {{ fs: {fs:?} }}"),
            UniEvent::PeerGoaway(i) => write!(f, "PeerGoaway({i})"),
            UniEvent::PeerMaxPushId(i) => write!(f, "PeerMaxPushId({i})"),
        }
    }
}

#[cfg(feature = "test-support")]
impl PartialEq for UniEvent {
    fn eq(&self, o: &Self) -> bool {
        match (self, o) {
            (UniEvent::PeerSettings { fs: a, .. }, UniEvent::PeerSettings { fs: b, .. }) => a == b,
            (UniEvent::PeerGoaway(a), UniEvent::PeerGoaway(b)) => a == b,
            (UniEvent::PeerMaxPushId(a), UniEvent::PeerMaxPushId(b)) => a == b,
            _ => false,
        }
    }
}

