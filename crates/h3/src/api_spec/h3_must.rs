//! Catalog C7 for HTTP/3 (carryover cat-C7): each "MUST be treated as a connection error of type X" of RFC 9114 and
//! RFC 9204 a peer's stream bytes can break, written from the sentence over the frames already received, and the
//! converse of the acceptance clauses (C5): the call that delivers a violation closes the connection with X
//! (`h3_must_close`, in `H3Api::on_stream_data`'s ensures). The machines' own specs (`rfc_control`, `rfc_req`) are not
//! read by the control and QPACK stream statements. A critical stream's reset or STOP_SENDING closing with
//! H3_CLOSED_CRITICAL_STREAM is `h3_step_on_stream_reset`'s and `h3_step_on_stop_sending`'s own clause.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // proof fns: erased in a plain build
use super::h3_codes::{lemma_added_empty, lemma_lines_code};
#[allow(unused_imports)]
use super::h3_step::*;
#[allow(unused_imports)]
use super::h3_view::SpecH3;
#[allow(unused_imports)]
use super::h3_vocab::*;
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::conn::*;
#[allow(unused_imports)]
use crate::frame::*;
#[allow(unused_imports)]
use crate::limits::*;
#[allow(unused_imports)]
use crate::message::*;
#[allow(unused_imports)]
use crate::qpack::field_section::*;
#[allow(unused_imports)]
use crate::qpack::instructions::*;
#[allow(unused_imports)]
use crate::qpack::int::*;
#[allow(unused_imports)]
use crate::request::{self, *};
#[allow(unused_imports)]
use crate::uni::{self, *};
#[allow(unused_imports)]
use wire::varint::*;

verus! {

// =============================================================================
// The control stream (RFC 9114 §6.2.1, §7)
// =============================================================================

/// The control stream's first `k` frames, if all are complete and well formed, and the bytes after them.
pub open spec fn ctrl_at(b: Seq<u8>, k: nat) -> Option<(Seq<SpecFrame>, Seq<u8>)>
    decreases k,
{
    if k == 0 {
        Some((Seq::empty(), b))
    } else {
        match ctrl_at(b, (k - 1) as nat) {
            None => None,
            Some((fs, r)) => match rfc_frame_header(r) {
                None => None,
                Some((h, ty, len)) => if r.len() < h + len {
                    None
                } else {
                    match rfc_frame_payload(ty, r.subrange(h as int, h + len)) {
                        Err(_) => None,
                        Ok(f) => Some((fs.push(f), r.skip(h + len))),
                    }
                },
            },
        }
    }
}

/// An earlier GOAWAY carried a smaller identifier than `id`.
pub open spec fn goaway_below(fs: Seq<SpecFrame>, id: u64) -> bool {
    exists|j: int| 0 <= j < fs.len() && (#[trigger] fs[j] matches SpecFrame::Goaway(v) && v < id)
}

/// An earlier MAX_PUSH_ID carried a larger value than `id`.
pub open spec fn max_push_above(fs: Seq<SpecFrame>, id: u64) -> bool {
    exists|j: int| 0 <= j < fs.len() && (#[trigger] fs[j] matches SpecFrame::MaxPushId(v) && v > id)
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
//# If the first frame of the control stream is any other frame
//# type, this MUST be treated as a connection error of type
//# H3_MISSING_SETTINGS.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.1
//# A frame payload that contains additional bytes
//# after the identified fields or a frame payload that terminates before
//# the end of the identified fields MUST be treated as a connection
//# error of type H3_FRAME_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.4.1
//# These reserved settings MUST NOT be sent, and
//# their receipt MUST be treated as a connection error of type
//# H3_SETTINGS_ERROR.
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
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.7
//# A MAX_PUSH_ID frame cannot reduce the maximum push
//# ID; receipt of a MAX_PUSH_ID frame that contains a smaller value than
//# previously received MUST be treated as a connection error of type
//# H3_ID_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
//# Receiving a GOAWAY containing a larger identifier than previously
//# received MUST be treated as a connection error of type H3_ID_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9114#section-10.8
//# An implementation MUST ensure that the length of a frame exactly matches the length of the fields it
//# contains.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.1
//# In particular, redundant length encodings MUST be verified to be self-consistent; see Section 10.8.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.3
//# If a CANCEL_PUSH frame is received that references a push ID greater than currently allowed on the
//# connection, this MUST be treated as a connection error of type H3_ID_ERROR.
/// The connection error the frame at the front of `r` MUST be, after the frames `fs`. We send no PUSH_PROMISE, so
/// every CANCEL_PUSH names an unmentioned push ID; one varint is at most 8 bytes, so a longer payload has extra ones.
pub open spec fn ctrl_must(fs: Seq<SpecFrame>, r: Seq<u8>) -> Option<u64> {
    match rfc_frame_header(r) {
        None => None,
        Some((h, ty, len)) => {
            let whole = r.len() >= h + len;
            let p = r.subrange(h as int, h + len);
            if fs.len() == 0 {
                if ty != FRAME_SETTINGS {
                    Some(H3_MISSING_SETTINGS)
                } else if !whole || len > MAX_SETTINGS_FRAME {
                    None
                } else {
                    match rfc_settings_pairs(p) {
                        None => Some(H3_FRAME_ERROR),
                        Some(s) => if exists|i: int| 0 <= i < s.len() && is_h2_reserved_setting_spec((#[trigger] s[i]).0) {
                            Some(H3_SETTINGS_ERROR)
                        } else {
                            None
                        },
                    }
                }
            } else if ty == FRAME_SETTINGS || ty == FRAME_DATA || ty == FRAME_HEADERS || ty == FRAME_PUSH_PROMISE
                || is_h2_reserved_frame_spec(ty) {
                Some(H3_FRAME_UNEXPECTED)
            } else if ty == FRAME_CANCEL_PUSH || ty == FRAME_GOAWAY || ty == FRAME_MAX_PUSH_ID {
                if len > 8 {
                    Some(H3_FRAME_ERROR)
                } else if !whole {
                    None
                } else {
                    match rfc_exact_varint(p) {
                        None => Some(H3_FRAME_ERROR),
                        Some(id) => if ty == FRAME_CANCEL_PUSH || (ty == FRAME_GOAWAY && goaway_below(fs, id)) || (ty
                            == FRAME_MAX_PUSH_ID && max_push_above(fs, id)) {
                            Some(H3_ID_ERROR)
                        } else {
                            None
                        },
                    }
                }
            } else {
                None
            }
        },
    }
}

/// The frame at the front of `r` closes the connection by our choice, not by a MUST above: a SETTINGS over our size
/// limit, or a duplicate setting (RFC 9114 §7.2.4's MAY).
pub open spec fn ctrl_ours(fs: Seq<SpecFrame>, r: Seq<u8>) -> bool {
    rfc_frame_header(r) matches Some((h, ty, len)) && fs.len() == 0 && ty == FRAME_SETTINGS && (len
        > MAX_SETTINGS_FRAME || (r.len() >= h + len && (rfc_settings_pairs(r.subrange(h as int, h + len)) matches Some(s)
        && !rfc_settings_valid(s))))
}

/// The control stream's frame `j`, if it got that far, closes nothing.
pub open spec fn ctrl_fine(b: Seq<u8>, j: nat) -> bool {
    ctrl_at(b, j) matches Some((fs, r)) ==> ctrl_must(fs, r) is None && !ctrl_ours(fs, r)
}

/// Frame `k` is the control stream's first violation, and MUST close with `c`.
pub open spec fn ctrl_breaks(b: Seq<u8>, k: nat, c: u64) -> bool {
    &&& ctrl_at(b, k) matches Some((fs, r)) && ctrl_must(fs, r) == Some(c)
    &&& forall|j: nat| j < k ==> #[trigger] ctrl_fine(b, j)
}

// =============================================================================
// The QPACK streams (RFC 9204 §4.3, §4.4)
// =============================================================================

/// The stream after its first `k` instructions, if all are complete and allowed: Set Dynamic Table Capacity to 0 on
/// the encoder stream (`enc`), Stream Cancellation on the decoder stream.
pub open spec fn instr_at(enc: bool, b: Seq<u8>, k: nat) -> Option<Seq<u8>>
    decreases k,
{
    if k == 0 {
        Some(b)
    } else {
        match instr_at(enc, b, (k - 1) as nat) {
            Some(r) => if r.len() == 0 || instr_must(enc, r) {
                None
            } else {
                match rfc_prefix_int(if enc { 5 } else { 6 }, r) {
                    PrefixIntSpec::Value { consumed, .. } => Some(r.skip(consumed as int)),
                    _ => None,
                }
            },
            None => None,
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9204#section-4.3.1
//# The decoder MUST treat a new dynamic table capacity
//# value that exceeds this limit as a connection error of type
//# QPACK_ENCODER_STREAM_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9204#section-3.2.2
//# It is an error if the encoder attempts to add an
//# entry that is larger than the dynamic table capacity; the decoder
//# MUST treat this as a connection error of type
//# QPACK_ENCODER_STREAM_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9204#section-2.2.3
//# If the decoder encounters a reference in an encoder instruction to a
//# dynamic table entry that has already been evicted, it MUST treat this
//# as a connection error of type QPACK_ENCODER_STREAM_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9204#section-4.4.1
//# If an encoder receives a Section Acknowledgment instruction referring
//# to a stream on which every encoded field section with a non-zero
//# Required Insert Count has already been acknowledged, this MUST be
//# treated as a connection error of type QPACK_DECODER_STREAM_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9204#section-4.4.3
//# An encoder that receives an Increment field equal to zero, or one
//# that increases the Known Received Count beyond what the encoder has
//# sent, MUST treat this as a connection error of type
//# QPACK_DECODER_STREAM_ERROR.
/// The instruction at the front of `r` MUST close: our table's capacity is 0 and we insert nothing, so on the encoder
/// stream every insert, duplicate and nonzero capacity, on the decoder stream every acknowledgment and increment.
pub open spec fn instr_must(enc: bool, r: Seq<u8>) -> bool {
    r.len() > 0 && if enc {
        r[0] & 0xE0u8 != 0x20u8 || (match rfc_prefix_int(5, r) {
            PrefixIntSpec::Incomplete => false,
            PrefixIntSpec::TooLarge => true,
            PrefixIntSpec::Value { value, .. } => value > 0,
        })
    } else {
        r[0] & 0xC0u8 != 0x40u8
    }
}

/// Instruction `j`, if the stream got that far, closes nothing (a cancelled stream ID over 2^62 - 1 is our refusal).
pub open spec fn instr_fine(enc: bool, b: Seq<u8>, j: nat) -> bool {
    instr_at(enc, b, j) matches Some(r) ==> !instr_must(enc, r) && !(r.len() > 0 && rfc_prefix_int(
        if enc { 5 } else { 6 },
        r,
    ) is TooLarge)
}

// =============================================================================
// A peer's unidirectional stream
// =============================================================================

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.2
//# Only servers can push; if a server receives a client-initiated push
//# stream, this MUST be treated as a connection error of type
//# H3_STREAM_CREATION_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
//# Only one control stream per peer is permitted;
//# receipt of a second stream claiming to be a control stream MUST be
//# treated as a connection error of type H3_STREAM_CREATION_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9204#section-4.2
//# Receipt of a second instance of either stream type MUST be
//# treated as a connection error of type H3_STREAM_CREATION_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
//# If either control
//# stream is closed at any point, this MUST be treated as a connection
//# error of type H3_CLOSED_CRITICAL_STREAM.
//= https://www.rfc-editor.org/rfc/rfc9204#section-4.2
//# Closure of either unidirectional stream type MUST be treated as a
//# connection error of type H3_CLOSED_CRITICAL_STREAM.
/// The bytes `b` of a peer's unidirectional stream (`fin`: all of them), whose type arrived when the peer had opened
/// `seen`, MUST close the connection with `c`.
pub open spec fn uni_breaks(b: Seq<u8>, fin: bool, seen: SeenUni, c: u64) -> bool {
    rfc_varint_decode(b) matches Some((n, ty)) && {
        let t = b.skip(n as int);
        if ty == STREAM_PUSH || (ty == STREAM_CONTROL && seen.control) || (ty == STREAM_QPACK_ENCODER && seen.encoder)
            || (ty == STREAM_QPACK_DECODER && seen.decoder) {
            c == H3_STREAM_CREATION_ERROR
        } else if ty == STREAM_CONTROL {
            ||| exists|k: nat| #[trigger] ctrl_breaks(t, k, c)
            ||| fin && c == H3_CLOSED_CRITICAL_STREAM && forall|j: nat| #[trigger] ctrl_fine(t, j)
        } else if ty == STREAM_QPACK_ENCODER || ty == STREAM_QPACK_DECODER {
            let enc = ty == STREAM_QPACK_ENCODER;
            ||| c == (if enc { QPACK_ENCODER_STREAM_ERROR } else { QPACK_DECODER_STREAM_ERROR }) && exists|k: nat|
                (#[trigger] instr_at(enc, t, k) matches Some(r) && instr_must(enc, r))
            ||| fin && c == H3_CLOSED_CRITICAL_STREAM && forall|j: nat| #[trigger] instr_fine(enc, t, j)
        } else {
            false
        }
    }
}

// =============================================================================
// Request streams (RFC 9114 §4.1, §7)
// =============================================================================

/// The request stream after its first `k` frames, if all are complete and none is refused or answered by h3 itself:
/// the message's phase and the bytes after them.
pub open spec fn req_at(b: Seq<u8>, k: nat) -> Option<(request::Phase, Seq<u8>)>
    decreases k,
{
    if k == 0 {
        Some((request::Phase::AwaitHeaders, b))
    } else {
        match req_at(b, (k - 1) as nat) {
            None => None,
            Some((ph, r)) => match rfc_frame_header(r) {
                None => None,
                Some((h, ty, len)) => {
                    let p = r.skip(h as int);
                    if p.len() < len || rfc_req_header_error(ph, ty, len) is Some {
                        None
                    } else if ty == FRAME_DATA {
                        if data_over(ph, len as int) {
                            None
                        } else {
                            Some((sub_cl(ph, len), p.skip(len as int)))
                        }
                    } else if ty == FRAME_HEADERS {
                        match rfc_headers(ph, p.take(len as int)) {
                            Ok((ev, ph2)) => if internal_head(ev) {
                                None
                            } else {
                                Some((ph2, p.skip(len as int)))
                            },
                            Err(_) => None,
                        }
                    } else {
                        Some((ph, p.skip(len as int)))
                    }
                },
            },
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# Receipt of an invalid sequence of frames MUST be treated as a
//# connection error of type H3_FRAME_UNEXPECTED.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.1
//# When a stream terminates cleanly, if the last frame on the stream was
//# truncated, this MUST be treated as a connection error of type
//# H3_FRAME_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9204#section-2.2.1
//# If it encounters a Required
//# Insert Count smaller than expected, it MUST treat this as a connection error
//# of type QPACK_DECOMPRESSION_FAILED; see Section 2.2.3.
//= https://www.rfc-editor.org/rfc/rfc9204#section-3.1
//# When the decoder encounters an invalid static table index in a field
//# line representation, it MUST treat this as a connection error of type
//# QPACK_DECOMPRESSION_FAILED.
/// The connection error the frame at the front of `r` MUST be, in phase `ph` (`fin`: `r` is all that is left). A
/// truncated frame already refused is not: a HEADERS over our limit (by its header; a 431 or a stream error) and content
/// past content-length (by the bytes that arrived). Reading was aborted there; what follows is not processed.
pub open spec fn req_must(ph: request::Phase, r: Seq<u8>, fin: bool) -> Option<u64> {
    match rfc_frame_header(r) {
        None => if fin && r.len() > 0 {
            Some(H3_FRAME_ERROR)
        } else {
            None
        },
        Some((h, ty, len)) => {
            let p = r.skip(h as int);
            if ty == FRAME_SETTINGS || ty == FRAME_CANCEL_PUSH || ty == FRAME_GOAWAY || ty == FRAME_MAX_PUSH_ID || ty
                == FRAME_PUSH_PROMISE || is_h2_reserved_frame_spec(ty) {
                Some(H3_FRAME_UNEXPECTED)
            } else if (ph is AwaitHeaders && ty == FRAME_DATA) || (ph is Trailers && (ty == FRAME_DATA || ty
                == FRAME_HEADERS)) {
                Some(H3_FRAME_UNEXPECTED)
            } else if (ty == FRAME_HEADERS && len > MAX_FIELD_SECTION_SIZE) || (ty == FRAME_DATA && data_over(
                ph,
                min_len(len, p),
            )) {
                None
            } else if p.len() < len {
                if fin {
                    Some(H3_FRAME_ERROR)
                } else {
                    None
                }
            } else if ty == FRAME_HEADERS && rfc_decode_field_section_bounded(
                p.take(len as int),
                MAX_FIELD_SECTION_SIZE,
            ) matches Err(BoundedError::Qpack(_)) {
                Some(QPACK_DECOMPRESSION_FAILED)
            } else {
                None
            }
        },
    }
}

/// The bytes `b` of a request stream MUST close the connection with `c`, at frame `k`.
pub open spec fn req_breaks(b: Seq<u8>, fin: bool, k: nat, c: u64) -> bool {
    req_at(b, k) matches Some((ph, r)) && req_must(ph, r, fin) == Some(c)
}

// =============================================================================
// The dispatcher
// =============================================================================

/// The call closed the connection with code `c`.
pub open spec fn h3_closed_with(new: SpecH3, o: Seq<SpecOutput>, c: u64) -> bool {
    new.v_closed() && o.len() > 0 && o.last() == SpecOutput::CloseConnection { code: c }
}

/// The bytes stream `id` has delivered once `data` arrives, and the critical streams open when its type did.
pub open spec fn uni_input(old: SpecH3, id: u64, data: Seq<u8>) -> (Seq<u8>, SeenUni) {
    let b0 = if old.v_uni_known(id) {
        old.v_uni_hist(id).0
    } else {
        Seq::<u8>::empty()
    };
    (b0 + data, if kind_of_bytes(b0) is Undetermined {
        old.v_uni_seen()
    } else {
        old.v_uni_hist(id).1
    })
}

/// The bytes of the message on request stream `id` once `data` arrives.
pub open spec fn req_input(old: SpecH3, id: u64, data: Seq<u8>) -> Seq<u8> {
    (if old.v_req_receiving(id) {
        old.v_req_hist(id).0
    } else {
        Seq::<u8>::empty()
    }) + data
}

/// C7: on an open connection, a call that delivers a violation (`uni_breaks`, `req_breaks`) closes it with that
/// violation's code. Request stream `id` is one h3 still reads: not finished, answered or refused before.
#[verifier::opaque]
pub open spec fn h3_must_close(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o: Seq<SpecOutput>) -> bool {
    &&& !old.v_closed() && id % 4 == 2 ==> forall|c: u64| #[trigger]
        uni_breaks(uni_input(old, id, data).0, fin, uni_input(old, id, data).1, c) ==> h3_closed_with(new, o, c)
    &&& !old.v_closed() && id % 4 == 0 && (old.v_req_receiving(id) || (!old.v_req_known(id) && !v_rejected_id(old, id)))
        ==> forall|k: nat, c: u64| #[trigger]
        req_breaks(req_input(old, id, data), fin, k, c) ==> h3_closed_with(new, o, c)
}

// =============================================================================
// Proofs
// =============================================================================

/// What `rfc_control`'s state holds after the frames `fs`.
spec fn ctrl_inv(st: CtrlState, fs: Seq<SpecFrame>) -> bool {
    &&& st.settings == (fs.len() > 0)
    &&& forall|j: int| 0 <= j < fs.len() ==> (#[trigger] fs[j] matches SpecFrame::Goaway(v) ==> st.goaway matches Some(g)
        && g <= v)
    &&& forall|j: int| 0 <= j < fs.len() ==> (#[trigger] fs[j] matches SpecFrame::MaxPushId(v) ==> st.max_push_id matches
        Some(g) && g >= v)
    &&& st.goaway matches Some(g) ==> exists|j: int| 0 <= j < fs.len() && #[trigger] fs[j] == SpecFrame::Goaway(g)
    &&& st.max_push_id matches Some(g) ==> exists|j: int| 0 <= j < fs.len() && #[trigger] fs[j] == SpecFrame::MaxPushId(g)
}

/// A violating frame is `rfc_control`'s error.
proof fn lemma_ctrl_must(st: CtrlState, fs: Seq<SpecFrame>, r: Seq<u8>, fin: bool)
    requires
        ctrl_inv(st, fs),
    ensures
        ctrl_must(fs, r) matches Some(c) ==> rfc_control(r, st, fin).1 == Some(c),
{
    hide(rfc_frame_header);
    hide(rfc_varint_decode);
    hide(rfc_settings_pairs);
    if let Some((h, ty, len)) = rfc_frame_header(r) {
        let p = r.subrange(h as int, h + len);
        if ty == FRAME_GOAWAY && rfc_exact_varint(p) is Some && goaway_below(fs, rfc_exact_varint(p)->0) {
            let j = choose|j: int|
                0 <= j < fs.len() && (#[trigger] fs[j] matches SpecFrame::Goaway(v) && v < rfc_exact_varint(p)->0);
            assert(st.goaway->0 <= fs[j]->Goaway_0);
        }
        if ty == FRAME_MAX_PUSH_ID && rfc_exact_varint(p) is Some && max_push_above(fs, rfc_exact_varint(p)->0) {
            let j = choose|j: int|
                0 <= j < fs.len() && (#[trigger] fs[j] matches SpecFrame::MaxPushId(v) && v > rfc_exact_varint(p)->0);
            assert(st.max_push_id->0 >= fs[j]->MaxPushId_0);
        }
    }
}

/// A complete frame that closes nothing takes `rfc_control` to the next one.
proof fn lemma_ctrl_step(st: CtrlState, fs: Seq<SpecFrame>, r: Seq<u8>, fin: bool) -> (st2: CtrlState)
    requires
        ctrl_inv(st, fs),
        ctrl_must(fs, r) is None,
        !ctrl_ours(fs, r),
        rfc_frame_header(r) matches Some((h, _, len)) && r.len() >= h + len,
    ensures
        ({
            let (h, ty, len) = rfc_frame_header(r)->0;
            &&& rfc_frame_payload(ty, r.subrange(h as int, h + len)) matches Ok(f) && ctrl_inv(st2, fs.push(f))
            &&& rfc_control(r, st, fin).1 == rfc_control(r.skip(h + len), st2, fin).1
        }),
{
    hide(rfc_frame_header);
    hide(rfc_varint_decode);
    hide(rfc_settings_pairs);
    let (h, ty, len) = rfc_frame_header(r)->0;
    let p = r.subrange(h as int, h + len);
    assert(rfc_control_header_error(st, ty, len) is None);
    assert(rfc_frame_payload(ty, p) is Ok);
    let f = rfc_frame_payload(ty, p)->Ok_0;
    if let SpecFrame::Goaway(id) = f {
        if let Some(g) = st.goaway {
            let j = choose|j: int| 0 <= j < fs.len() && #[trigger] fs[j] == SpecFrame::Goaway(g);
            assert(!(fs[j]->Goaway_0 < id));
        }
    }
    if let SpecFrame::MaxPushId(id) = f {
        if let Some(g) = st.max_push_id {
            let j = choose|j: int| 0 <= j < fs.len() && #[trigger] fs[j] == SpecFrame::MaxPushId(g);
            assert(!(fs[j]->MaxPushId_0 > id));
        }
    }
    assert(rfc_control_frame(st, f) is Ok);
    let st2 = rfc_control_frame(st, f)->Ok_0.1;
    let fs2 = fs.push(f);
    assert(fs2[fs.len() as int] == f);
    assert forall|j: int| 0 <= j < fs.len() implies #[trigger] fs2[j] == fs[j] by {}
    assert(st2.goaway matches Some(g) ==> exists|j: int| 0 <= j < fs2.len() && #[trigger] fs2[j] == SpecFrame::Goaway(g)) by {
        if let Some(g) = st2.goaway {
            if !(f is Goaway) {
                let j = choose|j: int| 0 <= j < fs.len() && #[trigger] fs[j] == SpecFrame::Goaway(g);
                assert(fs2[j] == SpecFrame::Goaway(g));
            }
        }
    }
    assert(st2.max_push_id matches Some(g) ==> exists|j: int|
        0 <= j < fs2.len() && #[trigger] fs2[j] == SpecFrame::MaxPushId(g)) by {
        if let Some(g) = st2.max_push_id {
            if !(f is MaxPushId) {
                let j = choose|j: int| 0 <= j < fs.len() && #[trigger] fs[j] == SpecFrame::MaxPushId(g);
                assert(fs2[j] == SpecFrame::MaxPushId(g));
            }
        }
    }
    st2
}

/// After `k` frames that close nothing, `rfc_control` is at the rest.
proof fn lemma_ctrl_at(b: Seq<u8>, k: nat, fin: bool) -> (st: CtrlState)
    requires
        ctrl_at(b, k) is Some,
        forall|j: nat| j < k ==> #[trigger] ctrl_fine(b, j),
    ensures
        ctrl_inv(st, ctrl_at(b, k).unwrap().0),
        rfc_control(b, ctrl_init(), fin).1 == rfc_control(ctrl_at(b, k).unwrap().1, st, fin).1,
    decreases k,
{
    hide(rfc_control);
    hide(rfc_frame_payload);
    hide(rfc_frame_header);
    if k == 0 {
        ctrl_init()
    } else {
        let j = (k - 1) as nat;
        let st = lemma_ctrl_at(b, j, fin);
        assert(ctrl_fine(b, j));
        let (fs, r) = ctrl_at(b, j)->0;
        lemma_ctrl_step(st, fs, r, fin)
    }
}

/// A FIN on a control stream that breaks nothing else closes it.
proof fn lemma_ctrl_fin(b: Seq<u8>, k: nat)
    requires
        ctrl_at(b, k) is Some,
        forall|j: nat| #[trigger] ctrl_fine(b, j),
    ensures
        rfc_control(b, ctrl_init(), true).1 == Some(H3_CLOSED_CRITICAL_STREAM),
    decreases ctrl_at(b, k).unwrap().1.len(),
{
    let st = lemma_ctrl_at(b, k, true);
    let (fs, r) = ctrl_at(b, k)->0;
    assert(ctrl_fine(b, k));
    lemma_frame_header_bounds(r);
    if let Some((h, ty, len)) = rfc_frame_header(r) {
        if r.len() >= h + len {
            let _ = lemma_ctrl_step(st, fs, r, true);
            assert(ctrl_at(b, k + 1) is Some);
            lemma_ctrl_fin(b, k + 1);
        } else {
            assert(rfc_control_header_error(st, ty, len) is None);
        }
    }
}

/// `rfc_encoder_stream` or `rfc_decoder_stream`.
spec fn rfc_instrs(enc: bool, b: Seq<u8>) -> Result<nat, u64> {
    if enc {
        rfc_encoder_stream(b)
    } else {
        rfc_decoder_stream(b)
    }
}

/// After `k` allowed instructions the stream's error is the rest's.
proof fn lemma_instr_at(enc: bool, b: Seq<u8>, k: nat)
    requires
        instr_at(enc, b, k) is Some,
    ensures
        rfc_instrs(enc, instr_at(enc, b, k)->0) matches Err(c) ==> rfc_instrs(enc, b) == Err::<nat, u64>(c),
        rfc_instrs(enc, instr_at(enc, b, k)->0) is Ok ==> rfc_instrs(enc, b) is Ok,
    decreases k,
{
    hide(rfc_prefix_int);
    if k > 0 {
        lemma_instr_at(enc, b, (k - 1) as nat);
    }
}

/// A QPACK stream whose instructions all pass has no error of its own.
proof fn lemma_instr_fin(enc: bool, b: Seq<u8>, k: nat)
    requires
        instr_at(enc, b, k) is Some,
        forall|j: nat| #[trigger] instr_fine(enc, b, j),
    ensures
        rfc_instrs(enc, b) is Ok,
    decreases instr_at(enc, b, k)->0.len(),
{
    hide(rfc_prefix_int);
    let r = instr_at(enc, b, k)->0;
    let n: u8 = if enc { 5 } else { 6 };
    lemma_instr_at(enc, b, k);
    assert(instr_fine(enc, b, k));
    if r.len() > 0 {
        lemma_prefix_int_consumed(n, r);
        if rfc_prefix_int(n, r) is Value {
            assert(instr_at(enc, b, k + 1) is Some);
            lemma_instr_fin(enc, b, k + 1);
        }
    }
}

/// Every violation of a peer's unidirectional stream is `rfc_uni_stream`'s error.
proof fn lemma_uni_breaks(b: Seq<u8>, fin: bool, seen: SeenUni, c: u64)
    requires
        uni_breaks(b, fin, seen, c),
    ensures
        rfc_uni_stream(b, fin, seen).1 == Some(c),
{
    hide(rfc_control);
    hide(rfc_varint_decode);
    hide(ctrl_must);
    let (n, ty) = rfc_varint_decode(b)->0;
    let t = b.skip(n as int);
    if !(ty == STREAM_PUSH || rfc_duplicate(seen, ty)) {
        if ty == STREAM_CONTROL {
            if exists|k: nat| #[trigger] ctrl_breaks(t, k, c) {
                let k = choose|k: nat| #[trigger] ctrl_breaks(t, k, c);
                let st = lemma_ctrl_at(t, k, fin);
                lemma_ctrl_must(st, ctrl_at(t, k).unwrap().0, ctrl_at(t, k).unwrap().1, fin);
            } else {
                assert(ctrl_at(t, 0) is Some);
                lemma_ctrl_fin(t, 0);
            }
        } else {
            let enc = ty == STREAM_QPACK_ENCODER;
            if exists|k: nat| (#[trigger] instr_at(enc, t, k) matches Some(r) && instr_must(enc, r)) {
                let k = choose|k: nat| (#[trigger] instr_at(enc, t, k) matches Some(r) && instr_must(enc, r));
                lemma_instr_at(enc, t, k);
                if !(fin && c == H3_CLOSED_CRITICAL_STREAM && forall|j: nat| #[trigger] instr_fine(enc, t, j)) {
                } else {
                    assert(instr_fine(enc, t, k));
                }
            } else {
                assert(instr_at(enc, t, 0) is Some);
                lemma_instr_fin(enc, t, 0);
            }
        }
    }
}

proof fn lemma_add_body_quiet(acc: Seq<SpecReqEvent>, x: Seq<u8>)
    ensures
        no_internal(add_body(acc, x)) == no_internal(acc),
{
    let a = add_body(acc, x);
    if no_internal(a) {
        assert forall|i: int| 0 <= i < acc.len() implies !internal_head(#[trigger] acc[i]) by {
            assert(!internal_head(a[i]));
        }
    }
}

/// Events merged by `push_all` hide no head h3 answers itself.
pub proof fn lemma_push_all_quiet(s: Seq<SpecReqEvent>)
    requires
        no_internal(concat_bodies(s)),
    ensures
        no_internal(s),
    decreases s.len(),
{
    if s.len() > 0 {
        let a = concat_bodies(s.drop_last());
        let x = s.last();
        if let SpecReqEvent::BodyBytes(d) = x {
            lemma_add_body_quiet(a, d);
        } else {
            assert(a.push(x).last() == x);
            assert forall|i: int| 0 <= i < a.len() implies !internal_head(#[trigger] a[i]) by {
                assert(a.push(x)[i] == a[i]);
            }
        }
        lemma_push_all_quiet(s.drop_last());
        assert forall|i: int| 0 <= i < s.len() implies !internal_head(#[trigger] s[i]) by {
            if i < s.len() - 1 {
                assert(s.drop_last()[i] == s[i]);
            }
        }
    }
}

/// After `k` frames that close nothing, `rfc_req` is at the rest, no head answered by h3 among its events.
proof fn lemma_req_at(b: Seq<u8>, k: nat, fin: bool) -> (acc: Seq<SpecReqEvent>)
    requires
        req_at(b, k) is Some,
    ensures
        no_internal(acc),
        rfc_request_stream(b, fin) == rfc_req(req_at(b, k).unwrap().1, req_at(b, k).unwrap().0, acc, fin),
    decreases k,
{
    hide(rfc_frame_header);
    hide(rfc_headers);
    if k == 0 {
        Seq::empty()
    } else {
        let acc = lemma_req_at(b, (k - 1) as nat, fin);
        let (ph, r) = req_at(b, (k - 1) as nat)->0;
        let (h, ty, len) = rfc_frame_header(r)->0;
        let p = r.skip(h as int);
        if ty == FRAME_DATA {
            lemma_add_body_quiet(acc, p.take(len as int));
            add_body(acc, p.take(len as int))
        } else if ty == FRAME_HEADERS {
            acc.push(rfc_headers(ph, p.take(len as int))->Ok_0.0)
        } else {
            acc
        }
    }
}

/// Every violation of a request stream is `rfc_request_stream`'s error, after no head h3 answers itself.
proof fn lemma_req_breaks(b: Seq<u8>, fin: bool, k: nat, c: u64)
    requires
        req_breaks(b, fin, k, c),
    ensures
        rfc_request_stream(b, fin).1 == Some(ReqError::Connection(c)),
        no_internal(rfc_request_stream(b, fin).0),
{
    hide(rfc_frame_header);
    let acc = lemma_req_at(b, k, fin);
    let (ph, r) = req_at(b, k)->0;
    if let Some((h, ty, len)) = rfc_frame_header(r) {
        let p = r.skip(h as int);
        lemma_add_body_quiet(acc, p);
        if ty == FRAME_HEADERS && p.len() >= len {
            let q = p.take(len as int);
            if let Some(s) = rfc_section_start(q) {
                lemma_lines_code(q.skip(s as int), MAX_FIELD_SECTION_SIZE);
            }
        }
    }
}

/// With no head answered by h3, a request-stream connection error is the call's last output.
proof fn lemma_req_outs_close(
    id: u64,
    evs: Seq<SpecReqEvent>,
    tr: Seq<(Seq<u8>, Seq<u8>)>,
    c: u64,
    cx: Ctx,
    o: Seq<SpecOutput>,
)
    requires
        req_outs(id, evs, tr, Some(ReqError::Connection(c)), cx, o),
        no_internal(evs),
    ensures
        o.len() > 0 && o.last() == (SpecOutput::CloseConnection { code: c }),
    decreases evs.len(),
{
    if evs.len() > 0 {
        assert(!internal_head(evs[0]));
        let e2 = evs.skip(1);
        assert forall|i: int| 0 <= i < e2.len() implies !internal_head(#[trigger] e2[i]) by {
            assert(e2[i] == evs[i + 1]);
        }
        match evs[0] {
            SpecReqEvent::Trailers(t) => lemma_req_outs_close(id, e2, t, c, cx, o),
            _ => {
                let tr2 = if evs[0] is End {
                    Seq::empty()
                } else {
                    tr
                };
                lemma_req_outs_close(id, e2, tr2, c, cx, o.skip(1));
                assert(o.skip(1).last() == o.last());
            },
        }
    }
}

/// `h3_must_close` holds of `on_stream_data`'s step.
pub proof fn lemma_must_on_stream_data(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
    ensures
        h3_must_close(old, new, id, data, fin, outs_view(o1)),
{
    hide(rfc_uni_stream);
    hide(rfc_request_stream);
    hide(uni_breaks);
    hide(req_breaks);
    hide(req_outs);
    reveal(h3_must_close);
    lemma_added_empty(o1);
    let o = outs_view(o1);
    if !old.v_closed() && id % 4 == 2 {
        let (b, seen) = uni_input(old, id, data);
        assert forall|c: u64| #[trigger] uni_breaks(b, fin, seen, c) implies h3_closed_with(new, o, c) by {
            lemma_uni_breaks(b, fin, seen, c);
            assert(o[0] is CloseConnection);
        }
    }
    if !old.v_closed() && id % 4 == 0 && (old.v_req_receiving(id) || (!old.v_req_known(id) && !v_rejected_id(old, id))) {
        let b = req_input(old, id, data);
        let e0 = if old.v_req_receiving(id) {
            old.v_req_hist(id).1
        } else {
            Seq::<SpecReqEvent>::empty()
        };
        let t0 = if old.v_req_receiving(id) {
            old.v_req_hist(id).2
        } else {
            Seq::<(Seq<u8>, Seq<u8>)>::empty()
        };
        assert forall|k: nat, c: u64| #[trigger] req_breaks(b, fin, k, c) implies h3_closed_with(new, o, c) by {
            lemma_req_breaks(b, fin, k, c);
            let ev = new.v_req_hist(id).1;
            let ne = ev.skip(e0.len() as int);
            lemma_push_all_quiet(ev);
            assert forall|i: int| 0 <= i < ne.len() implies !internal_head(#[trigger] ne[i]) by {
                assert(ne[i] == ev[i + e0.len()]);
            }
            let cx = Ctx {
                fin,
                peer: old.v_peer_max_field_section(),
                send_open: v_state_before(old, id).send_open,
            };
            lemma_req_outs_close(id, ne, t0, c, cx, o);
            assert(o[o.len() - 1] is CloseConnection);
        }
    }
}

/// The statements above are not vacuous: a control stream that opens with a frame other than SETTINGS, a
/// CANCEL_PUSH after SETTINGS (one varint, or a payload that is not one: 0x40 alone), an Insert on the encoder stream and a request that opens with DATA are violations, and an empty stream is not one.
pub proof fn sat_h3_must(seen: SeenUni, c: u64)
    requires
        !seen.control && !seen.encoder,
    ensures
        uni_breaks(seq![0u8, 0x21, 0], false, seen, H3_MISSING_SETTINGS),
        uni_breaks(seq![0u8, 4, 0, 3, 1, 0x40], false, seen, H3_FRAME_ERROR),
        uni_breaks(seq![0u8, 4, 0, 3, 1, 0], false, seen, H3_ID_ERROR),
        uni_breaks(seq![2u8, 0xC0], false, seen, QPACK_ENCODER_STREAM_ERROR),
        uni_breaks(seq![0u8], true, seen, H3_CLOSED_CRITICAL_STREAM),
        req_breaks(seq![0u8, 0], false, 0, H3_FRAME_UNEXPECTED),
        !uni_breaks(Seq::empty(), true, seen, c),
        !req_breaks(Seq::empty(), true, 0, c),
{
    hide(uni_breaks);
    hide(req_breaks);
    lemma_cancel_push_breaks(0x40, seen);
    lemma_cancel_push_breaks(0, seen);
    lemma_sat_missing(seen);
    lemma_sat_short(seen, c);
}

/// `sat_h3_must`'s control stream that opens with a frame other than SETTINGS.
proof fn lemma_sat_missing(seen: SeenUni)
    requires
        !seen.control,
    ensures
        uni_breaks(seq![0u8, 0x21, 0], false, seen, H3_MISSING_SETTINGS),
{
    lemma_byte_varint(seq![0u8, 0x21, 0]);
    lemma_byte_varint(seq![0x21u8, 0]);
    lemma_byte_varint(seq![0u8]);
    let t = seq![0u8, 0x21, 0].skip(1);
    assert(t =~= seq![0x21u8, 0]);
    assert(t.skip(1) =~= seq![0u8]);
    assert(ctrl_at(t, 0) == Some((Seq::<SpecFrame>::empty(), t)));
    assert(ctrl_breaks(t, 0, H3_MISSING_SETTINGS));
}

/// `sat_h3_must`'s streams other than the CANCEL_PUSH ones and `lemma_sat_missing`'s.
proof fn lemma_sat_short(seen: SeenUni, c: u64)
    requires
        !seen.control && !seen.encoder,
    ensures
        uni_breaks(seq![2u8, 0xC0], false, seen, QPACK_ENCODER_STREAM_ERROR),
        uni_breaks(seq![0u8], true, seen, H3_CLOSED_CRITICAL_STREAM),
        req_breaks(seq![0u8, 0], false, 0, H3_FRAME_UNEXPECTED),
        !uni_breaks(Seq::empty(), true, seen, c),
        !req_breaks(Seq::empty(), true, 0, c),
{
    lemma_byte_varint(seq![0u8]);
    lemma_byte_varint(seq![2u8, 0xC0]);
    lemma_byte_varint(seq![0u8, 0]);
    let q = seq![2u8, 0xC0].skip(1);
    assert(q[0] == 0xC0u8);
    assert(0xC0u8 & 0xE0u8 != 0x20u8) by (bit_vector);
    assert(instr_at(true, q, 0) == Some(q));
    let z = seq![0u8].skip(1);
    assert(z.len() == 0);
    assert forall|j: nat| #[trigger] ctrl_fine(z, j) by {
        lemma_empty_ctrl(z, j);
    }
    assert(seq![0u8, 0].skip(1) =~= seq![0u8]);
    assert(req_at(seq![0u8, 0], 0) == Some((request::Phase::AwaitHeaders, seq![0u8, 0])));
}

/// A control stream's empty SETTINGS, then a CANCEL_PUSH whose 1-byte payload `x` is the varint 0 or a cut varint.
proof fn lemma_cancel_push_breaks(x: u8, seen: SeenUni)
    requires
        !seen.control,
        x == 0 || x == 0x40,
    ensures
        uni_breaks(
            seq![0u8, 4, 0, 3, 1, x],
            false,
            seen,
            if x == 0 {
                H3_ID_ERROR
            } else {
                H3_FRAME_ERROR
            },
        ),
{
    hide(rfc_varint_decode);
    let b = seq![0u8, 4, 0, 3, 1, x];
    let t = seq![4u8, 0, 3, 1, x];
    let r = seq![3u8, 1, x];
    let p = seq![x];
    let e = Seq::<u8>::empty();
    let c = if x == 0 {
        H3_ID_ERROR
    } else {
        H3_FRAME_ERROR
    };
    lemma_byte_varint(b);
    lemma_byte_varint(t);
    lemma_byte_varint(seq![0u8, 3, 1, x]);
    lemma_byte_varint(r);
    lemma_byte_varint(seq![1u8, x]);
    assert(b.skip(1) =~= t);
    assert(t.skip(1) =~= seq![0u8, 3, 1, x]);
    assert(t.skip(2) =~= r);
    assert(r.skip(1) =~= seq![1u8, x]);
    assert(t.subrange(2, 2) =~= e);
    assert(r.subrange(2, 3) =~= p);
    if x == 0 {
        lemma_byte_varint(p);
    } else {
        lemma_cut_varint(p);
    }
    assert(rfc_settings_pairs(e) == Some(Seq::<(u64, u64)>::empty()));
    assert(ctrl_at(t, 0) == Some((Seq::<SpecFrame>::empty(), t)));
    let fs = Seq::<SpecFrame>::empty().push(SpecFrame::Settings(Seq::empty()));
    assert(ctrl_at(t, 1) == Some((fs, r)));
    assert(ctrl_must(fs, r) == Some(c));
    assert(ctrl_fine(t, 0));
    assert(ctrl_breaks(t, 1, c));
}

/// 0x40 alone is a 2-byte varint cut after its first byte.
proof fn lemma_cut_varint(b: Seq<u8>)
    requires
        b == seq![0x40u8],
    ensures
        rfc_varint_decode(b) is None,
{
    assert(0x40u8 >> 6 == 1u8) by (bit_vector);
    assert(1u8 << 1u8 == 2u8) by (bit_vector);
}

/// A stream with no bytes has no frame past the first position.
proof fn lemma_empty_ctrl(z: Seq<u8>, j: nat)
    requires
        z.len() == 0,
    ensures
        ctrl_at(z, j) matches Some((_, r)) ==> r.len() == 0,
        ctrl_fine(z, j),
    decreases j,
{
    if j > 0 {
        lemma_empty_ctrl(z, (j - 1) as nat);
    }
}

/// A byte below 0x40 is a one-byte varint.
pub proof fn lemma_byte_varint(b: Seq<u8>)
    requires
        b.len() > 0,
        b[0] < 0x40,
    ensures
        rfc_varint_decode(b) == Some((1nat, b[0] as u64)),
{
    let v = b[0];
    assert(v >> 6 == 0 && (v & 0x3f) as u64 == v as u64) by (bit_vector)
        requires
            v < 0x40,
    ;
    assert(1u8 << 0u8 == 1u8) by (bit_vector);
    assert(b.subrange(1, 1).len() == 0);
}

} // verus!
