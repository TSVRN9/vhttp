//! Specs: responses.
use super::*;

verus! {

// =============================================================================
// Specs: responses
// =============================================================================

/// ":status"
pub open spec fn lit_status() -> Seq<u8> {
    seq![58u8, 115u8, 116u8, 97u8, 116u8, 117u8, 115u8]
}

pub open spec fn status_digits(s: u16) -> Seq<u8> {
    seq![(48 + s / 100) as u8, (48 + (s / 10) % 10) as u8, (48 + s % 10) as u8]
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3.2
//# This pseudo-
//# header field MUST be included in all responses; otherwise, the
//# response is malformed (see Section 4.1.2).
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3
//# Endpoints MUST NOT
//# generate pseudo-header fields other than those defined in this
//# document.
/// The field section we encode for `r`: `:status` first, then `r.headers` (which
/// `valid_response` keeps free of pseudo-headers).
pub open spec fn resp_fields(r: SpecResponse) -> Fields {
    seq![(lit_status(), status_digits(r.status))] + r.headers
}

pub open spec fn body_frames(b: Seq<u8>) -> Seq<u8> {
    if b.len() == 0 {
        Seq::empty()
    } else {
        spec_frame_bytes(FRAME_DATA, b)
    }
}

/// `data` carries `r`: a HEADERS frame whose payload decodes back to `resp_fields(r)`, then the
/// body as one DATA frame (none if empty); and the encoder's bound, at most `h3_resp_write_max(r)` bytes (a section of
/// at most `fields_size + 2`, ruling H34F-R6).
pub open spec fn response_wire(data: Seq<u8>, r: SpecResponse) -> bool {
    match rfc_frame_header(data) {
        Some((h, ty, len)) => {
            &&& data.len() <= crate::api::h3_resp_write_max(r)
            &&& ty == FRAME_HEADERS
            &&& h + len <= data.len()
            &&& rfc_decode_field_section(data.subrange(h as int, h + len)) == Ok::<Fields, u64>(
                resp_fields(r),
            )
            &&& data.skip(h + len) == body_frames(r.body)
        },
        None => false,
    }
}

/// Σ(name + value + 32) over the lines (RFC 9114 §4.2.2).
pub open spec fn fields_size(f: Fields) -> int
    decreases f.len(),
{
    if f.len() == 0 {
        0
    } else {
        fields_size(f.drop_last()) + field_line_size(f.last())
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.2.2
//# An implementation that
//# has received this parameter SHOULD NOT send an HTTP message header
//# that exceeds the indicated size, as the peer will likely refuse to
//# process it.
pub open spec fn fits_peer(peer: Option<u64>, n: int) -> bool {
    match peer {
        None => true,
        Some(l) => n <= l,
    }
}

/// The HEADERS and DATA frames of `r` can exceed `usize::MAX` bytes: the section is at most `fields_size + 2`, the body
/// `body.len()`, and each of the two frame headers 16 bytes. (Stated on the bound the writer checks.)
pub open spec fn h3_resp_wire_over(r: SpecResponse) -> bool {
    fields_size(resp_fields(r)) + 2 + r.body.len() + 32 > usize::MAX
}

/// One `StreamWrite` of `r` on `id`, with FIN if `fin` (the head and the body as the first piece; R5).
pub open spec fn one_response_f(o: Seq<SpecOutput>, id: u64, r: SpecResponse, fin: bool) -> bool {
    o.len() == 1 && match o[0] {
        SpecOutput::StreamWrite { stream_id, data, fin: f } => stream_id == id && f == fin && response_wire(
            data,
            r,
        ),
        _ => false,
    }
}

/// One `StreamWrite` of `r` on `id`, with FIN.
pub open spec fn one_response(o: Seq<SpecOutput>, id: u64, r: SpecResponse) -> bool {
    one_response_f(o, id, r, true)
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.1
//# DATA frames MUST be associated with an HTTP request or response.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.4
//# SETTINGS frames MUST NOT be sent on any stream other than the control stream.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.1
//# Each frame's payload MUST contain exactly the fields identified in its description.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.7
//# A server MUST NOT send a MAX_PUSH_ID frame.
/// The outputs of a body piece `data` on `id`: one `StreamWrite` of its DATA frame (none if empty), with FIN if `fin`;
/// nothing for an empty piece without FIN (R5).
pub open spec fn body_piece_outs(o: Seq<SpecOutput>, id: u64, data: Seq<u8>, fin: bool) -> bool {
    if data.len() == 0 && !fin {
        o == Seq::<SpecOutput>::empty()
    } else {
        o == seq![SpecOutput::StreamWrite { stream_id: id, data: body_frames(data), fin }]
    }
}

pub open spec fn empty_response(status: u16) -> SpecResponse {
    SpecResponse { status, headers: Seq::empty(), body: Seq::empty() }
}


} // verus!
