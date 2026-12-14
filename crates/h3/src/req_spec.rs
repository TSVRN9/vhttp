//! 9b5 P8, the spec half (F-H3 H3-2): `rfc_request_stream` resumed from a request stream machine that holds no payload
//! byte. The machine keeps a frame-header token (at most 15 bytes, fed one at a time) and a payload mode: skipped
//! (unknown frame), passed on as content (DATA), or decoded as it arrives (HEADERS: the payload bytes so far `q`, kept
//! only as ghost; the exec decoder's state is `sec_run` over them). `rest2` is the stream from the next bytes on in
//! that state, and `split2` states that it is `rfc_request_stream` of everything received, for every future suffix.
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::frame::*;
#[allow(unused_imports)]
use crate::limits::*;
#[allow(unused_imports)]
use crate::request::*;
#[allow(unused_imports)]
use wire::varint::*;
use vstd::prelude::*;

verus! {

/// What the bytes after the token belong to: frames, or the rest of an `n`-byte payload that is skipped (unknown
/// frame), passed on as content (DATA) or decoded (HEADERS).
pub enum SMode {
    Frames,
    Unknown(u64),
    Data(u64),
    Headers(u64),
}

/// The stream after `n` more bytes of a HEADERS payload whose first bytes were `q` (`rfc_req`'s HEADERS case).
pub open spec fn rfc_hdr(q: Seq<u8>, n: u64, ph: Phase, acc: Seq<SpecReqEvent>, b: Seq<u8>, f: bool) -> (
    Seq<SpecReqEvent>,
    Option<ReqError>,
) {
    if b.len() < n {
        (acc, crate::request::cut(f))
    } else {
        match rfc_headers(ph, q + b.take(n as int)) {
            Err(e) => (acc, Some(e)),
            Ok((ev, ph2)) => rfc_req(b.skip(n as int), ph2, acc.push(ev), f),
        }
    }
}

/// The stream from `b` on, in mode `m` (`q`: the HEADERS payload so far), phase `ph`, after events `acc`.
pub open spec fn rest2(m: SMode, q: Seq<u8>, ph: Phase, acc: Seq<SpecReqEvent>, b: Seq<u8>, f: bool) -> (
    Seq<SpecReqEvent>,
    Option<ReqError>,
) {
    match m {
        SMode::Frames => rfc_req(b, ph, acc, f),
        SMode::Unknown(n) => rfc_skip(b, n, ph, acc, f),
        SMode::Data(n) => rfc_data(b, n, ph, acc, f),
        SMode::Headers(n) => rfc_hdr(q, n, ph, acc, b, f),
    }
}

/// For every suffix `t`, the spec of `all + t` is the stream from the token `tok` and `t` on.
pub open spec fn split2(all: Seq<u8>, acc: Seq<SpecReqEvent>, m: SMode, q: Seq<u8>, ph: Phase, tok: Seq<u8>) -> bool {
    forall|t: Seq<u8>, f: bool| #[trigger] rfc_request_stream(all + t, f) == rest2(m, q, ph, acc, tok + t, f)
}

/// The state's shape: the token is an incomplete frame header and holds bytes only between frames; a payload mode has
/// bytes to come; DATA only in the content, HEADERS never after the trailers.
pub open spec fn mode_ok2(m: SMode, ph: Phase, tok: Seq<u8>) -> bool {
    match m {
        SMode::Frames => rfc_frame_header(tok) is None,
        SMode::Unknown(n) => n > 0 && tok.len() == 0,
        SMode::Data(n) => n > 0 && tok.len() == 0 && ph is Body,
        SMode::Headers(n) => n > 0 && tok.len() == 0 && !(ph is Trailers),
    }
}

/// The result when the bytes end here: only a FIN at a frame boundary ends the message.
pub open spec fn end2(m: SMode, ph: Phase, acc: Seq<SpecReqEvent>, tlen: nat, f: bool) -> (
    Seq<SpecReqEvent>,
    Option<ReqError>,
) {
    if f && m is Frames && tlen == 0 {
        rfc_end(ph, acc)
    } else {
        (acc, crate::request::cut(f))
    }
}

/// A frame's start, decided from its header alone: its error, or the mode its payload is read in.
pub open spec fn dispatch(ty: u64, len: u64, ph: Phase, acc: Seq<SpecReqEvent>, t: Seq<u8>, f: bool) -> (
    Seq<SpecReqEvent>,
    Option<ReqError>,
) {
    if rfc_req_header_error(ph, ty, len) is Some {
        (acc, rfc_req_header_error(ph, ty, len))
    } else if ty == FRAME_DATA {
        rfc_data(t, len, ph, acc, f)
    } else if ty == FRAME_HEADERS {
        rfc_hdr(Seq::empty(), len, ph, acc, t, f)
    } else {
        rfc_skip(t, len, ph, acc, f)
    }
}

/// With nothing more, the state's stream is `end2`.
pub proof fn lemma_end2(m: SMode, q: Seq<u8>, ph: Phase, acc: Seq<SpecReqEvent>, tok: Seq<u8>, f: bool)
    requires
        mode_ok2(m, ph, tok),
    ensures
        rest2(m, q, ph, acc, tok + Seq::empty(), f) == end2(m, ph, acc, tok.len(), f),
{
    assert(tok + Seq::<u8>::empty() =~= tok);
    match m {
        SMode::Frames => {},
        SMode::Unknown(n) => {},
        SMode::Data(n) => {
            assert(min_len(n, tok) == 0);
            assert(tok.take(0) =~= Seq::<u8>::empty());
        },
        SMode::Headers(n) => {},
    }
}

/// A byte that completes a frame header ends the token: the header is all of it.
pub proof fn lemma_tok_push(tok: Seq<u8>, x: u8)
    requires
        rfc_frame_header(tok) is None,
        rfc_frame_header(tok.push(x)) is Some,
    ensures
        rfc_frame_header(tok.push(x))->Some_0.0 == tok.len() + 1,
{
    let b = tok.push(x);
    lemma_decode_len_bounds(b);
    match rfc_varint_decode(tok) {
        None => {
            // the first varint ends at the new byte, so nothing is left for the second
            if tok.len() > 0 {
                assert(b[0] == tok[0]);
            }
            let n1 = rfc_varint_decode(b)->Some_0.0;
            assert(n1 == b.len());
            assert(b.skip(n1 as int).len() == 0);
        },
        Some((n1, _)) => {
            lemma_decode_prefix(tok, seq![x]);
            assert(tok + seq![x] =~= b);
            lemma_decode_len_bounds(tok);
            let r = tok.skip(n1 as int);
            assert(b.skip(n1 as int) =~= r.push(x));
            assert(rfc_varint_decode(r) is None);
            lemma_decode_len_bounds(r.push(x));
            if r.len() > 0 {
                assert(r.push(x)[0] == r[0]);
            }
        },
    }
}

/// A frame whose header is all of `b`, followed by `t`: decided by `dispatch`.
pub proof fn lemma_dispatch(b: Seq<u8>, ph: Phase, acc: Seq<SpecReqEvent>, ty: u64, len: u64, t: Seq<u8>, f: bool)
    requires
        rfc_frame_header(b) == Some((b.len(), ty, len)),
    ensures
        rfc_req(b + t, ph, acc, f) == dispatch(ty, len, ph, acc, t, f),
{
    hide(rfc_headers);
    hide(rfc_end);
    lemma_frame_header_prefix(b, t);
    assert((b + t).skip(b.len() as int) =~= t);
    assert(b.skip(b.len() as int) =~= Seq::<u8>::empty());
    lemma_frame_at(b, ph, acc, b.len(), ty, len, t, f);
    assert(Seq::<u8>::empty() + t =~= t);
    if rfc_req_header_error(ph, ty, len) is None && ty == FRAME_HEADERS {
        assert(Seq::<u8>::empty() + t.take(len as int) =~= t.take(len as int));
    }
}

/// Feeding `c` (at most what the payload still needs) moves it from the input to the payload so far.
pub proof fn lemma_hdr_feed(q: Seq<u8>, n: u64, ph: Phase, acc: Seq<SpecReqEvent>, c: Seq<u8>, t: Seq<u8>, f: bool)
    requires
        c.len() <= n,
    ensures
        rfc_hdr(q, n, ph, acc, c + t, f) == rfc_hdr(q + c, (n - c.len()) as u64, ph, acc, t, f),
{
    hide(rfc_headers);
    let k = (n - c.len()) as u64;
    if (c + t).len() >= n {
        assert((c + t).take(n as int) =~= c + t.take(k as int));
        assert(q + (c + t.take(k as int)) =~= (q + c) + t.take(k as int));
        assert((c + t).skip(n as int) =~= t.skip(k as int));
    }
}

/// A complete HEADERS payload `q`, followed by `t`.
pub proof fn lemma_hdr_done(q: Seq<u8>, ph: Phase, acc: Seq<SpecReqEvent>, t: Seq<u8>, f: bool)
    ensures
        rfc_hdr(q, 0, ph, acc, t, f) == match rfc_headers(ph, q) {
            Err(e) => (acc, Some(e)),
            Ok((ev, ph2)) => rfc_req(t, ph2, acc.push(ev), f),
        },
{
    hide(rfc_headers);
    assert(t.take(0) =~= Seq::<u8>::empty());
    assert(q + Seq::<u8>::empty() =~= q);
    assert(t.skip(0) =~= t);
}

/// `split2` moves past `c` when the state's stream on `c` followed by anything is the new state's on the rest.
pub proof fn lemma_split_step(
    all: Seq<u8>,
    acc: Seq<SpecReqEvent>,
    m: SMode,
    q: Seq<u8>,
    ph: Phase,
    tok: Seq<u8>,
    c: Seq<u8>,
    acc1: Seq<SpecReqEvent>,
    m1: SMode,
    q1: Seq<u8>,
    ph1: Phase,
    tok1: Seq<u8>,
)
    requires
        split2(all, acc, m, q, ph, tok),
        forall|t: Seq<u8>, f: bool| #[trigger]
            rest2(m, q, ph, acc, tok + (c + t), f) == rest2(m1, q1, ph1, acc1, tok1 + t, f),
    ensures
        split2(all + c, acc1, m1, q1, ph1, tok1),
{
    assert forall|t: Seq<u8>, f: bool| #[trigger]
        rfc_request_stream((all + c) + t, f) == rest2(m1, q1, ph1, acc1, tok1 + t, f) by {
        assert(all + (c + t) =~= (all + c) + t);
        assert(rfc_request_stream(all + (c + t), f) == rest2(m, q, ph, acc, tok + (c + t), f));
        assert(rest2(m, q, ph, acc, tok + (c + t), f) == rest2(m1, q1, ph1, acc1, tok1 + t, f));
    }
}

/// `split2` with an error decided on `c`: every continuation reports it.
pub proof fn lemma_split_err(
    all: Seq<u8>,
    acc: Seq<SpecReqEvent>,
    m: SMode,
    q: Seq<u8>,
    ph: Phase,
    tok: Seq<u8>,
    c: Seq<u8>,
    acc1: Seq<SpecReqEvent>,
    e: ReqError,
)
    requires
        split2(all, acc, m, q, ph, tok),
        forall|t: Seq<u8>, f: bool| #[trigger] rest2(m, q, ph, acc, tok + (c + t), f) == (acc1, Some(e)),
    ensures
        forall|t: Seq<u8>, f: bool| #[trigger] rfc_request_stream((all + c) + t, f) == (acc1, Some(e)),
{
    assert forall|t: Seq<u8>, f: bool| #[trigger] rfc_request_stream((all + c) + t, f) == (acc1, Some(e)) by {
        assert(all + (c + t) =~= (all + c) + t);
        assert(rest2(m, q, ph, acc, tok + (c + t), f) == (acc1, Some(e)));
    }
}


// =============================================================================
// Acceptance clauses (rule 5): each is the error the RFC 9114 transcription reports (§4.1 frame sequence, §4.1.2
// malformed messages, §7.1 frame layout, §7.2 frame types, §4.2 field validation, RFC 9204 §4.5 decoding, through
// `rfc_request_stream`, `rest2` and `rfc_headers`), so a stricter refusal fails the proof.
// =============================================================================

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# Receipt of an invalid sequence of frames MUST be treated as a
//# connection error of type H3_FRAME_UNEXPECTED.  In particular, a DATA
//# frame before any HEADERS frame, or a HEADERS or DATA frame after the
//# trailing HEADERS frame, is considered invalid.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.2
//# Malformed requests or responses that are
//# detected MUST be treated as a stream error of type H3_MESSAGE_ERROR.
/// `e` is the error the request stream's spec reports for the bytes `all` (and the FIN when `fin`).
pub open spec fn allowed_req_err(all: Seq<u8>, fin: bool, e: ReqError) -> bool {
    rfc_request_stream(all, fin).1 == Some(e)
}

/// `allowed_req_err` is not vacuous: no byte and no FIN is no error.
proof fn lemma_allowed_req_err_rejects()
    ensures
        !allowed_req_err(Seq::empty(), false, ReqError::Stream(H3_MESSAGE_ERROR)),
{
    lemma_empty_hdr();
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-7.1
//# When a stream terminates cleanly, if the last frame on the stream was
//# truncated, this MUST be treated as a connection error of type
//# H3_FRAME_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# Receipt of an invalid sequence of frames MUST be treated as a
//# connection error of type H3_FRAME_UNEXPECTED.  In particular, a DATA
//# frame before any HEADERS frame, or a HEADERS or DATA frame after the
//# trailing HEADERS frame, is considered invalid.
/// `e` is the error every continuation of `b` reports from the state (`m`, `q`, `ph`, `acc`).
pub open spec fn allowed_rest_err(m: SMode, q: Seq<u8>, ph: Phase, acc: Seq<SpecReqEvent>, b: Seq<u8>, e: ReqError) -> bool {
    forall|t: Seq<u8>, f: bool| rest2(m, q, ph, acc, b + t, f).1 == Some(e)
}

/// `allowed_rest_err` is not vacuous: between frames, with nothing received, no continuation is forced to fail.
proof fn lemma_allowed_rest_err_rejects()
    ensures
        !allowed_rest_err(
            SMode::Frames,
            Seq::empty(),
            Phase::AwaitHeaders,
            Seq::empty(),
            Seq::empty(),
            ReqError::Stream(H3_MESSAGE_ERROR),
        ),
{
    lemma_empty_hdr();
    let e = Seq::<u8>::empty();
    assert(e + e =~= e);
    assert(rest2(SMode::Frames, e, Phase::AwaitHeaders, Seq::empty(), e + e, false).1 is None);
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.2
//# Malformed requests or responses that are
//# detected MUST be treated as a stream error of type H3_MESSAGE_ERROR.
/// `e` is the error a complete HEADERS payload `q` is in phase `ph`.
pub open spec fn allowed_hdr_err(ph: Phase, q: Seq<u8>, e: ReqError) -> bool {
    rfc_headers(ph, q) == Err::<(SpecReqEvent, Phase), ReqError>(e)
}

/// `allowed_hdr_err` is not vacuous: a section after the trailers is never a malformed message (it is a
/// connection error, §4.1), whatever its bytes.
proof fn lemma_allowed_hdr_err_rejects()
    ensures
        !allowed_hdr_err(Phase::Trailers { cl_left: None }, Seq::empty(), ReqError::Stream(H3_MESSAGE_ERROR)),
{
}

proof fn lemma_empty_hdr()
    ensures
        rfc_frame_header(Seq::empty()) is None,
{
    lemma_decode_len_bounds(Seq::empty());
}

} // verus!
