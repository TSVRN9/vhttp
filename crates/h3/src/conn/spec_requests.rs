//! Specs: request-stream delegation.
use super::*;

verus! {

// =============================================================================
// Specs: request-stream delegation
// =============================================================================

/// What a request-stream call's outputs depend on besides the events: the FIN flag, the peer's
/// SETTINGS_MAX_FIELD_SECTION_SIZE, and whether our sending part is still open.
pub struct Ctx {
    pub fin: bool,
    pub peer: Option<u64>,
    pub send_open: bool,
}

/// STOP_SENDING with `code`, unless the peer's sending part has ended.
pub open spec fn stop_outs(id: u64, code: u64, fin: bool) -> Seq<SpecOutput> {
    if fin {
        Seq::empty()
    } else {
        seq![SpecOutput::StopSending { stream_id: id, code }]
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.2
//# Malformed requests or responses that are
//# detected MUST be treated as a stream error of type H3_MESSAGE_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.1
//# Implementations SHOULD cancel requests by abruptly terminating any
//# directions of a stream that are still open.
/// The outputs of a stream error with code `c`: our sending part (if still open) reset, and reading aborted (unless
/// the peer's sending part has ended), with that code.
pub open spec fn abort_outs(id: u64, c: u64, cx: Ctx) -> Seq<SpecOutput> {
    (if cx.send_open {
        seq![SpecOutput::ResetStream { stream_id: id, code: c }]
    } else {
        Seq::empty()
    }) + stop_outs(id, c, cx.fin)
}

//= https://www.rfc-editor.org/rfc/rfc9110#section-5.4
//# A server that receives a request header field line, field value, or set of fields larger than it wishes to
//# process MUST respond with an appropriate 4xx (Client Error) status code.
/// `o` is what the connection outputs for the request machine's error `e`: nothing without one; a connection error
/// closes the connection; a stream error aborts the stream (`abort_outs`); a header section larger than we accept is
/// answered 431 (RFC 6585 §5: Request Header Fields Too Large).
pub open spec fn err_outs(id: u64, e: Option<ReqError>, cx: Ctx, o: Seq<SpecOutput>) -> bool {
    match e {
        None => o == Seq::<SpecOutput>::empty(),
        Some(ReqError::Connection(c)) => o == seq![SpecOutput::CloseConnection { code: c }],
        Some(ReqError::Stream(c)) => o == abort_outs(id, c, cx),
        Some(ReqError::HeadTooLarge) => answered_outs(id, 431, cx, o),
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# When the server does
//# not need to receive the remainder of the request, it MAY abort
//# reading the request stream, send a complete response, and cleanly
//# close the sending part of the stream.  The error code H3_NO_ERROR
//# SHOULD be used when requesting that the client stop sending on the
//# request stream.
/// A request the connection answers itself with `status` (no headers, no body), never passed to
/// the application: the response with FIN, then STOP_SENDING(H3_NO_ERROR) unless the request has
/// ended. If the peer's field-section limit doesn't admit it, the request is rejected instead;
/// if our sending part is already closed (peer STOP_SENDING), only reading is aborted.
pub open spec fn answered_outs(id: u64, status: u16, cx: Ctx, o: Seq<SpecOutput>) -> bool {
    let stop = stop_outs(id, H3_NO_ERROR, cx.fin);
    if !cx.send_open {
        o == stop
    } else if fits_peer(cx.peer, fields_size(resp_fields(empty_response(status)))) {
        o.len() == 1 + stop.len() && one_response(o.take(1), id, empty_response(status)) && o.skip(1)
            == stop
    } else {
        o == rejected_outs(id, cx.fin)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.1
//# When the server cancels a request without performing any application
//# processing, the request is considered "rejected".  The server SHOULD
//# abort its response stream with the error code H3_REQUEST_REJECTED.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.1
//# Servers MUST NOT use the H3_REQUEST_REJECTED error code for requests
//# that were partially or fully processed.
/// A request rejected without any of it reaching the application (the only uses: a new stream
/// at or above our GOAWAY ID, and a 501/421/431 the peer's limit doesn't admit).
pub open spec fn rejected_outs(id: u64, fin: bool) -> Seq<SpecOutput> {
    seq![SpecOutput::ResetStream { stream_id: id, code: H3_REQUEST_REJECTED }] + stop_outs(
        id,
        H3_REQUEST_REJECTED,
        fin,
    )
}

/// The head of a request the connection answers itself.
pub open spec fn internal_head(e: SpecReqEvent) -> bool {
    match e {
        SpecReqEvent::Head(SpecRequestHead::Connect { .. }) => true,
        SpecReqEvent::Head(SpecRequestHead::Request(r)) => !http_scheme(r.scheme),
        _ => false,
    }
}

pub open spec fn no_internal(s: Seq<SpecReqEvent>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> !internal_head(#[trigger] s[i])
}

pub open spec fn has_request(o: Seq<SpecOutput>) -> bool {
    exists|i: int| 0 <= i < o.len() && (#[trigger] o[i]) is Request
}

/// "HEAD"
pub open spec fn lit_head_method() -> Seq<u8> {
    seq![72u8, 69u8, 65u8, 68u8]
}

pub open spec fn is_head_request(o: SpecOutput) -> bool {
    match o {
        SpecOutput::Request { head, .. } => head.method == lit_head_method(),
        _ => false,
    }
}

/// `o` delivers a request whose method is HEAD.
pub open spec fn head_req(o: Seq<SpecOutput>) -> bool {
    exists|i: int| 0 <= i < o.len() && is_head_request(#[trigger] o[i])
}

//= https://www.rfc-editor.org/rfc/rfc9110#section-13.2.1
//# A server MUST ignore all received preconditions if its response to the same request without those
//# conditions, prior to processing the request content, would have been a status code other than a 2xx
//# (Successful) or 412 (Precondition Failed).
//= https://www.rfc-editor.org/rfc/rfc9110#section-9.3.6
//# A server MUST reject a CONNECT request that targets an empty or invalid port number, typically by responding
//# with a 400 (Bad Request) status code.
//= https://www.rfc-editor.org/rfc/rfc9110#section-6.5.1
//# A recipient MUST NOT merge a trailer field into a header section unless the recipient understands the
//# corresponding header field definition and that definition explicitly permits and defines how trailer field
//# values can be safely merged.
/// `o` is what the connection outputs for new request-machine events `evs` on stream `id`,
/// given the trailer section `tr` held from earlier calls, the machine's error `err` and the
/// call's context `cx`. A CONNECT is answered 501 (RFC 9110 §9.1: an unimplemented method) and a
/// scheme other than http/https 421 (RFC 9110 §15.5.20: Misdirected Request); either ends the
/// stream's processing, so later events and the error are not output. Trailers are held until
/// the end.
pub open spec fn req_outs(
    id: u64,
    evs: Seq<SpecReqEvent>,
    tr: Fields,
    err: Option<ReqError>,
    cx: Ctx,
    o: Seq<SpecOutput>,
) -> bool
    decreases evs.len(),
{
    if evs.len() == 0 {
        err_outs(id, err, cx, o)
    } else {
        match evs[0] {
            SpecReqEvent::Head(SpecRequestHead::Connect { .. }) => answered_outs(id, 501, cx, o),
            SpecReqEvent::Head(SpecRequestHead::Request(r)) => if !http_scheme(r.scheme) {
                answered_outs(id, 421, cx, o)
            } else {
                o.len() > 0 && o[0] == SpecOutput::Request { stream_id: id, head: r } && req_outs(
                    id,
                    evs.skip(1),
                    tr,
                    err,
                    cx,
                    o.skip(1),
                )
            },
            SpecReqEvent::BodyBytes(d) => o.len() > 0 && o[0] == SpecOutput::RequestBody {
                stream_id: id,
                data: d,
            } && req_outs(id, evs.skip(1), tr, err, cx, o.skip(1)),
            SpecReqEvent::Trailers(t) => req_outs(id, evs.skip(1), t, err, cx, o),
            SpecReqEvent::End => o.len() > 0 && o[0] == SpecOutput::RequestEnd {
                stream_id: id,
                trailers: tr,
            } && req_outs(id, evs.skip(1), Seq::empty(), err, cx, o.skip(1)),
        }
    }
}

pub open spec fn uni_err_outs(e: Option<u64>) -> Seq<SpecOutput> {
    match e {
        None => Seq::empty(),
        Some(c) => seq![SpecOutput::CloseConnection { code: c }],
    }
}


} // verus!
