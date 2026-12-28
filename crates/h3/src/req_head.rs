//! The request a stream's bytes carry (`rfc_request_head`), stated over the bytes alone, and that no later byte of the
//! stream changes it: what the server theorem says about the request the application is given.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::frame::*;
#[allow(unused_imports)]
use crate::message::*;
#[allow(unused_imports)]
use crate::request::*;

verus! {

/// The first event of a request stream, when it is a request for the application: not a CONNECT, and of a scheme this server
/// answers for (`http_scheme`); h3 answers the others itself (`h3_own::own_head`).
pub open spec fn head_of(evs: Seq<SpecReqEvent>) -> Option<SpecRequest> {
    if evs.len() > 0 {
        match evs[0] {
            SpecReqEvent::Head(SpecRequestHead::Request(r)) if http_scheme(r.scheme) => Some(r),
            _ => None,
        }
    } else {
        None
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# An HTTP message (request or response) consists of:
//#
//# 1.  the header section, including message control data, sent as a
//# single HEADERS frame,
/// The request for the application whose header section the bytes `b` of a request stream carry (`head_of`), once it has
/// arrived whole and is valid.
#[verifier::opaque]
pub open spec fn rfc_request_head(b: Seq<u8>) -> Option<SpecRequest> {
    head_of(rfc_request_stream(b, false).0)
}

/// Once there is a first event, no later frame changes it, except that content grows.
pub proof fn lemma_first_event(b: Seq<u8>, ph: Phase, acc: Seq<SpecReqEvent>, fin: bool)
    requires
        acc.len() > 0,
        acc[0] is Head,
    ensures
        rfc_req(b, ph, acc, fin).0.len() > 0,
        rfc_req(b, ph, acc, fin).0[0] == acc[0],
    decreases b.len(),
{
    hide(rfc_headers);
    lemma_frame_header_bounds(b);
    if let Some((h, ty, len)) = rfc_frame_header(b) {
        let p = b.skip(h as int);
        if rfc_req_header_error(ph, ty, len) is Some {
        } else if ty == FRAME_DATA {
            if !data_over(ph, min_len(len, p)) && p.len() >= len {
                lemma_first_event(p.skip(len as int), sub_cl(ph, len), add_body(acc, p.take(len as int)), fin);
            }
        } else if p.len() < len {
        } else if ty == FRAME_HEADERS {
            if let Ok((ev, ph2)) = rfc_headers(ph, p.take(len as int)) {
                lemma_first_event(p.skip(len as int), ph2, acc.push(ev), fin);
            }
        } else {
            lemma_first_event(p.skip(len as int), ph, acc, fin);
        }
    }
}

/// Before the header section, a stream carries no event but the header section's own; with it, whatever follows and
/// whether the stream has ended, the first event is the same.
proof fn lemma_head_stays(b: Seq<u8>, d: Seq<u8>, f0: bool, f1: bool)
    ensures
        head_of(rfc_request_stream(b, f0).0) is Some ==> head_of(rfc_request_stream(b + d, f1).0) == head_of(
            rfc_request_stream(b, f0).0,
        ),
    decreases b.len(),
{
    hide(rfc_headers);
    let none = Seq::<SpecReqEvent>::empty();
    let ph = Phase::AwaitHeaders;
    lemma_frame_header_bounds(b);
    if let Some((h, ty, len)) = rfc_frame_header(b) {
        lemma_frame_header_prefix(b, d);
        let p = b.skip(h as int);
        let q = (b + d).skip(h as int);
        assert(q =~= p + d);
        if rfc_req_header_error(ph, ty, len) is None && ty != FRAME_DATA && p.len() >= len {
            assert(q.take(len as int) =~= p.take(len as int));
            assert(q.skip(len as int) =~= p.skip(len as int) + d);
            if ty == FRAME_HEADERS {
                if let Ok((ev, ph2)) = rfc_headers(ph, p.take(len as int)) {
                    assert(ev is Head) by {
                        reveal(rfc_headers);
                    }
                    lemma_first_event(p.skip(len as int), ph2, none.push(ev), f0);
                    lemma_first_event(q.skip(len as int), ph2, none.push(ev), f1);
                }
            } else {
                lemma_head_stays(p.skip(len as int), d, f0, f1);
            }
        }
    }
}

/// The request stays the one it is as more bytes arrive.
pub proof fn lemma_request_head_stays(b: Seq<u8>, d: Seq<u8>)
    ensures
        rfc_request_head(b) is Some ==> rfc_request_head(b + d) == rfc_request_head(b),
{
    reveal(rfc_request_head);
    lemma_head_stays(b, d, false, false);
}

/// No request is there before its first byte.
pub proof fn lemma_request_head_some(b: Seq<u8>)
    ensures
        rfc_request_head(b) is Some ==> b.len() > 0,
{
    reveal(rfc_request_head);
    if b.len() == 0 {
        assert(rfc_varint_decode(b) is None);
        assert(rfc_frame_header(b) is None);
    }
}

/// Whether the stream has ended does not matter to the request.
pub proof fn lemma_request_head_fin(b: Seq<u8>, fin: bool)
    ensures
        head_of(rfc_request_stream(b, fin).0) == rfc_request_head(b),
{
    reveal(rfc_request_head);
    lemma_head_stays(b, Seq::empty(), fin, false);
    lemma_head_stays(b, Seq::empty(), false, fin);
    assert(b + Seq::<u8>::empty() =~= b);
}

} // verus!
