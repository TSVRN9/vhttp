//! The constants, specs and small lemmas of shell's `handler` that the modules below it read.
#![allow(unused_imports)]
use vstd::prelude::*;
use byteq::budget::{tick, Budget};
#[cfg(verus_keep_ghost)]  // the bound on a section's lines, read by the cost proof only
use byteq::chunks::MAX_LINES;
use h3::head::SecRequest;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use h3::conn::lit_head_method;
use h3::message::Response;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::message::{count_name, find_name, lit_connect, lit_cookie, lit_method, lookup, request_headers, rfc_validate_request};
#[allow(unused_imports)]
use h3::message::{SpecRequest, SpecRequestHead, SpecResponse};
use h3::qpack::field_section::FieldLine;
use h3::qpack::section::Section;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use loader::load::names::{covers, lemma_covers_len};
use loader::load::names::{Names, MAX_AUTHORITY};
use vstd::slice::slice_to_vec;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::conn::spec_responses::{fields_size, resp_fields};
#[cfg(verus_keep_ghost)]
use byteq::capvec::slot_bytes;
#[cfg(verus_keep_ghost)]
use crate::mem_ask::{lemma_line_size, m_answer, m_handler};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::mem_ask::sized;

verus! {

// Names and values are arrays of characters, not `b".."`: Verus knows nothing of what such a literal holds, so that no proof
// could tell `M_HEAD` from `M_GET`, or say that a request h3 decodes is a GET.
/// The shipped response's body, header name and header value (today's `crates/server` `response()`).
pub const RESPONSE_BODY: &'static [u8; 36] = b"hello from a verified HTTP/3 server\n";

pub const CT_NAME: &'static [u8; 12] = &[b'c', b'o', b'n', b't', b'e', b'n', b't', b'-', b't', b'y', b'p', b'e'];

pub const CT_VALUE: &'static [u8; 10] = &[b't', b'e', b'x', b't', b'/', b'p', b'l', b'a', b'i', b'n'];

/// The methods RFC 9110 §9.3 defines, in its order. `StaticHandler` serves the first two.
pub const M_GET: &'static [u8; 3] = &[b'G', b'E', b'T'];

pub const M_HEAD: &'static [u8; 4] = &[b'H', b'E', b'A', b'D'];

pub const M_POST: &'static [u8; 4] = &[b'P', b'O', b'S', b'T'];

pub const M_PUT: &'static [u8; 3] = &[b'P', b'U', b'T'];

pub const M_DELETE: &'static [u8; 6] = &[b'D', b'E', b'L', b'E', b'T', b'E'];

pub const M_CONNECT: &'static [u8; 7] = &[b'C', b'O', b'N', b'N', b'E', b'C', b'T'];

pub const M_OPTIONS: &'static [u8; 7] = &[b'O', b'P', b'T', b'I', b'O', b'N', b'S'];

pub const M_TRACE: &'static [u8; 5] = &[b'T', b'R', b'A', b'C', b'E'];

pub const ALLOW_NAME: &'static [u8; 5] = &[b'a', b'l', b'l', b'o', b'w'];

//= https://www.rfc-editor.org/rfc/rfc9110#section-5.6.1.1
//# In any production that uses the list construct, a sender MUST NOT generate empty list elements.
/// The methods `served_method` holds of (RFC 9110 §10.2.1: `Allow = #method`).
pub const ALLOW_VALUE: &'static [u8; 9] = &[b'G', b'E', b'T', b',', b' ', b'H', b'E', b'A', b'D'];

pub const IF_MATCH: &'static [u8; 8] = &[b'i', b'f', b'-', b'm', b'a', b't', b'c', b'h'];

pub const IF_NONE_MATCH: &'static [u8; 13] = &[b'i', b'f', b'-', b'n', b'o', b'n', b'e', b'-', b'm', b'a', b't', b'c', b'h'];

pub const STAR: &'static [u8; 1] = &[b'*'];

pub open spec fn served_method(m: Seq<u8>) -> bool {
    m == M_GET@ || m == M_HEAD@
}

/// The methods are h3's, letter for letter.
pub proof fn lemma_methods()
    ensures
        M_HEAD@ == lit_head_method(),
        M_CONNECT@ == lit_connect(),
        M_GET@ != M_HEAD@,
{
    assert(M_HEAD@ =~= lit_head_method());
    assert(M_CONNECT@ =~= lit_connect());
}

/// The methods RFC 9110 §9.3 defines (method names are case-sensitive, §9.1).
pub open spec fn rfc_method_known(m: Seq<u8>) -> bool {
    served_method(m) || m == M_POST@ || m == M_PUT@ || m == M_DELETE@ || m == M_CONNECT@ || m == M_OPTIONS@ || m == M_TRACE@
}

/// The values of the field lines named `n`, in order; joined by commas they are the field's value (RFC 9110 §5.3).
pub open spec fn field_values(h: Seq<(Seq<u8>, Seq<u8>)>, n: Seq<u8>) -> Seq<Seq<u8>>
    decreases h.len(),
{
    if h.len() == 0 {
        Seq::empty()
    } else {
        let v = field_values(h.drop_last(), n);
        if h.last().0 == n {
            v.push(h.last().1)
        } else {
            v
        }
    }
}

/// The field's value is `*`: one line, and that its value.
pub open spec fn is_star(v: Seq<Seq<u8>>) -> bool {
    v.len() == 1 && v[0] == STAR@
}

//= https://www.rfc-editor.org/rfc/rfc9110#section-13.2.2
//# A recipient cache or origin server MUST evaluate the request
//# preconditions defined by this specification in the following order:
//= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.1
//# When an origin server receives a request that selects a representation
//# and that request includes an If-Match header field, the origin server
//# MUST evaluate the If-Match condition per Section 13.2 prior to
//# performing the method.
//= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.1
//# An origin server MUST use the strong comparison function when
//# comparing entity tags for If-Match (Section 8.8.3.2), since the
//# client intends this precondition to prevent the method from being
//# applied if there have been any changes to the representation data.
//= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.2
//# When an origin server receives a request that selects a representation
//# and that request includes an If-None-Match header field, the origin
//# server MUST evaluate the If-None-Match condition per Section 13.2
//# prior to performing the method.
//= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.2
//# A recipient MUST use the weak comparison function when comparing
//# entity tags for If-None-Match (Section 8.8.3.2), since weak entity
//# tags can be used for cache validation even if there have been changes
//# to the representation data.
/// The status a GET or HEAD of a representation that exists and has neither an entity tag nor a modification date
/// gets from its preconditions (RFC 9110 §13.2.2). Step 1: If-Match is true for `*` alone, for no listed tag matches
/// by any comparison, and a false one is a 412. Steps 2, 4 and 5 (the date conditions, If-Range) are ignored for want
/// of a date and of Range support. Step 3: If-None-Match is false for `*` alone, which is a 304 for GET and HEAD.
pub open spec fn rfc_precondition(h: Seq<(Seq<u8>, Seq<u8>)>) -> u16 {
    let im = field_values(h, IF_MATCH@);
    let inm = field_values(h, IF_NONE_MATCH@);
    if im.len() > 0 && !is_star(im) {
        412
    } else if is_star(inm) {
        304
    } else {
        200
    }
}

/// `StaticHandler`'s status: 501 for a method RFC 9110 §9.3 does not define, 405 for one it defines and the
/// representation does not support (both before any precondition, §13.2.1), else the preconditions'.
pub open spec fn static_status(q: SpecRequest) -> u16 {
    if !rfc_method_known(q.method) {
        501
    } else if !served_method(q.method) {
        405
    } else {
        rfc_precondition(q.headers)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9110#section-15.4.5
//# The server generating a 304 response MUST generate any of the following header fields that would have been
//# sent in a 200 (OK) response to the same request:
//= https://www.rfc-editor.org/rfc/rfc9110#section-8.6
//# A server MAY send a Content-Length header field in a 304 (Not Modified) response to a conditional GET
//# request (Section 15.4.5); a server MUST NOT send Content-Length in such a response unless its field value
//# equals the decimal number of octets that would have been sent in the content of a 200 (OK) response to the
//# same request.
//= https://www.rfc-editor.org/rfc/rfc9110#section-10.2.1
//# An origin server MUST generate an Allow header field in a 405 (Method Not Allowed) response and MAY do so in
//# any other response.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.5.6
//# The origin server MUST generate an Allow header field in a 405 response containing a list of the target
//# resource's currently supported methods.
/// `StaticHandler`'s response: a 200 describes its content, a 405 lists the methods, the others carry the status alone
/// (a 304 would carry of the 200's fields only those of RFC 9110 §15.4.5, and the 200 has none of them).
pub open spec fn static_response(q: SpecRequest) -> SpecResponse {
    let status = static_status(q);
    SpecResponse {
        status,
        headers: if status == 200 {
            seq![(CT_NAME@, CT_VALUE@)]
        } else if status == 405 {
            seq![(ALLOW_NAME@, ALLOW_VALUE@)]
        } else {
            Seq::empty()
        },
        // ruling REJ-R1: a HEAD response has GET's status and headers and no content (RFC 9110 §9.3.2).
        body: if status == 200 && q.method != lit_head_method() {
            RESPONSE_BODY@
        } else {
            Seq::empty()
        },
    }
}

/// The response to `q` of a server whose certificate names `names`: 421 (RFC 9110 §15.5.20) for an authority they do not
/// cover, else the handler's.
pub open spec fn spec_answer(names: Seq<Seq<u8>>, q: SpecRequest) -> SpecResponse {
    if covers(names, q.authority) {
        static_response(q)
    } else {
        SpecResponse { status: 421, headers: Seq::empty(), body: Seq::empty() }
    }
}

} // verus!
