//! The request handler (design §9.2): what answers a request. The shipped default is the verified `StaticHandler`
//! (fill SH-*); a user-supplied handler is the user's program, outside this program's theorem, so the trait states
//! only its cost: the server's guarantee covers what it does with whatever response the handler returns.
use vstd::prelude::*;

use byteq::budget::Budget;
use byteq::list::{copied, List};
use h3::head::SecRequest;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use h3::conn::lit_head_method;
use h3::message::Response;
use h3::qpack::field_section::FieldLine;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::conn::spec_responses::{fields_size, resp_fields};

verus! {

/// What one `respond` may tick (§7.5: set with headroom; a fill may lower it, never raise it without a ruling). The
/// response's bytes are charged where they are sent (`send_response`, `O(d_resp + log n)`).
pub closed spec fn c_resp() -> nat {
    0x1_0000
}

//= https://www.rfc-editor.org/rfc/rfc9110#section-2.3
//# At a minimum, a recipient MUST be able to parse and process protocol element lengths that are at least as
//# long as the values that it generates for those same protocol elements in other messages.
/// `c_resp`'s value, and a response's section is within the size h3 accepts in a request.
pub proof fn lemma_c_resp_value()
    ensures
        c_resp() == 0x1_0000,
        RESP_MAX <= h3::limits::MAX_FIELD_SECTION_SIZE,
{
}

/// The largest response a handler returns, its field section's decoded size and its body (rule 7: `send_response`'s
/// cost is in the response's bytes, so a unit's cost needs them bounded).
pub const RESP_MAX: u64 = 0x400;

/// A response's bytes, as `QuicServerApi::send_response`'s cost counts them.
pub open spec fn resp_size(r: Response) -> int {
    fields_size(resp_fields(r@)) + r.body@.len()
}

pub trait Handler {
    /// The response to `req` (the head h3 delivers, `Output::Request`'s); no functional ensures (a user handler is the
    /// user's program, §9.2), only its cost and its size.
    fn respond(&mut self, req: &SecRequest, Tracked(b): Tracked<&mut Budget>) -> (r: Response)
        requires
            req.wf(),
            old(b).n() >= c_resp(),
        ensures
            old(b).n() - final(b).n() <= c_resp(),
            resp_size(r) <= RESP_MAX,
    ;
}

/// The shipped response's body, header name and header value (today's `crates/server` `response()`).
pub const RESPONSE_BODY: &'static [u8; 36] = b"hello from a verified HTTP/3 server\n";

pub const CT_NAME: &'static [u8; 12] = b"content-type";

pub const CT_VALUE: &'static [u8; 10] = b"text/plain";

/// The verified default handler (§9.2): the fixed response, whatever the request, without its content for a HEAD
/// request (RFC 9110 §9.3.2); its copies cost at most `c_resp()`.
pub struct StaticHandler;

impl Handler for StaticHandler {
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.3
    //# A recipient MUST ignore If-Modified-Since if the request contains an If-None-Match header field; the
    //# condition in If-None-Match is considered to be a more accurate replacement for the condition in If-
    //# Modified-Since, and the two are only combined for the sake of interoperating with older
    //# intermediaries that might not implement If-None-Match.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.3
    //# A recipient MUST ignore the If-Modified-Since header field if the received field value is not a
    //# valid HTTP-date, the field value has more than one member, or if the request method is neither GET
    //# nor HEAD.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.3
    //# A recipient MUST ignore the If-Modified-Since header field if the resource does not have a
    //# modification date available.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.4
    //# A recipient MUST ignore If-Unmodified-Since if the request contains an If-Match header field; the
    //# condition in If-Match is considered to be a more accurate replacement for the condition in
    //# If-Unmodified- Since, and the two are only combined for the sake of interoperating with older
    //# intermediaries that might not implement If-Match.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.4
    //# A recipient MUST ignore the If-Unmodified-Since header field if the received field value is not a
    //# valid HTTP-date (including when the field value appears to be a list of dates).
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.4
    //# A recipient MUST ignore the If-Unmodified-Since header field if the resource does not have a
    //# modification date available.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.5
    //# A server MUST ignore an If- Range header field received in a request that does not contain a Range
    //# header field.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.5
    //# An origin server MUST ignore an If-Range header field received in a request for a target resource
    //# that does not support Range requests.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.5
    //# A recipient of an If-Range header field MUST ignore the Range header field if the If-Range condition
    //# evaluates to false.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-13.2.1
    //# Likewise, a server MUST ignore the conditional request header fields defined by this specification
    //# when received with a request method that does not involve the selection or modification of a
    //# selected representation, such as CONNECT, OPTIONS, or TRACE.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-14.2
    //# A server MUST ignore a Range header field received with a request method that is unrecognized or for
    //# which range handling is not defined.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-14.2
    //# An origin server MUST ignore a Range header field that contains a range unit it does not understand.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-14.4
    //# A server MUST ignore a Content-Range header field received in a request with a method for which
    //# Content-Range support is not defined.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-8.7
    //# An origin server that receives a Content-Location field in a request message MUST treat the
    //# information as transitory request context rather than as metadata to be saved verbatim as part of
    //# the representation.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-8.7
    //# However, an origin server MUST NOT use such context information to alter the request semantics.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-3.3
    //# As a result, a server MUST NOT assume that two requests on the same connection are from the same
    //# user agent unless the connection is secured and specific to that agent.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-2.2
    //# A sender MUST NOT generate protocol elements that do not match the grammar defined by the
    //# corresponding ABNF rules.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-2.2
    //# Within a given message, a sender MUST NOT generate protocol elements or syntax alternatives that are
    //# only allowed to be generated by participants in other roles (i.e., a role that the sender does not
    //# have for that message).
    //= https://www.rfc-editor.org/rfc/rfc9110#section-5.3
    //# This means that, aside from the well-known exception noted below, a sender MUST NOT generate
    //# multiple field lines with the same name in a message (whether in the headers or trailers) or append
    //# a field line when a field line of the same name already exists in the message, unless that field's
    //# definition allows multiple field line values to be recombined as a comma-separated list (i.e., at
    //# least one alternative of the field's definition allows a comma-separated list, such as an ABNF rule
    //# of #(values) defined in Section 5.6.1).
    //= https://www.rfc-editor.org/rfc/rfc9110#section-6.6.1
    //# An origin server without a clock MUST NOT generate a Date header field.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-8.8.2.1
    //# An origin server without a clock MUST NOT generate a Last-Modified date for a response unless that
    //# date value was assigned to the resource by some other system (presumably one with a clock).
    //= https://www.rfc-editor.org/rfc/rfc9110#section-9.3.4
    //# An origin server MUST NOT send a validator field (Section 8.8), such as an ETag or Last-Modified
    //# field, in a successful response to PUT unless the request's representation data was saved without
    //# any transformation applied to the content (i.e., the resource's new representation data is identical
    //# to the content received in the PUT request) and the validator field value reflects the new
    //# representation.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-8.6
    //# A server MAY send a Content-Length header field in a response to a HEAD request (Section 9.3.2); a
    //# server MUST NOT send Content-Length in such a response unless its field value equals the decimal
    //# number of octets that would have been sent in the content of a response if the same request had used
    //# the GET method.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-9.1
    //# All general-purpose servers MUST support the methods GET and HEAD.
    //= https://www.rfc-editor.org/rfc/rfc9110#section-9.3.2
    //# The HEAD method is identical to GET except that the server MUST NOT send content in the response.
    /// The response reads nothing of the request but whether its method is HEAD, so every field the rules above have a
    /// server ignore is ignored.
    fn respond(&mut self, req: &SecRequest, Tracked(b): Tracked<&mut Budget>) -> (r: Response)
        ensures
            r.status == 200,
            r.headers@.len() == 1,
            r.headers@[0].name@ == CT_NAME@,
            r.headers@[0].value@ == CT_VALUE@,
            // ruling REJ-R1: a HEAD response has GET's status and headers and no content (RFC 9110 §9.3.2).
            r.body@ == (if req@.method == lit_head_method() { Seq::<u8>::empty() } else { RESPONSE_BODY@ }),
    {
        let mut headers = List::with_capacity(1);
        headers.push(
            FieldLine { name: copied(CT_NAME.as_slice(), Tracked(b)), value: copied(CT_VALUE.as_slice(), Tracked(b)) },
        );
        let body = if req.is_head_method() { Vec::new() } else { copied(RESPONSE_BODY.as_slice(), Tracked(b)) };
        let r = Response { status: 200, headers, body };
        proof {
            let f = resp_fields(r@);
            assert(f.len() == 2);
            assert(f.drop_last().drop_last() =~= Seq::<(Seq<u8>, Seq<u8>)>::empty());
            reveal_with_fuel(fields_size, 3);
            assert(fields_size(f) == 42 + 54);
        }
        r
    }
}

/// `Handler` is satisfiable (§7.3): from every budget its requires admits, a result spending nothing meets its
/// ensures, whatever the response.
#[allow(non_snake_case)]
pub proof fn sat_Handler(n0: nat) -> (n1: nat)
    requires
        n0 >= c_resp(),
    ensures
        n0 - n1 <= c_resp(),
{
    n0
}

} // verus!
