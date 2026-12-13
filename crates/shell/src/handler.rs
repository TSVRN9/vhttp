//! The request handler (design §9.2): what answers a request. The shipped default is the verified `StaticHandler`
//! (fill SH-*); a user-supplied handler is the user's program, outside this program's theorem, so the trait states
//! only its cost: the server's guarantee covers what it does with whatever response the handler returns.
use vstd::prelude::*;

use byteq::budget::Budget;
use h3::head::SecRequest;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use h3::conn::lit_head_method;
use h3::message::Response;
use h3::qpack::field_section::FieldLine;
use vstd::slice::slice_to_vec;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::conn::spec_responses::{fields_size, resp_fields};

verus! {

/// What one `respond` may tick (§7.5: set with headroom; a fill may lower it, never raise it without a ruling). The
/// response's bytes are charged where they are sent (`send_response`, `O(d_resp + log n)`).
pub closed spec fn c_resp() -> nat {
    0x1_0000
}

pub proof fn lemma_c_resp_value()
    ensures
        c_resp() == 0x1_0000,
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
/// request (RFC 9110 §9.3.2); it ticks nothing, so costs at most `c_resp()`.
pub struct StaticHandler;

impl Handler for StaticHandler {
    fn respond(&mut self, req: &SecRequest, Tracked(b): Tracked<&mut Budget>) -> (r: Response)
        ensures
            r.status == 200,
            r.headers@.len() == 1,
            r.headers@[0].name@ == CT_NAME@,
            r.headers@[0].value@ == CT_VALUE@,
            // sc-rejected-response: a HEAD response has GET's status and headers and no content (RFC 9110 §9.3.2).
            r.body@ == (if req@.method == lit_head_method() { Seq::<u8>::empty() } else { RESPONSE_BODY@ }),
    {
        let mut headers = Vec::new();
        headers.push(FieldLine { name: slice_to_vec(CT_NAME.as_slice()), value: slice_to_vec(CT_VALUE.as_slice()) });
        let body = if req.is_head_method() { Vec::new() } else { slice_to_vec(RESPONSE_BODY.as_slice()) };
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
