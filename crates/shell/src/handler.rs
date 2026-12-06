//! The request handler (design §9.2): what answers a request. The shipped default is the verified `StaticHandler`
//! (fill SH-*); a user-supplied handler is the user's program, outside this program's theorem, so the trait states
//! only its cost: the server's guarantee covers what it does with whatever response the handler returns.
use vstd::prelude::*;

use byteq::budget::Budget;
use h3::message::{RequestHead, Response};
use h3::qpack::field_section::FieldLine;
use vstd::slice::slice_to_vec;

verus! {

/// What one `respond` may tick (§7.5: set with headroom; a fill may lower it, never raise it without a ruling). The
/// response's bytes are charged where they are sent (`send_response`, `O(d_resp + log n)`).
pub closed spec fn c_resp() -> nat {
    0x1_0000
}

pub trait Handler {
    /// The response to `req`; no functional ensures (a user handler is the user's program, §9.2).
    fn respond(&mut self, req: &RequestHead, Tracked(b): Tracked<&mut Budget>) -> (r: Response)
        requires
            old(b).n() >= c_resp(),
        ensures
            old(b).n() - final(b).n() <= c_resp(),
    ;
}

/// The shipped response's body, header name and header value (today's `crates/server` `response()`).
pub const RESPONSE_BODY: &'static [u8; 36] = b"hello from a verified HTTP/3 server\n";

pub const CT_NAME: &'static [u8; 12] = b"content-type";

pub const CT_VALUE: &'static [u8; 10] = b"text/plain";

/// The verified default handler (§9.2): the fixed response, whatever the request; it ticks nothing, so costs at most `c_resp()`.
pub struct StaticHandler;

impl Handler for StaticHandler {
    fn respond(&mut self, req: &RequestHead, Tracked(b): Tracked<&mut Budget>) -> (r: Response)
        ensures
            r.status == 200,
            r.headers@.len() == 1,
            r.headers@[0].name@ == CT_NAME@,
            r.headers@[0].value@ == CT_VALUE@,
            r.body@ == RESPONSE_BODY@,
    {
        let mut headers = Vec::new();
        headers.push(FieldLine { name: slice_to_vec(CT_NAME.as_slice()), value: slice_to_vec(CT_VALUE.as_slice()) });
        Response { status: 200, headers, body: slice_to_vec(RESPONSE_BODY.as_slice()) }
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
