//! The request handler (design §9.2): what answers a request. The shipped default is the verified `StaticHandler`
//! (fill SH-*); a user-supplied handler is the user's program, outside this program's theorem, so the trait states
//! only its cost: the server's guarantee covers what it does with whatever response the handler returns.
use vstd::prelude::*;

use byteq::budget::Budget;
use h3::message::{RequestHead, Response};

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
