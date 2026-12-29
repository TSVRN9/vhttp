//! RFC 9000 §13.3: every piece of CRYPTO or STREAM data that a connection counts as in flight is in the record of a packet in flight, or of
//! one detected whose report waits (`flown`). A part of `conn_inv`, from the count of the pieces that the connection keeps
//! (`conn::pieces_ok`).
use vstd::prelude::*;

use super::conn_view::SpecConn;
use crate::streams::Streams;
#[cfg(verus_keep_ghost)]
use crate::recovery::riding::rides;

verus! {

#[verifier::opaque]
pub open spec fn flown(v: SpecConn) -> bool {
    &&& v.streams.streams matches Some(s) ==> forall|id: u64, p: (u64, u64)|
        !s.send_reset(id) && #[trigger] s.tx_flight(id).contains(p) && p.0 < p.1 ==> rides(v.ld.now_state(), 2, (Some(id), p))
    &&& forall|p: (u64, u64)| #[trigger] v.crypto.ctx_i.flight_spec().contains(p) && p.0 < p.1 ==> rides(v.ld.now_state(), 0, (None, p))
    &&& forall|p: (u64, u64)| #[trigger] v.crypto.ctx_h.flight_spec().contains(p) && p.0 < p.1 ==> rides(v.ld.now_state(), 1, (None, p))
}

/// No stream that we did not reset has data in flight.
#[verifier::opaque]
pub open spec fn grounded(s: Streams) -> bool {
    forall|id: u64, p: (u64, u64)| !s.send_reset(id) && #[trigger] s.tx_flight(id).contains(p) ==> p.0 >= p.1
}

/// A connection with nothing in flight.
pub proof fn lemma_flown_none(v: SpecConn)
    requires
        v.streams.streams matches Some(s) ==> grounded(s),
        v.crypto.ctx_i.ranges_held() == 0,
        v.crypto.ctx_h.ranges_held() == 0,
        !(v.crypto.ctx_i.state() is ResetSent),
        !(v.crypto.ctx_h.state() is ResetSent),
    ensures
        flown(v),
{
    reveal(flown);
    reveal(grounded);
    v.crypto.ctx_i.lemma_none_flying();
    v.crypto.ctx_h.lemma_none_flying();
}

} // verus!
