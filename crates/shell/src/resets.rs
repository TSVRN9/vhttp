//! RESET_STREAM over the run (RFC 9000 §3.3, §13.3): once a connection sent a stream's RESET_STREAM, it sends no STREAM or
//! STREAM_DATA_BLOCKED frame of that stream, every RESET_STREAM of it sent again has the same code, and its Final Size is the
//! most sent on the stream (§4.5).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::h3s_resets::{resets_final, resets_sized};
use quic::route::ConnId;

verus! {

/// At every view, for every connection, over every datagram it sent so far (`v_out_log`): `resets_final` and
/// `resets_sized`.
#[verifier::opaque]
pub open spec fn resets_sent(run: Seq<SpecServer>) -> bool {
    forall|i: int, c: ConnId| 0 <= i < run.len() && #[trigger] run[i].slots.contains_key(c) ==> {
        &&& resets_final(run[i].slots[c].q.h3s.conn.v_out_log())
        &&& resets_sized(run[i].slots[c].q.h3s.conn.v_out_log())
    }
}

/// `resets_sent`, from what holds of the connections at each view.
pub proof fn lemma_resets_sent(run: Seq<SpecServer>)
    requires
        requests_ok(run),
    ensures
        resets_sent(run),
{
    reveal(requests_ok);
    reveal(resets_sent);
    assert forall|i: int, c: ConnId| 0 <= i < run.len() && #[trigger] run[i].slots.contains_key(c) implies {
        &&& resets_final(run[i].slots[c].q.h3s.conn.v_out_log())
        &&& resets_sized(run[i].slots[c].q.h3s.conn.v_out_log())
    } by {
        assert(slots_held(run[i]));
    }
}

} // verus!
