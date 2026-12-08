//! H3-4 (G1, carryover sc-h3s-g1): `H3Api::on_stream_data`'s stream-count requires from `ConnApi`'s ensures, by
//! pigeonhole and without a runtime check (L-H3S-1). Ruling H34-R1 makes the transport hold a peer stream's slot until
//! the glue releases it (`conn_peer_inv`: removed ==> released), and the glue releases a stream only once h3 no longer
//! tracks it, so h3's table lies in the room the transport admits at every call. A stream h3 starts on is in the room
//! too (its event was appended while it was, and it is unreleased), so it is the room's one slot the table does not
//! already hold.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::conn::{conn_peer_inv, lemma_v_peer_open_le_limit, v_peer_room};
use h3::api_spec::h3_view::SpecH3;
#[cfg(verus_keep_ghost)]
use h3::limits::H3_MAX_PEER_STREAMS;

verus! {

/// h3's table lies in the transport's room: every request stream h3 tracks is a peer bidirectional stream the
/// transport still holds, and every peer uni stream h3 tracks a peer uni stream it still holds. Kept by the connection
/// calls because the room only loses a stream by removal, and removal needs the glue's release (H34-R1).
pub open spec fn h3s_in_room(c: SpecConn, h: SpecH3) -> bool {
    &&& forall|x: u64| #[trigger] h.v_req_known(x) ==> v_peer_room(c, true).contains(x)
    &&& forall|x: u64| #[trigger] h.v_uni_known(x) ==> v_peer_room(c, false).contains(x)
}

/// G1, as `H3Api::on_stream_data` states it: a request stream the transport holds that h3 does not track yet fits
/// under `H3_MAX_PEER_STREAMS` (and a uni stream likewise).
pub proof fn lemma_g1_pigeonhole(c: SpecConn, h: SpecH3, x: u64)
    requires
        conn_peer_inv(c),
        h3s_in_room(c, h),
        x % 4 == 0 ==> v_peer_room(c, true).contains(x),
        x % 4 == 2 ==> v_peer_room(c, false).contains(x),
    ensures
        x % 4 == 0 && !h.v_req_known(x) ==> h.v_req_count() < H3_MAX_PEER_STREAMS,
        x % 4 == 2 && !h.v_uni_known(x) ==> h.v_uni_count() < H3_MAX_PEER_STREAMS,
{
    lemma_v_peer_open_le_limit(c);
    if x % 4 == 0 && !h.v_req_known(x) {
        let room = v_peer_room(c, true);
        assert(h.rstate.dom().subset_of(room.remove(x))) by {
            assert forall|y: u64| #[trigger] h.rstate.dom().contains(y) implies room.remove(x).contains(y) by {
                assert(h.v_req_known(y));
                assert(y != x);
            }
        }
        vstd::set_lib::lemma_len_subset(h.rstate.dom(), room.remove(x));
        assert(room.remove(x).len() == room.len() - 1);
    }
    if x % 4 == 2 && !h.v_uni_known(x) {
        let room = v_peer_room(c, false);
        assert(h.uset.subset_of(room.remove(x))) by {
            assert forall|y: u64| #[trigger] h.uset.contains(y) implies room.remove(x).contains(y) by {
                assert(h.v_uni_known(y));
                assert(y != x);
            }
        }
        vstd::set_lib::lemma_len_subset(h.uset, room.remove(x));
        assert(room.remove(x).len() == room.len() - 1);
    }
}

} // verus!
