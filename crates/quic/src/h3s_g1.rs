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
use crate::conn::{conn_peer_inv, conn_peer_step, conn_release_step, lemma_v_peer_open_le_limit, v_peer_room};
#[cfg(verus_keep_ghost)]
use crate::streams::{peer_step, release_step};
#[cfg(verus_keep_ghost)]
use h3::api::h3_inv;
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

/// h3 tracks stream `x` (a request stream or a peer uni stream).
pub open spec fn h3s_tracks(h: SpecH3, x: u64) -> bool {
    h.v_req_known(x) || h.v_uni_known(x)
}

/// h3 tracks nothing.
pub open spec fn h3s_tracks_none(h: SpecH3) -> bool {
    forall|x: u64| !#[trigger] h3s_tracks(h, x)
}

/// The glue's G1 invariant (ruling H34-R1 and H34F-R1): the connection is closed (the glue's ghost flag: it feeds h3
/// nothing more, RFC 9000 §10.2.1), or every stream h3 tracks is unreleased and under the peer limit, or (before the
/// streams exist) h3 tracks nothing. Unreleased means the transport still holds the stream (`conn_peer_inv`).
pub open spec fn h3s_g1(c: SpecConn, h: SpecH3, closed: bool) -> bool {
    ||| closed
    ||| match c.streams.streams {
        Some(s) => forall|x: u64| #[trigger] h3s_tracks(h, x) ==> !s.is_released(x) && x / 4 < s.peer_limit(x % 4 == 0),
        None => h3s_tracks_none(h),
    }
}

/// The flag after an op: set once the streams end (a close moves them to `dead`).
pub open spec fn h3s_closed_after(old: SpecConn, new: SpecConn, closed: bool) -> bool {
    closed || (old.streams.streams is Some && new.streams.streams is None)
}

/// A connection op that is a `conn_peer_step` (every op but `stream_release` and `poll_stream_events`) keeps the
/// invariant: the released set and the limits only keep or rise.
pub proof fn lemma_g1_step(old: SpecConn, new: SpecConn, h: SpecH3, closed: bool)
    requires
        h3s_g1(old, h, closed),
        conn_peer_step(old, new),
    ensures
        h3s_g1(new, h, h3s_closed_after(old, new, closed)),
{
    if !closed {
        match (old.streams.streams, new.streams.streams) {
            (Some(s0), Some(s1)) => {
                reveal(peer_step);
                assert forall|x: u64| #[trigger] h3s_tracks(h, x) implies !s1.is_released(x) && x / 4 < s1.peer_limit(
                    x % 4 == 0,
                ) by {
                    assert(h3s_tracks(h, x));
                    assert(s1.peer_limit(x % 4 == 0) >= s0.peer_limit(x % 4 == 0));
                }
            },
            _ => {},
        }
    }
}

/// `stream_release(id)` keeps the invariant when h3 no longer tracks `id` (the glue's own condition for releasing).
pub proof fn lemma_g1_release(old: SpecConn, new: SpecConn, h: SpecH3, closed: bool, id: u64)
    requires
        h3s_g1(old, h, closed),
        conn_release_step(old, new, id),
        !h3s_tracks(h, id),
    ensures
        h3s_g1(new, h, closed),
{
    if !closed {
        if let (Some(s0), Some(s1)) = (old.streams.streams, new.streams.streams) {
            assert forall|x: u64| #[trigger] h3s_tracks(h, x) implies !s1.is_released(x) && x / 4 < s1.peer_limit(
                x % 4 == 0,
            ) by {
                assert(x != id);
            }
        }
    }
}

/// The invariant gives `h3s_in_room`, when the connection is not closed: an unreleased stream is not removed
/// (`conn_peer_inv`), and h3's keys have the right residues (`h3_inv`).
pub proof fn lemma_g1_room(c: SpecConn, h: SpecH3, closed: bool)
    requires
        h3s_g1(c, h, closed),
        !closed,
        conn_peer_inv(c),
        h3_inv(h),
        c.streams.streams is Some,
    ensures
        h3s_in_room(c, h),
{
    let s = c.streams.streams->0;
    s.lemma_peer_room();
    assert forall|x: u64| #[trigger] h.v_req_known(x) implies v_peer_room(c, true).contains(x) by {
        assert(h3s_tracks(h, x));
        assert(x % 4 == 0);
        assert(!s.is_removed(x));
    }
    assert forall|x: u64| #[trigger] h.v_uni_known(x) implies v_peer_room(c, false).contains(x) by {
        assert(h3s_tracks(h, x));
        assert(x % 4 == 2);
        assert(!s.is_removed(x));
    }
}

/// An op that leaves the streams alone (`new.streams == old.streams`: `crypto_read`, `crypto_write`, `poll_cid_updates`,
/// `discard_closed`, `crypto_drop`) keeps the invariant, with the flag as it was.
pub proof fn lemma_g1_same(old: SpecConn, new: SpecConn, h: SpecH3, closed: bool)
    requires
        h3s_g1(old, h, closed),
        new.streams == old.streams,
    ensures
        h3s_g1(new, h, closed),
        h3s_closed_after(old, new, closed) == closed,
{
}

} // verus!
