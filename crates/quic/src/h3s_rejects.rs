//! A RESET_STREAM with H3_REQUEST_REJECTED goes only on a request stream h3 wrote nothing on (RFC 9114 §4.1.1): from what the glue keeps of
//! the requests h3 rejected (`crate::h3s_unsaid`), for the streams on record and the frames of each datagram sent. Proof only.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_step::conn_step_poll_transmit;
use crate::api_spec::conn_view::SpecConn;
use crate::datagram::*;
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::h3s_unsaid::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_why::*;
use crate::streams::*;
use h3::api_spec::h3_view::SpecH3;

verus! {

/// While the connection has streams: nothing was written on a request stream it has on record as reset with H3_REQUEST_REJECTED.
#[verifier::opaque]
pub open spec fn rejects_held(c: SpecConn, em: spec_fn(u64) -> Seq<u8>) -> bool {
    c.streams.streams matches Some(s) ==> forall|x: u64| #[trigger] s.reset_code(x) == Some(h3::codes::H3_REQUEST_REJECTED) ==> em(x).len() == 0
}

/// `f`, if a RESET_STREAM with H3_REQUEST_REJECTED, is of a stream `em` has nothing on.
pub open spec fn frame_unsaid(em: spec_fn(u64) -> Seq<u8>, f: SpecFrame) -> bool {
    f matches SpecFrame::ResetStream { stream_id: x, error_code, .. } ==> error_code == h3::codes::H3_REQUEST_REJECTED ==> em(x).len() == 0
}

/// `frame_unsaid` of every frame of the packets `ps`.
#[verifier::opaque]
pub open spec fn packets_unsaid(em: spec_fn(u64) -> Seq<u8>, ps: Seq<SpecOutPacket>) -> bool {
    forall|i: int, j: int| 0 <= i < ps.len() && 0 <= j < ps[i].frames.len() ==> frame_unsaid(em, #[trigger] ps[i].frames[j])
}

/// A reset with H3_REQUEST_REJECTED on record is h3's, so h3 rejected the stream, and wrote nothing on it.
pub proof fn lemma_rejects_held(c: SpecConn, h: SpecH3, em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>, t: Turned)
    requires
        h3s_why(c, grounds_of(h, t)),
        unsaid_ok(h, em, hd, t.rejected),
    ensures
        rejects_held(c, em),
{
    reveal(rejects_held);
    reveal(unsaid_ok);
    reveal(h3s_why);
    if let Some(s) = c.streams.streams {
        assert forall|x: u64| #[trigger] s.reset_code(x) == Some(h3::codes::H3_REQUEST_REJECTED) implies em(x).len() == 0 by {
            assert(why_one(s, grounds_of(h, t), x));
            assert(s.reset_ours(x));
            assert(t.rejected.contains(x));
        }
    }
}

/// Nothing is written yet.
pub proof fn lemma_rejects_none_yet(c: SpecConn, em: spec_fn(u64) -> Seq<u8>)
    requires
        forall|x: u64| (#[trigger] em(x)).len() == 0,
    ensures
        rejects_held(c, em),
{
    reveal(rejects_held);
}

/// What one send carries.
pub proof fn lemma_unsaid_sent(c0: SpecConn, c1: SpecConn, now: u64, d: SpecOutDatagram, em: spec_fn(u64) -> Seq<u8>)
    requires
        rejects_held(c0, em),
        conn_step_poll_transmit(c0, c1, now, Some(d)),
    ensures
        packets_unsaid(em, d.packets),
{
    reveal(rejects_held);
    reveal(packets_unsaid);
    crate::h3s_resets::lemma_resets_sent(c0, c1, now, Some(d));
    let e = choose|e: SpecOutDatagram| c1.v_out_log() == #[trigger] c0.v_out_log().push(e) && crate::h3s_resets::dgram_written(c0, e)
        && crate::h3s_resets::dgram_moved(c0, c1, e);
    assert(c0.v_out_log().push(e).last() == e && c0.v_out_log().push(d).last() == d);
    assert forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() implies frame_unsaid(
        em,
        #[trigger] d.packets[i].frames[j],
    ) by {
        assert(crate::streams::frame_written(c0.streams.streams, d.packets[i].frames[j]));
    }
}

/// All that an open connection has sent: its streams have each reset on record.
pub proof fn lemma_unsaid_log(c: SpecConn, em: spec_fn(u64) -> Seq<u8>, m: int)
    requires
        rejects_held(c, em),
        crate::h3s_resets::resets_ok(c),
        c.v_phase_spec() is Open,
        0 <= m < c.v_out_log().len(),
    ensures
        packets_unsaid(em, c.v_out_log()[m].packets),
{
    reveal(rejects_held);
    reveal(packets_unsaid);
    reveal(crate::h3s_resets::resets_held);
    let d = c.v_out_log()[m];
    assert forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() implies frame_unsaid(
        em,
        #[trigger] d.packets[i].frames[j],
    ) by {
        assert(crate::h3s_resets::carries(d, d.packets[i].frames[j]));
        assert(crate::h3s_resets::abort_held(c, d.packets[i].frames[j]));
    }
}

} // verus!
