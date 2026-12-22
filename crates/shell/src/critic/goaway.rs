//! What the statement says of GOAWAY (docs/areas, mastercheck): RFC 9114 §5.2.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::codes::H3_REQUEST_REJECTED;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::{ctrl_preamble, goaway_frames, nonincreasing};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.6
//# In the
//# server-to-client direction, it carries a QUIC stream ID for a client-
//# initiated bidirectional stream encoded as a variable-length integer.
/// MM-29: the control stream may hold, right after SETTINGS and with no request seen, a GOAWAY with any number `x`: 0,
/// which refuses every request; 1, which no client may accept (H3_ID_ERROR).
pub proof fn lemma_any_goaway(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: u64)
    requires
        l.out.contains_key(3),
        l.out[3] == ctrl_preamble() + goaway_frames(Seq::empty().push(x)),
    ensures
        answered(h, cfg, l, a, 3),
{
    assert(nonincreasing(Seq::empty().push(x)));
}

/// MM-30: once a GOAWAY of 0 is out, every request may be reset as rejected, and none is owed an answer: a server that
/// serves nobody. `x` is the reset, and `b` the acts up to when it is out.
pub proof fn lemma_goaway_serves_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, pn: u64, to: Addr, id: u64, n: u64,
    b: Seq<Act>, i: int)
    requires
        h3_seen(h, l, a).goaways == Seq::<u64>::empty().push(0),
        id % 4 == 0,
        n == high(s, id),
        0 <= i < frames_out(h, b).len(),
        frames_out(h, b)[i].f == (SpecFrame::ResetStream { stream_id: id, error_code: H3_REQUEST_REJECTED, final_size: n }),
    ensures
        frame_ok(h, cfg, l, a, s, PacketKind::OneRtt, pn, to, frames_out(h, b)[i].f),
        stream_stopped(h, b, id),
{
    assert(h3_seen(h, l, a).goaways.last() == 0);
}

/// Both, for `account::lemma_account_findings`.
pub proof fn lemma_goaway_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, pn: u64, to: Addr, id: u64, n: u64,
    b: Seq<Act>, i: int)
{
    if l.out.contains_key(3) && l.out[3] == ctrl_preamble() + goaway_frames(Seq::empty().push(id)) {
        lemma_any_goaway(h, cfg, l, a, id);
    }
    if h3_seen(h, l, a).goaways == Seq::<u64>::empty().push(0) && id % 4 == 0 && n == high(s, id) && 0 <= i < frames_out(h, b).len()
        && frames_out(h, b)[i].f == (SpecFrame::ResetStream { stream_id: id, error_code: H3_REQUEST_REJECTED, final_size: n }) {
        lemma_goaway_serves_none(h, cfg, l, a, s, pn, to, id, n, b, i);
    }
}

} // verus!
