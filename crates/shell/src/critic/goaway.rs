//! What the statement says of GOAWAY (docs/areas, mastercheck): RFC 9114 §5.2.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::{ctrl_preamble, goaway_frames};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// MM-29 (fixed): a GOAWAY names no request stream (RFC 9114 §7.2.6).
pub proof fn lemma_any_goaway_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: u64)
    requires
        l.out.contains_key(3),
        l.out[3] == ctrl_preamble() + goaway_frames(Seq::empty().push(x)),
        l.out.contains_key(0),
        x % 4 != 0 || x == 0,
    ensures
        !goaways_ok(h, l),
        !life_ok(h, cfg, l),
{
    let gs = Seq::<u64>::empty().push(x);
    assert(gs[0] == x);
    assert(!goaways_ok(h, l)) by {
        assert(l.out[3] == ctrl_preamble() + goaway_frames(gs) && 0 <= 0 < gs.len() && l.out.contains_key(0u64));
    }
}

/// MM-30 (fixed): a GOAWAY is sent that nobody asked for: the control stream goes on past its SETTINGS (§5.2).
pub proof fn lemma_goaway_serves_none_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, offset: u64,
    data: Seq<u8>, fin: bool)
    requires
        offset + data.len() > ctrl_preamble().len(),
        last_tick(a) matches Some(t) ==> !stopped(h, t),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::Stream { stream_id: 3, offset, data, fin }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
//# Requests or pushes with the indicated identifier or greater are
//# rejected (Section 4.1.1) by the sender of the GOAWAY.
/// MM-82, too strict, and ours does not meet it: a request that crosses our GOAWAY, on a stream at or past the identifier in it,
/// may have no response (`goaways_ok`), and its response is owed all the same, although the reset with H3_REQUEST_REJECTED is
/// allowed. So a server that goes on after its GOAWAY, to serve what it promised to, may not sleep once such a request came.
pub proof fn lemma_rejected_is_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, gs: Seq<u64>, i: int, id: u64)
    requires
        goaways_ok(h, l),
        l.out.contains_key(3) && l.out[3] == ctrl_preamble() + goaway_frames(gs),
        0 <= i < gs.len() && gs[i] <= id,
        owed_reply(h, cfg, a, id) is Some,
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a),
        !stream_stopped(h, a, id) && !reset_by(frames_in(h, a), id) && !clogged(h, l, a),
    ensures
        !l.out.contains_key(id),
        !asleep_ok(h, cfg, l, a, until),
{
    if l.out.contains_key(id) {
        assert(gs[i] <= id && goaway_frames(gs).len() >= 0);
    }
    assert(!answered(h, cfg, l, a, id));
    crate::critic::fixed::lemma_reply_debt(h, cfg, l, a, until, id);
    crate::critic::fixed::lemma_debt(h, cfg, l, a, until, Duty::Reply(id));
}

} // verus!
