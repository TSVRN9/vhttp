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
/// MM-82 (fixed), which was too strict: the response to a request that crossed our GOAWAY was owed, though none may be sent. Its reset is
/// owed instead (`debt::lemma_owed_whatever_rejects` has the response).
pub proof fn lemma_rejected_is_owed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        crate::critic::debt::free(h, cfg, l, a),
        turned_away(h, l, a, id) && h3_read(a, id).0 > 0,
        id % 4 == 0 && !all_through(h, a, id),
        !(exists|n: nat| #[trigger] ended_at(frames_out(h, a), id, n)),
        !carried_by(h, a, |x: Fr| x.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    crate::critic::debt::lemma_reset_owed(h, cfg, l, a, id, until);
    crate::critic::debt::lemma_debt(h, cfg, l, a, until, Duty::Reset(id));
}

} // verus!
