//! What a sent frame may still say once its stream is over, and how many connection IDs may be out (docs/areas, mastercheck):
//! RFC 9000 §3.3 and §5.1.1.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::get::sends::{frame_fine, said};
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// Our side of request stream `id` is in "Data Recvd": the client acknowledged a packet that held all of it, end included.
pub open spec fn all_acked(h: Seq<Ev>, l: Life, a: Seq<Act>, id: u64) -> bool {
    exists|i: int| 0 <= i < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[i]).f == (SpecFrame::Stream {
        stream_id: id,
        offset: 0,
        data: l.out[id],
        fin: true,
    }) && is_acked(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-3.3
//# A sender MUST NOT send any of these frames from a terminal state
//# ("Data Recvd" or "Reset Recvd").
/// MM-85: a response the client has acknowledged to its end may be sent again and again: `frame_ok` looks at no acknowledgement.
/// (`frame_fine` is `frame_ok`, and `said` is `answered`.)
pub proof fn lemma_sent_after_all_acked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, id: u64,
    data: Seq<u8>)
    requires
        id % 4 == 0,
        all_acked(h, l, a, id),
        said(h, cfg, l, a, id),
        l.out[id] == data,
        !reset_by(s, id),
        data.len() <= may_send(tls(h, cfg, l, a).1, frames_in(h, a), id),
        high_all(s.push(Fr { k, pn, now: 0, peer: arbitrary(), f: SpecFrame::Stream { stream_id: id, offset: 0, data, fin: true } })) <= may_send_all(
            tls(h, cfg, l, a).1,
            frames_in(h, a),
        ),
    ensures
        frame_fine(h, cfg, l, a, s, k, pn, to, SpecFrame::Stream { stream_id: id, offset: 0, data, fin: true }),
{
    assert(is_piece(data, data, 0)) by {
        assert(data =~= data.subrange(0, data.len() as int));
    }
    reveal(said);
    reveal(frame_fine);
}

/// MM-85: and it may be reset after that, if the client asked for a stop.
pub proof fn lemma_reset_after_all_acked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, id: u64, c: u64)
    requires
        id % 4 == 0,
        all_acked(h, l, a, id),
        !reset_by(s, id),
        times_in(frames_in(h, a), SpecFrame::StopSending { stream_id: id, error_code: c }) > 0,
        high(s, id) <= u64::MAX,
    ensures
        frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::ResetStream { stream_id: id, error_code: c, final_size: high(s, id) as u64 }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
//# An endpoint MAY
//# send connection IDs that temporarily exceed a peer's limit if the
//# NEW_CONNECTION_ID frame also requires the retirement of any excess,
//# by including a sufficiently large value in the Retire Prior To field.
/// MM-86, too strict: a server that has the client replace all its IDs at once is refused, for the ones to be retired count.
pub proof fn lemma_replacing_id_refused(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, seq: u64, cid: Seq<
    u8,
>, token: Seq<u8>)
    requires
        our_seqs(s, frames_in(h, a)).len() >= their_tp(tls(h, cfg, l, a).1).active_connection_id_limit,
        !our_seqs(s, frames_in(h, a)).contains(seq),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::NewConnectionId { seq, retire_prior_to: seq, cid, reset_token: token }),
{
}

/// The findings of this file, for `account::lemma_account_findings`.
pub proof fn lemma_closed_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, to: Addr, id: u64, c: u64)
{
    let s = frames_out(h, a);
    let ev = tls(h, cfg, l, a).1;
    let f = SpecFrame::Stream { stream_id: id, offset: 0, data: l.out[id], fin: true };
    if id % 4 == 0 && all_acked(h, l, a, id) && said(h, cfg, l, a, id) && l.out[id].len() <= may_send(ev, frames_in(h, a), id) && !reset_by(s, id)
        && high_all(s.push(Fr { k, pn, now: 0, peer: arbitrary(), f })) <= may_send_all(ev, frames_in(h, a)) {
        lemma_sent_after_all_acked(h, cfg, l, a, s, k, pn, to, id, l.out[id]);
    }
    if id % 4 == 0 && all_acked(h, l, a, id) && !reset_by(s, id) && high(s, id) <= u64::MAX && times_in(
        frames_in(h, a),
        SpecFrame::StopSending { stream_id: id, error_code: c },
    ) > 0 {
        lemma_reset_after_all_acked(h, cfg, l, a, s, k, pn, to, id, c);
    }
    if our_seqs(s, frames_in(h, a)).len() >= their_tp(ev).active_connection_id_limit && !our_seqs(s, frames_in(h, a)).contains(id) {
        lemma_replacing_id_refused(h, cfg, l, a, s, k, pn, to, id, Seq::empty(), Seq::empty());
    }
}

} // verus!
