//! What a sent frame may still say once its stream is over, and how many connection IDs may be out (docs/areas, mastercheck):
//! RFC 9000 §3.3 and §5.1.1.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::cc_on_lost;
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

/// ... and loss recovery took that in, or it did not yet.
pub open spec fn all_taken(h: Seq<Ev>, l: Life, a: Seq<Act>, id: u64) -> bool {
    exists|i: int| 0 <= i < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[i]).f == (SpecFrame::Stream {
        stream_id: id,
        offset: 0,
        data: l.out[id],
        fin: true,
    }) && is_acked(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn) && is_counted(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn)
}

/// MM-85 (fixed): a response the client has acknowledged to its end is sent again, or reset (RFC 9000 §3.3, quoted at `all_through`). The
/// first is refused once loss recovery took the acknowledgment in (MM-180).
pub proof fn lemma_sent_after_all_acked_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, id: u64,
    offset: u64, data: Seq<u8>, fin: bool, c: u64, z: u64)
    requires
        all_acked(h, l, a, id),
    ensures
        all_taken(h, l, a, id) ==> !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::Stream { stream_id: id, offset, data, fin }),
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::ResetStream { stream_id: id, error_code: c, final_size: z }),
{
    let n = l.out[id].len();
    let fs = frames_out(h, a);
    let i = choose|i: int| 0 <= i < fs.len() && (#[trigger] fs[i]).f == (SpecFrame::Stream { stream_id: id, offset: 0, data: l.out[id], fin: true })
        && is_acked(a, fs[i].k, fs[i].pn);
    assert(ended_at(fs, id, n));
    assert forall|o: nat| o <= n implies #[trigger] byte_reached(h, a, id, o) by {
        assert(covers(fs[i], id, o));
    }
    assert(all_through(h, a, id));
    if all_taken(h, l, a, id) {
        let j = choose|j: int| 0 <= j < fs.len() && (#[trigger] fs[j]).f == (SpecFrame::Stream { stream_id: id, offset: 0, data: l.out[id], fin: true })
            && is_acked(a, fs[j].k, fs[j].pn) && is_counted(a, fs[j].k, fs[j].pn);
        let f = SpecFrame::Stream { stream_id: id, offset, data, fin };
        if frame_ok(h, cfg, l, a, s, k, pn, to, f) {
            assert(is_piece(data, l.out[id], offset));
            assert(says_first(fs[j], f));
        }
    }
}

/// MM-180 (fixed), the breach: part of a response goes again though the client acknowledged what it begins with and recovery took that in,
/// the rest of the stream still on its way. The clause asked only of streams that were through.
pub proof fn lemma_piece_again_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, i: int, f: SpecFrame)
    requires
        0 <= i < frames_out(h, a).len(),
        says_first(frames_out(h, a)[i], f),
        is_acked(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn) && is_counted(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, f),
{
}

/// MM-180, which was too strict: an ACK frame names packets that recovery takes in one at a time, a datagram may go between, and what it says
/// again of the packets not yet taken in is no breach, though the acknowledgment was read.
pub proof fn lemma_not_yet_taken_rejects(h: Seq<Ev>, a: Seq<Act>, f: SpecFrame)
    requires
        forall|i: int| 0 <= i < frames_out(h, a).len() && says_first(#[trigger] frames_out(h, a)[i], f) ==> !is_counted(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn),
    ensures
        !told_first(h, a, f),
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

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.4
//# Endpoints MAY ignore the
//# loss of Handshake, 0-RTT, and 1-RTT packets that might have arrived
//# before the peer had packet protection keys to process those packets.
/// MM-89, too strict: the window is NewReno's to the byte. A lost Handshake packet always cuts it, whatever keys the client had, and a
/// server that ignores the loss, or has another controller (RFC 9002 §7 lets it), is refused once it sends more.
pub proof fn lemma_early_loss_counts(h: Seq<Ev>, a: Seq<Act>, to: Addr, pn: u64)
    requires
        find_pkt(pkts(h, a), PacketKind::Handshake, pn) matches Some(x) && x.to == to && x.counts && !too_old(h, a, x),
        !is_acked(a, PacketKind::Handshake, pn),
    ensures
        cc(h, a.push(Act::Counted { k: PacketKind::Handshake, pn, grow: false }), to) == cc_on_lost(
            cc(h, a, to),
            record_of(find_pkt(pkts(h, a), PacketKind::Handshake, pn)->Some_0),
            last_flight(pkts(h, a)),
        ),
{
    assert(a.push(Act::Counted { k: PacketKind::Handshake, pn, grow: false }).drop_last() =~= a);
}

/// The findings of this file, for `account::lemma_account_findings`.
pub proof fn lemma_closed_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, to: Addr, id: u64)
{
    let s = frames_out(h, a);
    let ev = tls(h, cfg, l, a).1;
    if find_pkt(pkts(h, a), PacketKind::Handshake, pn) matches Some(x) && x.to == to && x.counts && !too_old(h, a, x) && !is_acked(a, PacketKind::Handshake, pn) {
        lemma_early_loss_counts(h, a, to, pn);
    }
    if our_seqs(s, frames_in(h, a)).len() >= their_tp(ev).active_connection_id_limit && !our_seqs(s, frames_in(h, a)).contains(id) {
        lemma_replacing_id_refused(h, cfg, l, a, s, k, pn, to, id, Seq::empty(), Seq::empty());
    }
}

} // verus!
