//! RFC 9000 §5.1.1, §19.15: the other half of `rfc_tokens::recorded_told`. Every connection ID that a NEW_CONNECTION_ID
//! frame of a packet gave an open connection is in its record, unless it is to be retired: by a Retire Prior To that a frame
//! asked for, or with an evicted path (`ids_given`, part of `tokens_given`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use crate::cid::peer_has_seq;
#[allow(unused_imports)]
use crate::cid::PeerCids;
#[cfg(verus_keep_ghost)]
use crate::conn::{frame_moves, frame_runs, frame_stop, frames_run, new_cid_stop, packet_runs, packet_settles, packet_taken, peer_ids_held,
    peer_ids_same, peer_uses, rxq_of, RxQ};
#[allow(unused_imports)]
use crate::datagram::{PathId, SpecPlain};
#[allow(unused_imports)]
use crate::payload::PacketKind;
#[allow(unused_imports)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::{packet_got, packets_got};

verus! {

/// What the frame `f` gave, if it gives an ID, is still recorded in `q` with that number, or is to be retired.
pub open spec fn frame_kept(f: SpecFrame, q: PeerCids) -> bool {
    f matches SpecFrame::NewConnectionId { seq, cid, .. } ==> seq < q.largest_rpt_spec() || q.evicted(seq)
        || q.received_cids().dom().contains(seq) && q.received_cids()[seq].0 == cid
}

/// Of every frame of the packets `l`.
#[verifier::opaque]
pub open spec fn all_kept(q: PeerCids, l: Seq<RxPkt>) -> bool {
    forall|i: int, j: int| 0 <= i < l.len() && 0 <= j < l[i].p.frames.len() ==> frame_kept(#[trigger] l[i].p.frames[j], q)
}

/// The frame `f` asked for all below `b` to be retired.
pub open spec fn asks_floor(f: SpecFrame, b: u64) -> bool {
    f matches SpecFrame::NewConnectionId { retire_prior_to, .. } && retire_prior_to == b
}

/// `q`'s Retire Prior To was asked for by a frame of the packets `l`.
#[verifier::opaque]
pub open spec fn floor_asked(q: PeerCids, l: Seq<RxPkt>) -> bool {
    q.largest_rpt_spec() == 0 || exists|i: int, j: int|
        0 <= i < l.len() && 0 <= j < l[i].p.frames.len() && asks_floor(#[trigger] l[i].p.frames[j], q.largest_rpt_spec())
}

pub open spec fn ids_given(q: PeerCids, l: Seq<RxPkt>) -> bool {
    all_kept(q, l) && floor_asked(q, l)
}

/// `q` was never asked to retire anything.
#[verifier::opaque]
pub open spec fn floor_zero(q: PeerCids) -> bool {
    q.largest_rpt_spec() == 0
}

pub proof fn lemma_floor_zero(q: PeerCids)
    requires
        q.largest_rpt_spec() == 0,
    ensures
        floor_zero(q),
{
    reveal(floor_zero);
}

/// Nothing received.
pub proof fn lemma_given_none(q: PeerCids, l: Seq<RxPkt>)
    requires
        l.len() == 0,
        floor_zero(q),
    ensures
        ids_given(q, l),
{
    reveal(floor_zero);
    reveal(all_kept);
    reveal(floor_asked);
}

/// The record and Retire Prior To stand.
pub proof fn lemma_given_stands(q: PeerCids, q2: PeerCids, l: Seq<RxPkt>)
    requires
        ids_given(q, l),
        q2.received_cids() == q.received_cids(),
        q2.largest_rpt_spec() == q.largest_rpt_spec(),
        forall|s: u64| s >= q2.largest_rpt_spec() ==> #[trigger] q2.evicted(s) == q.evicted(s),
    ensures
        ids_given(q2, l),
{
    reveal(all_kept);
    reveal(floor_asked);
    assert forall|i: int, j: int| 0 <= i < l.len() && 0 <= j < l[i].p.frames.len() implies frame_kept(#[trigger] l[i].p.frames[j], q2) by {
        assert(frame_kept(l[i].p.frames[j], q));
    }
}

/// What a step from `q` to `q2` keeps: every frame recorded stays so, and Retire Prior To only rises.
pub open spec fn keeps_given(q: PeerCids, q2: PeerCids) -> bool {
    &&& q.largest_rpt_spec() <= q2.largest_rpt_spec()
    &&& forall|g: SpecFrame| frame_kept(g, q) ==> #[trigger] frame_kept(g, q2)
}

/// One frame.
proof fn lemma_frame_given(m: RxQ, k: PacketKind, dcid: Seq<u8>, f: SpecFrame, m2: RxQ)
    requires
        m.peer_cids.wf(),
        frame_runs(m, k, dcid, f, m2),
    ensures
        m2.peer_cids.wf(),
        keeps_given(m.peer_cids, m2.peer_cids),
        frame_kept(f, m2.peer_cids),
        m2.peer_cids.largest_rpt_spec() == m.peer_cids.largest_rpt_spec() || asks_floor(f, m2.peer_cids.largest_rpt_spec()),
{
    reveal(frame_moves);
    reveal(frame_stop);
    let (q, q2) = (m.peer_cids, m2.peer_cids);
    q.lemma_recorded_held();
    if let SpecFrame::NewConnectionId { seq, retire_prior_to, cid, reset_token } = f {
        assert(new_cid_stop(q, m.cid_limit, seq, retire_prior_to, cid, reset_token) is None);
        assert forall|g: SpecFrame| frame_kept(g, q) implies #[trigger] frame_kept(g, q2) by {
            if let SpecFrame::NewConnectionId { seq: s, cid: c, .. } = g {
                if s >= q2.largest_rpt_spec() && !q.evicted(s) {
                    assert(q.received_cids().dom().contains(s));
                    assert(peer_has_seq(q.entries(), s));
                }
            }
        }
        if seq >= q2.largest_rpt_spec() && !q.evicted(seq) && peer_has_seq(q.entries(), seq) {
            let i = choose|i: int| 0 <= i < q.entries().len() && (#[trigger] q.entries()[i]).0 == seq;
            lemma_no_clash(q, i, seq, cid, reset_token);
        }
    } else {
        assert(q2.received_cids() == q.received_cids() && q2.largest_rpt_spec() == q.largest_rpt_spec() && q2.wf()
            && (forall|s: u64| s >= q2.largest_rpt_spec() ==> #[trigger] q2.evicted(s) == q.evicted(s)));
    }
}

/// An entry with the number of a frame that broke no rule has its ID.
proof fn lemma_no_clash(q: PeerCids, i: int, seq: u64, cid: Seq<u8>, token: Seq<u8>)
    requires
        0 <= i < q.entries().len(),
        q.entries()[i].0 == seq,
        !crate::cid::peer_clash(q.entries(), seq, cid, token),
    ensures
        q.entries()[i].1@ == cid,
{
    assert(!crate::cid::clash_at(q.entries()[i], seq, cid, token));
}

/// The frames of a packet, in order.
proof fn lemma_frames_given(q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, q2: RxQ)
    requires
        q.peer_cids.wf(),
        frames_run(q, k, dcid, fs, q2),
    ensures
        q2.peer_cids.wf(),
        keeps_given(q.peer_cids, q2.peer_cids),
        forall|j: int| 0 <= j < fs.len() ==> frame_kept(#[trigger] fs[j], q2.peer_cids),
        q2.peer_cids.largest_rpt_spec() == q.peer_cids.largest_rpt_spec() || exists|j: int|
            0 <= j < fs.len() && asks_floor(#[trigger] fs[j], q2.peer_cids.largest_rpt_spec()),
    decreases fs.len(),
{
    reveal(frames_run);
    if fs.len() > 0 {
        let n = fs.len() - 1;
        let m = choose|m: RxQ| frames_run(q, k, dcid, fs.drop_last(), m) && #[trigger] frame_runs(m, k, dcid, fs.last(), q2);
        lemma_frames_given(q, k, dcid, fs.drop_last(), m);
        lemma_frame_given(m, k, dcid, fs.last(), q2);
        assert forall|j: int| 0 <= j < fs.len() implies frame_kept(#[trigger] fs[j], q2.peer_cids) by {
            if j < n {
                assert(fs.drop_last()[j] == fs[j]);
                assert(frame_kept(fs[j], m.peer_cids));
            }
        }
        if q2.peer_cids.largest_rpt_spec() != q.peer_cids.largest_rpt_spec() {
            if q2.peer_cids.largest_rpt_spec() == m.peer_cids.largest_rpt_spec() {
                let j = choose|j: int| 0 <= j < n && asks_floor(#[trigger] fs.drop_last()[j], m.peer_cids.largest_rpt_spec());
                assert(fs.drop_last()[j] == fs[j]);
                assert(asks_floor(fs[j], q2.peer_cids.largest_rpt_spec()));
            } else {
                assert(asks_floor(fs[n], q2.peer_cids.largest_rpt_spec()));
            }
        }
    }
}

/// One packet processed.
proof fn lemma_packet_given(q: PeerCids, q2: PeerCids, l: Seq<RxPkt>, x: RxPkt)
    requires
        ids_given(q, l),
        keeps_given(q, q2),
        forall|j: int| 0 <= j < x.p.frames.len() ==> frame_kept(#[trigger] x.p.frames[j], q2),
        q2.largest_rpt_spec() == q.largest_rpt_spec() || exists|j: int|
            0 <= j < x.p.frames.len() && asks_floor(#[trigger] x.p.frames[j], q2.largest_rpt_spec()),
    ensures
        ids_given(q2, l.push(x)),
{
    reveal(all_kept);
    reveal(floor_asked);
    let l2 = l.push(x);
    let n = l.len() as int;
    assert(l2[n] == x);
    assert forall|i: int, j: int| 0 <= i < l2.len() && 0 <= j < l2[i].p.frames.len() implies frame_kept(#[trigger] l2[i].p.frames[j], q2) by {
        if i < n {
            assert(l2[i] == l[i]);
            assert(frame_kept(l[i].p.frames[j], q));
        } else {
            assert(frame_kept(x.p.frames[j], q2));
        }
    }
    if q2.largest_rpt_spec() != 0 {
        if q2.largest_rpt_spec() == q.largest_rpt_spec() {
            let (i, j) = choose|i: int, j: int| 0 <= i < l.len() && 0 <= j < l[i].p.frames.len() && asks_floor(#[trigger] l[i].p.frames[j], q.largest_rpt_spec());
            assert(l2[i] == l[i]);
            assert(asks_floor(l2[i].p.frames[j], q2.largest_rpt_spec()));
        } else {
            let j = choose|j: int| 0 <= j < x.p.frames.len() && asks_floor(#[trigger] x.p.frames[j], q2.largest_rpt_spec());
            assert(asks_floor(l2[n].p.frames[j], q2.largest_rpt_spec()));
        }
    }
}

/// One more packet whose every frame ran (the one a datagram stopped at).
pub proof fn lemma_given_stop(q: RxQ, x: RxPkt, q2: RxQ, l: Seq<RxPkt>)
    requires
        q.peer_cids.wf(),
        ids_given(q.peer_cids, l),
        frames_run(q, x.p.kind, x.p.dcid, x.p.frames, q2),
    ensures
        q2.peer_cids.wf(),
        ids_given(q2.peer_cids, l.push(x)),
{
    lemma_frames_given(q, x.p.kind, x.p.dcid, x.p.frames, q2);
    lemma_packet_given(q.peer_cids, q2.peer_cids, l, x);
}

/// The packets of a datagram up to one that stops it (`add`).
pub proof fn lemma_given_ran(l: Seq<RxPkt>, v: SpecConn, path: PathId, len: usize, now: u64, sent: nat, first: Seq<u8>, ps: Seq<SpecPlain>, v2: SpecConn, add: Seq<RxPkt>)
    requires
        v.cids.peer_cids.wf(),
        ids_given(v.cids.peer_cids, l),
        packets_got(v, path, len, now, sent, first, ps, v2, add),
    ensures
        v2.cids.peer_cids.wf(),
        ids_given(v2.cids.peer_cids, l + add),
    decreases ps.len(),
{
    reveal(packets_got);
    if ps.len() == 0 {
        assert(l + add =~= l);
    } else {
        let y = ps.last();
        let (m, a) = choose|m: SpecConn, a: Seq<RxPkt>|
            packets_got(v, path, len, now, sent, first, ps.drop_last(), m, a) && #[trigger] packet_got(m, path, len, now, sent, first, y, v2, a, add);
        lemma_given_ran(l, v, path, len, now, sent, first, ps.drop_last(), m, a);
        reveal(packet_runs);
        if packet_taken(m, path, len, first, y) {
            let q = choose|q: RxQ| #[trigger] frames_run(rxq_of(m), y.kind, y.dcid, y.frames, q) && packet_settles(y.kind, q, rxq_of(v2));
            lemma_frames_given(rxq_of(m), y.kind, y.dcid, y.frames, q);
            let x = RxPkt { path, now, sent, p: y };
            lemma_packet_given(m.cids.peer_cids, q.peer_cids, l + a, x);
            assert((l + a).push(x) =~= l + add);
            assert(peer_ids_same(q.peer_cids, v2.cids.peer_cids));
            lemma_given_stands(q.peer_cids, v2.cids.peer_cids, l + add);
        }
    }
}

} // verus!
