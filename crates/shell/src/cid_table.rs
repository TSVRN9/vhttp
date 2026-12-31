//! The client's IDs by the acts (`master::progress::cid_for`) in the table of the connection that holds them (row mm-path-act, (C)).
//! From quic's `rfc_tokens::tokens_given`. docs/areas/cl-pathact.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::credit::bare;
use crate::came::*;
use crate::heard::*;
use crate::lives::*;
use crate::theorem::*;
use crate::master::*;
use crate::sent_ids::{lemma_rx_frames, lemma_rx_there};
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use quic::frame::SpecFrame;
use quic::rfc_conn::{frames_of, rx_of};
use quic::rfc_given::{all_kept, asks_floor, floor_asked, frame_kept};
use quic::rfc_tokens::tokens_given;

verus! {

/// Where a frame received came from.
proof fn lemma_rx_from(l: Seq<RxPkt>, k: int) -> (r: (int, int))
    requires
        0 <= k < frames_of(rx_of(l)).len(),
    ensures
        0 <= r.0 < l.len(),
        0 <= r.1 < l[r.0].p.frames.len(),
        l[r.0].p.frames[r.1] == frames_of(rx_of(l))[k],
    decreases l.len(),
{
    lemma_rx_frames(l);
    lemma_rx_frames(l.drop_last());
    let m = l.map_values(|x: RxPkt| x.p);
    assert(m.drop_last() =~= l.drop_last().map_values(|x: RxPkt| x.p));
    let n = frames_of(rx_of(l.drop_last())).len() as int;
    if k < n {
        let r = lemma_rx_from(l.drop_last(), k);
        assert(l.drop_last()[r.0] == l[r.0]);
        r
    } else {
        (l.len() - 1, k - n)
    }
}

/// An ID the client gave that is not retired is recorded under its number, or given up by the connection.
pub proof fn lemma_given_known(h: Seq<Ev>, a: Seq<Act>, v: SpecConn, k: int)
    requires
        tokens_given(v),
        v.v_phase_spec() is Open,
        bare(frames_in(h, a)) == frames_of(rx_of(v.rx_log)),
        0 <= k < frames_in(h, a).len(),
        frames_in(h, a)[k].f matches SpecFrame::NewConnectionId { seq, .. } && !we_retired(h, a, seq),
    ensures
        frames_in(h, a)[k].f matches SpecFrame::NewConnectionId { seq, cid, .. } && (v.cids.peer_cids.received_cids().dom().contains(seq)
            && v.cids.peer_cids.received_cids()[seq].0 == cid || v.cids.peer_cids.evicted(seq)),
{
    let (g, q, l) = (frames_in(h, a), v.cids.peer_cids, v.rx_log);
    assert(bare(g)[k] == g[k].f);
    let (i, x) = lemma_rx_from(l, k);
    reveal(all_kept);
    reveal(floor_asked);
    assert(frame_kept(l[i].p.frames[x], q));
    if let SpecFrame::NewConnectionId { seq, .. } = g[k].f {
        if seq < q.largest_rpt_spec() {
            let (i2, x2) = choose|i2: int, x2: int| 0 <= i2 < l.len() && 0 <= x2 < l[i2].p.frames.len() && asks_floor(
                #[trigger] l[i2].p.frames[x2], q.largest_rpt_spec());
            let k2 = lemma_rx_there(l, i2, x2);
            assert(bare(g)[k2] == g[k2].f);
        }
    }
}

} // verus!
