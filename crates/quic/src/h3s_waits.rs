//! Why a request's output may wait in the glue's queue between calls: the stream still takes bytes, and fewer were sent on it than h3
//! emitted, so what holds the rest is the client's credit or a window (`lemma_entry_waits`). In the words of the frames sent, for the
//! layers above. Proof only.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use crate::api_spec::grants::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_rr::pq_has;
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_view::*;
#[cfg(verus_keep_ghost)]
use crate::conn::{conn_peer_inv, sent_frames, v_send_ended};
#[cfg(verus_keep_ghost)]
use crate::datagram::{SpecOutDatagram, SpecOutPacket};
#[cfg(verus_keep_ghost)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::h3_server_api::{h3s_bytes_ok, h3s_bytes_on, h3s_held_ok};
#[cfg(verus_keep_ghost)]
use crate::h3s_resets::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_tx::{tx_entry, tx_match};
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::log_frames;
#[cfg(verus_keep_ghost)]
use wire::varint::VARINT_MAX;

verus! {

/// A frame of the packets is one of them.
proof fn lemma_sent_in(ps: Seq<SpecOutPacket>, x: int) -> (r: (int, int))
    requires
        0 <= x < sent_frames(ps).len(),
    ensures
        0 <= r.0 < ps.len() && 0 <= r.1 < ps[r.0].frames.len() && ps[r.0].frames[r.1] == sent_frames(ps)[x],
    decreases ps.len(),
{
    let q = ps.drop_last();
    if x < sent_frames(q).len() {
        let r = lemma_sent_in(q, x);
        assert(q[r.0] == ps[r.0]);
        r
    } else {
        (ps.len() - 1, x - sent_frames(q).len())
    }
}

/// A frame of the log is one of its datagrams'.
pub proof fn lemma_log_in(log: Seq<SpecOutDatagram>, x: int) -> (m: int)
    requires
        0 <= x < log_frames(log).len(),
    ensures
        0 <= m < log.len() && carries(log[m], log_frames(log)[x]),
    decreases log.len(),
{
    let q = log.drop_last();
    if x < log_frames(q).len() {
        let m = lemma_log_in(q, x);
        assert(q[m] == log[m]);
        m
    } else {
        let r = lemma_sent_in(log.last().packets, x - log_frames(q).len());
        assert(log.last().packets[r.0].frames[r.1] == log_frames(log)[x]);
        log.len() - 1
    }
}

/// Entry `i` of the queue, not our control stream's, on an open connection whose events h3 all took.
#[verifier::spinoff_prover]
pub proof fn lemma_entry_waits(v: SpecH3Server, i: int)
    requires
        h3s_held_ok(v),
        pend_live(v.conn, v.pending),
        conn_peer_inv(v.conn),
        v.conn.v_phase_spec() is Open,
        v.started,
        v.conn.streams.events.len() == 0,
        0 <= i < v.pending.len(),
        v.pending[i].id != 3,
    ensures
        ({
            let id = v.pending[i].id;
            let fs = log_frames(v.conn.v_out_log());
            &&& id % 4 == 0
            &&& !v_send_ended(v.conn, id)
            &&& rfc_high(fs, id) < v.v_emitted(id).len()
            &&& forall|k: int| 0 <= k < fs.len() ==> !(#[trigger] fs[k] matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id)
        }),
{
    let (c, e, log) = (v.conn, v.pending[i], v.conn.v_out_log());
    let (id, fs) = (e.id, log_frames(log));
    assert(pq_has(v.pending, id));
    assert(h3s_bytes_on(v, id)) by { reveal(h3s_bytes_ok) }
    let s = c.streams.streams->0;
    assert(e.off < e.data.len() && !s.send_reset(id)) by { reveal(pend_live) }
    assert(!s.send_ended(id));
    crate::streams::lemma_wrote_fits(s, id);
    let m = v.v_emitted(id);
    assert(s.wrote(id).len() < m.len()) by {
        if m.len() <= VARINT_MAX {
            assert(tx_entry(s, m, e));
        }
    }
    assert forall|k: int| 0 <= k < fs.len() implies !(#[trigger] fs[k] matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id)
        && end_on(fs[k], id) <= s.wrote(id).len() by {
        let n = lemma_log_in(log, k);
        assert(abort_held(c, fs[k])) by { reveal(resets_held) }
        assert(top_held(s, log, id)) by { reveal(tops_held) }
        crate::streams::lemma_reset_rec(s, id);
    }
    lemma_high_le(fs, id, s.wrote(id).len());
}

} // verus!
