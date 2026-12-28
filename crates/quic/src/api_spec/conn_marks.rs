//! RFC 9000 §13.3: of what a connection sends until the client acknowledges it, what counts as sent and what as acknowledged, by its
//! records of connection IDs (`marks_out`, `marks_got`), and what a call may do to them. `ld_set::set_held` says where what counts is.
use vstd::prelude::*;

use super::conn_view::SpecConn;
use super::ld_held::*;
#[cfg(verus_keep_ghost)]
use super::ld_set::*;
#[cfg(verus_keep_ghost)]
use super::ld_run::LdRun;
use crate::api_spec::conn_api::SpecRecord;
use crate::cid::{LocalCids, PeerCids};
#[cfg(verus_keep_ghost)]
use crate::conn::{ids_report, streams_told, told_report, told_to, peer_ids_held, peer_ids_left, peer_ids_same, rec_retires, retire_due, rets_kept, rets_out, sent_frames};
use crate::datagram::SpecOutPacket;
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::streams::{strm, tx_id};
#[cfg(verus_keep_ghost)]
use crate::rec_frames::{desc_spec, descs};
use crate::sent::RecFrame;
use crate::streams::Streams;

verus! {

/// The client told us to retire its ID `s`, and we owe no RETIRE_CONNECTION_ID for it (§19.16).
pub open spec fn retire_out(p: PeerCids, s: u64) -> bool {
    s < p.largest_rpt_spec() && !p.retire_pending_spec().contains(s)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# *  New connection IDs are sent in NEW_CONNECTION_ID frames and
//# retransmitted if the packet containing them is lost.
/// Our ID numbered `s`, in use and not the handshake's, waits for no NEW_CONNECTION_ID frame.
pub open spec fn id_out(l: LocalCids, s: u64) -> bool {
    s != 0 && crate::cid::local_has_seq(l.active_spec(), s) && !l.pending_spec().contains(s)
}

/// No more of our IDs count.
pub open spec fn local_marks(l: LocalCids, l2: LocalCids) -> bool {
    forall|s: u64| #[trigger] id_out(l2, s) ==> id_out(l, s)
}

/// The streams, if any, count `q` as sent (`Streams::marks_spec`), or as acknowledged.
pub open spec fn st_out(st: Option<Streams>, q: Claim) -> bool {
    st matches Some(s) && s.marks_spec().out.contains(q)
}

pub open spec fn st_got(st: Option<Streams>, q: Claim) -> bool {
    st matches Some(s) && s.marks_spec().got.contains(q)
}

/// They ever sent `q`.
pub open spec fn st_all(st: Option<Streams>, q: Claim) -> bool {
    st matches Some(s) && s.marks_spec().all.contains(q)
}

/// They count `q` as acknowledged, and what is of a stream's sending part as it knows it itself (`Streams`' `tx_known`).
pub open spec fn st_took(st: Option<Streams>, q: Claim) -> bool {
    st_got(st, q) && (tx_id(q) is Some ==> (st matches Some(s) && s.marks_spec().heard.contains(q)))
}

/// What counts as sent.
pub open spec fn marks_out(st: Option<Streams>, l: LocalCids, p: PeerCids) -> spec_fn(Claim) -> bool {
    |q: Claim| match q {
        Claim::Is(RecFrame::RetireConnectionId(s)) => retire_out(p, s),
        Claim::Is(RecFrame::NewConnectionId { seq }) => id_out(l, seq),
        _ => strm(q) && st_out(st, q),
    }
}

/// What counts as acknowledged.
pub open spec fn marks_got(st: Option<Streams>, l: LocalCids, p: PeerCids) -> spec_fn(Claim) -> bool {
    |q: Claim| match q {
        Claim::Is(RecFrame::RetireConnectionId(s)) => p.acked().contains(s),
        _ => strm(q) && st_got(st, q),
    }
}

pub open spec fn conn_out(v: SpecConn) -> spec_fn(Claim) -> bool {
    marks_out(v.streams.streams, v.cids.local_cids, v.cids.peer_cids)
}

pub open spec fn conn_got(v: SpecConn) -> spec_fn(Claim) -> bool {
    marks_got(v.streams.streams, v.cids.local_cids, v.cids.peer_cids)
}

/// Nothing more counts, of the client's IDs.
pub open spec fn peer_marks(p: PeerCids, p2: PeerCids) -> bool {
    &&& forall|s: u64| #[trigger] retire_out(p2, s) ==> retire_out(p, s)
    &&& forall|s: u64| #[trigger] p2.acked().contains(s) ==> p.acked().contains(s)
    &&& forall|s: u64| #[trigger] p2.retire_unacked_spec().contains(s) ==> p.retire_unacked_spec().contains(s)
}

/// Nothing more counts.
pub open spec fn marks_kept(st: Option<Streams>, l: LocalCids, p: PeerCids, st2: Option<Streams>, l2: LocalCids, p2: PeerCids) -> bool {
    &&& peer_marks(p, p2)
    &&& local_marks(l, l2)
    &&& forall|q: Claim| #[trigger] st_out(st2, q) ==> st_out(st, q)
    &&& forall|q: Claim| #[trigger] st_got(st2, q) ==> st_got(st, q)
    &&& st2 is Some ==> st is Some && super::ld_caught::got_on(st, st2)
    &&& forall|q: Claim| #[trigger] st_all(st2, q) ==> st_all(st, q)
}

pub open spec fn conn_marks_kept(o: SpecConn, n: SpecConn) -> bool {
    marks_kept(o.streams.streams, o.cids.local_cids, o.cids.peer_cids, n.streams.streams, n.cids.local_cids, n.cids.peer_cids)
}

pub proof fn lemma_peer_marks(p: PeerCids, p2: PeerCids)
    requires
        peer_ids_held(p, p2),
    ensures
        peer_marks(p, p2),
{
    assert forall|s: u64| #[trigger] retire_out(p2, s) implies retire_out(p, s) by {
        if p.retire_pending_spec().contains(s) {
            assert(p2.retire_pending_spec().contains(s));
        }
    }
}

/// What a report does to them.
pub proof fn lemma_marks_reported(r: Option<(bool, SpecRecord)>, st: Option<Streams>, l: LocalCids, p: PeerCids, st2: Option<Streams>, l2: LocalCids, p2: PeerCids)
    requires
        p.wf(),
        ids_report(p, l, r, p2, l2),
        told_report(st, r, st2),
        peer_ids_left(p, p2),
        rets_kept(p, p2),
    ensures
        forall|q: Claim| #[trigger] marks_out(st2, l2, p2)(q) ==> app(q) && (out_after(r, marks_out(st, l, p)(q), q) || marks_got(st, l, p)(q)),
        forall|q: Claim| #[trigger] marks_got(st2, l2, p2)(q) ==> app(q) && got_after(r, marks_got(st, l, p)(q), q),
{
    p.lemma_wf();
    reveal(ids_report);
    reveal(told_to);
    if let Some((_, rec)) = r {
        assert(rec.frames.take(rec.frames.len() as int) =~= rec.frames);
    }
    assert forall|q: Claim| #[trigger] marks_out(st2, l2, p2)(q) implies app(q) && (out_after(r, marks_out(st, l, p)(q), q) || marks_got(st, l, p)(q)) by {
        if q matches Claim::Is(RecFrame::NewConnectionId { .. }) {
            let s = q->Is_0->NewConnectionId_seq;
            assert(id_out(l2, s) && id_out(l, s));
            if let Some((lost, rec)) = r {
                lemma_rec_gives(rec.frames, s);
                if lost && crate::conn::rec_gives(rec.frames, s) {
                    assert(l2.pending_spec().contains(s));
                }
            }
        }
        if q matches Claim::Is(RecFrame::RetireConnectionId(_)) {
            let s = q->Is_0->RetireConnectionId_0;
            assert(p.retired(s));
            if p.retire_pending_spec().contains(s) {
                assert(p2.retire_pending_spec().contains(s));
            }
            if let Some((_, rec)) = r {
                lemma_rec_retires(rec.frames, s);
            }
        }
    }
    assert forall|q: Claim| #[trigger] marks_got(st2, l2, p2)(q) implies app(q) && got_after(r, marks_got(st, l, p)(q), q) by {
        if q matches Claim::Is(RecFrame::RetireConnectionId(_)) {
            let s = q->Is_0->RetireConnectionId_0;
            assert(p2.acked().contains(s));
            if let Some((_, rec)) = r {
                lemma_rec_retires(rec.frames, s);
            }
        }
    }
}

proof fn lemma_rec_gives(fs: Seq<RecFrame>, s: u64)
    ensures
        crate::conn::rec_gives(fs, s) == bears(fs, Claim::Is(RecFrame::NewConnectionId { seq: s })),
{
    let f = RecFrame::NewConnectionId { seq: s };
    if fs.contains(f) {
        let i = choose|i: int| 0 <= i < fs.len() && fs[i] == f;
        assert(fs[i] == f);
    }
}

pub(super) proof fn lemma_rec_retires(fs: Seq<RecFrame>, s: u64)
    ensures
        rec_retires(fs, s) == bears(fs, Claim::Is(RecFrame::RetireConnectionId(s))),
{
    let f = RecFrame::RetireConnectionId(s);
    if fs.contains(f) {
        let i = choose|i: int| 0 <= i < fs.len() && fs[i] == f;
        assert(fs[i] == f);
    }
}

} // verus!
