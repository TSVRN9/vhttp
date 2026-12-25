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
use crate::conn::{ids_report, peer_ids_held, peer_ids_left, peer_ids_same, rec_retires, retire_due, rets_kept, rets_out, sent_frames};
use crate::datagram::SpecOutPacket;
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::rec_frames::{desc_spec, descs};
use crate::sent::RecFrame;
use crate::streams::Streams;

verus! {

/// The client told us to retire its ID `s`, and we owe no RETIRE_CONNECTION_ID for it (§19.16).
pub open spec fn retire_out(p: PeerCids, s: u64) -> bool {
    s < p.largest_rpt_spec() && !p.retire_pending_spec().contains(s)
}

/// What counts as sent.
pub open spec fn marks_out(st: Option<Streams>, l: LocalCids, p: PeerCids) -> spec_fn(Claim) -> bool {
    |q: Claim| match q {
        Claim::Is(RecFrame::RetireConnectionId(s)) => retire_out(p, s),
        _ => false,
    }
}

/// What counts as acknowledged.
pub open spec fn marks_got(st: Option<Streams>, l: LocalCids, p: PeerCids) -> spec_fn(Claim) -> bool {
    |q: Claim| match q {
        Claim::Is(RecFrame::RetireConnectionId(s)) => p.acked().contains(s),
        _ => false,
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
}

/// Nothing more counts.
pub open spec fn marks_kept(st: Option<Streams>, l: LocalCids, p: PeerCids, st2: Option<Streams>, l2: LocalCids, p2: PeerCids) -> bool {
    peer_marks(p, p2)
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
        peer_ids_left(p, p2),
        rets_kept(p, p2),
    ensures
        forall|q: Claim| #[trigger] marks_out(st2, l2, p2)(q) ==> app(q) && (out_after(r, marks_out(st, l, p)(q), q) || marks_got(st, l, p)(q)),
        forall|q: Claim| #[trigger] marks_got(st2, l2, p2)(q) ==> app(q) && got_after(r, marks_got(st, l, p)(q), q),
{
    p.lemma_wf();
    reveal(ids_report);
    assert forall|q: Claim| #[trigger] marks_out(st2, l2, p2)(q) implies app(q) && (out_after(r, marks_out(st, l, p)(q), q) || marks_got(st, l, p)(q)) by {
        let s = q->Is_0->RetireConnectionId_0;
        assert(p.retired(s));
        if p.retire_pending_spec().contains(s) {
            assert(p2.retire_pending_spec().contains(s));
        }
        if let Some((_, rec)) = r {
            lemma_rec_retires(rec.frames, s);
        }
    }
    assert forall|q: Claim| #[trigger] marks_got(st2, l2, p2)(q) implies app(q) && got_after(r, marks_got(st, l, p)(q), q) by {
        let s = q->Is_0->RetireConnectionId_0;
        assert(p2.acked().contains(s));
        if let Some((_, rec)) = r {
            lemma_rec_retires(rec.frames, s);
        }
    }
}

/// What the packets `ps` do to them.
pub proof fn lemma_marks_sent(st: Option<Streams>, l: LocalCids, p: PeerCids, ps: Seq<SpecOutPacket>, st2: Option<Streams>, l2: LocalCids, p2: PeerCids)
    requires
        peer_ids_same(p, p2),
        rets_out(p.retire_pending_spec(), Seq::empty(), p2.retire_pending_spec(), sent_frames(ps)),
    ensures
        forall|q: Claim| #[trigger] marks_out(st2, l2, p2)(q) ==> marks_out(st, l, p)(q) || app(q) && packs(ps, q),
        forall|q: Claim| #[trigger] marks_got(st2, l2, p2)(q) ==> marks_got(st, l, p)(q),
{
    reveal(rets_out);
    assert forall|q: Claim| #[trigger] marks_out(st2, l2, p2)(q) implies marks_out(st, l, p)(q) || app(q) && packs(ps, q) by {
        let s = q->Is_0->RetireConnectionId_0;
        assert(retire_out(p2, s));
        if p.retire_pending_spec().contains(s) {
            assert(retire_due(p.retire_pending_spec(), Seq::empty(), s));
            assert(retire_due(p2.retire_pending_spec(), sent_frames(ps), s));
            lemma_sent_packs(ps, SpecFrame::RetireConnectionId(s), q->Is_0);
        }
    }
}

/// A frame of descriptor `g` among those of the packets.
pub proof fn lemma_sent_packs(ps: Seq<SpecOutPacket>, f: SpecFrame, g: RecFrame)
    requires
        sent_frames(ps).contains(f),
        desc_spec(f) == Some(g),
    ensures
        packs(ps, Claim::Is(g)),
    decreases ps.len(),
{
    let (a, b) = (sent_frames(ps.drop_last()), sent_frames(ps));
    let i = choose|i: int| 0 <= i < b.len() && b[i] == f;
    if i < a.len() {
        assert(a[i] == f);
        lemma_sent_packs(ps.drop_last(), f, g);
        let j = choose|j: int| 0 <= j < ps.drop_last().len() && bears(descs((#[trigger] ps.drop_last()[j]).frames), Claim::Is(g));
        assert(ps[j] == ps.drop_last()[j]);
    } else {
        let fs = ps[ps.len() - 1].frames;
        assert(fs[i - a.len()] == f);
        lemma_descs_has(fs, i - a.len());
        assert(bears(descs(ps[ps.len() - 1].frames), Claim::Is(g)));
    }
}

proof fn lemma_rec_retires(fs: Seq<RecFrame>, s: u64)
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
