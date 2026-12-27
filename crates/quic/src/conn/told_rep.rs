//! RFC 9000 §13.3: what the report of a packet lost or acknowledged does to what counts of the streams' frames (`Streams::marks_spec`):
//! frame by frame (`told_to`), then of the record (`told_report`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_held::bears;
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_held::Claim;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_marks::{st_all, st_got, st_out, st_took};
use crate::api_spec::conn_api::SpecRecord;
use crate::api_spec::conn_view::SpecConn;
use crate::sent::RecFrame;
#[cfg(verus_keep_ghost)]
use crate::streams::strm;
use crate::streams::Streams;

verus! {

/// The first `n` frames of `fs`, of a packet lost or acknowledged, reported: none lost counts as sent, and nothing more counts as
/// acknowledged but what an acknowledged one carried.
#[verifier::opaque]
pub open spec fn told_to(s: Option<Streams>, lost: bool, fs: Seq<RecFrame>, n: int, s2: Option<Streams>) -> bool {
    &&& s is None ==> s2 is None
    &&& super::streams_tidy(s, s2)
    &&& forall|q: Claim| strm(q) && #[trigger] st_out(s2, q) ==> st_out(s, q) && !(lost && bears(fs.take(n), q))
    &&& forall|q: Claim| strm(q) && #[trigger] st_got(s2, q) ==> st_got(s, q) || !lost && bears(fs.take(n), q)
    // ... nor less
    &&& s2 is Some ==> forall|q: Claim| strm(q) && #[trigger] st_got(s, q) ==> st_got(s2, q)
    &&& s2 is Some && !lost ==> forall|q: Claim| strm(q) && #[trigger] bears(fs.take(n), q) ==> st_got(s2, q)
    // ... which a stream's sending part knows, of what it sent
    &&& s2 is Some ==> forall|q: Claim| #[trigger] st_all(s, q) ==> st_all(s2, q)
    &&& forall|q: Claim| #[trigger] st_all(s2, q) ==> st_all(s, q)
    &&& s2 is Some ==> forall|q: Claim| strm(q) && #[trigger] st_took(s, q) ==> st_took(s2, q)
    &&& s2 is Some && !lost ==> forall|q: Claim| strm(q) && st_all(s, q) && #[trigger] bears(fs.take(n), q) ==> st_took(s2, q)
}

/// ... of the record reported, if any.
pub open spec fn told_report(s: Option<Streams>, r: Option<(bool, SpecRecord)>, s2: Option<Streams>) -> bool {
    match r {
        Some((lost, rec)) => told_to(s, lost, rec.frames, rec.frames.len() as int, s2),
        None => told_to(s, false, Seq::empty(), 0, s2),
    }
}

/// `backlog_step`'s: the record it reports.
pub open spec fn conn_told_report(o: SpecConn, n: SpecConn) -> bool {
    o.rs matches Some(v) ==> told_report(o.streams.streams, crate::api::recovery::pump_report(v), n.streams.streams)
}

pub(super) proof fn lemma_told_to_none(s: Option<Streams>, lost: bool, fs: Seq<RecFrame>)
    ensures
        told_to(s, lost, fs, 0, s),
{
    if let Some(a) = s {
        crate::streams::lemma_tidy_refl(a);
    }
    reveal(told_to);
    assert forall|q: Claim| !#[trigger] bears(fs.take(0), q) by {}
}

/// One the streams have no part in.
pub(super) proof fn lemma_told_to_other(s: Option<Streams>, lost: bool, d: RecFrame)
    requires
        !crate::streams::is_stream_layer_frame(crate::rec_frames::frame_of_desc(d)),
    ensures
        told_to(s, lost, seq![d], 1, s),
{
    if let Some(a) = s {
        crate::streams::lemma_tidy_refl(a);
    }
    reveal(told_to);
    assert(seq![d].take(1) =~= seq![d]);
    crate::rec_frames::lemma_fd_tags(d);
    assert forall|q: Claim| strm(q) implies !#[trigger] bears(seq![d], q) by {
        assert(seq![d][0] == d);
    }
}

pub(super) proof fn lemma_told_to_one(s: Streams, lost: bool, d: RecFrame, s2: Streams)
    requires
        s2.marks_spec() == if lost { s.marks_spec().lost(d) } else { s.marks_spec().acked(d) },
        crate::streams::tidy_kept(s, s2),
    ensures
        told_to(Some(s), lost, seq![d], 1, Some(s2)),
{
    reveal(told_to);
    assert(seq![d].take(1) =~= seq![d]);
}

/// Frame `j` reported after those before it.
pub(super) proof fn lemma_told_to_step(s: Option<Streams>, lost: bool, fs: Seq<RecFrame>, j: int, s1: Option<Streams>, s2: Option<Streams>)
    requires
        0 <= j < fs.len(),
        told_to(s, lost, fs, j, s1),
        told_to(s1, lost, seq![fs[j]], 1, s2),
    ensures
        told_to(s, lost, fs, j + 1, s2),
{
    reveal(told_to);
    if let (Some(a), Some(b), Some(c)) = (s, s1, s2) {
        crate::streams::lemma_tidy_trans(a, b, c);
    }
    let (a, b, c) = (fs.take(j), seq![fs[j]], fs.take(j + 1));
    assert(b.take(1) =~= b);
    assert forall|q: Claim| #[trigger] bears(c, q) == (bears(a, q) || bears(b, q)) by {
        lemma_bears_push(a, fs[j], q);
        assert(a.push(fs[j]) =~= c);
    }
}

proof fn lemma_bears_push(a: Seq<RecFrame>, d: RecFrame, q: Claim)
    ensures
        bears(a.push(d), q) == (bears(a, q) || bears(seq![d], q)),
{
    let c = a.push(d);
    let n = a.len() as int;
    assert(c[n] == d && seq![d][0] == d);
    assert forall|i: int| 0 <= i < n implies c[i] == a[i] by {}
    if bears(a, q) {
        match q {
            Claim::Is(f) => {
                let i = choose|i: int| 0 <= i < n && a[i] == f;
                assert(c[i] == f);
            },
            Claim::Crypto { at } => {
                let i = choose|i: int| 0 <= i < n && ((#[trigger] a[i]) matches RecFrame::Crypto { off, len } && off <= at < off + len);
                assert(c[i] == a[i]);
            },
            Claim::Byte { id, at } => {
                let i = choose|i: int|
                    0 <= i < n && ((#[trigger] a[i]) matches RecFrame::Stream { id: d, off, len, .. } && d == id && off <= at < off + len);
                assert(c[i] == a[i]);
            },
            Claim::End { id } => {
                let i = choose|i: int| 0 <= i < n && ((#[trigger] a[i]) matches RecFrame::Stream { id: d, fin, .. } && d == id && fin);
                assert(c[i] == a[i]);
            },
        }
    }
}

/// Before the report the streams' events went on; after it nothing of theirs moved.
pub(super) proof fn lemma_told_report_same(s: Option<Streams>, s1: Option<Streams>, r: Option<(bool, SpecRecord)>, s2: Option<Streams>)
    requires
        s is None ==> s1 is None,
        super::streams_told(s, s1),
        s is Some && s1 is None ==> s2 is None,
        told_report(s1, r, s2),
    ensures
        told_report(s, r, s2),
{
    if let (Some(a), Some(b), Some(c)) = (s, s1, s2) {
        crate::streams::lemma_tidy_after(a, b, c);
    }
    reveal(told_to);
    assert forall|q: Claim| #[trigger] st_out(s2, q) implies st_out(s1, q) == st_out(s, q) by {}
    assert forall|q: Claim| #[trigger] st_got(s2, q) implies st_got(s1, q) == st_got(s, q) by {}
    assert forall|q: Claim| s2 is Some && strm(q) && #[trigger] st_got(s, q) implies st_got(s2, q) by {
        assert(st_got(s1, q));
    }
    assert forall|q: Claim| #[trigger] st_all(s2, q) implies st_all(s, q) by {
        assert(st_all(s1, q));
    }
    assert forall|q: Claim| s2 is Some && #[trigger] st_all(s, q) implies st_all(s2, q) by {
        assert(st_all(s1, q));
    }
    assert forall|q: Claim| s2 is Some && strm(q) && #[trigger] st_took(s, q) implies st_took(s2, q) by {
        assert(st_took(s1, q));
    }
}

/// A record without frames reported, or none: the streams told what they had.
pub proof fn lemma_told_idle(s: Option<Streams>, s2: Option<Streams>)
    requires
        s is None ==> s2 is None,
        super::streams_told(s, s2),
    ensures
        forall|r: Option<(bool, SpecRecord)>| (r matches Some((_, rec)) ==> rec.frames.len() == 0) ==> #[trigger] told_report(s, r, s2),
{
    assert forall|r: Option<(bool, SpecRecord)>| (r matches Some((_, rec)) ==> rec.frames.len() == 0) implies #[trigger] told_report(s, r, s2) by {
        reveal(told_to);
        if let Some((_, rec)) = r {
            assert(rec.frames.take(0) =~= rec.frames);
            assert forall|q: Claim| !#[trigger] bears(rec.frames.take(0), q) by {}
        } else {
            assert forall|q: Claim| !#[trigger] bears(Seq::<RecFrame>::empty().take(0), q) by {}
        }
    }
}

/// What it refuses: a lost packet's RESET_STREAM still counts as sent.
pub proof fn lemma_told_report_rejects(s: Streams, rec: SpecRecord, f: RecFrame, s2: Streams)
    requires
        rec.frames.contains(f),
        f is ResetStream,
        s2.marks_spec().out.contains(Claim::Is(f)),
    ensures
        !told_report(Some(s), Some((true, rec)), Some(s2)),
{
    let (q, n) = (Claim::Is(f), rec.frames.len() as int);
    assert(rec.frames.take(n) =~= rec.frames);
    assert(strm(q) && bears(rec.frames.take(n), q));
    if told_to(Some(s), true, rec.frames, n, Some(s2)) {
        reveal(told_to);
        assert(st_out(Some(s2), q));
    }
}

} // verus!
