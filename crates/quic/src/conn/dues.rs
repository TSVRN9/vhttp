//! RFC 9000 §13.3: what a step of `poll_transmit` does to what is owed the client: of what counts as sent (`marks_out`) after it, each was
//! so before it, or is in a frame built since; and a RETIRE_CONNECTION_ID owed is owed still or in a frame.
use vstd::prelude::*;

use crate::api_spec::conn_marks::{marks_got, marks_out, st_all};
use crate::streams::tx_id;
use crate::api_spec::ld_held::{bears, Claim};
use crate::api_spec::ld_set::packs;
use crate::cid::{LocalCids, PeerCids};
use crate::datagram::{SpecOutDatagram, SpecOutPacket};
use crate::frame::{spec_frame_type, SpecFrame};
use crate::payload::ack_eliciting;
use crate::rec_frames::{desc_spec, descs};
use crate::sent::RecFrame;
use crate::streams::Streams;

use super::{HsDone, extends, rets_kept, rets_out, rets_sent, retire_due, sent_frames, Connection};
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_caught::got_on;

verus! {

/// What says what is owed: the streams, both sides' connection IDs, and HANDSHAKE_DONE's state.
pub ghost struct Dues {
    pub st: Option<Streams>,
    pub l: LocalCids,
    pub p: PeerCids,
    pub done: HsDone,
}

impl Dues {
    pub open spec fn out(self, q: Claim) -> bool {
        marks_out(self.st, self.l, self.p)(q)
    }

    pub open spec fn got(self, q: Claim) -> bool {
        marks_got(self.st, self.l, self.p)(q)
    }

    pub open spec fn rets(self) -> Seq<u64> {
        self.p.retire_pending_spec()
    }
}

impl Connection {
    pub open(super) spec fn dues(&self) -> Dues {
        Dues { st: self.streams, l: self.local_cids, p: self.peer_cids, done: self.hs_done }
    }
}

/// Frame `f` carries `q`.
pub open spec fn says(f: SpecFrame, q: Claim) -> bool {
    desc_spec(f) matches Some(g) && bears(seq![g], q)
}

/// One of the frames `fs` does.
pub open spec fn framed(fs: Seq<SpecFrame>, q: Claim) -> bool {
    exists|i: int| 0 <= i < fs.len() && says(#[trigger] fs[i], q)
}

/// HANDSHAKE_DONE's state across frames `f0` to `f1`: it moves only from owed to sent, and a frame of it built since did that.
pub open spec fn done_framed(w0: Dues, f0: Seq<SpecFrame>, w1: Dues, f1: Seq<SpecFrame>) -> bool {
    &&& f0.contains(SpecFrame::HandshakeDone) ==> f1.contains(SpecFrame::HandshakeDone)
    &&& w1.done == w0.done || w0.done is Pending && w1.done is Sent
    &&& f1.contains(SpecFrame::HandshakeDone) && !f0.contains(SpecFrame::HandshakeDone) ==> w0.done is Pending && w1.done is Sent
}

/// What is owed went from `w0` to `w1` and the frames from `f0` to `f1`.
#[verifier::opaque]
pub open spec fn dues_out(w0: Dues, f0: Seq<SpecFrame>, w1: Dues, f1: Seq<SpecFrame>) -> bool {
    &&& done_framed(w0, f0, w1, f1)
    &&& rets_out(w0.rets(), f0, w1.rets(), f1)
    // one that begins to wait for its acknowledgment is in a frame built since
    &&& forall|s: u64| #[trigger] w1.p.retire_unacked_spec().contains(s) ==> w0.p.retire_unacked_spec().contains(s) || framed(f1,
        Claim::Is(RecFrame::RetireConnectionId(s)))
    &&& forall|q: Claim| #[trigger] w1.out(q) ==> w0.out(q) || framed(f1, q)
    &&& forall|q: Claim| #[trigger] framed(f0, q) ==> framed(f1, q)
    &&& forall|q: Claim| #[trigger] w1.got(q) ==> w0.got(q)
    &&& got_still(w0, w1)
    // what a frame says of a stream's sending part, the streams said
    &&& forall|q: Claim| tx_id(q) is Some && #[trigger] framed(f1, q) ==> framed(f0, q) || st_all(w1.st, q)
    // ... and they said no more
    &&& forall|q: Claim| #[trigger] st_all(w1.st, q) ==> st_all(w0.st, q) || framed(f1, q)
}

/// From frame `n` on none is of a stream's sending part.
pub open spec fn no_tx_from(fs: Seq<SpecFrame>, n: int) -> bool {
    forall|i: int| n <= i < fs.len() ==> !((#[trigger] fs[i]) is Stream) && !(fs[i] is ResetStream)
}

/// What the streams count as acknowledged they still do.
pub open spec fn got_still(w0: Dues, w1: Dues) -> bool {
    &&& w1.st is Some == w0.st is Some
    &&& w1.st is Some ==> got_on(w0.st, w1.st)
}

/// `dues_out` of a poll that returns `r`.
pub open spec fn dues_sent(o: Dues, c: Dues, r: Option<SpecOutDatagram>) -> bool {
    dues_out(o, Seq::empty(), c, match r {
        Some(d) => sent_frames(d.packets),
        None => Seq::empty(),
    })
}

/// A poll that sent nothing does not come to owe HANDSHAKE_DONE.
pub proof fn lemma_dues_none_done(w0: Dues, w1: Dues)
    ensures
        dues_sent(w0, w1, None) && w1.done is Pending ==> w0.done is Pending,
{
    reveal(dues_out);
}

/// Nothing more counts as sent or acknowledged, and none of the retirements owed left.
pub open spec fn dues_kept(w0: Dues, w1: Dues) -> bool {
    &&& w1.done == w0.done
    &&& forall|s: u64| #[trigger] w0.rets().contains(s) ==> w1.rets().contains(s)
    &&& forall|s: u64| #[trigger] w1.p.retire_unacked_spec().contains(s) ==> w0.p.retire_unacked_spec().contains(s)
    &&& forall|q: Claim| #[trigger] w1.out(q) ==> w0.out(q)
    &&& forall|q: Claim| #[trigger] w1.got(q) ==> w0.got(q)
    &&& got_still(w0, w1)
    &&& forall|q: Claim| #[trigger] st_all(w1.st, q) ==> st_all(w0.st, q)
}

proof fn lemma_framed_more(f0: Seq<SpecFrame>, f1: Seq<SpecFrame>)
    requires
        extends(f0, f1),
    ensures
        forall|q: Claim| #[trigger] framed(f0, q) ==> framed(f1, q),
{
    assert forall|q: Claim| #[trigger] framed(f0, q) implies framed(f1, q) by {
        let i = choose|i: int| 0 <= i < f0.len() && says(#[trigger] f0[i], q);
        assert(says(f1[i], q));
    }
}

/// Packets none of whose frames is of a stream's sending part.
pub(super) proof fn lemma_packets_no_tx(ps: Seq<SpecOutPacket>)
    requires
        forall|m: int, j: int| 0 <= m < ps.len() && 0 <= j < ps[m].frames.len() ==> !((#[trigger] ps[m].frames[j]) is Stream) && !(ps[m].frames[j] is ResetStream),
    ensures
        no_tx_from(sent_frames(ps), 0),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let (a, v, fs) = (ps.drop_last(), ps.last(), sent_frames(ps));
        assert forall|m: int, j: int| 0 <= m < a.len() && 0 <= j < a[m].frames.len() implies !((#[trigger] a[m].frames[j]) is Stream) && !(a[m].frames[j] is ResetStream) by {
            assert(a[m].frames[j] == ps[m].frames[j]);
        }
        lemma_packets_no_tx(a);
        assert(fs == sent_frames(a) + v.frames);
        assert forall|i: int| 0 <= i < fs.len() implies !((#[trigger] fs[i]) is Stream) && !(fs[i] is ResetStream) by {
            let n = sent_frames(a).len();
            if i < n {
                assert(fs[i] == sent_frames(a)[i]);
            } else {
                assert(fs[i] == ps[ps.len() - 1].frames[i - n]);
            }
        }
    }
}

/// None owed left, and the frames only grew.
pub(super) proof fn lemma_dues_more(w0: Dues, f0: Seq<SpecFrame>, w1: Dues, f1: Seq<SpecFrame>)
    requires
        dues_kept(w0, w1),
        extends(f0, f1),
        no_tx_from(f1, f0.len() as int),
        f1.contains(SpecFrame::HandshakeDone) ==> f0.contains(SpecFrame::HandshakeDone),
    ensures
        dues_out(w0, f0, w1, f1),
{
    assert forall|q: Claim| tx_id(q) is Some && #[trigger] framed(f1, q) implies framed(f0, q) || st_all(w1.st, q) by {
        let i = choose|i: int| 0 <= i < f1.len() && says(#[trigger] f1[i], q);
        let g = desc_spec(f1[i])->0;
        assert(seq![g].len() == 1 && seq![g][0] == g);
        assert(f1[i] is Stream || f1[i] is ResetStream);
        assert(says(f0[i], q));
    }
    lemma_dues_grew(w0, f0, w1, f1);
}

/// ... and what more counts as sent is in the new ones.
proof fn lemma_dues_grew(w0: Dues, f0: Seq<SpecFrame>, w1: Dues, f1: Seq<SpecFrame>)
    requires
        forall|s: u64| #[trigger] w0.rets().contains(s) ==> w1.rets().contains(s),
        forall|s: u64| #[trigger] w1.p.retire_unacked_spec().contains(s) ==> w0.p.retire_unacked_spec().contains(s) || framed(f1,
            Claim::Is(RecFrame::RetireConnectionId(s))),
        forall|q: Claim| #[trigger] w1.out(q) ==> w0.out(q) || framed(f1, q),
        forall|q: Claim| #[trigger] w1.got(q) ==> w0.got(q),
        got_still(w0, w1),
        extends(f0, f1),
        forall|q: Claim| tx_id(q) is Some && #[trigger] framed(f1, q) ==> framed(f0, q) || st_all(w1.st, q),
        forall|q: Claim| #[trigger] st_all(w1.st, q) ==> st_all(w0.st, q) || framed(f1, q),
        w1.done == w0.done,
        f1.contains(SpecFrame::HandshakeDone) ==> f0.contains(SpecFrame::HandshakeDone),
    ensures
        dues_out(w0, f0, w1, f1),
{
    reveal(rets_out);
    reveal(dues_out);
    lemma_framed_more(f0, f1);
    assert(done_framed(w0, f0, w1, f1)) by {
        if f0.contains(SpecFrame::HandshakeDone) {
            let i = choose|i: int| 0 <= i < f0.len() && f0[i] == SpecFrame::HandshakeDone;
            assert(f1[i] == f0[i]);
        }
    }
    let (p0, p1) = (w0.rets(), w1.rets());
    assert forall|s: u64| #[trigger] retire_due(p0, f0, s) implies retire_due(p1, f1, s) by {
        if f0.contains(SpecFrame::RetireConnectionId(s)) {
            let i = choose|i: int| 0 <= i < f0.len() && f0[i] == SpecFrame::RetireConnectionId(s);
            assert(f1[i] == f0[i]);
        }
    }
}

/// The streams sent the frames `fs`: nothing else of theirs counts as sent that did not.
pub open spec fn streams_said(o: Option<Streams>, c: Option<Streams>, fs: Seq<SpecFrame>) -> bool {
    match (o, c) {
        (Some(s0), Some(s1)) => crate::streams::told_sent(s0, s1, fs),
        (None, None) => fs.len() == 0,
        _ => false,
    }
}

/// Our connection IDs that began to count as sent are in frames built since.
pub(super) proof fn lemma_dues_ids(w0: Dues, f0: Seq<SpecFrame>, w1: Dues, f1: Seq<SpecFrame>)
    requires
        w1.p == w0.p,
        w1.st == w0.st,
        w1.done == w0.done,
        f1.contains(SpecFrame::HandshakeDone) ==> f0.contains(SpecFrame::HandshakeDone),
        extends(f0, f1),
        no_tx_from(f1, f0.len() as int),
        forall|s: u64| #[trigger] crate::api_spec::conn_marks::id_out(w1.l, s) ==> crate::api_spec::conn_marks::id_out(w0.l, s)
            || framed(f1, Claim::Is(RecFrame::NewConnectionId { seq: s })),
    ensures
        dues_out(w0, f0, w1, f1),
{
    let m = Dues { l: w1.l, ..w0 };
    lemma_dues_more(w0, f0, w0, f0);
    assert forall|q: Claim| #[trigger] w1.out(q) implies w0.out(q) || framed(f1, q) by {
        if let Claim::Is(RecFrame::NewConnectionId { seq }) = q {
            assert(crate::api_spec::conn_marks::id_out(w1.l, seq));
        }
    }
    assert forall|q: Claim| tx_id(q) is Some && #[trigger] framed(f1, q) implies framed(f0, q) || st_all(w1.st, q) by {
        let i = choose|i: int| 0 <= i < f1.len() && says(#[trigger] f1[i], q);
        let g = desc_spec(f1[i])->0;
        assert(seq![g].len() == 1 && seq![g][0] == g);
        assert(f1[i] is Stream || f1[i] is ResetStream);
        assert(says(f0[i], q));
    }
    lemma_dues_grew(w0, f0, w1, f1);
}

/// The streams' frames joined those built.
pub(super) proof fn lemma_dues_said(w0: Dues, f0: Seq<SpecFrame>, w1: Dues, f1: Seq<SpecFrame>)
    requires
        w1.l == w0.l && w1.p == w0.p && w1.done == w0.done,
        f1.contains(SpecFrame::HandshakeDone) ==> f0.contains(SpecFrame::HandshakeDone),
        streams_said(w0.st, w1.st, f1.skip(f0.len() as int)),
        extends(f0, f1),
    ensures
        dues_out(w0, f0, w1, f1),
{
    let n = f1.skip(f0.len() as int);
    assert forall|q: Claim| #[trigger] st_all(w1.st, q) implies st_all(w0.st, q) || framed(f1, q) by {
        if framed(n, q) {
            let i = choose|i: int| 0 <= i < n.len() && says(#[trigger] n[i], q);
            assert(says(f1[f0.len() + i], q));
        }
    }
    assert forall|q: Claim| #[trigger] w1.out(q) implies w0.out(q) || framed(f1, q) by {
        if framed(n, q) {
            let i = choose|i: int| 0 <= i < n.len() && says(#[trigger] n[i], q);
            assert(says(f1[f0.len() + i], q));
        }
    }
    assert forall|q: Claim| tx_id(q) is Some && #[trigger] framed(f1, q) implies framed(f0, q) || st_all(w1.st, q) by {
        let i = choose|i: int| 0 <= i < f1.len() && says(#[trigger] f1[i], q);
        if i < f0.len() {
            assert(says(f0[i], q));
        } else {
            assert(says(n[i - f0.len()], q));
            assert(framed(n, q));
        }
    }
    lemma_dues_grew(w0, f0, w1, f1);
}

/// A call that touches none of those owed, and sends nothing.
pub(super) proof fn lemma_dues_none(w: Dues)
    ensures
        dues_out(w, Seq::empty(), w, Seq::empty()),
{
    lemma_dues_more(w, Seq::empty(), w, Seq::empty());
}

pub(super) proof fn lemma_dues_trans(w0: Dues, f0: Seq<SpecFrame>, w1: Dues, f1: Seq<SpecFrame>, w2: Dues, f2: Seq<SpecFrame>)
    requires
        dues_out(w0, f0, w1, f1),
        dues_out(w1, f1, w2, f2),
    ensures
        dues_out(w0, f0, w2, f2),
{
    reveal(rets_out);
    reveal(dues_out);
}

/// A poll's: the teardown before it (`o` to `m`) keeps those owed, and the mark after it (`n` to `c`).
pub(super) proof fn lemma_dues_polled(o: Dues, m: Dues, n: Dues, c: Dues, r: Option<SpecOutDatagram>)
    requires
        rets_kept(o.p, m.p),
        dues_sent(m, n, r),
        rets_kept(n.p, c.p),
    ensures
        rets_sent(o.p, c.p, r),
{
    reveal(rets_out);
    reveal(dues_out);
    let (e, f) = (Seq::<SpecFrame>::empty(), match r {
        Some(d) => sent_frames(d.packets),
        None => Seq::empty(),
    });
    assert forall|s: u64| #[trigger] retire_due(o.rets(), e, s) implies retire_due(c.rets(), f, s) by {
        assert(o.rets().contains(s) && m.rets().contains(s));
        assert(retire_due(m.rets(), e, s));
        assert(retire_due(n.rets(), f, s));
    }
    assert(rets_out(o.rets(), e, c.rets(), f));
    assert(o.rets() == o.p.retire_pending_spec() && c.rets() == c.p.retire_pending_spec());
}

/// The first one owed goes in frame `g`.
pub(super) proof fn lemma_dues_push(w0: Dues, f0: Seq<SpecFrame>, w1: Dues, g: SpecFrame)
    requires
        w1.st == w0.st && w1.l == w0.l,
        w1.p.acked() == w0.p.acked() && w1.p.largest_rpt_spec() == w0.p.largest_rpt_spec(),
        w1.rets() == w0.rets() || w0.rets().len() > 0 && w1.rets() == w0.rets().drop_first() && g == SpecFrame::RetireConnectionId(w0.rets()[0]),
        forall|s: u64| #[trigger] w1.p.retire_unacked_spec().contains(s) ==> w0.p.retire_unacked_spec().contains(s) || g
            == SpecFrame::RetireConnectionId(s),
        !(g is Stream) && !(g is ResetStream),
        if g is HandshakeDone { w0.done is Pending && w1.done is Sent } else { w1.done == w0.done },
    ensures
        dues_out(w0, f0, w1, f0.push(g)),
{
    reveal(rets_out);
    reveal(dues_out);
    let f1 = f0.push(g);
    let (p0, p1) = (w0.rets(), w1.rets());
    lemma_framed_more(f0, f1);
    assert(f1.last() == g);
    assert(done_framed(w0, f0, w1, f1)) by {
        assert forall|x: SpecFrame| f1.contains(x) <==> f0.contains(x) || x == g by {
            if f0.contains(x) {
                let i = choose|i: int| 0 <= i < f0.len() && f0[i] == x;
                assert(f1[i] == x);
            }
            if f1.contains(x) {
                let i = choose|i: int| 0 <= i < f1.len() && f1[i] == x;
                if i < f0.len() {
                    assert(f0[i] == x);
                }
            }
            if x == g {
                assert(f1[f0.len() as int] == x);
            }
        }
    }
    assert forall|s: u64| #[trigger] retire_due(p0, f0, s) implies retire_due(p1, f1, s) by {
        if f0.contains(SpecFrame::RetireConnectionId(s)) {
            let i = choose|i: int| 0 <= i < f0.len() && f0[i] == SpecFrame::RetireConnectionId(s);
            assert(f1[i] == f0[i]);
        } else {
            let i = choose|i: int| 0 <= i < p0.len() && p0[i] == s;
            if p1 != p0 && i > 0 {
                assert(p1[i - 1] == s);
            } else if p1 != p0 {
                assert(f1[f0.len() as int] == SpecFrame::RetireConnectionId(s));
            }
        }
    }
    assert forall|s: u64| #[trigger] w1.p.retire_unacked_spec().contains(s) implies w0.p.retire_unacked_spec().contains(s) || framed(f1,
        Claim::Is(RecFrame::RetireConnectionId(s))) by {
        if !w0.p.retire_unacked_spec().contains(s) {
            assert(g == SpecFrame::RetireConnectionId(s));
            assert(seq![desc_spec(g)->0][0] == RecFrame::RetireConnectionId(s));
            assert(says(f1[f0.len() as int], Claim::Is(RecFrame::RetireConnectionId(s))));
        }
    }
    assert forall|q: Claim| #[trigger] w1.out(q) implies w0.out(q) || framed(f1, q) by {
        if let Claim::Is(RecFrame::RetireConnectionId(s)) = q {
            if p0.contains(s) {
                let i = choose|i: int| 0 <= i < p0.len() && p0[i] == s;
                if i > 0 {
                    assert(p1 == p0 || p1[i - 1] == s);
                }
                assert(g == SpecFrame::RetireConnectionId(s));
                assert(seq![desc_spec(g)->0][0] == q->Is_0);
                assert(says(f1[f0.len() as int], q));
            }
        }
    }
    assert forall|q: Claim| tx_id(q) is Some && #[trigger] framed(f1, q) implies framed(f0, q) || st_all(w1.st, q) by {
        let i = choose|i: int| 0 <= i < f1.len() && says(#[trigger] f1[i], q);
        let d = desc_spec(f1[i])->0;
        assert(seq![d].len() == 1 && seq![d][0] == d);
        assert(f1[i] is Stream || f1[i] is ResetStream);
        assert(says(f0[i], q));
    }
}

/// No packet joined, so none of those owed left.
pub(super) proof fn lemma_dues_idle(w0: Dues, w1: Dues, f: Seq<SpecFrame>)
    requires
        dues_out(w0, Seq::empty(), w1, Seq::empty()),
    ensures
        dues_out(w0, f, w1, f),
{
    reveal(rets_out);
    reveal(dues_out);
    let (p0, p1) = (w0.rets(), w1.rets());
    assert(!Seq::<SpecFrame>::empty().contains(SpecFrame::HandshakeDone));
    assert(done_framed(w0, f, w1, f));
    assert forall|s: u64| #[trigger] retire_due(p0, f, s) implies retire_due(p1, f, s) by {
        if p0.contains(s) {
            assert(retire_due(p0, Seq::empty(), s));
            assert(retire_due(p1, Seq::empty(), s));
        }
    }
    assert forall|q: Claim| #[trigger] w1.out(q) implies w0.out(q) || framed(f, q) by {
        assert(!framed(Seq::empty(), q));
    }
}

/// Packet `v` joins the packets `s`: what it took from those owed is in the datagram.
pub(super) proof fn lemma_dues_packet(w0: Dues, w1: Dues, s: Seq<SpecOutPacket>, v: SpecOutPacket)
    requires
        dues_out(w0, Seq::empty(), w1, v.frames),
    ensures
        dues_out(w0, sent_frames(s), w1, sent_frames(s.push(v))),
{
    reveal(rets_out);
    reveal(dues_out);
    let (a, b) = (sent_frames(s), sent_frames(s.push(v)));
    let (p0, p1) = (w0.rets(), w1.rets());
    assert(s.push(v).drop_last() =~= s);
    assert(b == a + v.frames);
    assert(extends(a, b));
    lemma_framed_more(a, b);
    assert(!Seq::<SpecFrame>::empty().contains(SpecFrame::HandshakeDone));
    assert(done_framed(w0, a, w1, b)) by {
        let hd = SpecFrame::HandshakeDone;
        if a.contains(hd) {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == hd;
            assert(b[i] == hd);
        } else if b.contains(hd) {
            let i = choose|i: int| 0 <= i < b.len() && b[i] == hd;
            if i < a.len() {
                assert(a[i] == hd);
            }
            assert(v.frames[i - a.len()] == hd);
        }
    }
    assert forall|x: u64| #[trigger] retire_due(p0, a, x) implies retire_due(p1, b, x) by {
        let r = SpecFrame::RetireConnectionId(x);
        if a.contains(r) {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == r;
            assert(b[i] == r);
        } else {
            assert(retire_due(p0, Seq::empty(), x));
            assert(retire_due(p1, v.frames, x));
            if v.frames.contains(r) {
                let i = choose|i: int| 0 <= i < v.frames.len() && v.frames[i] == r;
                assert(b[a.len() + i] == r);
            }
        }
    }
    assert forall|x: u64| #[trigger] w1.p.retire_unacked_spec().contains(x) implies w0.p.retire_unacked_spec().contains(x) || framed(b,
        Claim::Is(RecFrame::RetireConnectionId(x))) by {
        if !w0.p.retire_unacked_spec().contains(x) {
            let q = Claim::Is(RecFrame::RetireConnectionId(x));
            assert(framed(v.frames, q));
            let i = choose|i: int| 0 <= i < v.frames.len() && says(#[trigger] v.frames[i], q);
            assert(says(b[a.len() + i], q));
        }
    }
    assert forall|q: Claim| #[trigger] w1.out(q) implies w0.out(q) || framed(b, q) by {
        if !w0.out(q) {
            let i = choose|i: int| 0 <= i < v.frames.len() && says(#[trigger] v.frames[i], q);
            assert(says(b[a.len() + i], q));
        }
    }
    assert forall|q: Claim| #[trigger] st_all(w1.st, q) implies st_all(w0.st, q) || framed(b, q) by {
        if !st_all(w0.st, q) {
            let i = choose|i: int| 0 <= i < v.frames.len() && says(#[trigger] v.frames[i], q);
            assert(says(b[a.len() + i], q));
        }
    }
    assert forall|q: Claim| tx_id(q) is Some && #[trigger] framed(b, q) implies framed(a, q) || st_all(w1.st, q) by {
        let i = choose|i: int| 0 <= i < b.len() && says(#[trigger] b[i], q);
        if i < a.len() {
            assert(says(a[i], q));
        } else {
            assert(says(v.frames[i - a.len()], q));
            assert(framed(v.frames, q));
            assert(!framed(Seq::empty(), q));
        }
    }
}

/// A frame that carries `q` is recorded.
proof fn lemma_says_descs(fs: Seq<SpecFrame>, q: Claim)
    requires
        framed(fs, q),
    ensures
        bears(descs(fs), q),
{
    let i = choose|i: int| 0 <= i < fs.len() && says(#[trigger] fs[i], q);
    let g = desc_spec(fs[i])->0;
    assert(seq![g][0] == g);
    crate::api_spec::ld_held::lemma_descs_has(fs, i);
    let z = choose|z: int| 0 <= z < descs(fs).len() && descs(fs)[z] == g;
    assert(descs(fs)[z] == g);
}

/// ... in the packet it went in.
pub proof fn lemma_framed_packs(ps: Seq<SpecOutPacket>, q: Claim)
    requires
        framed(sent_frames(ps), q),
    ensures
        packs(ps, q),
    decreases ps.len(),
{
    let fs = sent_frames(ps);
    let i = choose|i: int| 0 <= i < fs.len() && says(#[trigger] fs[i], q);
    let (a, v) = (ps.drop_last(), ps.last());
    let n = sent_frames(a).len();
    if i < n {
        assert(says(sent_frames(a)[i], q));
        lemma_framed_packs(a, q);
        let j = choose|j: int| 0 <= j < a.len() && bears(descs((#[trigger] a[j]).frames), q);
        assert(ps[j] == a[j]);
    } else {
        assert(says(v.frames[i - n], q));
        lemma_says_descs(v.frames, q);
        assert(ps[ps.len() - 1] == v);
    }
}

/// ... and what a packet's record says one of its frames did.
proof fn lemma_descs_says(fs: Seq<SpecFrame>, z: int) -> (i: int)
    requires
        0 <= z < descs(fs).len(),
    ensures
        0 <= i < fs.len(),
        desc_spec(fs[i]) == Some(descs(fs)[z]),
    decreases fs.len(),
{
    let d = descs(fs.drop_last());
    if z < d.len() {
        let i = lemma_descs_says(fs.drop_last(), z);
        assert(fs.drop_last()[i] == fs[i]);
        assert(descs(fs)[z] == d[z]);
        i
    } else {
        fs.len() - 1
    }
}

pub proof fn lemma_packs_framed(ps: Seq<SpecOutPacket>, q: Claim)
    requires
        packs(ps, q),
        tx_id(q) is Some,
    ensures
        framed(sent_frames(ps), q),
    decreases ps.len(),
{
    let j = choose|j: int| 0 <= j < ps.len() && bears(descs((#[trigger] ps[j]).frames), q);
    let (a, v) = (ps.drop_last(), ps.last());
    let n = sent_frames(a).len();
    let fs = sent_frames(ps);
    if j < a.len() {
        assert(a[j] == ps[j]);
        lemma_packs_framed(a, q);
        let i = choose|i: int| 0 <= i < n && says(#[trigger] sent_frames(a)[i], q);
        assert(fs[i] == sent_frames(a)[i]);
    } else {
        let ds = descs(v.frames);
        let z = match q {
            Claim::Is(f) => choose|z: int| 0 <= z < ds.len() && ds[z] == f,
            Claim::Byte { id, at } => choose|z: int| 0 <= z < ds.len() && ((#[trigger] ds[z]) matches crate::sent::RecFrame::Stream { id: d, off, len, .. } && d == id && off <= at < off + len),
            Claim::End { id } => choose|z: int| 0 <= z < ds.len() && ((#[trigger] ds[z]) matches crate::sent::RecFrame::Stream { id: d, fin, .. } && d == id && fin),
            Claim::Crypto { .. } => 0,
        };
        let i = lemma_descs_says(v.frames, z);
        assert(seq![ds[z]][0] == ds[z]);
        assert(says(v.frames[i], q));
        assert(fs[n + i] == v.frames[i]);
    }
}

/// Packets of PATH frames alone say no HANDSHAKE_DONE.
pub(super) proof fn lemma_packets_no_hd(ps: Seq<SpecOutPacket>)
    requires
        forall|m: int, j: int| 0 <= m < ps.len() && 0 <= j < ps[m].frames.len() ==> !((#[trigger] ps[m].frames[j]) is HandshakeDone),
    ensures
        !sent_frames(ps).contains(SpecFrame::HandshakeDone),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let (a, b) = (sent_frames(ps.drop_last()), sent_frames(ps));
        assert forall|m: int, j: int| 0 <= m < ps.drop_last().len() && 0 <= j < ps.drop_last()[m].frames.len() implies !((#[trigger] ps.drop_last()[m].frames[j]) is HandshakeDone) by {
            assert(ps.drop_last()[m] == ps[m]);
        }
        lemma_packets_no_hd(ps.drop_last());
        assert(b == a + ps.last().frames);
        if b.contains(SpecFrame::HandshakeDone) {
            let i = choose|i: int| 0 <= i < b.len() && b[i] == SpecFrame::HandshakeDone;
            if i < a.len() {
                assert(a[i] == b[i]);
            } else {
                assert(ps[ps.len() - 1].frames[i - a.len()] is HandshakeDone);
            }
        }
    }
}

proof fn lemma_sent_frames_has(ps: Seq<SpecOutPacket>, i: int, f: SpecFrame)
    requires
        0 <= i < ps.len(),
        ps[i].frames.contains(f),
    ensures
        sent_frames(ps).contains(f),
    decreases ps.len(),
{
    let (a, b) = (sent_frames(ps.drop_last()), sent_frames(ps));
    assert(b == a + ps.last().frames);
    if i < ps.len() - 1 {
        assert(ps.drop_last()[i] == ps[i]);
        lemma_sent_frames_has(ps.drop_last(), i, f);
        let j = choose|j: int| 0 <= j < a.len() && a[j] == f;
        assert(b[j] == f);
    } else {
        let j = choose|j: int| 0 <= j < ps[i].frames.len() && ps[i].frames[j] == f;
        assert(b[a.len() + j] == f);
    }
}

/// What the packets a poll sent do to them.
pub proof fn lemma_dues_marks(m: Dues, n: Dues, ps: Seq<SpecOutPacket>, o1: spec_fn(Claim) -> bool, g1: spec_fn(Claim) -> bool, o2: spec_fn(Claim) -> bool,
    g2: spec_fn(Claim) -> bool)
    requires
        dues_out(m, Seq::empty(), n, sent_frames(ps)),
        o1 == marks_out(m.st, m.l, m.p) && g1 == marks_got(m.st, m.l, m.p),
        o2 == marks_out(n.st, n.l, n.p) && g2 == marks_got(n.st, n.l, n.p),
    ensures
        forall|q: Claim| #[trigger] o2(q) ==> o1(q) || crate::api_spec::ld_set::app(q) && packs(ps, q),
        forall|q: Claim| #[trigger] g2(q) ==> g1(q),
        got_still(m, n),
        forall|q: Claim| tx_id(q) is Some && #[trigger] packs(ps, q) ==> st_all(n.st, q),
        forall|q: Claim| #[trigger] st_all(n.st, q) ==> st_all(m.st, q) || packs(ps, q),
        forall|s: u64| #[trigger] n.p.retire_unacked_spec().contains(s) ==> m.p.retire_unacked_spec().contains(s) || packs(ps,
            Claim::Is(RecFrame::RetireConnectionId(s))),
        forall|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).frames.contains(SpecFrame::HandshakeDone) ==> m.done is Pending && n.done is Sent,
{
    reveal(dues_out);
    assert forall|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).frames.contains(SpecFrame::HandshakeDone) implies m.done is Pending
        && n.done is Sent by {
        assert(!Seq::<SpecFrame>::empty().contains(SpecFrame::HandshakeDone));
        lemma_sent_frames_has(ps, i, SpecFrame::HandshakeDone);
    }
    assert forall|s: u64| #[trigger] n.p.retire_unacked_spec().contains(s) implies m.p.retire_unacked_spec().contains(s) || packs(ps,
        Claim::Is(RecFrame::RetireConnectionId(s))) by {
        if !m.p.retire_unacked_spec().contains(s) {
            lemma_framed_packs(ps, Claim::Is(RecFrame::RetireConnectionId(s)));
        }
    }
    assert forall|q: Claim| #[trigger] st_all(n.st, q) implies st_all(m.st, q) || packs(ps, q) by {
        if !st_all(m.st, q) {
            lemma_framed_packs(ps, q);
        }
    }
    assert forall|q: Claim| tx_id(q) is Some && #[trigger] packs(ps, q) implies st_all(n.st, q) by {
        lemma_packs_framed(ps, q);
        assert(framed(sent_frames(ps), q));
        assert(!framed(Seq::empty(), q));
    }
    assert forall|q: Claim| #[trigger] o2(q) implies o1(q) || crate::api_spec::ld_set::app(q) && packs(ps, q) by {
        assert(n.out(q));
        if !m.out(q) {
            lemma_framed_packs(ps, q);
        }
    }
    assert forall|q: Claim| #[trigger] g2(q) implies g1(q) by {
        assert(n.got(q));
    }
}

proof fn lemma_says_eliciting(f: SpecFrame, q: Claim)
    requires
        says(f, q),
    ensures
        ack_eliciting(spec_frame_type(f)),
{
    if let SpecFrame::Stream { offset, fin, .. } = f {
        let (x, y) = (if offset > 0 { 4u64 } else { 0 }, if fin { 1u64 } else { 0 });
        assert(8 <= (8u64 | x | 2 | y) < 16) by (bit_vector)
            requires
                x == 0 || x == 4,
                y == 0 || y == 1,
        ;
    }
}

/// Frames none of which elicits an ACK carry none of it.
pub(super) proof fn lemma_dues_quiet(fs: Seq<SpecFrame>)
    requires
        forall|i: int| 0 <= i < fs.len() ==> !ack_eliciting(spec_frame_type(#[trigger] fs[i])),
    ensures
        forall|w0: Dues, w1: Dues| #[trigger] dues_out(w0, Seq::empty(), w1, fs) ==> dues_out(w0, Seq::empty(), w1, Seq::empty()),
{
    assert forall|q: Claim| !#[trigger] framed(fs, q) by {
        if framed(fs, q) {
            let i = choose|i: int| 0 <= i < fs.len() && says(#[trigger] fs[i], q);
            lemma_says_eliciting(fs[i], q);
        }
    }
    reveal(rets_out);
    reveal(dues_out);
    assert(!Seq::<SpecFrame>::empty().contains(SpecFrame::HandshakeDone));
    assert(!fs.contains(SpecFrame::HandshakeDone)) by {
        if fs.contains(SpecFrame::HandshakeDone) {
            let i = choose|i: int| 0 <= i < fs.len() && fs[i] == SpecFrame::HandshakeDone;
            assert(!ack_eliciting(spec_frame_type(fs[i])));
        }
    }
    assert forall|w0: Dues, w1: Dues| #[trigger] dues_out(w0, Seq::empty(), w1, fs) implies dues_out(w0, Seq::empty(), w1, Seq::empty()) by {
        assert forall|s: u64| #[trigger] retire_due(w0.rets(), Seq::empty(), s) implies retire_due(w1.rets(), Seq::empty(), s) by {
            assert(retire_due(w1.rets(), fs, s));
            if fs.contains(SpecFrame::RetireConnectionId(s)) {
                let i = choose|i: int| 0 <= i < fs.len() && fs[i] == SpecFrame::RetireConnectionId(s);
                assert(!ack_eliciting(spec_frame_type(fs[i])));
            }
        }
        assert forall|q: Claim| #[trigger] framed(Seq::<SpecFrame>::empty(), q) implies false by {}
    }
}

} // verus!
