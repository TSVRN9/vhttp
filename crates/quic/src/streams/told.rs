//! RFC 9000 §13.3: what our streams and their credit told the client, by the record of what they sent (`Marks`): a RESET_STREAM, a
//! STOP_SENDING or a limit that no part has pending is in a packet that counts as sent, or the client acknowledged it (`wf_told`).
//! `poll_frames` puts what it sends in the record; a loss takes it out; an acknowledgement is recorded for good. No other op touches it
//! (`told_same`).
use super::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_held::bears;
use crate::api_spec::ld_held::Claim;
#[cfg(verus_keep_ghost)]
use crate::conn::{framed, says};
use crate::sent::RecFrame;

verus! {

/// What counts as sent, and what as acknowledged.
pub ghost struct Marks {
    pub out: ISet<Claim>,
    pub got: ISet<Claim>,
}

impl Marks {
    pub open spec fn has(self, q: Claim) -> bool {
        self.out.contains(q) || self.got.contains(q)
    }

    pub open spec fn none() -> Marks {
        Marks { out: ISet::empty(), got: ISet::empty() }
    }

    /// Frame `f` was sent.
    pub open spec fn sent(self, f: SpecFrame) -> Marks {
        Marks { out: ISet::new(|q: Claim| self.out.contains(q) || says(f, q)), got: self.got }
    }

    /// ... or the frames `fs`.
    pub open spec fn sents(self, fs: Seq<SpecFrame>) -> Marks {
        Marks { out: ISet::new(|q: Claim| self.out.contains(q) || framed(fs, q)), got: self.got }
    }

    /// A packet with `d` was lost.
    pub open spec fn lost(self, d: RecFrame) -> Marks {
        Marks { out: ISet::new(|q: Claim| self.out.contains(q) && !bears(seq![d], q)), got: self.got }
    }

    pub open spec fn lost_f(self, f: SpecFrame) -> Marks {
        match crate::rec_frames::desc_spec(f) {
            Some(d) => self.lost(d),
            None => self,
        }
    }

    pub open spec fn acked_f(self, f: SpecFrame) -> Marks {
        match crate::rec_frames::desc_spec(f) {
            Some(d) => self.acked(d),
            None => self,
        }
    }

    /// ... or acknowledged.
    pub open spec fn acked(self, d: RecFrame) -> Marks {
        Marks { out: self.out, got: ISet::new(|q: Claim| self.got.contains(q) || bears(seq![d], q)) }
    }
}

pub open spec fn is(f: RecFrame) -> Claim {
    Claim::Is(f)
}

/// What a receiving part has no frame pending for was told: our STOP_SENDING, and the limit we raised.
pub open spec fn rx_told(id: u64, r: RecvStream, m: Marks) -> bool {
    &&& r.claim_stop() matches Some(c) ==> m.has(is(RecFrame::StopSending { id, code: c }))
    &&& r.claim_credit() matches Some(v) ==> m.has(is(RecFrame::MaxStreamData { id, max: v }))
}

/// The client acknowledged a RESET_STREAM of ours for stream `id`.
pub open spec fn reset_got(id: u64, m: Marks) -> bool {
    exists|code: u64, final_size: u64| m.got.contains(#[trigger] is(RecFrame::ResetStream { id, code, final_size }))
}

/// ... and a sending part: our RESET_STREAM.
pub open spec fn tx_told(id: u64, p: SendStream, m: Marks) -> bool {
    if p.state() is ResetRecvd {
        reset_got(id, m)
    } else {
        &&& p.claim_reset() matches Some((code, final_size)) ==> m.has(is(RecFrame::ResetStream { id, code, final_size }))
        &&& forall|o: nat| #[trigger] p.ackd(o) ==> m.got.contains(byte(id, o))
        &&& p.fin_acked_spec() ==> m.got.contains(Claim::End { id })
        &&& p.end_out() ==> m.has(Claim::End { id })
    }
}

pub open spec fn byte(id: u64, o: nat) -> Claim {
    Claim::Byte { id, at: o as int }
}

/// The client acknowledged `len` bytes of stream `id` from `off` on, and its end if `fin`.
pub open spec fn piece_got(id: u64, off: u64, len: u64, fin: bool, m: Marks) -> bool {
    &&& forall|o: nat| off <= o < off + len ==> m.got.contains(#[trigger] byte(id, o))
    &&& fin ==> m.got.contains(Claim::End { id })
}

pub(super) open spec fn ent_told(e: Entry, m: Marks) -> bool {
    &&& e.recv matches Some(r) ==> rx_told(e.id, r, m)
    &&& e.send matches Some(p) ==> tx_told(e.id, p, m) && p.flushed()
}

/// The op told the client nothing more by the entry's parts.
pub(super) open spec fn ent_claims_kept(a: Entry, b: Entry) -> bool {
    &&& b.id == a.id
    &&& b.recv matches Some(r1) ==> (a.recv matches Some(r0) && rx_claims_kept(r0, r1))
    &&& b.send matches Some(p1) ==> (a.send matches Some(p0) && tx_claims_kept(p0, p1) && (p0.flushed() ==> p1.flushed()))
}

/// A new entry's parts told it nothing.
pub(super) open spec fn ent_unsaid(e: Entry) -> bool {
    &&& e.recv matches Some(r) ==> r.claim_stop() is None && r.claim_credit() is None
    &&& e.send matches Some(p) ==> tx_untold(p) && p.flushed()
}

/// No MAX_STREAMS more counts as told.
pub(super) open spec fn ids_claims_kept(a: StreamIds, b: StreamIds) -> bool {
    forall|bidi: bool| (#[trigger] b.peer_credit_spec(bidi)).claim() is Some ==> b.peer_credit_spec(bidi).claim() == a.peer_credit_spec(bidi).claim()
}

/// The connection's limit, and the stream counts.
pub(super) open spec fn conn_told(ids: StreamIds, cr: RecvCredit, m: Marks) -> bool {
    &&& cr.claim() matches Some(v) ==> m.has(is(RecFrame::MaxData(v)))
    &&& forall|bidi: bool| (#[trigger] ids.peer_credit_spec(bidi)).claim() matches Some(max) ==> m.has(is(RecFrame::MaxStreams { bidi, max }))
}

#[verifier::opaque]
pub(super) open spec fn wf_told(entries: Seq<Entry>, ids: StreamIds, cr: RecvCredit, m: Marks) -> bool {
    &&& conn_told(ids, cr, m)
    &&& forall|k: int| 0 <= k < entries.len() ==> ent_told(#[trigger] entries[k], m)
}

/// A removed request stream is over (RFC 9000 §3.1): the client acknowledged our RESET_STREAM, or each of the `n` bytes sent and the
/// end.
pub open spec fn over_told(id: u64, n: nat, m: Marks) -> bool {
    reset_got(id, m) || m.got.contains(Claim::End { id }) && forall|o: nat| o < n ==> m.got.contains(#[trigger] byte(id, o))
}

/// So is each, `ends` the bytes sent on the streams; and each of ours that has no entry any more.
#[verifier::opaque]
pub(super) open(super) spec fn wf_over(a: Seq<Entry>, removed: Set<u64>, ends: Map<u64, nat>, m: Marks) -> bool {
    &&& forall|x: u64| #[trigger] removed.contains(x) && x % 4 == 0 ==> ends.contains_key(x) && over_told(x, ends[x], m)
    &&& forall|x: u64| own_gone(a, ends, x) ==> #[trigger] over_told(x, ends[x], m)
}

/// Our stream `x` sent and has no entry.
pub(super) open(super) spec fn own_gone(a: Seq<Entry>, ends: Map<u64, nat>, x: u64) -> bool {
    x % 4 == 3 && ends.contains_key(x) && !has_id(a, x)
}

/// Every stream of `a0` is in `a1`.
pub(super) open(super) spec fn ids_in(a0: Seq<Entry>, a1: Seq<Entry>) -> bool {
    forall|x: u64| #[trigger] has_id(a0, x) ==> has_id(a1, x)
}

pub(super) proof fn lemma_in_update(a: Seq<Entry>, i: int, e: Entry)
    requires
        0 <= i < a.len(),
        e.id == a[i].id,
    ensures
        ids_in(a, a.update(i, e)),
{
    assert forall|x: u64| #[trigger] has_id(a, x) implies has_id(a.update(i, e), x) by {
        let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == x;
        assert(a.update(i, e)[k].id == x);
    }
}

pub(super) proof fn lemma_in_insert(a: Seq<Entry>, i: int, e: Entry)
    requires
        0 <= i <= a.len(),
    ensures
        ids_in(a, a.insert(i, e)),
        has_id(a.insert(i, e), e.id),
{
    let t = a.insert(i, e);
    assert(t[i].id == e.id);
    assert forall|x: u64| #[trigger] has_id(a, x) implies has_id(t, x) by {
        let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == x;
        assert(t[if k < i { k } else { k + 1 }].id == x);
    }
}

/// No removed stream sent more, and no acknowledgement is forgotten.
pub(super) proof fn lemma_over_up(a0: Seq<Entry>, a1: Seq<Entry>, removed: Set<u64>, e0: Map<u64, nat>, e1: Map<u64, nat>, m0: Marks, m1: Marks)
    requires
        wf_over(a0, removed, e0, m0),
        a1 == a0 || ids_in(a0, a1),
        m0.got.subset_of(m1.got),
        forall|x: u64| #[trigger] removed.contains(x) && x % 4 == 0 && e0.contains_key(x) ==> e1.contains_key(x) && e1[x] == e0[x],
        e1 == e0 || exists|y: u64, n: nat| has_id(a1, y) && e1 == #[trigger] e0.insert(y, n),
    ensures
        wf_over(a1, removed, e1, m1),
{
    reveal(wf_over);
    assert forall|x: u64| #[trigger] removed.contains(x) && x % 4 == 0 implies e1.contains_key(x) && over_told(x, e1[x], m1) by {
        lemma_over_more(x, e0[x], m0, m1);
    }
    assert forall|x: u64| own_gone(a1, e1, x) implies #[trigger] over_told(x, e1[x], m1) by {
        assert(own_gone(a0, e0, x) && e1[x] == e0[x]);
        lemma_over_more(x, e0[x], m0, m1);
    }
}

proof fn lemma_over_more(x: u64, n: nat, m0: Marks, m1: Marks)
    requires
        over_told(x, n, m0),
        m0.got.subset_of(m1.got),
    ensures
        over_told(x, n, m1),
{
    if reset_got(x, m0) {
        let (code, final_size) = choose|code: u64, final_size: u64| m0.got.contains(#[trigger] is(RecFrame::ResetStream { id: x, code, final_size }));
        assert(m1.got.contains(is(RecFrame::ResetStream { id: x, code, final_size })));
    }
}

/// Stream `x`, whose sending part ended as `p`, is removed.
pub(super) proof fn lemma_over_removed(a: Seq<Entry>, i: int, removed: Set<u64>, ends: Map<u64, nat>, m: Marks, p: SendStream)
    requires
        wf_over(a, removed, ends, m),
        0 <= i < a.len(),
        p.wf(),
        p.state() is DataRecvd || p.state() is ResetRecvd,
        tx_told(a[i].id, p, m),
        ends.contains_key(a[i].id) && ends[a[i].id] == p.sent_end_spec(),
    ensures
        wf_over(a.remove(i), removed.insert(a[i].id), ends, m),
        wf_over(a.remove(i), removed, ends, m),
{
    reveal(wf_over);
    let x = a[i].id;
    if p.state() is DataRecvd {
        p.lemma_all_acked();
        assert forall|o: nat| o < ends[x] implies m.got.contains(#[trigger] byte(x, o)) by {
            assert(p.ackd(o));
        }
    }
    lemma_gone_one(a, i, ends);
}

/// Only stream `a[i]` lost its entry.
pub(super) proof fn lemma_gone_one(a: Seq<Entry>, i: int, ends: Map<u64, nat>)
    requires
        0 <= i < a.len(),
    ensures
        forall|x: u64| #[trigger] own_gone(a.remove(i), ends, x) ==> x == a[i].id || own_gone(a, ends, x),
{
    let t = a.remove(i);
    assert forall|x: u64| #[trigger] own_gone(t, ends, x) implies x == a[i].id || own_gone(a, ends, x) by {
        if has_id(a, x) && x != a[i].id {
            let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == x;
            assert(t[if k < i { k } else { k - 1 }].id == x);
        }
    }
}

/// Nothing more counts as sent or acknowledged, nor less.
pub open spec fn told_same(s0: Streams, s1: Streams) -> bool {
    s1.marks_spec() == s0.marks_spec()
}

/// A claim of the streams' frames.
pub open spec fn strm(q: Claim) -> bool {
    match q {
        Claim::Is(RecFrame::ResetStream { .. }) | Claim::Is(RecFrame::StopSending { .. }) => true,
        Claim::Is(RecFrame::MaxData(_)) | Claim::Is(RecFrame::MaxStreamData { .. }) | Claim::Is(RecFrame::MaxStreams { .. }) => true,
        Claim::Byte { .. } | Claim::End { .. } => true,
        _ => false,
    }
}

/// The frames `fs` were sent: nothing else counts as sent that did not, and nothing more as acknowledged.
pub open spec fn told_sent(s0: Streams, s1: Streams, fs: Seq<SpecFrame>) -> bool {
    &&& forall|q: Claim| strm(q) && #[trigger] s1.marks_spec().out.contains(q) ==> s0.marks_spec().out.contains(q) || framed(fs, q)
    &&& s1.marks_spec().got == s0.marks_spec().got
}

/// More counts as sent or acknowledged: what was told still was.
pub open spec fn marks_up(a: Marks, b: Marks) -> bool {
    a.out.subset_of(b.out) && a.got.subset_of(b.got)
}

/// Frame `f` says what a part's claim needs.
pub(super) proof fn lemma_says(m: Marks, f: SpecFrame, d: RecFrame)
    requires
        crate::rec_frames::desc_spec(f) == Some(d),
    ensures
        m.sent(f).out.contains(is(d)),
        marks_up(m, m.sent(f)),
{
    assert(seq![d][0] == d);
    assert(says(f, is(d)));
}

pub(super) proof fn lemma_told_ent(s: Streams, i: int)
    requires
        s.wf(),
        0 <= i < s.entries@.len(),
    ensures
        ent_told(s.entries@[i], s.marks@),
{
    reveal(wf_told);
}

pub(super) proof fn lemma_told_conn(s: Streams)
    requires
        s.wf(),
    ensures
        conn_told(s.ids, s.conn_recv, s.marks@),
{
    reveal(wf_told);
}

/// More counts: every part's claims stand.
pub(super) proof fn lemma_told_up(entries: Seq<Entry>, ids: StreamIds, cr: RecvCredit, m: Marks, m2: Marks)
    requires
        wf_told(entries, ids, cr, m),
        marks_up(m, m2),
    ensures
        wf_told(entries, ids, cr, m2),
{
    reveal(wf_told);
    assert forall|k: int| 0 <= k < entries.len() implies ent_told(#[trigger] entries[k], m2) by {
        assert(ent_told(entries[k], m));
    }
    assert forall|b: bool| (#[trigger] ids.peer_credit_spec(b)).claim() matches Some(max) ==> m2.has(is(RecFrame::MaxStreams { bidi: b, max })) by {}
}

pub(super) proof fn lemma_told_sent_one(s0: Streams, s1: Streams, s2: Streams, fs: Seq<SpecFrame>, f: SpecFrame)
    requires
        told_sent(s0, s1, fs),
        s2.marks_spec() == s1.marks_spec().sent(f) || s2.marks_spec() == s1.marks_spec(),
    ensures
        told_sent(s0, s2, fs.push(f)),
{
    let gs = fs.push(f);
    assert forall|q: Claim| strm(q) && #[trigger] s2.marks_spec().out.contains(q) implies s0.marks_spec().out.contains(q) || framed(gs, q) by {
        if s1.marks_spec().out.contains(q) {
            if framed(fs, q) {
                let i = choose|i: int| 0 <= i < fs.len() && says(#[trigger] fs[i], q);
                assert(says(gs[i], q));
            }
        } else {
            assert(says(gs[fs.len() as int], q));
        }
    }
}

pub(super) proof fn lemma_told_sent_add(s0: Streams, s1: Streams, s2: Streams, a: Seq<SpecFrame>, b: Seq<SpecFrame>)
    requires
        told_sent(s0, s1, a),
        told_sent(s1, s2, b),
    ensures
        told_sent(s0, s2, a + b),
{
    assert forall|q: Claim| strm(q) && #[trigger] s2.marks_spec().out.contains(q) implies s0.marks_spec().out.contains(q) || framed(a + b, q) by {
        if framed(a, q) {
            let i = choose|i: int| 0 <= i < a.len() && says(#[trigger] a[i], q);
            assert(says((a + b)[i], q));
        } else if framed(b, q) {
            let i = choose|i: int| 0 <= i < b.len() && says(#[trigger] b[i], q);
            assert(says((a + b)[a.len() + i], q));
        }
    }
}

/// Stream `id` counts nothing as told by a frame of the kind of `d`.
pub(super) open spec fn untold(e: Entry, d: RecFrame) -> bool {
    match d {
        RecFrame::ResetStream { .. } => e.send matches Some(p) ==> p.state() is ResetRecvd || p.claim_reset() is None,
        RecFrame::StopSending { .. } => e.recv matches Some(r) ==> r.claim_stop() is None,
        RecFrame::MaxStreamData { .. } => e.recv matches Some(r) ==> r.claim_credit() is None,
        RecFrame::Stream { fin, .. } => e.send matches Some(p) ==> fin ==> !p.end_out(),
        _ => true,
    }
}

/// A lost control frame of the receiving part (op 2 its STOP_SENDING, 3 its MAX_STREAM_DATA) counts no more.
pub(super) open spec fn recv_untold(e: Entry, op: u8) -> bool {
    e.recv matches Some(r) ==> (op == 2 ==> r.claim_stop() is None) && (op == 3 ==> r.claim_credit() is None)
}

pub open spec fn desc_stream(d: RecFrame) -> Option<u64> {
    match d {
        RecFrame::ResetStream { id, .. } => Some(id),
        RecFrame::StopSending { id, .. } => Some(id),
        RecFrame::MaxStreamData { id, .. } => Some(id),
        RecFrame::Stream { id, .. } => Some(id),
        _ => None,
    }
}

/// `d` lost, and what it told owed again: the invariant without it.
pub(super) proof fn lemma_told_lost(s: Streams, d: RecFrame)
    requires
        s.wf(),
        forall|k: int| 0 <= k < s.entries@.len() && Some((#[trigger] s.entries@[k]).id) == desc_stream(d) ==> untold(s.entries@[k], d),
        d is MaxData ==> s.conn_recv.claim() is None,
        d matches RecFrame::MaxStreams { bidi, .. } ==> s.ids.peer_credit_spec(bidi).claim() is None,
    ensures
        wf_told(s.entries@, s.ids, s.conn_recv, s.marks@.lost(d)),
{
    reveal(wf_told);
    let m = s.marks@;
    let m2 = m.lost(d);
    assert forall|f: RecFrame| f != d && m.has(is(f)) implies #[trigger] m2.has(is(f)) by {
        assert(!seq![d].contains(f)) by {
            assert(seq![d][0] == d);
        }
    }
    assert forall|k: int| 0 <= k < s.entries@.len() implies ent_told(#[trigger] s.entries@[k], m2) by {
        assert(ent_told(s.entries@[k], m));
        let id = s.entries@[k].id;
        if s.entries@[k].send matches Some(p) && p.end_out() {
            assert(!bears(seq![d], Claim::End { id }));
        }
    }
    assert forall|b: bool| (#[trigger] s.ids.peer_credit_spec(b)).claim() matches Some(max) ==> m2.has(is(RecFrame::MaxStreams { bidi: b, max })) by {}
}

pub(super) proof fn lemma_reset_got(m: Marks, id: u64, code: u64, final_size: u64)
    ensures
        reset_got(id, m.acked(RecFrame::ResetStream { id, code, final_size })),
        marks_up(m, m.acked(RecFrame::ResetStream { id, code, final_size })),
{
    let d = RecFrame::ResetStream { id, code, final_size };
    assert(seq![d][0] == d);
    assert(m.acked(d).got.contains(is(d)));
}

pub(super) proof fn lemma_acked_f(m: Marks, f: SpecFrame)
    ensures
        marks_up(m, m.acked_f(f)),
        f matches SpecFrame::ResetStream { stream_id, .. } ==> reset_got(stream_id, m.acked_f(f)),
        f matches SpecFrame::Stream { stream_id, offset, data, fin } ==> data.len() <= u16::MAX ==> piece_got(stream_id, offset, data.len() as u64, fin, m.acked_f(f)),
{
    if let SpecFrame::Stream { stream_id, offset, data, fin } = f {
        lemma_piece_got(m, stream_id, offset, data.len() as u16, fin);
    }
    if let SpecFrame::ResetStream { stream_id, error_code, final_size } = f {
        lemma_reset_got(m, stream_id, error_code, final_size);
    }
}

pub(super) proof fn lemma_piece_got(m: Marks, id: u64, off: u64, len: u16, fin: bool)
    ensures
        piece_got(id, off, len as u64, fin, m.acked(RecFrame::Stream { id, off, len, fin })),
{
    let d = RecFrame::Stream { id, off, len, fin };
    assert(seq![d][0] == d);
}

/// The frames `fs` of part `p0` went out.
pub(super) proof fn lemma_told_polled(id: u64, p0: SendStream, p1: SendStream, m: Marks, fs: Seq<SpecFrame>)
    requires
        tx_told(id, p0, m),
        tx_polled(p0, p1, framed(fs, Claim::End { id })),
    ensures
        tx_told(id, p1, m.sents(fs)),
{
}

/// The end is among the frames `a`, or in `f` after them.
pub(super) proof fn lemma_framed_push(a: Seq<SpecFrame>, f: SpecFrame, q: Claim)
    ensures
        framed(a + seq![f], q) == (framed(a, q) || says(f, q)),
{
    let b = a + seq![f];
    if framed(a, q) {
        let i = choose|i: int| 0 <= i < a.len() && says(#[trigger] a[i], q);
        assert(says(b[i], q));
    }
    if says(f, q) {
        assert(says(b[a.len() as int], q));
    }
    if framed(b, q) {
        let i = choose|i: int| 0 <= i < b.len() && says(#[trigger] b[i], q);
        assert(i < a.len() ==> says(a[i], q));
    }
}

/// A STREAM frame says its stream ends when its FIN is set.
pub(super) proof fn lemma_says_end(id: u64, offset: u64, data: Seq<u8>, fin: bool)
    ensures
        says(SpecFrame::Stream { stream_id: id, offset, data, fin }, Claim::End { id }) == fin,
{
    let d = RecFrame::Stream { id, off: offset, len: data.len() as u16, fin };
    assert(seq![d][0] == d);
}

/// What the invariant refuses: a STOP_SENDING neither pending, nor in a packet that counts as sent, nor acknowledged.
pub proof fn lemma_told_rejects(id: u64, r: RecvStream, m: Marks, c: u64)
    requires
        r.claim_stop() == Some(c),
        !m.out.contains(is(RecFrame::StopSending { id, code: c })),
        !m.got.contains(is(RecFrame::StopSending { id, code: c })),
    ensures
        !rx_told(id, r, m),
{
}

} // verus!
