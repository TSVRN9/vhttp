#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_held::bears;
use super::*;
use super::spent;
#[cfg(verus_keep_ghost)]
use crate::avl;
#[cfg(verus_keep_ghost)]
use crate::rec_frames::frame_of_desc;
use crate::sent::RecFrame;

verus! {

broadcast use {crate::streams::hist::lemma_tops_self, crate::streams::hist::lemma_tops_steps};

/// The record of the lost frame `f`, if its description is one, is taken out last.
proof fn lemma_lost_marks(s0: Streams, s1: Streams, f: Option<RecFrame>)
    requires
        s0.wf(),
        s1 == (Streams { marks: s1.marks, ..s0 }),
        s1.marks@ == (match f { Some(d) => s0.marks@.lost(d), None => s0.marks@ }),
        f matches Some(d) ==> {
            &&& forall|k: int| 0 <= k < s0.entries@.len() && Some((#[trigger] s0.entries@[k]).id) == desc_stream(d) ==> untold(s0.entries@[k], d)
            &&& d is MaxData ==> s0.conn_recv.claim() is None
            &&& d matches RecFrame::MaxStreams { bidi, .. } ==> s0.ids.peer_credit_spec(bidi).claim() is None
        },
    ensures
        s1.wf(),
        s1.failed_spec() == s0.failed_spec(),
        s1.tx_held() == s0.tx_held(),
        s1.measure() == s0.measure(),
        qs4_rest(s0, s1),
        grants_kept(s0, s1),
        inits_kept(s0, s1),
        tx_kept_but(s0, s1, None),
        hist::tops_kept(s0, s1),
        ends_up(s0, s1),
        forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
        forall|j: u64| #[trigger] s1.rx_spec(j) == s0.rx_spec(j),
        forall|j: u64| #[trigger] s1.reset_rec(j) == s0.reset_rec(j),
        forall|j: u64| #[trigger] s1.send_reset(j) == s0.send_reset(j),
        forall|j: u64| #[trigger] s1.is_removed(j) == s0.is_removed(j),
        forall|j: u64| #[trigger] s1.tx_out(j) == s0.tx_out(j),
{
    if let Some(d) = f {
        lemma_told_lost(s0, d);
    }
    lemma_marks_only(s0, s1);
}

/// The report `d` that op `op` of `send_op` hears of stream `id`, if of an acknowledgement.
pub(super) open spec fn op_of(id: u64, op: u8, off: u64, len: u64, fin: bool, d: Option<RecFrame>) -> bool {
    if op == 0 {
        len <= u16::MAX && d == Some(RecFrame::Stream { id, off, len: len as u16, fin })
    } else if op == 1 {
        d matches Some(RecFrame::ResetStream { id: x, .. }) && x == id
    } else {
        d is None
    }
}

pub(super) open spec fn acked_by(m: Marks, d: Option<RecFrame>) -> Marks {
    match d {
        Some(g) => m.acked(g),
        None => m,
    }
}

/// What the acknowledgement adds, all of stream `id`.
proof fn lemma_acked_by(m: Marks, id: u64, op: u8, off: u64, len: u64, fin: bool, d: Option<RecFrame>)
    requires
        op_of(id, op, off, len, fin, d),
    ensures
        marks_by(m, acked_by(m, d), Some(id)),
        op == 0 ==> piece_got(id, off, len, fin, acked_by(m, d)),
        op == 1 ==> reset_got(id, acked_by(m, d)),
        forall|o: nat| acked_by(m, d).heard.contains(#[trigger] byte(id, o)) ==> m.heard.contains(byte(id, o)) || op == 0 && off <= o < off + len,
        acked_by(m, d).heard.contains(Claim::End { id }) ==> m.heard.contains(Claim::End { id }) || op == 0 && fin && m.all.contains(Claim::End { id }),
        reset_heard(id, acked_by(m, d)) ==> reset_heard(id, m) || op == 1 && exists|code: u64, final_size: u64| m.all.contains(#[trigger] is(RecFrame::ResetStream { id, code, final_size })),
{
    if let Some(g) = d {
        assert(seq![g][0] == g);
        assert(seq![g].len() == 1);
        assert forall|q: Claim| #[trigger] bears(seq![g], q) implies tx_id(q) is Some ==> tx_id(q) == Some(id) by {}
        if let RecFrame::Stream { len: n, .. } = g {
            lemma_piece_got(m, id, off, n, fin);
        }
        if let RecFrame::ResetStream { code, final_size, .. } = g {
            lemma_reset_got(m, id, code, final_size);
        }
        if reset_heard(id, m.acked(g)) {
            let (code, final_size) = choose|code: u64, final_size: u64| m.acked(g).heard.contains(#[trigger] is(RecFrame::ResetStream { id, code, final_size }));
            let q = is(RecFrame::ResetStream { id, code, final_size });
            assert(m.heard.contains(q) || m.all.contains(q) && bears(seq![g], q));
        }
    }
}

/// What `Streams::part_op` did to an entry's sending part: what the lemmas about the swapped entry ask.
#[verifier::opaque]
pub(super) open spec fn part_did(p0: SendStream, p1: SendStream, op: u8, off: u64, len: u64, fin: bool) -> bool {
    &&& p0.wf() && p1.wf()
    &&& p0.flushed() ==> p1.flushed()
    &&& op == 1 ==> p0.state() is ResetSent && p1.state() is ResetRecvd || !(p0.state() is ResetSent) && p1 == p0
    &&& op == 0 ==> tx_ack_kept(p0, p1)
    &&& op == 0 ==> p1.ended_spec() == p0.ended_spec()
    &&& p0.fin_written_spec() ==> p1.fin_written_spec()
    &&& op == 0 ==> {
        &&& forall|o: nat| #[trigger] p1.ackd(o) == (p0.ackd(o) || !(p0.state() is ResetRecvd) && off <= o < off + len)
        &&& p1.fin_acked_spec() == (p0.fin_acked_spec() || fin && (p0.state() is DataSent || p0.state() is ResetSent))
        &&& p0.state() is DataRecvd ==> p1.fin_acked_spec()
        &&& p1.end_out() ==> p0.end_out()
        &&& p0.state() is DataSent ==> p1.state() is DataSent || p1.state() is DataRecvd || is_reset(p1.state())
        &&& p0.state() is ResetSent ==> is_reset(p1.state())
        &&& !(p0.state() is DataSent || p0.state() is ResetSent) ==> p1.state() == p0.state()
    }
    &&& op >= 2 ==> tx_claims_kept(p0, p1)
    &&& op >= 2 ==> p1.state() == p0.state()
    &&& op == 2 && fin ==> !p1.end_out()
    &&& op > 2 ==> p1.state() is ResetRecvd || p1.claim_reset() is None
    &&& cuts_kept(p0, p1)
    &&& p1.cap_spec() == p0.cap_spec()
    &&& !(p1.state() is ResetRecvd) ==> !(p0.state() is ResetRecvd) && p1.flight_spec() == if (op == 0 || op == 2) && len > 0 {
        p0.flight_spec().remove((off, (off + len) as u64))
    } else {
        p0.flight_spec()
    }
    &&& p1.ranges_held() <= p0.ranges_held() && p1.td_nodes() == p0.td_nodes() && p1.td_window() == p0.td_window()
    &&& p1.sent_end_spec() == p0.sent_end_spec() && p1.max_spec() == p0.max_spec() && p1.reset_spec() == p0.reset_spec()
    &&& p1.held_spec() <= p0.held_spec() && p1.fin_written_spec() == p0.fin_written_spec() && p1.all_written() == p0.all_written()
}

/// ... and the stream's part, having heard it.
proof fn lemma_acked_ent(s0: Streams, e0: Entry, ne: Entry, op: u8, off: u64, len: u64, fin: bool, d: Option<RecFrame>)
    requires
        said_ok(s0.ids, s0.marks@),
        ent_told(e0, s0.marks@),
        op_of(e0.id, op, off, len, fin, d),
        ne.id == e0.id && ne.recv == e0.recv,
        e0.send is None ==> ne.send is None,
        e0.send matches Some(p0) ==> ne.send matches Some(p1) && {
            &&& p0.wf() && p1.wf()
            &&& p0.flushed() ==> p1.flushed()
            &&& op == 1 ==> p0.state() is ResetSent && p1.state() is ResetRecvd || !(p0.state() is ResetSent) && p1 == p0
            &&& op == 0 ==> tx_ack_kept(p0, p1)
            &&& p1.sent_end_spec() == p0.sent_end_spec()
            &&& op == 0 ==> p1.ended_spec() == p0.ended_spec()
            &&& p0.fin_written_spec() ==> p1.fin_written_spec()
            &&& op == 0 ==> {
                &&& forall|o: nat| #[trigger] p1.ackd(o) == (p0.ackd(o) || !(p0.state() is ResetRecvd) && off <= o < off + len)
                &&& p1.fin_acked_spec() == (p0.fin_acked_spec() || fin && (p0.state() is DataSent || p0.state() is ResetSent))
                &&& p0.state() is DataRecvd ==> p1.fin_acked_spec()
                &&& p1.end_out() ==> p0.end_out()
                &&& p0.state() is DataSent ==> p1.state() is DataSent || p1.state() is DataRecvd || is_reset(p1.state())
                &&& p0.state() is ResetSent ==> is_reset(p1.state())
                &&& !(p0.state() is DataSent || p0.state() is ResetSent) ==> p1.state() == p0.state()
            }
            &&& op >= 2 ==> tx_claims_kept(p0, p1)
            &&& cuts_kept(p0, p1)
        },
    ensures
        marks_by(s0.marks@, acked_by(s0.marks@, d), Some(e0.id)),
        ent_told(ne, acked_by(s0.marks@, d)),
{
    lemma_acked_by(s0.marks@, e0.id, op, off, len, fin, d);
    if let (Some(p0), Some(p1)) = (e0.send, ne.send) {
        let (a, b) = (s0.marks@, acked_by(s0.marks@, d));
        lemma_cuts_up(e0.id, p0, a, b);
        assert(cuts_said(ne.id, p1, b));
        assert(tx_told(e0.id, p0, a) && tx_known(e0.id, p0, a));
        if op == 1 {
            assert(reset_heard(e0.id, b) ==> is_reset(p0.state()));
            assert(tx_told(ne.id, p1, b));
            assert(tx_known(ne.id, p1, b));
        } else if op == 0 {
            assert(reset_heard(e0.id, b) ==> reset_heard(e0.id, a));
            p0.lemma_wf();
            if p0.state() is ResetRecvd {
                lemma_over_more(e0.id, p0.sent_end_spec() as nat, a, b);
            } else if p1.state() is ResetRecvd {
                assert forall|o: nat| o < p1.sent_end_spec() implies b.got.contains(#[trigger] byte(ne.id, o)) by {
                    assert(p1.ackd(o));
                }
            }
            assert(tx_told(ne.id, p1, b));
            assert forall|o: nat| b.heard.contains(#[trigger] byte(ne.id, o)) && !(p1.state() is ResetRecvd) implies p1.ackd(o) by {}
            assert(b.all == a.all);
            assert(reset_heard(e0.id, b) ==> p1.state() is ResetRecvd);
            assert(tx_known(ne.id, p1, b));
        } else {
            if p0.state() is ResetRecvd {
                lemma_over_more(e0.id, p0.sent_end_spec() as nat, a, b);
            }
            assert(tx_told(ne.id, p1, b));
            assert(tx_known(ne.id, p1, b));
        }
    }
}

/// ... of a stream with no entry left.
proof fn lemma_acked_gone(s0: Streams, s1: Streams, id: u64, op: u8, off: u64, len: u64, fin: bool, d: Option<RecFrame>)
    requires
        s0.wf(),
        !has_id(s0.entries@, id),
        op_of(id, op, off, len, fin, d),
        s1 == (Streams { marks: s1.marks, ..s0 }),
        s1.marks@ == acked_by(s0.marks@, d),
    ensures
        s1.wf(),
        only_marks(s0, s1),
{
    let (m, m2) = (s0.marks@, s1.marks@);
    lemma_told_said(s0);
    lemma_acked_by(m, id, op, off, len, fin, d);
    lemma_told_conn(s0);
    let x = if marks_by(m, m2, None) { None::<u64> } else { Some(id) };
    if x is Some {
        let q = choose|q: Claim| #[trigger] m2.heard.contains(q) && !m.heard.contains(q) && tx_id(q) is Some;
        assert(m2.heard.contains(q) && !m.heard.contains(q) && tx_id(q) is Some);
        assert(m.all.contains(q));
        assert(created(s0.ids, id));
    }
    assert forall|k: int| 0 <= k < s1.entries@.len() implies s0.entries@.contains(#[trigger] s1.entries@[k]) && x != Some(s1.entries@[k].id) by {}
    lemma_told_set(s0, s1, x);
    lemma_marks_only(s0, s1);
}

/// ... of no stream's sending part.
proof fn lemma_acked_other(s0: Streams, s1: Streams, d: Option<RecFrame>)
    requires
        s0.wf(),
        d matches Some(g) ==> !(g is Stream) && !(g is ResetStream),
        s1 == (Streams { marks: s1.marks, ..s0 }),
        s1.marks@ == acked_by(s0.marks@, d),
    ensures
        s1.wf(),
        only_marks(s0, s1),
{
    if let Some(g) = d {
        assert(seq![g][0] == g && seq![g].len() == 1);
    }
    lemma_told_conn(s0);
    lemma_told_set(s0, s1, None);
    lemma_marks_only(s0, s1);
}

/// What `lemma_marks_only` says of the rest.
spec fn only_marks(s0: Streams, s1: Streams) -> bool {
    &&& s1.failed_spec() == s0.failed_spec()
    &&& s1.tx_held() == s0.tx_held()
    &&& s1.measure() == s0.measure()
    &&& s1.n_entries() == s0.n_entries()
    &&& qs4_rest(s0, s1)
    &&& grants_kept(s0, s1)
    &&& inits_kept(s0, s1)
    &&& tx_kept_but(s0, s1, None)
    &&& forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j)
    &&& forall|j: u64| #[trigger] s1.reset_rec(j) == s0.reset_rec(j)
    &&& forall|j: u64| #[trigger] s1.send_reset(j) == s0.send_reset(j)
    &&& forall|j: u64| #[trigger] s1.is_removed(j) == s0.is_removed(j)
    &&& forall|j: u64| #[trigger] s1.tx_out(j) == s0.tx_out(j)
    &&& forall|b: bool| #[trigger] s1.peer_closed(b) == s0.peer_closed(b)
}

impl Streams {
    /// `on_frame_acked`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn on_frame_acked_ensures(old: Streams, new: Streams, f: &Frame, r: Ghost<nat>) -> bool {
        &&& new.wf()
        &&& !new.failed_spec()
        &&& new.tx_held() <= old.tx_held()
        &&& new.conn_recv_spec().window_spec() == old.conn_recv_spec().window_spec()
        &&& forall|j: u64| #[trigger] new.reset_rec(j) == old.reset_rec(j)
        &&& forall|j: u64| #[trigger] new.rx_trace(j) == old.rx_trace(j)
        &&& forall|j: u64| #[trigger] old.is_removed(j) ==> new.is_removed(j)
        // E5: a peer stream is re-credited only as this ack removes it.
        &&& forall|b: bool| #[trigger]
            new.peer_closed(b) == old.peer_closed(b) || (new.peer_closed(
                b,
            ) == old.peer_closed(b) + 1 && (frame_stream_id(f@) matches Some(id) && (id
                % 4 == 0) == b && (id % 4 == 0 || id % 4 == 2) && new.is_removed(id)
                && !old.is_removed(id)))
        &&& piece_removed(old, new, f@)
        &&& tx_kept_but(old, new, piece_stream(f@))
        &&& forall|j: u64| #[trigger] new.send_reset(j) == old.send_reset(j)
        &&& new.n_entries() <= old.n_entries()
        &&& r@ <= (old.n_entries() - new.n_entries()) * c_gc()
    }

    /// Frame `f`, returned by `poll_frames`, was acknowledged. A sending part's ack may end the
    /// stream, which is then removed (§4.4: flow control state is kept until then). Returns the removal's cost
    /// (`gc`): charged per entry removed, so an ACK's removals cost at most `max_entries()·c_gc()` (9b2 Task 10d).
    pub fn on_frame_acked(&mut self, f: &Frame) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            !old(self).failed_spec(),
            // D10 (b): a STREAM frame's piece is in flight unless its part was reset (conn's `pieces_ok`).
            f@ matches SpecFrame::Stream { data, .. } ==> data.len() <= u16::MAX,
            piece_in_flight(*old(self), f@),
        ensures
            // §13.3: the frame counts as acknowledged.
            final(self).marks_spec() == old(self).marks_spec().acked_f(f@),
            // QS-4b (QS4-R3): the advertised stream windows unchanged.
            inits_kept(*old(self), *final(self)),
            // §4.1, §4.6: the credit record stands.
            grants_kept(*old(self), *final(self)),
            Self::on_frame_acked_ensures(*old(self), *final(self), f, r),
            // QS-4: no receive history changes, nothing pushed, the peer limits kept.
            peer_quiet(*old(self), *final(self)),
            final(self).measure() <= old(self).measure(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let ghost gd = crate::rec_frames::desc_spec(f@);
        let ghost mut work: nat = 0;
        match f {
            Frame::Stream { stream_id, offset, data, fin } => {
                let Ghost(c) = self.send_op(*stream_id, 0, *offset, data.len() as u64, *fin, Ghost(gd));
                proof {
                    work = work + c;
                }
            },
            Frame::ResetStream { stream_id, .. } => {
                let Ghost(c) = self.send_op(*stream_id, 1, 0, 0, false, Ghost(gd));
                proof {
                    work = work + c;
                }
            },
            _ => {
                self.marks = Ghost(acked_by(self.marks@, gd));
                proof {
                    lemma_tidy_same(s0, *self);
                    lemma_acked_other(s0, *self, gd);
                    assert(tx_kept_but(s0, *self, None));
                }
            },
        }
        proof {
            s0.ids.lemma_wf();
            self.ids.lemma_wf();
            lemma_quiet_step(s0, *self);
        }
        Ghost(work)
    }

    /// `on_frame_lost`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn on_frame_lost_ensures(old: Streams, new: Streams, f: &Frame) -> bool {
        &&& new.wf()
        &&& !new.failed_spec()
        &&& new.tx_held() <= old.tx_held()
        &&& new.conn_recv_spec().window_spec() == old.conn_recv_spec().window_spec()
        &&& forall|j: u64| #[trigger] new.reset_rec(j) == old.reset_rec(j)
        &&& forall|j: u64| #[trigger] new.rx_trace(j) == old.rx_trace(j)
        &&& forall|j: u64| #[trigger] new.is_removed(j) == old.is_removed(j)
        &&& piece_removed(old, new, f@)
        &&& tx_kept_but(old, new, piece_stream(f@))
        &&& forall|j: u64| #[trigger] new.send_reset(j) == old.send_reset(j)
    }

    /// Frame `f`, returned by `poll_frames`, was lost: lost STREAM bytes are queued again
    /// (unless the stream was reset since), RESET_STREAM and STOP_SENDING resent unchanged,
    /// and credit frames resent with the current value (§13.3).
    #[verifier::spinoff_prover]
    pub fn on_frame_lost(&mut self, f: &Frame)
        requires
            old(self).wf(),
            !old(self).failed_spec(),
            // D10 (b): a STREAM frame's piece is in flight unless its part was reset (conn's `pieces_ok`).
            f@ matches SpecFrame::Stream { data, .. } ==> data.len() <= u16::MAX,
            piece_in_flight(*old(self), f@),
        ensures
            // §13.3: the frame counts no more as sent.
            final(self).marks_spec() == old(self).marks_spec().lost_f(f@),
            // QS-4b (QS4-R3): the advertised stream windows unchanged.
            inits_kept(*old(self), *final(self)),
            // §4.1, §4.6: the credit record stands.
            grants_kept(*old(self), *final(self)),
            Self::on_frame_lost_ensures(*old(self), *final(self), f),
            // QS-4: no receive history changes, nothing pushed, the peer limits kept.
            peer_quiet(*old(self), *final(self)),
            final(self).measure() <= old(self).measure(),
    {
        proof { reveal(wf_limits); }
        let ghost s0 = *self;
        match f {
            // A loss removes no entry (`send_op` runs `gc` only on an ack): its cost is 0.
            Frame::Stream { stream_id, offset, data, fin } => {
                let _ = self.send_op(*stream_id, 2, *offset, data.len() as u64, *fin, Ghost(None));
            },
            Frame::ResetStream { stream_id, .. } => {
                let _ = self.send_op(*stream_id, 3, 0, 0, false, Ghost(None));
            },
            Frame::StopSending { stream_id, .. } => self.recv_lost(*stream_id, 2),
            Frame::MaxStreamData { stream_id, .. } => self.recv_lost(*stream_id, 3),
            Frame::MaxData(_) => self.max_data_lost(),
            Frame::MaxStreams { bidi, .. } => self.max_streams_lost(*bidi),
            _ => {
                proof {
                    assert(tx_kept_but(s0, *self, None));
                }
            },
        }
        let ghost sl = *self;
        self.marks = Ghost(self.marks@.lost_f(f@));
        proof {
            lemma_tidy_refl(s0);
            lemma_tidy_same(sl, *self);
            lemma_tidy_trans(s0, sl, *self);
            lemma_lost_marks(sl, *self, crate::rec_frames::desc_spec(f@));
            s0.ids.lemma_wf();
            self.ids.lemma_wf();
            lemma_quiet_step(s0, *self);
        }
    }

    /// Our MAX_DATA was lost: the limit is owed again.
    pub(super) fn max_data_lost(&mut self)
        requires
            old(self).wf(),
        ensures
            tidy_kept(*old(self), *final(self)),
            final(self).wf(),
            final(self).failed == old(self).failed,
            final(self).tx_held() == old(self).tx_held(),
            final(self).rx_conn == old(self).rx_conn,
            final(self).conn_recv_spec().window_spec() == old(self).conn_recv_spec().window_spec(),
            inits_kept(*old(self), *final(self)),
            qs4_kept(*old(self), *final(self)),
            forall|j: u64| #[trigger] final(self).reset_rec(j) == old(self).reset_rec(j),
            grants_kept(*old(self), *final(self)),
            forall|j: u64| #[trigger] final(self).rx_trace(j) == old(self).rx_trace(j),
            forall|j: u64| #[trigger] final(self).is_removed(j) == old(self).is_removed(j),
            forall|j: u64| #[trigger] final(self).tx_out(j) == old(self).tx_out(j),
            tx_kept_but(*old(self), *final(self), None),
            final(self).resets == old(self).resets,
            final(self).measure() == old(self).measure(),
            final(self).conn_recv.claim() is None,
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        self.conn_recv.on_lost();
        proof {
            spent::lemma_spent_told(s0.entries@, s0.conn_recv, self.conn_recv, s0.conn_counted);
            lemma_tidy_same(s0, *self);
            lemma_told_conn(s0);
            lemma_told_set(s0, *self, None);
            assert(forall|j: u64| #[trigger] self.rx_trace(j) == s0.rx_trace(j));
            lemma_measure_ent(s0, *self);
        }
    }

    /// Our MAX_STREAMS was lost: the count is owed again.
    pub(super) fn max_streams_lost(&mut self, bidi: bool)
        requires
            old(self).wf(),
        ensures
            tidy_kept(*old(self), *final(self)),
            final(self).wf(),
            final(self).failed == old(self).failed,
            final(self).tx_held() == old(self).tx_held(),
            final(self).rx_conn == old(self).rx_conn,
            final(self).conn_recv_spec().window_spec() == old(self).conn_recv_spec().window_spec(),
            inits_kept(*old(self), *final(self)),
            qs4_kept(*old(self), *final(self)),
            forall|j: u64| #[trigger] final(self).reset_rec(j) == old(self).reset_rec(j),
            grants_kept(*old(self), *final(self)),
            forall|j: u64| #[trigger] final(self).rx_trace(j) == old(self).rx_trace(j),
            forall|j: u64| #[trigger] final(self).is_removed(j) == old(self).is_removed(j),
            forall|j: u64| #[trigger] final(self).tx_out(j) == old(self).tx_out(j),
            tx_kept_but(*old(self), *final(self), None),
            final(self).resets == old(self).resets,
            final(self).measure() == old(self).measure(),
            final(self).ids.peer_credit_spec(bidi).claim() is None,
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        self.ids.max_streams_lost(bidi);
        proof {
            s0.ids.lemma_wf();
            self.ids.lemma_wf();
            lemma_tidy_same(s0, *self);
            lemma_told_conn(s0);
            lemma_grants_same(s0, *self);
            lemma_ids_frame(s0, *self);
            assert(forall|j: u64| #[trigger] self.rx_trace(j) == s0.rx_trace(j));
            lemma_measure_ent(s0, *self);
        }
    }

    /// `recv_op_at` on stream `id`'s entry, if it has one with a receiving part.
    pub(super) fn recv_lost(&mut self, id: u64, op: u8)
        requires
            old(self).wf(),
            op == 2 || op == 3,
        ensures
            tidy_kept(*old(self), *final(self)),
            forall|j: int| 0 <= j < final(self).entries@.len() && (#[trigger] final(self).entries@[j]).id == id ==> recv_untold(final(self).entries@[j], op),
            final(self).wf(),
            final(self).failed == old(self).failed,
            final(self).tx_held() <= old(self).tx_held(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_kept(*old(self), *final(self)),
            forall|j: u64| #[trigger] final(self).reset_rec(j) == old(self).reset_rec(j),
            grants_kept(*old(self), *final(self)),
            forall|j: u64| #[trigger] final(self).rx_trace(j) == old(self).rx_trace(j),
            forall|j: u64| #[trigger] final(self).is_removed(j) == old(self).is_removed(j),
            forall|j: u64| #[trigger] final(self).tx_out(j) == old(self).tx_out(j),
            final(self).resets == old(self).resets,
            final(self).measure() == old(self).measure(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let (found, Ghost(i), _) = self.find(id);
        proof { lemma_tidy_refl(s0); }
        if found {
            proof {
                assert(kept(s0, s0));
                assert(sends_same(s0, s0));
                lemma_credit_tx_none(s0, 0, Seq::<Frame>::empty());
            }
            self.recv_op_at(id, Ghost(i), op, Ghost(s0), Ghost(0), Ghost(Seq::<Frame>::empty()));
            proof {
                lemma_flights_same(s0, *self);
                lemma_measure_td(s0, *self);
            }
        }
    }

    /// An ack or loss on stream `id`'s sending part: op 0 data acked, 1 reset acked (each
    /// followed by `gc`), 2 data lost, 3 reset lost. Returns `gc`'s cost (0 on a loss, which removes nothing).
    pub(super) fn send_op(&mut self, id: u64, op: u8, off: u64, len: u64, fin: bool, Ghost(d): Ghost<Option<RecFrame>>) -> (r: Ghost<nat>)
        requires
            op_of(id, op, off, len, fin, d),
            old(self).wf(),
            (op == 0 || op == 2) && len > 0 && !old(self).let_go(id) ==> off + len <= VARINT_MAX && old(
                self,
            ).tx_flight(id).contains((off, (off + len) as u64)),
        ensures
            tidy_kept(*old(self), *final(self)),
            op == 3 ==> forall|j: int| 0 <= j < final(self).entries@.len() && (#[trigger] final(self).entries@[j]).id == id ==> untold(final(self).entries@[j], RecFrame::ResetStream { id: 0, code: 0, final_size: 0 }),
            op == 2 ==> forall|j: int| 0 <= j < final(self).entries@.len() && (#[trigger] final(self).entries@[j]).id == id ==> untold(final(self).entries@[j], RecFrame::Stream { id: 0, off: 0, len: 0, fin }),
            final(self).wf(),
            final(self).failed == old(self).failed,
            final(self).tx_held() <= old(self).tx_held(),
            final(self).measure() <= old(self).measure(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_rest(*old(self), *final(self)),
            final(self).marks@ == acked_by(old(self).marks@, d),
            forall|j: u64| #[trigger] final(self).reset_rec(j) == old(self).reset_rec(j),
            grants_kept(*old(self), *final(self)),
            forall|j: u64| #[trigger] final(self).rx_trace(j) == old(self).rx_trace(j),
            forall|j: u64| #[trigger] old(self).is_removed(j) ==> final(self).is_removed(j),
            op >= 2 ==> forall|j: u64|
                #[trigger] final(self).is_removed(j) == old(self).is_removed(j),
            forall|b: bool| #[trigger]
                final(self).peer_closed(b) == old(self).peer_closed(b) || (final(self).peer_closed(
                    b,
                ) == old(self).peer_closed(b) + 1 && (id % 4 == 0) == b && (id % 4 == 0 || id % 4
                    == 2) && final(self).is_removed(id) && !old(self).is_removed(id)),
            (op == 0 || op == 2) && len > 0 && !final(self).let_go(id) ==> !old(self).let_go(id) && final(self).tx_flight(id) == old(
                self,
            ).tx_flight(id).remove((off, (off + len) as u64)),
            tx_kept_but(
                *old(self),
                *final(self),
                if (op == 0 || op == 2) && len > 0 {
                    Some(id)
                } else {
                    None
                },
            ),
            final(self).resets == old(self).resets,
            final(self).n_entries() <= old(self).n_entries(),
            r@ <= (old(self).n_entries() - final(self).n_entries()) * c_gc(),
            op >= 2 ==> r@ == 0,
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let ghost mut work: nat = 0;
        // The lookup, the swaps and the removal's read are dropped here, as the sending part's worker is (L-QS RCA
        // 2026-12-03-ack-worker-uncharged): `send_op_b` charges them; this fn goes when conn converts (L-QC).
        let (found, Ghost(i), _) = self.find(id);
        if found {
            self.send_op_at(id, Ghost(i), op, off, len, fin, Ghost(d));
            if op < 2 {
                let ghost s1 = *self;
                let (_, Ghost(cg)) = self.gc(id, Ghost(i));
                proof {
                    lemma_tidy_gc(s0, s1, *self, id);
                    work = work + cg;
                    assert(self.send_reset(id) == s1.send_reset(id));
                    assert(!self.let_go(id) ==> self.tx_out(id) == s1.tx_out(id));
                    assert forall|j: u64| !#[trigger] self.let_go(j) implies self.tx_out(j) == s1.tx_out(j) by {}
                }
            }
        } else {
            proof {
                assert(self.tx_flight(id) == Set::<(u64, u64)>::empty());
            }
            self.marks = Ghost(acked_by(self.marks@, d));
            proof {
                lemma_tidy_same(s0, *self);
                lemma_acked_gone(s0, *self, id, op, off, len, fin, d);
            }
        }
        Ghost(work)
    }

    /// `send_op_at` on the entry's sending part (split from it for the rlimit).
    fn part_op(p: &mut SendStream, op: u8, off: u64, len: u64, fin: bool)
        requires
            old(p).wf(),
            (op == 0 || op == 2) && len > 0 && !(old(p).state() is ResetRecvd) ==> off + len <= VARINT_MAX && old(p).in_flight(off, len),
        ensures
            part_did(*old(p), *final(p), op, off, len, fin),
    {
        proof {
            p.lemma_wf();
            p.lemma_flight_idle();
            p.lemma_in_flight(off, len);
        }
        if op == 0 {
            p.on_data_acked(off, len, fin);
        } else if op == 1 {
            p.on_reset_acked();
        } else if op == 2 {
            p.on_data_lost(off, len, fin);
        } else {
            p.on_reset_lost();
        }
        proof { reveal(part_did); }
    }

    /// The entry back in its place after `part_op`: what `send_op_at` ensures (split from it for the rlimit).
    #[verifier::spinoff_prover]
    proof fn lemma_op_done(s0: Streams, s1: Streams, k: u64, i: usize, ne: Entry, op: u8, off: u64, len: u64, fin: bool, d: Option<RecFrame>)
        requires
            op_of(k, op, off, len, fin, d),
            s0.wf(),
            i < s0.entries@.len(),
            s0.entries@[i as int].id == k,
            (op == 0 || op == 2) && len > 0 && !s0.let_go(s0.entries@[i as int].id) ==> off + len
                <= VARINT_MAX && s0.tx_flight(s0.entries@[i as int].id).contains(
                (off, (off + len) as u64),
            ),
            s1.entries.wf(),
            s1 == (Streams { entries: s1.entries, marks: s1.marks, ..s0 }),
            s1.entries@ == s0.entries@.update(i as int, ne),
            s1.marks@ == acked_by(s0.marks@, d),
            ne == (Entry { send: ne.send, ..s0.entries@[i as int] }),
            s0.entries@[i as int].send is None ==> ne.send is None,
            s0.entries@[i as int].send matches Some(p0) ==> ne.send matches Some(p1) && part_did(p0, p1, op, off, len, fin),
        ensures
            op >= 2 ==> tidy_kept(s0, s1),
            tidy_but(s0, s1, Some(k)),
            op == 3 ==> untold(s1.entries@[i as int], RecFrame::ResetStream { id: 0, code: 0, final_size: 0 }),
            op == 2 ==> untold(s1.entries@[i as int], RecFrame::Stream { id: 0, off: 0, len: 0, fin }),
            s1.wf(),
            s1.entries@.len() == s0.entries@.len(),
            s1.entries@[i as int].id == s0.entries@[i as int].id,
            s1.failed == s0.failed,
            s1.tx_held() <= s0.tx_held(),
            s1.measure() <= s0.measure(),
            s1.rx_conn == s0.rx_conn,
            qs4_rest(s0, s1),
            s1.marks@ == acked_by(s0.marks@, d),
            grants_kept(s0, s1),
            s1.ids == s0.ids,
            s1.removed == s0.removed,
            s1.resets == s0.resets,
            s1.same_traces(s0),
            forall|j: u64| #[trigger] s1.reset_rec(j) == s0.reset_rec(j),
            forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
            forall|j: u64| #[trigger] s1.is_removed(j) == s0.is_removed(j),
            forall|b: bool| #[trigger] s1.peer_closed(b) == s0.peer_closed(b),
            (op == 0 || op == 2) && len > 0 && !s1.let_go(s0.entries@[i as int].id)
                ==> !s0.let_go(s0.entries@[i as int].id) && s1.tx_flight(s0.entries@[i as int].id) == s0.tx_flight(
                s0.entries@[i as int].id,
            ).remove((off, (off + len) as u64)),
            tx_kept_but(
                s0,
                s1,
                if (op == 0 || op == 2) && len > 0 {
                    Some(s0.entries@[i as int].id)
                } else {
                    None
                },
            ),
    {
        hide(ent_told);
        hide(marks_by);
        hide(op_of);
        hide(acked_by);
        reveal(part_did);
        let e0 = s0.entries@[i as int];
        lemma_part_at(s0, i as int);
        lemma_tidy_update(s0, s1, i as int, ne);
        lemma_told_ent(s0, i as int);
        lemma_told_said(s0);
        lemma_acked_ent(s0, e0, ne, op, off, len, fin, d);
        lemma_swap_same_rx(s0, s1, i as int, ne);
        lemma_send_swap_measure(s0, s1, i as int, ne);
        lemma_send_op_flight(s0, s1, i as int, e0, ne, op, off, len);
    }

    /// `send_op` on entry `i`, before its `gc` (split from it for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn send_op_at(&mut self, k: u64, Ghost(i): Ghost<usize>, op: u8, off: u64, len: u64, fin: bool, Ghost(d): Ghost<Option<RecFrame>>)
        requires
            op_of(k, op, off, len, fin, d),
            old(self).wf(),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            (op == 0 || op == 2) && len > 0 && !old(self).let_go(old(self).entries@[i as int].id) ==> off + len
                <= VARINT_MAX && old(self).tx_flight(old(self).entries@[i as int].id).contains(
                (off, (off + len) as u64),
            ),
        ensures
            op >= 2 ==> tidy_kept(*old(self), *final(self)),
            tidy_but(*old(self), *final(self), Some(k)),
            op == 3 ==> untold(final(self).entries@[i as int], RecFrame::ResetStream { id: 0, code: 0, final_size: 0 }),
            op == 2 ==> untold(final(self).entries@[i as int], RecFrame::Stream { id: 0, off: 0, len: 0, fin }),
            final(self).wf(),
            final(self).entries@.len() == old(self).entries@.len(),
            final(self).entries@[i as int].id == old(self).entries@[i as int].id,
            final(self).failed == old(self).failed,
            final(self).tx_held() <= old(self).tx_held(),
            final(self).measure() <= old(self).measure(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_rest(*old(self), *final(self)),
            final(self).marks@ == acked_by(old(self).marks@, d),
            grants_kept(*old(self), *final(self)),
            final(self).ids == old(self).ids,
            final(self).removed == old(self).removed,
            final(self).resets == old(self).resets,
            final(self).same_traces(*old(self)),
            forall|j: u64| #[trigger] final(self).reset_rec(j) == old(self).reset_rec(j),
            forall|j: u64| #[trigger] final(self).rx_trace(j) == old(self).rx_trace(j),
            forall|j: u64| #[trigger] final(self).is_removed(j) == old(self).is_removed(j),
            forall|b: bool| #[trigger] final(self).peer_closed(b) == old(self).peer_closed(b),
            (op == 0 || op == 2) && len > 0 && !final(self).let_go(old(self).entries@[i as int].id)
                ==> !old(self).let_go(old(self).entries@[i as int].id) && final(self).tx_flight(old(self).entries@[i as int].id) == old(self).tx_flight(
                old(self).entries@[i as int].id,
            ).remove((off, (off + len) as u64)),
            tx_kept_but(
                *old(self),
                *final(self),
                if (op == 0 || op == 2) && len > 0 {
                    Some(old(self).entries@[i as int].id)
                } else {
                    None
                },
            ),
    {
        hide(op_of);
        hide(acked_by);
        proof { reveal(wf_entries); }
        let ghost s0 = *self;
        proof {
            lemma_entries_bound(*self);
        }
        let mut e = Entry { id: k, recv: None, send: None, queued: false, released: false };
        let _ = self.entries.em_swap(k, Ghost(i), &mut e);
        proof {
            assert(entry_ok(e, s0.rx_bidi, s0.rx_uni));
        }
        let ghost e0 = e;
        proof {
            assert(e0 == s0.entries@[i as int]);
        }
        if let Some(mut p) = e.send.take() {
            proof {
                lemma_part_at(s0, i as int);
                p.lemma_wf();
                p.lemma_in_flight(off, len);
            }
            let ghost p0 = p;
            Streams::part_op(&mut p, op, off, len, fin);
            proof { assert(e0.send == Some(p0)); }
            e.send = Some(p);
        }
        let ghost ne = e;
        assert(crate::streams::emap::ent_ok(ne)) by { reveal(part_did); }
        let _ = self.entries.em_swap(k, Ghost(i), &mut e);
        self.marks = Ghost(acked_by(self.marks@, d));
        proof {
            assert(self.entries@ == s0.entries@.update(i as int, ne));
            Streams::lemma_op_done(s0, *self, k, i, ne, op, off, len, fin, d);
        }
    }
}


// ---- The budget forms (FD-7, T17-template.md): `NAME_b` is `NAME` with its ghost cost ticked on `bud`.
impl Streams {
    /// `on_frame_acked_b`'s postcondition but its cost, which its ensures states on the budget.
    pub open spec fn on_frame_acked_ensures_b(old: Streams, new: Streams, f: &Frame) -> bool {
        &&& new.wf()
        &&& !new.failed_spec()
        &&& new.tx_held() <= old.tx_held()
        &&& new.conn_recv_spec().window_spec() == old.conn_recv_spec().window_spec()
        &&& forall|j: u64| #[trigger] new.reset_rec(j) == old.reset_rec(j)
        &&& forall|j: u64| #[trigger] new.rx_trace(j) == old.rx_trace(j)
        &&& forall|j: u64| #[trigger] old.is_removed(j) ==> new.is_removed(j)
        // E5: a peer stream is re-credited only as this ack removes it.
        &&& forall|b: bool| #[trigger]
            new.peer_closed(b) == old.peer_closed(b) || (new.peer_closed(
                b,
            ) == old.peer_closed(b) + 1 && (frame_stream_id(f@) matches Some(id) && (id
                % 4 == 0) == b && (id % 4 == 0 || id % 4 == 2) && new.is_removed(id)
                && !old.is_removed(id)))
        &&& piece_removed(old, new, f@)
        &&& tx_kept_but(old, new, piece_stream(f@))
        &&& forall|j: u64| #[trigger] new.send_reset(j) == old.send_reset(j)
        &&& new.n_entries() <= old.n_entries()
    }

    pub fn on_frame_acked_b(&mut self, f: &Frame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !old(self).failed_spec(),
            // D10 (b): a STREAM frame's piece is in flight unless its part was reset (conn's `pieces_ok`).
            f@ matches SpecFrame::Stream { data, .. } ==> data.len() <= u16::MAX,
            piece_in_flight(*old(self), f@),
            old(bud).n() >= ack_send_cost(*old(self), f@) + ack_gc_room(f@),
        ensures
            // §13.3: the frame counts as acknowledged.
            final(self).marks_spec() == old(self).marks_spec().acked_f(f@),
            // QS-4b (QS4-R3): the advertised stream windows unchanged.
            inits_kept(*old(self), *final(self)),
            // §4.1, §4.6: the credit record stands.
            grants_kept(*old(self), *final(self)),
            Self::on_frame_acked_ensures_b(*old(self), *final(self), f),
            // QS-4: no receive history changes, nothing pushed, the peer limits kept.
            peer_quiet(*old(self), *final(self)),
            final(self).measure() <= old(self).measure(),
            old(bud).n() - final(bud).n() <= ack_send_cost(*old(self), f@) + (old(self).n_entries() - final(self).n_entries())
                * c_gc(),
            final(bud).asked() <= old(bud).asked() + frame_ask(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let ghost gd = crate::rec_frames::desc_spec(f@);
        match f {
            Frame::Stream { stream_id, offset, data, fin } => {
                self.send_op_b(*stream_id, 0, *offset, data.len() as u64, *fin, Ghost(gd), Tracked(bud));
            },
            Frame::ResetStream { stream_id, .. } => {
                self.send_op_b(*stream_id, 1, 0, 0, false, Ghost(gd), Tracked(bud));
            },
            _ => {
                self.marks = Ghost(acked_by(self.marks@, gd));
                proof {
                    lemma_tidy_same(s0, *self);
                    lemma_acked_other(s0, *self, gd);
                    assert(tx_kept_but(s0, *self, None));
                }
            },
        }
        proof {
            s0.ids.lemma_wf();
            self.ids.lemma_wf();
            lemma_quiet_step(s0, *self);
        }
    }

    #[verifier::spinoff_prover]
    pub fn on_frame_lost_b(&mut self, f: &Frame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !old(self).failed_spec(),
            // D10 (b): a STREAM frame's piece is in flight unless its part was reset (conn's `pieces_ok`).
            f@ matches SpecFrame::Stream { data, .. } ==> data.len() <= u16::MAX,
            piece_in_flight(*old(self), f@),
            old(bud).n() >= ack_send_cost_lost(*old(self), f@),
        ensures
            // §13.3: the frame counts no more as sent.
            final(self).marks_spec() == old(self).marks_spec().lost_f(f@),
            // QS-4b (QS4-R3): the advertised stream windows unchanged.
            inits_kept(*old(self), *final(self)),
            // §4.1, §4.6: the credit record stands.
            grants_kept(*old(self), *final(self)),
            Self::on_frame_lost_ensures(*old(self), *final(self), f),
            // QS-4: no receive history changes, nothing pushed, the peer limits kept.
            peer_quiet(*old(self), *final(self)),
            final(self).measure() <= old(self).measure(),
            old(bud).n() - final(bud).n() <= ack_send_cost_lost(*old(self), f@),
            final(bud).asked() <= old(bud).asked() + frame_ask(),
    {
        proof { reveal(wf_limits); }
        let ghost s0 = *self;
        match f {
            // A loss removes no entry (`send_op` runs `gc` only on an ack): its cost is 0.
            Frame::Stream { stream_id, offset, data, fin } => {
                self.send_op_b(*stream_id, 2, *offset, data.len() as u64, *fin, Ghost(None), Tracked(bud));
            },
            Frame::ResetStream { stream_id, .. } => {
                self.send_op_b(*stream_id, 3, 0, 0, false, Ghost(None), Tracked(bud));
            },
            Frame::StopSending { stream_id, .. } => self.recv_lost_b(*stream_id, 2, Tracked(bud)),
            Frame::MaxStreamData { stream_id, .. } => self.recv_lost_b(*stream_id, 3, Tracked(bud)),
            Frame::MaxData(_) => self.max_data_lost(),
            Frame::MaxStreams { bidi, .. } => self.max_streams_lost(*bidi),
            _ => {
                proof {
                    assert(tx_kept_but(s0, *self, None));
                }
            },
        }
        let ghost sl = *self;
        self.marks = Ghost(self.marks@.lost_f(f@));
        proof {
            lemma_tidy_refl(s0);
            lemma_tidy_same(sl, *self);
            lemma_tidy_trans(s0, sl, *self);
            lemma_lost_marks(sl, *self, crate::rec_frames::desc_spec(f@));
        }
        proof {
            s0.ids.lemma_wf();
            self.ids.lemma_wf();
            lemma_quiet_step(s0, *self);
        }
    }

    /// `recv_lost` on the Budget API: the lookup and the entry's two swaps.
    pub(super) fn recv_lost_b(&mut self, id: u64, op: u8, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            op == 2 || op == 3,
            old(bud).n() >= c_find() + 2 * c_swap(),
        ensures
            tidy_kept(*old(self), *final(self)),
            forall|j: int| 0 <= j < final(self).entries@.len() && (#[trigger] final(self).entries@[j]).id == id ==> recv_untold(final(self).entries@[j], op),
            final(self).wf(),
            final(self).failed == old(self).failed,
            final(self).tx_held() <= old(self).tx_held(),
            final(self).measure() == old(self).measure(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_kept(*old(self), *final(self)),
            forall|j: u64| #[trigger] final(self).reset_rec(j) == old(self).reset_rec(j),
            grants_kept(*old(self), *final(self)),
            forall|j: u64| #[trigger] final(self).rx_trace(j) == old(self).rx_trace(j),
            forall|j: u64| #[trigger] final(self).is_removed(j) == old(self).is_removed(j),
            forall|j: u64| #[trigger] final(self).tx_out(j) == old(self).tx_out(j),
            final(self).resets == old(self).resets,
            old(bud).n() - final(bud).n() <= c_find() + 2 * c_swap(),
            final(bud).asked() <= old(bud).asked() + 6 * avl::node_bytes::<()>(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let (found, Ghost(i)) = self.find_b(id, Tracked(bud));
        proof { lemma_tidy_refl(s0); }
        if found {
            proof {
                assert(kept(s0, s0));
                assert(sends_same(s0, s0));
                lemma_credit_tx_none(s0, 0, Seq::<Frame>::empty());
            }
            self.recv_op_at_b(id, Ghost(i), op, Ghost(s0), Ghost(0), Ghost(Seq::<Frame>::empty()), Tracked(bud));
            proof {
                lemma_flights_same(s0, *self);
                lemma_measure_td(s0, *self);
            }
        }
    }

    pub(super) fn send_op_b(&mut self, id: u64, op: u8, off: u64, len: u64, fin: bool, Ghost(d): Ghost<Option<RecFrame>>, Tracked(bud): Tracked<&mut Budget>)
        requires
            op_of(id, op, off, len, fin, d),
            old(self).wf(),
            (op == 0 || op == 2) && len > 0 && !old(self).let_go(id) ==> off + len <= VARINT_MAX && old(
                self,
            ).tx_flight(id).contains((off, (off + len) as u64)),
            old(bud).n() >= send_op_cost(*old(self), id, op) + (if op < 2 {
                c_gc()
            } else {
                0
            }),
        ensures
            tidy_kept(*old(self), *final(self)),
            op == 3 ==> forall|j: int| 0 <= j < final(self).entries@.len() && (#[trigger] final(self).entries@[j]).id == id ==> untold(final(self).entries@[j], RecFrame::ResetStream { id: 0, code: 0, final_size: 0 }),
            op == 2 ==> forall|j: int| 0 <= j < final(self).entries@.len() && (#[trigger] final(self).entries@[j]).id == id ==> untold(final(self).entries@[j], RecFrame::Stream { id: 0, off: 0, len: 0, fin }),
            final(self).wf(),
            final(self).failed == old(self).failed,
            final(self).tx_held() <= old(self).tx_held(),
            final(self).measure() <= old(self).measure(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_rest(*old(self), *final(self)),
            final(self).marks@ == acked_by(old(self).marks@, d),
            forall|j: u64| #[trigger] final(self).reset_rec(j) == old(self).reset_rec(j),
            grants_kept(*old(self), *final(self)),
            forall|j: u64| #[trigger] final(self).rx_trace(j) == old(self).rx_trace(j),
            forall|j: u64| #[trigger] old(self).is_removed(j) ==> final(self).is_removed(j),
            op >= 2 ==> forall|j: u64|
                #[trigger] final(self).is_removed(j) == old(self).is_removed(j),
            forall|b: bool| #[trigger]
                final(self).peer_closed(b) == old(self).peer_closed(b) || (final(self).peer_closed(
                    b,
                ) == old(self).peer_closed(b) + 1 && (id % 4 == 0) == b && (id % 4 == 0 || id % 4
                    == 2) && final(self).is_removed(id) && !old(self).is_removed(id)),
            (op == 0 || op == 2) && len > 0 && !final(self).let_go(id) ==> !old(self).let_go(id) && final(self).tx_flight(id) == old(
                self,
            ).tx_flight(id).remove((off, (off + len) as u64)),
            tx_kept_but(
                *old(self),
                *final(self),
                if (op == 0 || op == 2) && len > 0 {
                    Some(id)
                } else {
                    None
                },
            ),
            final(self).resets == old(self).resets,
            final(self).n_entries() <= old(self).n_entries(),
            old(bud).n() - final(bud).n() <= send_op_cost(*old(self), id, op) + (old(self).n_entries()
                - final(self).n_entries()) * c_gc(),
            op >= 2 ==> old(bud).n() - final(bud).n() <= send_op_cost(*old(self), id, op),
            final(bud).asked() <= old(bud).asked() + frame_ask(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let (found, Ghost(i)) = self.find_b(id, Tracked(bud));
        if found {
            proof {
                lemma_send_op_cost_at(s0, i as int, op);
            }
            self.send_op_at_b(id, Ghost(i), op, off, len, fin, Ghost(d), Tracked(bud));
            if op < 2 {
                let ghost s1 = *self;
                self.gc_b(id, Ghost(i), Tracked(bud));
                proof {
                    lemma_tidy_gc(s0, s1, *self, id);
                    assert(self.send_reset(id) == s1.send_reset(id));
                    assert(!self.let_go(id) ==> self.tx_out(id) == s1.tx_out(id));
                    assert forall|j: u64| !#[trigger] self.let_go(j) implies self.tx_out(j) == s1.tx_out(j) by {}
                }
            }
        } else {
            proof {
                assert(self.tx_flight(id) == Set::<(u64, u64)>::empty());
            }
            self.marks = Ghost(acked_by(self.marks@, d));
            proof {
                lemma_tidy_same(s0, *self);
                lemma_acked_gone(s0, *self, id, op, off, len, fin, d);
            }
        }
    }

    /// `part_op` with its ghost cost ticked on `bud`.
    fn part_op_b(p: &mut SendStream, op: u8, off: u64, len: u64, fin: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(p).wf(),
            (op == 0 || op == 2) && len > 0 && !(old(p).state() is ResetRecvd) ==> off + len <= VARINT_MAX && old(p).in_flight(off, len),
            op == 0 || op == 2 ==> old(bud).n() >= c_ss1() * (old(p).ht() + 1) + c_ss2() * crate::ranges::MAX_FLUSH,
        ensures
            part_did(*old(p), *final(p), op, off, len, fin),
            old(bud).n() - final(bud).n() <= if op == 0 || op == 2 {
                c_ss1() * (old(p).ht() + 1) + c_ss2() * crate::ranges::MAX_FLUSH
            } else {
                0
            },
            final(bud).asked() <= old(bud).asked() + 3 * avl::node_bytes::<u64>(),
    {
        proof {
            p.lemma_wf();
            p.lemma_flight_idle();
            p.lemma_in_flight(off, len);
        }
        if op == 0 {
            p.on_data_acked_b(off, len, fin, Tracked(bud));
        } else if op == 1 {
            p.on_reset_acked();
        } else if op == 2 {
            p.on_data_lost_b(off, len, fin, Tracked(bud));
        } else {
            p.on_reset_lost();
        }
        proof { reveal(part_did); }
    }

    #[verifier::spinoff_prover]
    pub(super) fn send_op_at_b(&mut self, k: u64, Ghost(i): Ghost<usize>, op: u8, off: u64, len: u64, fin: bool, Ghost(d): Ghost<Option<RecFrame>>, Tracked(bud): Tracked<&mut Budget>)
        requires
            op_of(k, op, off, len, fin, d),
            old(self).wf(),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            (op == 0 || op == 2) && len > 0 && !old(self).let_go(old(self).entries@[i as int].id) ==> off + len
                <= VARINT_MAX && old(self).tx_flight(old(self).entries@[i as int].id).contains(
                (off, (off + len) as u64),
            ),
            old(bud).n() >= (if op == 0 || op == 2 {
                entry_ack_cost(old(self).entries@[i as int])
            } else {
                0
            }) + 2 * c_swap(),
        ensures
            op >= 2 ==> tidy_kept(*old(self), *final(self)),
            tidy_but(*old(self), *final(self), Some(k)),
            op == 3 ==> untold(final(self).entries@[i as int], RecFrame::ResetStream { id: 0, code: 0, final_size: 0 }),
            op == 2 ==> untold(final(self).entries@[i as int], RecFrame::Stream { id: 0, off: 0, len: 0, fin }),
            old(bud).n() - final(bud).n() <= (if op == 0 || op == 2 {
                entry_ack_cost(old(self).entries@[i as int])
            } else {
                0
            }) + 2 * c_swap(),
            final(self).wf(),
            final(self).entries@.len() == old(self).entries@.len(),
            final(self).entries@[i as int].id == old(self).entries@[i as int].id,
            final(self).failed == old(self).failed,
            final(self).tx_held() <= old(self).tx_held(),
            final(self).measure() <= old(self).measure(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_rest(*old(self), *final(self)),
            final(self).marks@ == acked_by(old(self).marks@, d),
            grants_kept(*old(self), *final(self)),
            final(self).ids == old(self).ids,
            final(self).removed == old(self).removed,
            final(self).resets == old(self).resets,
            final(self).same_traces(*old(self)),
            forall|j: u64| #[trigger] final(self).reset_rec(j) == old(self).reset_rec(j),
            forall|j: u64| #[trigger] final(self).rx_trace(j) == old(self).rx_trace(j),
            forall|j: u64| #[trigger] final(self).is_removed(j) == old(self).is_removed(j),
            forall|b: bool| #[trigger] final(self).peer_closed(b) == old(self).peer_closed(b),
            (op == 0 || op == 2) && len > 0 && !final(self).let_go(old(self).entries@[i as int].id)
                ==> !old(self).let_go(old(self).entries@[i as int].id) && final(self).tx_flight(old(self).entries@[i as int].id) == old(self).tx_flight(
                old(self).entries@[i as int].id,
            ).remove((off, (off + len) as u64)),
            tx_kept_but(
                *old(self),
                *final(self),
                if (op == 0 || op == 2) && len > 0 {
                    Some(old(self).entries@[i as int].id)
                } else {
                    None
                },
            ),
            final(bud).asked() <= old(bud).asked() + 6 * avl::node_bytes::<()>() + 3 * avl::node_bytes::<u64>(),
    {
        hide(op_of);
        hide(acked_by);
        proof { reveal(wf_entries); }
        let ghost s0 = *self;
        proof {
            lemma_entries_bound(*self);
        }
        let mut e = Entry { id: k, recv: None, send: None, queued: false, released: false };
        self.entries.em_swap_b(k, Ghost(i), &mut e, Tracked(bud));
        proof {
            assert(entry_ok(e, s0.rx_bidi, s0.rx_uni));
        }
        let ghost e0 = e;
        proof {
            assert(e0 == s0.entries@[i as int]);
        }
        if let Some(mut p) = e.send.take() {
            proof {
                lemma_part_at(s0, i as int);
                p.lemma_wf();
                p.lemma_in_flight(off, len);
            }
            let ghost p0 = p;
            Streams::part_op_b(&mut p, op, off, len, fin, Tracked(bud));
            proof { assert(e0.send == Some(p0)); }
            e.send = Some(p);
        }
        let ghost ne = e;
        assert(crate::streams::emap::ent_ok(ne)) by { reveal(part_did); }
        self.entries.em_swap_b(k, Ghost(i), &mut e, Tracked(bud));
        self.marks = Ghost(acked_by(self.marks@, d));
        proof {
            assert(self.entries@ == s0.entries@.update(i as int, ne));
            Streams::lemma_op_done(s0, *self, k, i, ne, op, off, len, fin, d);
        }
    }
}


// ---- QC6-CUT: the same on a record's descriptor (`RecFrame`), what the pump reports.
impl Streams {
    pub open spec fn on_frame_acked_ensures_s(old: Streams, new: Streams, f: SpecFrame) -> bool {
        &&& new.wf()
        &&& !new.failed_spec()
        &&& new.tx_held() <= old.tx_held()
        &&& new.conn_recv_spec().window_spec() == old.conn_recv_spec().window_spec()
        &&& forall|j: u64| #[trigger] new.reset_rec(j) == old.reset_rec(j)
        &&& forall|j: u64| #[trigger] new.rx_trace(j) == old.rx_trace(j)
        &&& forall|j: u64| #[trigger] old.is_removed(j) ==> new.is_removed(j)
        // E5: a peer stream is re-credited only as this ack removes it.
        &&& forall|b: bool| #[trigger]
            new.peer_closed(b) == old.peer_closed(b) || (new.peer_closed(
                b,
            ) == old.peer_closed(b) + 1 && (frame_stream_id(f) matches Some(id) && (id
                % 4 == 0) == b && (id % 4 == 0 || id % 4 == 2) && new.is_removed(id)
                && !old.is_removed(id)))
        &&& piece_removed(old, new, f)
        &&& tx_kept_but(old, new, piece_stream(f))
        &&& forall|j: u64| #[trigger] new.send_reset(j) == old.send_reset(j)
        &&& new.n_entries() <= old.n_entries()
    }

    pub open spec fn on_frame_lost_ensures_s(old: Streams, new: Streams, f: SpecFrame) -> bool {
        &&& new.wf()
        &&& !new.failed_spec()
        &&& new.tx_held() <= old.tx_held()
        &&& new.conn_recv_spec().window_spec() == old.conn_recv_spec().window_spec()
        &&& forall|j: u64| #[trigger] new.reset_rec(j) == old.reset_rec(j)
        &&& forall|j: u64| #[trigger] new.rx_trace(j) == old.rx_trace(j)
        &&& forall|j: u64| #[trigger] new.is_removed(j) == old.is_removed(j)
        &&& piece_removed(old, new, f)
        &&& tx_kept_but(old, new, piece_stream(f))
        &&& forall|j: u64| #[trigger] new.send_reset(j) == old.send_reset(j)
    }

    pub fn on_desc_acked_b(&mut self, d: &RecFrame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !old(self).failed_spec(),
            // D10 (b): a STREAM frame's piece is in flight unless its part was reset (conn's `pieces_ok`).
            piece_in_flight(*old(self), frame_of_desc(*d)),
            old(bud).n() >= ack_send_cost(*old(self), frame_of_desc(*d)) + ack_gc_room(frame_of_desc(*d)),
        ensures
            // §13.3: the frame counts as acknowledged.
            final(self).marks_spec() == old(self).marks_spec().acked(*d),
            // QS-4b (QS4-R3): the advertised stream windows unchanged.
            inits_kept(*old(self), *final(self)),
            // §4.1, §4.6: the credit record stands.
            grants_kept(*old(self), *final(self)),
            Self::on_frame_acked_ensures_s(*old(self), *final(self), frame_of_desc(*d)),
            // QS-4: no receive history changes, nothing pushed, the peer limits kept.
            peer_quiet(*old(self), *final(self)),
            final(self).measure() <= old(self).measure(),
            old(bud).n() - final(bud).n() <= ack_send_cost(*old(self), frame_of_desc(*d)) + (old(self).n_entries() - final(self).n_entries())
                * c_gc(),
            final(bud).asked() <= old(bud).asked() + frame_ask(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let ghost gd = Some(*d);
        match d {
            RecFrame::Stream { id: stream_id, off: offset, len, fin } => {
                self.send_op_b(*stream_id, 0, *offset, *len as u64, *fin, Ghost(gd), Tracked(bud));
            },
            RecFrame::ResetStream { id: stream_id, .. } => {
                self.send_op_b(*stream_id, 1, 0, 0, false, Ghost(gd), Tracked(bud));
            },
            _ => {
                self.marks = Ghost(acked_by(self.marks@, gd));
                proof {
                    lemma_tidy_same(s0, *self);
                    lemma_acked_other(s0, *self, gd);
                    assert(tx_kept_but(s0, *self, None));
                }
            },
        }
        proof {
            s0.ids.lemma_wf();
            self.ids.lemma_wf();
            lemma_quiet_step(s0, *self);
        }
    }

    pub fn on_desc_lost_b(&mut self, d: &RecFrame, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !old(self).failed_spec(),
            // D10 (b): a STREAM frame's piece is in flight unless its part was reset (conn's `pieces_ok`).
            piece_in_flight(*old(self), frame_of_desc(*d)),
            old(bud).n() >= ack_send_cost_lost(*old(self), frame_of_desc(*d)),
        ensures
            // §13.3: the frame counts no more as sent.
            final(self).marks_spec() == old(self).marks_spec().lost(*d),
            // QS-4b (QS4-R3): the advertised stream windows unchanged.
            inits_kept(*old(self), *final(self)),
            // §4.1, §4.6: the credit record stands.
            grants_kept(*old(self), *final(self)),
            Self::on_frame_lost_ensures_s(*old(self), *final(self), frame_of_desc(*d)),
            // QS-4: no receive history changes, nothing pushed, the peer limits kept.
            peer_quiet(*old(self), *final(self)),
            final(self).measure() <= old(self).measure(),
            old(bud).n() - final(bud).n() <= ack_send_cost_lost(*old(self), frame_of_desc(*d)),
            final(bud).asked() <= old(bud).asked() + frame_ask(),
    {
        proof { reveal(wf_limits); }
        let ghost s0 = *self;
        match d {
            // A loss removes no entry (`send_op` runs `gc` only on an ack): its cost is 0.
            RecFrame::Stream { id: stream_id, off: offset, len, fin } => {
                self.send_op_b(*stream_id, 2, *offset, *len as u64, *fin, Ghost(None), Tracked(bud));
            },
            RecFrame::ResetStream { id: stream_id, .. } => {
                self.send_op_b(*stream_id, 3, 0, 0, false, Ghost(None), Tracked(bud));
            },
            RecFrame::StopSending { id: stream_id, .. } => self.recv_lost_b(*stream_id, 2, Tracked(bud)),
            RecFrame::MaxStreamData { id: stream_id, .. } => self.recv_lost_b(*stream_id, 3, Tracked(bud)),
            RecFrame::MaxData(_) => self.max_data_lost(),
            RecFrame::MaxStreams { bidi, .. } => self.max_streams_lost(*bidi),
            _ => {
                proof {
                    assert(tx_kept_but(s0, *self, None));
                }
            },
        }
        let ghost sl = *self;
        self.marks = Ghost(self.marks@.lost(*d));
        proof {
            lemma_tidy_refl(s0);
            lemma_tidy_same(sl, *self);
            lemma_tidy_trans(s0, sl, *self);
            lemma_lost_marks(sl, *self, Some(*d));
        }
        proof {
            s0.ids.lemma_wf();
            self.ids.lemma_wf();
            lemma_quiet_step(s0, *self);
        }
    }

}

} // verus!
