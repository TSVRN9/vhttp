use super::*;
#[cfg(verus_keep_ghost)]
use crate::avl;
#[cfg(verus_keep_ghost)]
use crate::rec_frames::frame_of_desc;
use crate::sent::RecFrame;

verus! {

broadcast use {crate::streams::hist::lemma_tops_self, crate::streams::hist::lemma_tops_steps};

/// The record of the lost frame `f` is taken out last.
proof fn lemma_lost_marks(s0: Streams, s1: Streams, f: SpecFrame)
    requires
        s0.wf(),
        s1 == (Streams { marks: s1.marks, ..s0 }),
        s1.marks@ == s0.marks@.lost_f(f),
        crate::rec_frames::desc_spec(f) matches Some(d) ==> {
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
        forall|j: u64| #[trigger] s1.tx_flight(j) == s0.tx_flight(j),
{
    if let Some(d) = crate::rec_frames::desc_spec(f) {
        lemma_told_lost(s0, d);
    }
    lemma_marks_only(s0, s1);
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
        self.marks = Ghost(self.marks@.acked_f(f@));
        proof {
            lemma_acked_f(s0.marks@, f@);
            lemma_told_up(s0.entries@, s0.ids, s0.conn_recv, s0.marks@, self.marks@);
            lemma_marks_only(s0, *self);
        }
        let ghost mut work: nat = 0;
        match f {
            Frame::Stream { stream_id, offset, data, fin } => {
                let Ghost(c) = self.send_op(*stream_id, 0, *offset, data.len() as u64, *fin);
                proof {
                    work = work + c;
                }
            },
            Frame::ResetStream { stream_id, .. } => {
                let Ghost(c) = self.send_op(*stream_id, 1, 0, 0, false);
                proof {
                    work = work + c;
                }
            },
            _ => {
                proof {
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
                let _ = self.send_op(*stream_id, 2, *offset, data.len() as u64, *fin);
            },
            Frame::ResetStream { stream_id, .. } => {
                let _ = self.send_op(*stream_id, 3, 0, 0, false);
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
            lemma_lost_marks(sl, *self, f@);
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
            forall|j: u64| #[trigger] final(self).tx_flight(j) == old(self).tx_flight(j),
            tx_kept_but(*old(self), *final(self), None),
            final(self).resets == old(self).resets,
            final(self).measure() == old(self).measure(),
            final(self).conn_recv.claim() is None,
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        self.conn_recv.on_lost();
        proof {
            lemma_told_conn(s0);
            lemma_told_set(s0, *self);
            assert(forall|j: u64| #[trigger] self.rx_trace(j) == s0.rx_trace(j));
            lemma_measure_ent(s0, *self);
        }
    }

    /// Our MAX_STREAMS was lost: the count is owed again.
    pub(super) fn max_streams_lost(&mut self, bidi: bool)
        requires
            old(self).wf(),
        ensures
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
            forall|j: u64| #[trigger] final(self).tx_flight(j) == old(self).tx_flight(j),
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
            forall|j: u64| #[trigger] final(self).tx_flight(j) == old(self).tx_flight(j),
            final(self).resets == old(self).resets,
            final(self).measure() == old(self).measure(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let (found, Ghost(i), _) = self.find(id);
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
    pub(super) fn send_op(&mut self, id: u64, op: u8, off: u64, len: u64, fin: bool) -> (r: Ghost<nat>)
        requires
            op == 1 ==> reset_got(id, old(self).marks@),
            op == 0 ==> piece_got(id, off, len, fin, old(self).marks@),
            old(self).wf(),
            (op == 0 || op == 2) && len > 0 && !old(self).send_reset(id) ==> off + len <= VARINT_MAX && old(
                self,
            ).tx_flight(id).contains((off, (off + len) as u64)),
        ensures
            op == 3 ==> forall|j: int| 0 <= j < final(self).entries@.len() && (#[trigger] final(self).entries@[j]).id == id ==> untold(final(self).entries@[j], RecFrame::ResetStream { id: 0, code: 0, final_size: 0 }),
            op == 2 ==> forall|j: int| 0 <= j < final(self).entries@.len() && (#[trigger] final(self).entries@[j]).id == id ==> untold(final(self).entries@[j], RecFrame::Stream { id: 0, off: 0, len: 0, fin }),
            final(self).wf(),
            final(self).failed == old(self).failed,
            final(self).tx_held() <= old(self).tx_held(),
            final(self).measure() <= old(self).measure(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_kept(*old(self), *final(self)),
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
            (op == 0 || op == 2) && len > 0 && !old(self).send_reset(id) ==> final(self).tx_flight(id) == old(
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
            self.send_op_at(id, Ghost(i), op, off, len, fin);
            if op < 2 {
                let ghost s1 = *self;
                let (_, Ghost(cg)) = self.gc(id, Ghost(i));
                proof {
                    work = work + cg;
                    assert(self.send_reset(id) == s1.send_reset(id));
                    assert(!self.send_reset(id) ==> self.tx_flight(id) == s1.tx_flight(id));
                    assert forall|j: u64| !#[trigger] self.send_reset(j) implies self.send_reset(j) == s1.send_reset(j)
                        && self.tx_flight(j) == s1.tx_flight(j) by {}
                }
            }
        } else {
            proof {
                assert(self.tx_flight(id) == Set::<(u64, u64)>::empty());
            }
        }
        Ghost(work)
    }

    /// `send_op` on entry `i`, before its `gc` (split from it for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn send_op_at(&mut self, k: u64, Ghost(i): Ghost<usize>, op: u8, off: u64, len: u64, fin: bool)
        requires
            op == 1 ==> reset_got(k, old(self).marks@),
            op == 0 ==> piece_got(k, off, len, fin, old(self).marks@),
            old(self).wf(),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            (op == 0 || op == 2) && len > 0 && !old(self).send_reset(old(self).entries@[i as int].id) ==> off + len
                <= VARINT_MAX && old(self).tx_flight(old(self).entries@[i as int].id).contains(
                (off, (off + len) as u64),
            ),
        ensures
            op == 3 ==> untold(final(self).entries@[i as int], RecFrame::ResetStream { id: 0, code: 0, final_size: 0 }),
            op == 2 ==> untold(final(self).entries@[i as int], RecFrame::Stream { id: 0, off: 0, len: 0, fin }),
            final(self).wf(),
            final(self).entries@.len() == old(self).entries@.len(),
            final(self).entries@[i as int].id == old(self).entries@[i as int].id,
            final(self).failed == old(self).failed,
            final(self).tx_held() <= old(self).tx_held(),
            final(self).measure() <= old(self).measure(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_kept(*old(self), *final(self)),
            grants_kept(*old(self), *final(self)),
            final(self).ids == old(self).ids,
            final(self).removed == old(self).removed,
            final(self).resets == old(self).resets,
            final(self).same_traces(*old(self)),
            forall|j: u64| #[trigger] final(self).reset_rec(j) == old(self).reset_rec(j),
            forall|j: u64| #[trigger] final(self).rx_trace(j) == old(self).rx_trace(j),
            forall|j: u64| #[trigger] final(self).is_removed(j) == old(self).is_removed(j),
            forall|b: bool| #[trigger] final(self).peer_closed(b) == old(self).peer_closed(b),
            (op == 0 || op == 2) && len > 0 && !old(self).send_reset(old(self).entries@[i as int].id)
                ==> final(self).tx_flight(old(self).entries@[i as int].id) == old(self).tx_flight(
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
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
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
        if let Some(mut p) = e.send.take() {
            proof {
                lemma_part_at(s0, i as int);
                p.lemma_wf();
                p.lemma_flight_idle();
                p.lemma_in_flight(off, len);
            }
            let ghost p0 = p;
            if op == 0 {
                p.on_data_acked(off, len, fin);
            } else if op == 1 {
                p.on_reset_acked();
            } else if op == 2 {
                p.on_data_lost(off, len, fin);
            } else {
                p.on_reset_lost();
            }
            proof {
                assert(p.ranges_held() <= p0.ranges_held() && p.td_nodes() == p0.td_nodes());
                assert(e0.send == Some(p0));
            }
            e.send = Some(p);
        }
        let ghost ne = e;
        let _ = self.entries.em_swap(k, Ghost(i), &mut e);
        proof {
            assert(self.entries@ == s0.entries@.update(i as int, ne));
            lemma_told_ent(s0, i as int);
            lemma_swap_same_rx(s0, *self, i as int, ne);
            lemma_send_swap_measure(s0, *self, i as int, ne);
            lemma_send_op_flight(s0, *self, i as int, e0, ne, op, off, len);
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
        self.marks = Ghost(self.marks@.acked_f(f@));
        proof {
            lemma_acked_f(s0.marks@, f@);
            lemma_told_up(s0.entries@, s0.ids, s0.conn_recv, s0.marks@, self.marks@);
            lemma_marks_only(s0, *self);
        }
        match f {
            Frame::Stream { stream_id, offset, data, fin } => {
                self.send_op_b(*stream_id, 0, *offset, data.len() as u64, *fin, Tracked(bud));
            },
            Frame::ResetStream { stream_id, .. } => {
                self.send_op_b(*stream_id, 1, 0, 0, false, Tracked(bud));
            },
            _ => {
                proof {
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
                self.send_op_b(*stream_id, 2, *offset, data.len() as u64, *fin, Tracked(bud));
            },
            Frame::ResetStream { stream_id, .. } => {
                self.send_op_b(*stream_id, 3, 0, 0, false, Tracked(bud));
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
            if let Some(d) = crate::rec_frames::desc_spec(f@) {
                lemma_told_lost(sl, d);
            }
            lemma_marks_only(sl, *self);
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
            forall|j: u64| #[trigger] final(self).tx_flight(j) == old(self).tx_flight(j),
            final(self).resets == old(self).resets,
            old(bud).n() - final(bud).n() <= c_find() + 2 * c_swap(),
            final(bud).asked() <= old(bud).asked() + 6 * avl::node_bytes::<()>(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let (found, Ghost(i)) = self.find_b(id, Tracked(bud));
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

    pub(super) fn send_op_b(&mut self, id: u64, op: u8, off: u64, len: u64, fin: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            op == 1 ==> reset_got(id, old(self).marks@),
            op == 0 ==> piece_got(id, off, len, fin, old(self).marks@),
            old(self).wf(),
            (op == 0 || op == 2) && len > 0 && !old(self).send_reset(id) ==> off + len <= VARINT_MAX && old(
                self,
            ).tx_flight(id).contains((off, (off + len) as u64)),
            old(bud).n() >= send_op_cost(*old(self), id, op) + (if op < 2 {
                c_gc()
            } else {
                0
            }),
        ensures
            op == 3 ==> forall|j: int| 0 <= j < final(self).entries@.len() && (#[trigger] final(self).entries@[j]).id == id ==> untold(final(self).entries@[j], RecFrame::ResetStream { id: 0, code: 0, final_size: 0 }),
            op == 2 ==> forall|j: int| 0 <= j < final(self).entries@.len() && (#[trigger] final(self).entries@[j]).id == id ==> untold(final(self).entries@[j], RecFrame::Stream { id: 0, off: 0, len: 0, fin }),
            final(self).wf(),
            final(self).failed == old(self).failed,
            final(self).tx_held() <= old(self).tx_held(),
            final(self).measure() <= old(self).measure(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_kept(*old(self), *final(self)),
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
            (op == 0 || op == 2) && len > 0 && !old(self).send_reset(id) ==> final(self).tx_flight(id) == old(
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
            self.send_op_at_b(id, Ghost(i), op, off, len, fin, Tracked(bud));
            if op < 2 {
                let ghost s1 = *self;
                self.gc_b(id, Ghost(i), Tracked(bud));
                proof {
                    assert(self.send_reset(id) == s1.send_reset(id));
                    assert(!self.send_reset(id) ==> self.tx_flight(id) == s1.tx_flight(id));
                    assert forall|j: u64| !#[trigger] self.send_reset(j) implies self.send_reset(j) == s1.send_reset(j)
                        && self.tx_flight(j) == s1.tx_flight(j) by {}
                }
            }
        } else {
            proof {
                assert(self.tx_flight(id) == Set::<(u64, u64)>::empty());
            }
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn send_op_at_b(&mut self, k: u64, Ghost(i): Ghost<usize>, op: u8, off: u64, len: u64, fin: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            op == 1 ==> reset_got(k, old(self).marks@),
            op == 0 ==> piece_got(k, off, len, fin, old(self).marks@),
            old(self).wf(),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            (op == 0 || op == 2) && len > 0 && !old(self).send_reset(old(self).entries@[i as int].id) ==> off + len
                <= VARINT_MAX && old(self).tx_flight(old(self).entries@[i as int].id).contains(
                (off, (off + len) as u64),
            ),
            old(bud).n() >= (if op == 0 || op == 2 {
                entry_ack_cost(old(self).entries@[i as int])
            } else {
                0
            }) + 2 * c_swap(),
        ensures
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
            qs4_kept(*old(self), *final(self)),
            grants_kept(*old(self), *final(self)),
            final(self).ids == old(self).ids,
            final(self).removed == old(self).removed,
            final(self).resets == old(self).resets,
            final(self).same_traces(*old(self)),
            forall|j: u64| #[trigger] final(self).reset_rec(j) == old(self).reset_rec(j),
            forall|j: u64| #[trigger] final(self).rx_trace(j) == old(self).rx_trace(j),
            forall|j: u64| #[trigger] final(self).is_removed(j) == old(self).is_removed(j),
            forall|b: bool| #[trigger] final(self).peer_closed(b) == old(self).peer_closed(b),
            (op == 0 || op == 2) && len > 0 && !old(self).send_reset(old(self).entries@[i as int].id)
                ==> final(self).tx_flight(old(self).entries@[i as int].id) == old(self).tx_flight(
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
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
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
                p.lemma_flight_idle();
                p.lemma_in_flight(off, len);
            }
            let ghost p0 = p;
            if op == 0 {
                p.on_data_acked_b(off, len, fin, Tracked(bud));
            } else if op == 1 {
                p.on_reset_acked();
            } else if op == 2 {
                p.on_data_lost_b(off, len, fin, Tracked(bud));
            } else {
                p.on_reset_lost();
            }
            proof {
                assert(p.ranges_held() <= p0.ranges_held() && p.td_nodes() == p0.td_nodes());
                assert(e0.send == Some(p0));
            }
            e.send = Some(p);
        }
        let ghost ne = e;
        self.entries.em_swap_b(k, Ghost(i), &mut e, Tracked(bud));
        proof {
            assert(self.entries@ == s0.entries@.update(i as int, ne));
            lemma_told_ent(s0, i as int);
            lemma_swap_same_rx(s0, *self, i as int, ne);
            lemma_send_swap_measure(s0, *self, i as int, ne);
            lemma_send_op_flight(s0, *self, i as int, e0, ne, op, off, len);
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
        self.marks = Ghost(self.marks@.acked(*d));
        proof {
            if let RecFrame::ResetStream { id, code, final_size } = *d {
                lemma_reset_got(s0.marks@, id, code, final_size);
            }
            if let RecFrame::Stream { id, off, len, fin } = *d {
                lemma_piece_got(s0.marks@, id, off, len, fin);
            }
            lemma_told_up(s0.entries@, s0.ids, s0.conn_recv, s0.marks@, self.marks@);
            lemma_marks_only(s0, *self);
        }
        match d {
            RecFrame::Stream { id: stream_id, off: offset, len, fin } => {
                self.send_op_b(*stream_id, 0, *offset, *len as u64, *fin, Tracked(bud));
            },
            RecFrame::ResetStream { id: stream_id, .. } => {
                self.send_op_b(*stream_id, 1, 0, 0, false, Tracked(bud));
            },
            _ => {
                proof {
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
                self.send_op_b(*stream_id, 2, *offset, *len as u64, *fin, Tracked(bud));
            },
            RecFrame::ResetStream { id: stream_id, .. } => {
                self.send_op_b(*stream_id, 3, 0, 0, false, Tracked(bud));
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
            lemma_told_lost(sl, *d);
            lemma_marks_only(sl, *self);
        }
        proof {
            s0.ids.lemma_wf();
            self.ids.lemma_wf();
            lemma_quiet_step(s0, *self);
        }
    }

}

} // verus!
