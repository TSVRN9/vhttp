use super::*;
#[cfg(verus_keep_ghost)]
use crate::sent::RecFrame;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::{ctl_scratch, frame_push, lemma_sized, sized};
#[allow(unused_imports)]
use crate::avl;

verus! {

broadcast use {crate::streams::hist::lemma_tops_self, crate::streams::hist::lemma_tops_steps};

/// `poll_frames_b`'s three rounds joined: the control frames, then the two laps.
proof fn lemma_poll_joined(
    s0: Streams,
    sm: Streams,
    sa: Streams,
    s: Streams,
    pre: Seq<Frame>,
    om: Seq<Frame>,
    oa: Seq<Frame>,
    out: Seq<Frame>,
)
    requires
        pre.len() <= om.len() <= oa.len() <= out.len(),
        om.subrange(0, pre.len() as int) == pre,
        oa.subrange(0, om.len() as int) == om,
        out.subrange(0, oa.len() as int) == oa,
        tx_gained(s0, sm, frames_view(om.skip(pre.len() as int))),
        tx_gained(sm, sa, frames_view(oa.skip(om.len() as int))),
        tx_gained(sa, s, frames_view(out.skip(oa.len() as int))),
    ensures
        tx_gained(s0, s, frames_view(out.skip(pre.len() as int))),
{
    lemma_skip_split(om, oa, out);
    lemma_tx_gained_trans(sm, sa, s, frames_view(oa.skip(om.len() as int)), frames_view(out.skip(oa.len() as int)));
    assert(out.subrange(0, om.len() as int) == om) by {
        assert forall|i: int| 0 <= i < om.len() implies out[i] == om[i] by {
            assert(out.subrange(0, oa.len() as int)[i] == oa[i]);
            assert(oa.subrange(0, om.len() as int)[i] == om[i]);
        }
        assert(out.subrange(0, om.len() as int) =~= om);
    }
    lemma_skip_split(pre, om, out);
    lemma_tx_gained_trans(s0, sm, s, frames_view(om.skip(pre.len() as int)), frames_view(out.skip(om.len() as int)));
}

impl Streams {
    /// `poll_frames`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn poll_frames_ensures(old: Streams, new: Streams, budget: usize, old_out: Seq<Frame>, new_out: Seq<Frame>) -> bool {
        &&& new.wf()
        &&& !new.failed_spec()
        &&& new.tx_held() <= old.tx_held()
        &&& new.conn_recv_spec().window_spec() == old.conn_recv_spec().window_spec()
        &&& ({
            let fresh = new_out.skip(old_out.len() as int);
            &&& new_out.len() >= old_out.len()
            &&& new_out.subrange(0, old_out.len() as int) == old_out
            &&& frames_sendable(frames_view(fresh), PacketKind::OneRtt)
            &&& spec_frames_bytes(frames_view(fresh)).len() <= budget
            &&& new_out.len() <= crate::sent::MAX_REC_FRAMES
            &&& forall|k: int|
                0 <= k < fresh.len() ==> polled_rule(old, (#[trigger] fresh[k])@)
            &&& forall|k: int| 0 <= k < fresh.len() ==> tx_ok(new, (#[trigger] fresh[k])@)
        })
        &&& new.conn_send_spec().used_spec() == new.tx_sent()
            <= new.conn_send_spec().max_spec()
        &&& forall|j: u64| #[trigger] new.reset_rec(j) == old.reset_rec(j)
        &&& forall|j: u64| #[trigger] new.is_removed(j) == old.is_removed(j)
        &&& forall|j: u64| #[trigger] new.rx_spec(j).events == old.rx_spec(j).events
        // D10 (b): each stream's flight gains exactly the pieces of the STREAM frames returned for it.
        &&& tx_gained(old, new, frames_view(new_out.skip(old_out.len() as int)))
        &&& forall|j: u64| #[trigger] new.send_reset(j) == old.send_reset(j)
        // §4.1: the limits enforced on the peer are exactly the ones advertised, as the MAX_DATA and MAX_STREAM_DATA
        // frames returned raise them.
        &&& credits_sent(old, new, frames_view(new_out.skip(old_out.len() as int)))
        // §13.3: what more counts as sent, they say.
        &&& told_sent(old, new, frames_view(new_out.skip(old_out.len() as int)))
    }

    /// Appends what is due, in order, while it fits in `budget` encoded bytes: every pending
    /// RESET_STREAM, STOP_SENDING, MAX_DATA, MAX_STREAM_DATA, MAX_STREAMS (bidi, then uni),
    /// then STREAM chunks in entry order. A control frame that does not fit stays pending.
    /// The frames returned count as sent: each must later be reported to `on_frame_acked` or
    /// `on_frame_lost`.
    #[verifier::spinoff_prover]
    pub fn poll_frames(&mut self, budget: usize, out: &mut Vec<Frame>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(out)@.len() <= crate::sent::MAX_REC_FRAMES,
            old(self).wf(),
            !old(self).failed_spec(),
        ensures
            // QS-4b (QS4-R3): the advertised stream windows unchanged.
            inits_kept(*old(self), *final(self)),
            // §4.1, §4.6: the credit record stands.
            grants_kept(*old(self), *final(self)),
            Self::poll_frames_ensures(*old(self), *final(self), budget, old(out)@, final(out)@),
            // QS-4: no receive history changes and nothing pushed (a MAX_STREAMS commit may raise the peer limits).
            peer_step(*old(self), *final(self), Seq::<SpecStreamEvent>::empty()),
            hist_sent(*old(self), *final(self), ISet::empty(), None, frame_set(frames_view(final(out)@.skip(old(out)@.len() as int)))),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let ghost pre = out@;
        let ghost b = budget as nat;
        let mut room = budget;
        proof {
            lemma_out_init(s0, pre, b, room);
            lemma_credit_tx_none(s0, pre.len() as int, pre);
        }
        self.poll_control(&mut room, out, Ghost(s0), Ghost(pre), Ghost(b), Tracked(bud));
        let ghost sm = *self;
        let ghost om = out@;
        proof {
            lemma_flights_same(s0, sm);
            assert(pre.len() <= om.len() && om.subrange(0, pre.len() as int) == pre);
            lemma_no_piece(om, pre.len() as int);
            lemma_tx_gained_same(s0, sm, frames_view(om.skip(pre.len() as int)));
        }
        self.poll_streams(&mut room, out, Ghost(s0), Ghost(pre), Ghost(b));
        proof {
            lemma_skip_split(pre, om, out@);
            lemma_tx_gained_trans(s0, sm, *self, frames_view(om.skip(pre.len() as int)), frames_view(
                out@.skip(om.len() as int),
            ));
            lemma_poll_post(s0, *self, pre, b, out@, room);
            assert forall|j: u64| #[trigger] self.send_reset(j) == s0.send_reset(j) by {
                assert(self.reset_rec(j) == s0.reset_rec(j));
            }
        }
        proof {
            lemma_peer_step_same_rx(s0, *self);
        }
    }

    /// The control frames, in `poll_frames`'s order.
    pub(super) fn poll_control(
        &mut self,
        room: &mut usize,
        out: &mut Vec<Frame>,
        Ghost(s0): Ghost<Streams>,
        Ghost(pre): Ghost<Seq<Frame>>,
        Ghost(budget): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            credit_tx(s0, *old(self), pre.len() as int, old(out)@),
            no_piece(old(out)@, pre.len() as int),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            credit_tx(s0, *final(self), pre.len() as int, final(out)@),
            no_piece(final(out)@, pre.len() as int),
    {
        self.poll_resets(room, out, Ghost(s0), Ghost(pre), Ghost(budget));
        self.poll_stops(room, out, Ghost(s0), Ghost(pre), Ghost(budget));
        self.poll_max_data(room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
        self.poll_credits(room, out, Ghost(s0), Ghost(pre), Ghost(budget));
        self.poll_max_streams(true, room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
        self.poll_max_streams(false, room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
    }

    /// Every pending RESET_STREAM.
    pub(super) fn poll_resets(
        &mut self,
        room: &mut usize,
        out: &mut Vec<Frame>,
        Ghost(s0): Ghost<Streams>,
        Ghost(pre): Ghost<Seq<Frame>>,
        Ghost(budget): Ghost<nat>,
    )
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            credit_tx(s0, *old(self), pre.len() as int, old(out)@),
            no_piece(old(out)@, pre.len() as int),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            credit_tx(s0, *final(self), pre.len() as int, final(out)@),
            no_piece(final(out)@, pre.len() as int),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        proof {
            lemma_entries_bound(*self);
        }
        let (mut cur, _) = self.entries.em_first();
        let ghost mut i: usize = 0;
        while cur.is_some()
            invariant
                i <= s0.entries@.len(),
                cur == (if i < s0.entries@.len() {
                    Some(s0.entries@[i as int].id)
                } else {
                    None::<u64>
                }),
                kept(s0, *self),
                sends_same(s0, *self),
                out_ok(s0, pre, budget, out@, *room),
                out_tx(*self, pre.len() as int, out@),
                credit_tx(s0, *self, pre.len() as int, out@),
                no_piece(out@, pre.len() as int),
            decreases self.entries@.len() - i,
        {
            let k = cur.unwrap();
            proof {
                lemma_entries_bound(*self);
                assert(self.entries@[i as int].id == k);
            }
            proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
            proof {
                lemma_id_bound(*self, i as int);
                assert(entry_ok(self.entries@[i as int], self.rx_bidi, self.rx_uni));
            }
            let id = k;
            let (ent, _) = self.entries.em_get(k, Ghost(i));
            let pr = match &ent.send {
                Some(p) => p.pending_reset(),
                None => None,
            };
            if let Some((code, fs)) = pr {
                self.poll_reset_at(k, Ghost(i), code, fs, room, out, Ghost(s0), Ghost(pre), Ghost(budget));
            }
            proof {
                lemma_entries_bound(*self);
            }
            let (nx, _) = self.entries.em_next(k, Ghost(i));
            cur = nx;
            proof {
                i = (i + 1) as usize;
            }
        }
    }

    /// The RESET_STREAM that entry `i` waits to send, if it fits (split from `poll_resets` for the rlimit).
    #[verifier::spinoff_prover]
    fn poll_reset_at(
        &mut self,
        k: u64,
        Ghost(i): Ghost<usize>,
        code: u64,
        fs: u64,
        room: &mut usize,
        out: &mut Vec<Frame>,
        Ghost(s0): Ghost<Streams>,
        Ghost(pre): Ghost<Seq<Frame>>,
        Ghost(budget): Ghost<nat>,
    )
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            credit_tx(s0, *old(self), pre.len() as int, old(out)@),
            no_piece(old(out)@, pre.len() as int),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            old(self).entries@[i as int].send matches Some(p) && p.pending_reset_spec() == Some((code, fs)),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            credit_tx(s0, *final(self), pre.len() as int, final(out)@),
            no_piece(final(out)@, pre.len() as int),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let id = k;
        proof {
            lemma_entries_bound(*self);
            lemma_id_bound(*self, i as int);
            assert(entry_ok(self.entries@[i as int], self.rx_bidi, self.rx_uni));
            let p = self.entries@[i as int].send->0;
            p.lemma_wf();
            assert(self.resets@.contains_key(id) && self.resets@[id].0 == code);
            lemma_cut_owed(s0, *self, i as int);
            lemma_part_at(*self, i as int);
        }
        let ghost oo = out@;
        if emit(
            Frame::ResetStream { stream_id: id, error_code: code, final_size: fs },
            room,
            out,
            Ghost(s0),
            Ghost(pre),
            Ghost(budget),
            Ghost(*self),
        ) {
            let ghost sm = *self;
            self.marks = Ghost(self.marks@.sent(out@.last()@));
            proof {
                lemma_says(sm.marks@, out@.last()@, RecFrame::ResetStream { id, code, final_size: fs });
                lemma_marked(s0, sm, *self, pre.len() as int, out@, Some(id));
                lemma_tidy_same(sm, *self);
                lemma_credit_tx_push(s0, sm, *self, pre.len() as int, oo, out@.last());
            }
            self.commit_reset_at(k, Ghost(i), Ghost(s0), Ghost(pre.len() as int), Ghost(out@));
        }
    }

    pub(super) fn commit_reset_at(
        &mut self,
        k: u64,
        Ghost(i): Ghost<usize>,
        Ghost(s0): Ghost<Streams>,
        Ghost(n): Ghost<int>,
        Ghost(o): Ghost<Seq<Frame>>,
    )
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            out_tx(*old(self), n, o),
            0 <= n <= o.len(),
            old(self).entries@[i as int].send matches Some(p) ==> (p.pending_reset_spec() matches Some(c)
                ==> old(self).marks@.has(is(RecFrame::ResetStream { id: k, code: c.0, final_size: c.1 }))),
            credit_tx(s0, *old(self), n, o),
        ensures
            tidy_kept(*old(self), *final(self)),
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_tx(*final(self), n, o),
            credit_tx(s0, *final(self), n, o),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s1 = *self;
        proof {
            lemma_entries_bound(*self);
        }
        let mut e = Entry { id: k, recv: None, send: None, queued: false, released: false };
        let _ = self.entries.em_swap(k, Ghost(i), &mut e);
        proof {
            assert(entry_ok(e, s1.rx_bidi, s1.rx_uni));
        }
        if let Some(mut p) = e.send.take() {
            p.commit_reset();
            e.send = Some(p);
        }
        let ghost ne = e;
        let _ = self.entries.em_swap(k, Ghost(i), &mut e);
        proof {
            assert(self.entries@ == s1.entries@.update(i as int, ne));
            lemma_tidy_update(s1, *self, i as int, ne);
            lemma_told_ent(s1, i as int);
            lemma_swap_same_rx(s1, *self, i as int, ne);
            lemma_swap_kept(s0, s1, *self, i as int, ne);
            lemma_tx_grows(s1, *self, i as int, n, o);
            lemma_same_rx_limits(s1, *self, ne.id);
            assert(o.subrange(0, o.len() as int) =~= o);
            lemma_credit_tx_other(s0, s1, *self, n, o, o);
        }
    }

    /// Entry `i`'s pending STOP_SENDING (split from `poll_stops` for the rlimit).
    #[verifier::spinoff_prover]
    fn stop_at(&mut self, k: u64, Ghost(i): Ghost<usize>, room: &mut usize, out: &mut Vec<Frame>, Ghost(s0): Ghost<Streams>, Ghost(pre): Ghost<Seq<Frame>>, Ghost(budget): Ghost<nat>)
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            credit_tx(s0, *old(self), pre.len() as int, old(out)@),
            no_piece(old(out)@, pre.len() as int),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            credit_tx(s0, *final(self), pre.len() as int, final(out)@),
            no_piece(final(out)@, pre.len() as int),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        proof {
            lemma_entries_bound(*self);
            lemma_id_bound(*self, i as int);
            assert(entry_ok(self.entries@[i as int], self.rx_bidi, self.rx_uni));
        }
        let id = k;
        let (ent, _) = self.entries.em_get(k, Ghost(i));
        let ps = match &ent.recv {
            Some(r) => r.pending_stop(),
            None => None,
        };
        if let Some(code) = ps {
            proof {
                self.entries@[i as int].recv->0.lemma_wf();
                lemma_rx_part_at(*self, i as int);
                assert(rx_part_kept(s0.rx_spec(id), self.rx_spec(id)));
            }
            let ghost oo = out@;
            if emit(
                Frame::StopSending { stream_id: id, error_code: code },
                room,
                out,
                Ghost(s0),
                Ghost(pre),
                Ghost(budget),
                Ghost(*self),
            ) {
                let ghost sm = *self;
                self.marks = Ghost(self.marks@.sent(out@.last()@));
                proof {
                    lemma_ctl_marked(s0, sm, *self, pre.len() as int, oo, out@, RecFrame::StopSending { id, code }, None);
                }
                self.recv_op_at(k, Ghost(i), 0, Ghost(s0), Ghost(pre.len() as int), Ghost(out@));
            }
        }
    }

    /// Every pending STOP_SENDING.
    #[verifier::spinoff_prover]
    pub(super) fn poll_stops(
        &mut self,
        room: &mut usize,
        out: &mut Vec<Frame>,
        Ghost(s0): Ghost<Streams>,
        Ghost(pre): Ghost<Seq<Frame>>,
        Ghost(budget): Ghost<nat>,
    )
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            credit_tx(s0, *old(self), pre.len() as int, old(out)@),
            no_piece(old(out)@, pre.len() as int),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            credit_tx(s0, *final(self), pre.len() as int, final(out)@),
            no_piece(final(out)@, pre.len() as int),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        proof {
            lemma_entries_bound(*self);
        }
        let (mut cur, _) = self.entries.em_first();
        let ghost mut i: usize = 0;
        while cur.is_some()
            invariant
                i <= s0.entries@.len(),
                cur == (if i < s0.entries@.len() {
                    Some(s0.entries@[i as int].id)
                } else {
                    None::<u64>
                }),
                kept(s0, *self),
                sends_same(s0, *self),
                out_ok(s0, pre, budget, out@, *room),
                out_tx(*self, pre.len() as int, out@),
                credit_tx(s0, *self, pre.len() as int, out@),
                no_piece(out@, pre.len() as int),
            decreases self.entries@.len() - i,
        {
            let k = cur.unwrap();
            proof {
                lemma_entries_bound(*self);
                assert(self.entries@[i as int].id == k);
            }
            proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
            self.stop_at(k, Ghost(i), room, out, Ghost(s0), Ghost(pre), Ghost(budget));
            proof {
                lemma_entries_bound(*self);
            }
            let (nx, _) = self.entries.em_next(k, Ghost(i));
            cur = nx;
            proof {
                i = (i + 1) as usize;
            }
        }
    }

    /// A control operation on entry `i`'s receiving part: 0 `commit_stop`, 1 `commit_credit`
    /// (if pending), 2 `stop_lost`, 3 `credit_lost`.
    #[verifier::spinoff_prover]
    pub(super) fn recv_op_at(
        &mut self,
        k: u64,
        Ghost(i): Ghost<usize>,
        op: u8,
        Ghost(s0): Ghost<Streams>,
        Ghost(n): Ghost<int>,
        Ghost(o): Ghost<Seq<Frame>>,
    )
        requires
            kept(s0, *old(self)),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            out_tx(*old(self), n, o),
            0 <= n <= o.len(),
            // A MAX_STREAM_DATA is enforced as its frame, the last of `o`, is returned.
            op != 1 ==> credit_tx(s0, *old(self), n, o),
            op == 1 ==> n < o.len() && credit_tx(s0, *old(self), n, o.drop_last()) && (
            old(self).entries@[i as int].recv matches Some(r) && r.pending_credit_spec() matches Some(v) && o.last()@
                == (SpecFrame::MaxStreamData { stream_id: k, max: v })),
            // §13.3: a STOP_SENDING is in the record of what was sent by the time it is no longer pending.
            op == 0 ==> (old(self).entries@[i as int].recv matches Some(r) ==> (r.pending_stop_spec() matches Some(c)
                ==> old(self).marks@.has(is(RecFrame::StopSending { id: k, code: c })))),
        ensures
            tidy_kept(*old(self), *final(self)),
            out_tx(*final(self), n, o),
            credit_tx(s0, *final(self), n, o),
            kept(s0, *final(self)),
            final(self).conn_recv == old(self).conn_recv,
            sends_same(s0, *old(self)) ==> sends_same(s0, *final(self)),
            final(self).ids == old(self).ids,
            op != 1 ==> final(self).marks == old(self).marks,
            forall|j: int| 0 <= j < final(self).entries@.len() && (#[trigger] final(self).entries@[j]).id == k ==> recv_untold(final(self).entries@[j], op),
            forall|j: u64| j != old(self).entries@[i as int].id ==> #[trigger] final(self).rx_trace(
                j,
            ) == old(self).rx_trace(j),
            op != 1 ==> forall|j: u64| #[trigger] final(self).rx_trace(j) == old(self).rx_trace(j),
            final(self).td_weight() == old(self).td_weight(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s1 = *self;
        let ghost id = self.entries@[i as int].id;
        proof {
            lemma_entries_bound(*self);
        }
        let mut e = Entry { id: k, recv: None, send: None, queued: false, released: false };
        let _ = self.entries.em_swap(k, Ghost(i), &mut e);
        let ghost e0 = e;
        proof {
            assert(entry_ok(e, s1.rx_bidi, s1.rx_uni));
        }
        if let Some(mut r) = e.recv.take() {
            let ghost r0 = r;
            let ghost inp = if op == 1 {
                SpecRecvIn::Credit { limit: r0.pending_credit_spec()->0 as nat }
            } else {
                SpecRecvIn::Stop { code: 0 }
            };
            if op == 0 {
                r.commit_stop();
            } else if op == 1 {
                if r.pending_credit().is_some() {
                    r.commit_credit();
                }
            } else if op == 2 {
                r.stop_lost();
            } else if r.read_any() {
                r.credit_lost();
            } else {
                // More credit goes only to a stream of which bytes came.
                proof { r.lemma_unread_unclaimed(); }
            }
            proof {
                lemma_ctl(r0, r, inp);
            }
            self.rtr = Ghost(self.rtr@.insert(id, r.trace()));
            e.recv = Some(r);
        }
        let ghost ne = e;
        let _ = self.entries.em_swap(k, Ghost(i), &mut e);
        if op == 1 {
            self.marks = Ghost(self.marks@.sent(o.last()@));
        }
        proof {
            assert(self.entries@ == s1.entries@.update(i as int, ne));
            lemma_tidy_update(s1, *self, i as int, ne);
            lemma_told_ent(s1, i as int);
            if op == 1 {
                lemma_says(s1.marks@, o.last()@, RecFrame::MaxStreamData { id, max: e0.recv->0.pending_credit_spec()->0 });
            }
            lemma_recv_op_post(s0, s1, *self, i as int, e0, ne, n, o, op != 1);
            lemma_recv_op_credit(s0, s1, *self, i as int, ne, n, o, op == 1);
        }
    }

    /// The pending MAX_DATA.
    #[verifier::spinoff_prover]
    pub(super) fn poll_max_data(
        &mut self,
        room: &mut usize,
        out: &mut Vec<Frame>,
        Ghost(s0): Ghost<Streams>,
        Ghost(pre): Ghost<Seq<Frame>>,
        Ghost(budget): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            credit_tx(s0, *old(self), pre.len() as int, old(out)@),
            no_piece(old(out)@, pre.len() as int),
        ensures
            final(bud).asked() <= old(bud).asked() + ctl_scratch() + frame_push(),
            final(bud).n() == old(bud).n(),
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            credit_tx(s0, *final(self), pre.len() as int, final(out)@),
            no_piece(final(out)@, pre.len() as int),
            // ruling POLLC-R1: sent when pending, given a record slot and `CTL_MIN` bytes of room.
            final(out)@.len() >= old(out)@.len(),
            final(out)@.len() == old(out)@.len() ==> *final(self) == *old(self) && *final(room) == *old(room),
            old(out)@.len() < crate::sent::MAX_REC_FRAMES && *old(room) >= CTL_MIN && old(self).conn_recv.pending_spec()
                is Some ==> final(out)@.len() > old(out)@.len(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        if let Some(v) = self.conn_recv.pending() {
            proof {
                self.conn_recv.lemma_wf();
            }
            let f = Frame::MaxData(v);
            proof {
                lemma_ctl_frame_len(f@);
            }
            proof { Budget::ask(bud, ctl_scratch() + frame_push()); }
            if emit(f, room, out, Ghost(s0), Ghost(pre), Ghost(budget), Ghost(*self)) {
                let ghost s1 = *self;
                self.conn_recv.commit();
                self.marks = Ghost(self.marks@.sent(f@));
                proof {
                    lemma_told_conn(s1);
                    lemma_says(s1.marks@, f@, RecFrame::MaxData(v));
                    assert forall|j: u64| #[trigger] self.rx_spec(j) == s1.rx_spec(j) by {
                        assert(self.rx_trace(j) == s1.rx_trace(j) && self.rx_window(j) == s1.rx_window(j));
                    }
                    lemma_tidy_same(s1, *self);
                    lemma_credit_tx_push(s0, s1, *self, pre.len() as int, old(out)@, f);
                    lemma_max_data_kept(s0, s1, *self, pre.len() as int, out@);
                }
            }
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-4.2
    //# Therefore, a receiver MUST NOT wait for a STREAM_DATA_BLOCKED or
    //# DATA_BLOCKED frame before sending a MAX_STREAM_DATA or MAX_DATA frame;
    //# doing so could result in the sender being blocked for the rest of the
    //# connection.
    /// Every pending MAX_STREAM_DATA: only in Recv and never after our STOP_SENDING
    /// (`pending_credit`). Like MAX_DATA's and MAX_STREAMS's, each update depends on
    /// consumption alone (`RecvCredit`), never on a received *_BLOCKED frame.
    pub(super) fn poll_credits(
        &mut self,
        room: &mut usize,
        out: &mut Vec<Frame>,
        Ghost(s0): Ghost<Streams>,
        Ghost(pre): Ghost<Seq<Frame>>,
        Ghost(budget): Ghost<nat>,
    )
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            credit_tx(s0, *old(self), pre.len() as int, old(out)@),
            no_piece(old(out)@, pre.len() as int),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            credit_tx(s0, *final(self), pre.len() as int, final(out)@),
            no_piece(final(out)@, pre.len() as int),
    {
        proof {
            lemma_entries_bound(*self);
        }
        let (mut cur, _) = self.entries.em_first();
        let ghost mut i: usize = 0;
        while cur.is_some()
            invariant
                i <= s0.entries@.len(),
                cur == (if i < s0.entries@.len() {
                    Some(s0.entries@[i as int].id)
                } else {
                    None::<u64>
                }),
                kept(s0, *self),
                sends_same(s0, *self),
                out_ok(s0, pre, budget, out@, *room),
                out_tx(*self, pre.len() as int, out@),
                credit_tx(s0, *self, pre.len() as int, out@),
                no_piece(out@, pre.len() as int),
            decreases self.entries@.len() - i,
        {
            let k = cur.unwrap();
            proof {
                lemma_entries_bound(*self);
                assert(self.entries@[i as int].id == k);
            }
            let id = k;
            let (ent, _) = self.entries.em_get(k, Ghost(i));
            let pc = match &ent.recv {
                Some(r) => r.pending_credit(),
                None => None,
            };
            if let Some(v) = pc {
                proof {
                    lemma_rx_entry(s0, *self, i as int);
                    self.entries@[i as int].recv->0.lemma_wf();
                }
                let ghost oo = out@;
                if emit(
                    Frame::MaxStreamData { stream_id: id, max: v },
                    room,
                    out,
                    Ghost(s0),
                    Ghost(pre),
                    Ghost(budget),
                    Ghost(*self),
                ) {
                    proof {
                        assert(out@.drop_last() =~= oo);
                    }
                    self.recv_op_at(k, Ghost(i), 1, Ghost(s0), Ghost(pre.len() as int), Ghost(out@));
                }
            }
            proof {
                lemma_entries_bound(*self);
            }
            let (nx, _) = self.entries.em_next(k, Ghost(i));
            cur = nx;
            proof {
                i = (i + 1) as usize;
            }
        }
    }

    /// This direction's pending MAX_STREAMS.
    pub(super) fn poll_max_streams(
        &mut self,
        bidi: bool,
        room: &mut usize,
        out: &mut Vec<Frame>,
        Ghost(s0): Ghost<Streams>,
        Ghost(pre): Ghost<Seq<Frame>>,
        Ghost(budget): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            credit_tx(s0, *old(self), pre.len() as int, old(out)@),
            no_piece(old(out)@, pre.len() as int),
        ensures
            final(bud).asked() <= old(bud).asked() + ctl_scratch() + frame_push(),
            final(bud).n() == old(bud).n(),
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            credit_tx(s0, *final(self), pre.len() as int, final(out)@),
            no_piece(final(out)@, pre.len() as int),
            // ruling POLLC-R1: sent when pending, given a record slot and `CTL_MIN` bytes of room.
            final(out)@.len() >= old(out)@.len(),
            final(out)@.len() == old(out)@.len() ==> *final(self) == *old(self) && *final(room) == *old(room),
            old(out)@.len() < crate::sent::MAX_REC_FRAMES && *old(room) >= CTL_MIN && old(self).ids.pending_max_streams_spec(
                bidi,
            ) is Some ==> final(out)@.len() > old(out)@.len(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        if let Some(v) = self.ids.pending_max_streams(bidi) {
            let f = Frame::MaxStreams { bidi, max: v };
            proof {
                lemma_ctl_frame_len(f@);
            }
            proof { Budget::ask(bud, ctl_scratch() + frame_push()); }
            if emit(f, room, out, Ghost(s0), Ghost(pre), Ghost(budget), Ghost(*self)) {
                let ghost s1 = *self;
                self.ids.commit_max_streams(bidi);
                self.marks = Ghost(self.marks@.sent(f@));
                proof {
                    lemma_told_conn(s1);
                    lemma_says(s1.marks@, f@, RecFrame::MaxStreams { bidi, max: v });
                    assert forall|j: u64| #[trigger] self.rx_spec(j) == s1.rx_spec(j) by {
                        assert(self.rx_trace(j) == s1.rx_trace(j) && self.rx_window(j) == s1.rx_window(j));
                    }
                    s1.ids.lemma_wf();
                    self.ids.lemma_wf();
                    assert forall|b: bool| b != bidi implies #[trigger] self.peer_limit(b) == s1.peer_limit(b) by {
                        assert(b == !bidi);
                    }
                    lemma_tidy_same(s1, *self);
                    lemma_credit_tx_push(s0, s1, *self, pre.len() as int, old(out)@, f);
                    lemma_max_streams_kept(s0, s1, *self, bidi, pre.len() as int, out@);
                }
            }
        }
    }

    /// STREAM chunks, entry by entry.
    pub(super) fn poll_streams(
        &mut self,
        room: &mut usize,
        out: &mut Vec<Frame>,
        Ghost(s0): Ghost<Streams>,
        Ghost(pre): Ghost<Seq<Frame>>,
        Ghost(budget): Ghost<nat>,
    )
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            credit_tx(s0, *old(self), pre.len() as int, old(out)@),
        ensures
            kept(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            credit_tx(s0, *final(self), pre.len() as int, final(out)@),
            tx_gained(*old(self), *final(self), frames_view(final(out)@.skip(old(out)@.len() as int))),
            final(out)@.len() >= old(out)@.len(),
            final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
    {
        hide(out_ok);
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost sa = *self;
        let ghost oa = out@;
        proof {
            assert(frames_view(oa.skip(oa.len() as int)) =~= Seq::<SpecFrame>::empty());
            lemma_frame_pieces_none(Seq::<SpecFrame>::empty());
            lemma_tx_gained_same(sa, sa, Seq::<SpecFrame>::empty());
            assert(oa.subrange(0, oa.len() as int) =~= oa);
        }
        proof {
            lemma_entries_bound(*self);
        }
        let (mut cur, _) = self.entries.em_first();
        let ghost mut i: usize = 0;
        while cur.is_some()
            invariant
                i <= s0.entries@.len(),
                cur == (if i < s0.entries@.len() {
                    Some(s0.entries@[i as int].id)
                } else {
                    None::<u64>
                }),
                tx_gained(sa, *self, frames_view(out@.skip(oa.len() as int))),
                out@.len() >= oa.len(),
                out@.subrange(0, oa.len() as int) == oa,
                kept(s0, *self),
                forall|k: int|
                    i <= k < self.entries@.len() ==> sstate(#[trigger] self.entries@[k]) == sstate(
                        s0.entries@[k],
                    ),
                out_ok(s0, pre, budget, out@, *room),
                out_tx(*self, pre.len() as int, out@),
                credit_tx(s0, *self, pre.len() as int, out@),
            decreases self.entries@.len() - i,
        {
            let k = cur.unwrap();
            proof {
                lemma_entries_bound(*self);
                assert(self.entries@[i as int].id == k);
            }
            proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
            proof {
                lemma_id_bound(*self, i as int);
                assert(entry_ok(self.entries@[i as int], self.rx_bidi, self.rx_uni));
            }
            let (ent, _) = self.entries.em_get(k, Ghost(i));
            let open = match &ent.send {
                Some(p) => match p.state_exec() {
                    SendState::Ready | SendState::Send | SendState::DataSent => true,
                    _ => false,
                },
                None => false,
            };
            if open {
                let ghost sb = *self;
                let ghost ob = out@;
                self.poll_stream_at(k, Ghost(i), room, out, Ghost(s0), Ghost(pre), Ghost(budget));
                proof {
                    lemma_skip_split(oa, ob, out@);
                    lemma_tx_gained_trans(sa, sb, *self, frames_view(ob.skip(oa.len() as int)), frames_view(
                        out@.skip(ob.len() as int),
                    ));
                }
            }
            proof {
                lemma_entries_bound(*self);
            }
            let (nx, _) = self.entries.em_next(k, Ghost(i));
            cur = nx;
            proof {
                i = (i + 1) as usize;
            }
        }
    }

    pub(super) fn poll_stream_at(
        &mut self,
        k: u64,
        Ghost(i): Ghost<usize>,
        room: &mut usize,
        out: &mut Vec<Frame>,
        Ghost(s0): Ghost<Streams>,
        Ghost(pre): Ghost<Seq<Frame>>,
        Ghost(budget): Ghost<nat>,
    )
        requires
            kept(s0, *old(self)),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            old(self).entries@[i as int].send matches Some(p) && !no_data(p.state()),
            sstate(old(self).entries@[i as int]) == sstate(s0.entries@[i as int]),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            credit_tx(s0, *old(self), pre.len() as int, old(out)@),
        ensures
            kept(s0, *final(self)),
            forall|k: int|
                0 <= k < final(self).entries@.len() && k != i ==> #[trigger] final(self).entries@[k]
                    == old(self).entries@[k],
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            credit_tx(s0, *final(self), pre.len() as int, final(out)@),
            tx_gained(*old(self), *final(self), frames_view(final(out)@.skip(old(out)@.len() as int))),
            final(out)@.len() >= old(out)@.len(),
            final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
    {
        hide(out_ok);
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s1 = *self;
        proof {
            assert(pre.len() <= out@.len()) by {
                reveal(out_ok);
            }
            lemma_id_bound(s1, i as int);
            lemma_part_at(s0, i as int);
            assert(s0.entries@[i as int].id == s1.entries@[i as int].id);
        }
        let id = k;
        let ghost o0 = out@;
        proof {
            lemma_entries_bound(*self);
        }
        let mut e = Entry { id: k, recv: None, send: None, queued: false, released: false };
        let _ = self.entries.em_swap(k, Ghost(i), &mut e);
        let ghost e0 = e;
        proof {
            assert(entry_ok(e, s1.rx_bidi, s1.rx_uni));
            lemma_part_of(s0, s1, i as int);
        }
        if let Some(mut p) = e.send.take() {
            let cs = &mut self.conn_send;
            poll_stream(&mut p, id, cs, room, out, Ghost(s0), Ghost(pre), Ghost(budget));
            e.send = Some(p);
            self.ends = Ghost(self.ends@.insert(k, p.sent_end_spec() as nat));
            self.marks = Ghost(self.marks@.sents(frames_view(out@.skip(o0.len() as int))));
            proof {
                lemma_told_ent(s1, i as int);
                lemma_told_polled(id, e0.send->0, p, s1.marks@, frames_view(out@.skip(o0.len() as int)));
            }
        }
        let ghost ne = e;
        let _ = self.entries.em_swap(k, Ghost(i), &mut e);
        proof {
            assert(self.entries@ == s1.entries@.update(i as int, ne));
            lemma_tidy_update(s1, *self, i as int, ne);
            assert(ne.recv == s1.entries@[i as int].recv);
            if let Some(r) = ne.recv {
                assert(s1.rtr@.insert(id, r.trace()) =~= s1.rtr@);
            }
            lemma_swap(s1, *self, i as int, ne);
            lemma_swap_kept(s0, s1, *self, i as int, ne);
            lemma_tx_grows(s1, *self, i as int, pre.len() as int, o0);
            lemma_part_at(*self, i as int);
            lemma_out_tx_stream(*self, pre.len() as int, o0, out@, id, e0.send->0.sent_end_spec());
            lemma_streamed_top(out@, o0.len() as int, id, e0.send->0.sent_end_spec(), ne.send->0.sent_end_spec());
            lemma_same_rx_limits(s1, *self, id);
            lemma_credit_tx_other(s0, s1, *self, pre.len() as int, o0, out@);
            lemma_tx_gained_at(s1, *self, i as int, ne, frames_view(out@.skip(o0.len() as int)));
        }
    }
}

impl Streams {
    /// `recv_op_at` on the Budget API: the entry's two swaps.
    #[verifier::spinoff_prover]
    pub(super) fn recv_op_at_b(
        &mut self,
        k: u64,
        Ghost(i): Ghost<usize>,
        op: u8,
        Ghost(s0): Ghost<Streams>,
        Ghost(n): Ghost<int>,
        Ghost(o): Ghost<Seq<Frame>>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            kept(s0, *old(self)),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            out_tx(*old(self), n, o),
            0 <= n <= o.len(),
            // A MAX_STREAM_DATA is enforced as its frame, the last of `o`, is returned.
            op != 1 ==> credit_tx(s0, *old(self), n, o),
            op == 1 ==> n < o.len() && credit_tx(s0, *old(self), n, o.drop_last()) && (
            old(self).entries@[i as int].recv matches Some(r) && r.pending_credit_spec() matches Some(v) && o.last()@
                == (SpecFrame::MaxStreamData { stream_id: k, max: v })),
            // §13.3: a STOP_SENDING is in the record of what was sent by the time it is no longer pending.
            op == 0 ==> (old(self).entries@[i as int].recv matches Some(r) ==> (r.pending_stop_spec() matches Some(c)
                ==> old(self).marks@.has(is(RecFrame::StopSending { id: k, code: c })))),
            old(bud).n() >= 2 * c_swap(),
        ensures
            tidy_kept(*old(self), *final(self)),
            out_tx(*final(self), n, o),
            credit_tx(s0, *final(self), n, o),
            kept(s0, *final(self)),
            final(self).conn_recv == old(self).conn_recv,
            sends_same(s0, *old(self)) ==> sends_same(s0, *final(self)),
            final(self).ids == old(self).ids,
            op != 1 ==> final(self).marks == old(self).marks,
            forall|j: int| 0 <= j < final(self).entries@.len() && (#[trigger] final(self).entries@[j]).id == k ==> recv_untold(final(self).entries@[j], op),
            forall|j: u64| j != old(self).entries@[i as int].id ==> #[trigger] final(self).rx_trace(
                j,
            ) == old(self).rx_trace(j),
            op != 1 ==> forall|j: u64| #[trigger] final(self).rx_trace(j) == old(self).rx_trace(j),
            final(self).td_weight() == old(self).td_weight(),
            old(bud).n() - final(bud).n() <= 2 * c_swap(),
            final(bud).asked() <= old(bud).asked() + 6 * avl::node_bytes::<()>(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s1 = *self;
        let ghost id = self.entries@[i as int].id;
        proof {
            lemma_entries_bound(*self);
        }
        let mut e = Entry { id: k, recv: None, send: None, queued: false, released: false };
        self.entries.em_swap_b(k, Ghost(i), &mut e, Tracked(bud));
        let ghost e0 = e;
        proof {
            assert(entry_ok(e, s1.rx_bidi, s1.rx_uni));
        }
        if let Some(mut r) = e.recv.take() {
            let ghost r0 = r;
            let ghost inp = if op == 1 {
                SpecRecvIn::Credit { limit: r0.pending_credit_spec()->0 as nat }
            } else {
                SpecRecvIn::Stop { code: 0 }
            };
            if op == 0 {
                r.commit_stop();
            } else if op == 1 {
                if r.pending_credit().is_some() {
                    r.commit_credit();
                }
            } else if op == 2 {
                r.stop_lost();
            } else if r.read_any() {
                r.credit_lost();
            } else {
                // More credit goes only to a stream of which bytes came.
                proof { r.lemma_unread_unclaimed(); }
            }
            proof {
                lemma_ctl(r0, r, inp);
            }
            self.rtr = Ghost(self.rtr@.insert(id, r.trace()));
            e.recv = Some(r);
        }
        let ghost ne = e;
        self.entries.em_swap_b(k, Ghost(i), &mut e, Tracked(bud));
        if op == 1 {
            self.marks = Ghost(self.marks@.sent(o.last()@));
        }
        proof {
            assert(self.entries@ == s1.entries@.update(i as int, ne));
            lemma_tidy_update(s1, *self, i as int, ne);
            lemma_told_ent(s1, i as int);
            if op == 1 {
                lemma_says(s1.marks@, o.last()@, RecFrame::MaxStreamData { id, max: e0.recv->0.pending_credit_spec()->0 });
            }
            lemma_recv_op_post(s0, s1, *self, i as int, e0, ne, n, o, op != 1);
            lemma_recv_op_credit(s0, s1, *self, i as int, ne, n, o, op == 1);
        }
    }

}

// ---- `poll_frames` on the Budget API (ruling POLLC-R1, docs/rca/2026-12-13-poll-window-starvation.md): the entries
// owing frames are found through the map's pending sets (`pend`) in O(log n) each, round robin by stream id from the
// cursor; each round but a pass's last sends a frame, so a call costs a constant and one round per byte of room
// (rule 7: O(d) with d the budget given).

/// The room every control frame of the poll fits in: its type and at most three 8-byte varints.
pub const CTL_MIN: usize = 32;

/// The room in which a stream owing a frame always sends one: a STREAM header (type, id and offset, at most 17
/// bytes), an 8-byte length and `2 · FLOOR` bytes, the most `SendStream::poll_data` needs (`poll_data_b`).
pub const POLL_MIN: usize = 537;

/// The rounds of one pass: each but the last sends a frame into a record of at most `MAX_REC_FRAMES`.
pub open spec fn n_rounds() -> nat {
    (crate::sent::MAX_REC_FRAMES + 1) as nat
}

/// One poll round's fixed work: `next_off_b` and `want_b` at height at most 126, and `poll_data_b`'s worker
/// (`c_ack_part()` covers it). The round's copy is charged by the bytes it takes from the room.
pub open spec fn c_poll_it() -> nat {
    2 * crate::ranges::c_rs() * 127 + c_ack_part()
}

/// One control round: its tick, the two picks (`em_ge_b`) and the entry's three control steps (`ctl_at_b`).
pub open spec fn c_cround() -> nat {
    1 + 2 * emap_ht1() + 9 * c_swap()
}

/// One STREAM round's fixed part: its tick, the two picks, the entry's two swaps and its last (unsending) poll round.
pub open spec fn c_sround() -> nat {
    1 + 2 * emap_ht1() + 2 * c_swap() + c_poll_it()
}

/// The control frames: MAX_DATA's and the two MAX_STREAMS' steps, and the control pass.
pub open spec fn c_pctl() -> nat {
    3 + n_rounds() * c_cround()
}

/// The STREAM passes' fixed part (owed data, then new bytes).
pub open spec fn c_psend() -> nat {
    2 * n_rounds() * c_sround()
}

/// `poll_frames_b`'s cost at `budget` bytes: the passes' constant, and a round (with its bytes) per byte of room.
pub open spec fn c_poll(budget: nat) -> nat {
    c_pctl() + c_psend() + (c_poll_it() + 1) * budget
}

/// The poll chain's constants as numbers (for conn's transmit budget).
pub proof fn lemma_poll_costs()
    ensures
        c_poll_it() == 81829,
        c_cround() == 16754,
        c_sround() == 85570,
        c_pctl() == 284_821,
        c_psend() == 2_909_380,
        n_rounds() * c_cround() == 284_818,
        n_rounds() * c_sround() == 1_454_690,
{
    assert(c_poll_it() == 81829) by (compute_only);
    assert(c_cround() == 16754) by (compute_only);
    assert(c_sround() == 85570) by (compute_only);
    assert(c_pctl() == 284_821) by (compute_only);
    assert(c_psend() == 2_909_380) by (compute_only);
    assert(n_rounds() * c_cround() == 284_818) by (compute_only);
    assert(n_rounds() * c_sround() == 1_454_690) by (compute_only);
}

/// A round's budget: the rounds before it are within `n` of the frames sent, so one more fits `n_rounds()`.
proof fn lemma_round(b0: nat, u: nat, n: nat, m: nat, o: nat, cc: nat, w: nat)
    requires
        b0 >= n_rounds() * cc + w,
        b0 - u <= n * cc + w,
        o + n <= m,
        m <= crate::sent::MAX_REC_FRAMES,
    ensures
        n * cc <= n_rounds() * cc,
        m < crate::sent::MAX_REC_FRAMES ==> u >= cc && (n + 1) * cc <= n_rounds() * cc && n * cc + cc <= n_rounds()
            * cc,
        (n + 1) * cc == n * cc + cc,
{
    assert((n + 1) * cc == n * cc + cc) by (nonlinear_arith);
    assert(n * cc <= n_rounds() * cc) by (nonlinear_arith)
        requires
            n <= crate::sent::MAX_REC_FRAMES,
            n_rounds() == crate::sent::MAX_REC_FRAMES + 1,
    ;
    if m < crate::sent::MAX_REC_FRAMES {
        assert((n + 1) * cc <= n_rounds() * cc) by (nonlinear_arith)
            requires
                n + 1 <= crate::sent::MAX_REC_FRAMES,
                n_rounds() == crate::sent::MAX_REC_FRAMES + 1,
        ;
        assert((n + 1) * cc == n * cc + cc) by (nonlinear_arith);
    }
}

/// `ctl_reset_b`'s and `ctl_stop_b`'s frame, marked as sent (split from them for the rlimit): `o` is `oo` and the frame, `d` its
/// record, `x` the stream it resets.
#[verifier::spinoff_prover]
proof fn lemma_ctl_marked(s0: Streams, sm: Streams, s2: Streams, n: int, oo: Seq<Frame>, o: Seq<Frame>, d: RecFrame, x: Option<u64>)
    requires
        kept(s0, sm),
        sends_same(s0, sm),
        out_tx(sm, n, o),
        credit_tx(s0, sm, n, oo),
        0 <= n <= oo.len(),
        o == oo.push(o.last()),
        s2 == (Streams { marks: s2.marks, ..sm }),
        s2.marks@ == sm.marks@.sent(o.last()@),
        crate::rec_frames::desc_spec(o.last()@) == Some(d),
        match x {
            Some(id) => {
                &&& o.last()@ matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id
                &&& created(sm.ids, id)
                &&& forall|k: int|
                    0 <= k < sm.entries@.len() && (#[trigger] sm.entries@[k]).id == id ==> (sm.entries@[k].send matches Some(p) ==> is_reset(
                        p.state(),
                    ))
            },
            None => o.last()@ is StopSending,
        },
    ensures
        kept(s0, s2),
        sends_same(s0, s2),
        out_tx(s2, n, o),
        credit_tx(s0, s2, n, o),
        s2.marks@.out.contains(is(d)),
        crate::streams::marks_up(sm.marks@, s2.marks@),
        forall|j: u64| #[trigger] s2.rx_spec(j) == sm.rx_spec(j),
{
    lemma_says(sm.marks@, o.last()@, d);
    lemma_marked(s0, sm, s2, n, o, x);
    lemma_tidy_same(sm, s2);
    lemma_credit_tx_push(s0, sm, s2, n, oo, o.last());
}

/// The control frames the poll sends, each within `CTL_MIN` bytes.
proof fn lemma_ctl_frame_len(f: SpecFrame)
    requires
        frame_wf(f),
        f is ResetStream || f is StopSending || f is MaxStreamData || f is MaxData || f is MaxStreams,
    ensures
        spec_frame_bytes(f).len() <= CTL_MIN,
{
    lemma_frame_type_small(f);
    theorem_serialize_matches_rfc(spec_frame_type(f));
    match f {
        SpecFrame::ResetStream { stream_id, error_code, final_size } => {
            theorem_serialize_matches_rfc(stream_id);
            theorem_serialize_matches_rfc(error_code);
            theorem_serialize_matches_rfc(final_size);
        },
        SpecFrame::StopSending { stream_id, error_code } => {
            theorem_serialize_matches_rfc(stream_id);
            theorem_serialize_matches_rfc(error_code);
        },
        SpecFrame::MaxStreamData { stream_id, max } => {
            theorem_serialize_matches_rfc(stream_id);
            theorem_serialize_matches_rfc(max);
        },
        SpecFrame::MaxData(v) => {
            theorem_serialize_matches_rfc(v);
        },
        SpecFrame::MaxStreams { max, .. } => {
            assert(crate::codes::MAX_STREAMS_LIMIT <= VARINT_MAX) by (compute_only);
            theorem_serialize_matches_rfc(max);
        },
        _ => {},
    }
}

/// Scan `kind`'s control frame is pending on entry `e` (`ctl_at_b`): 0 RESET_STREAM, 1 STOP_SENDING, else
/// MAX_STREAM_DATA.
pub(super) open spec fn ctl_owed(e: Entry, kind: int) -> bool {
    if kind == 0 {
        e.send matches Some(p) && p.pending_reset_spec() is Some
    } else if kind == 1 {
        e.recv matches Some(r) && r.pending_stop_spec() is Some
    } else {
        e.recv matches Some(r) && r.pending_credit_spec() is Some
    }
}

/// A sending part the STREAM poll serves surely: owed data, or new bytes the connection's credit lets go (`SendStream::dat_goes`).
pub(super) open spec fn part_due(p: SendStream, cs: SendCredit) -> bool {
    p.data_owed_spec() || p.dat_goes(cs.available_spec())
}

/// Whichever stream with new bytes is first in a pass is served: the connection's credit has a full piece, or some of it is left
/// and each of them has a place for a short one. (Below `FLOOR`, a stream without one that comes first ends the pass.)
pub(super) open spec fn new_goes(s: Streams) -> bool {
    let av = s.conn_send.available_spec();
    av >= crate::ranges::FLOOR || av > 0 && forall|i: int| 0 <= i < s.entries@.len() && ent_dat(#[trigger] s.entries@[i])
        ==> s.entries@[i].send->0.slot_free()
}

/// A pass round robin from `c`, at (`wr`, `cur`), has passed stream id `id`: from `c` up to `cur`, or, once wrapped,
/// from `c` on and below `cur`.
pub(super) open spec fn lap_passed(c: u64, wr: bool, cur: u64, id: u64) -> bool {
    if !wr {
        c <= id && id < cur
    } else {
        c <= id || id < cur
    }
}

/// A key of STREAM pending set `kind` (1 or 2) is an entry's id whose sending part has data to send.
proof fn lemma_lap_key(s: Streams, kind: int, k: u64) -> (i: int)
    requires
        s.wf(),
        kind == 1 || kind == 2,
        avl::has_key(s.entries.ix_set_of(kind), k),
    ensures
        0 <= i < s.entries@.len(),
        s.entries@[i].id == k,
        s.entries@[i].id <= VARINT_MAX,
        ent_due(s.entries@[i], kind),
        s.entries@[i].send matches Some(p) && !no_data(p.state()),
{
    reveal(wf_entries);
    let i = lemma_key_entry(s, kind, k);
    lemma_id_bound(s, i);
    s.entries.lemma_wf();
    let p = s.entries@[i].send->0;
    assert(ent_ok(s.entries@[i]));
    p.lemma_due_next();
    i
}

/// A key of pending set `kind` is an entry's id, the entry due in that set.
proof fn lemma_key_entry(s: Streams, kind: int, k: u64) -> (i: int)
    requires
        s.wf(),
        avl::has_key(s.entries.ix_set_of(kind), k),
    ensures
        0 <= i < s.entries@.len(),
        s.entries@[i].id == k,
        ent_due(s.entries@[i], kind),
{
    s.entries.lemma_ix();
    assert(ix_exact(s.entries@, s.entries.ix_set_of(kind), kind));
    let i = choose|i: int| 0 <= i < s.entries@.len() && (#[trigger] s.entries@[i]).id == k;
    i
}

/// A pending set with no key: no entry is due in it.
proof fn lemma_set_empty(s: Streams, kind: int)
    requires
        s.wf(),
        forall|x: u64| !(#[trigger] avl::has_key(s.entries.ix_set_of(kind), x)),
    ensures
        forall|i: int| 0 <= i < s.entries@.len() ==> !ent_due(#[trigger] s.entries@[i], kind),
{
    s.entries.lemma_ix();
    assert(ix_exact(s.entries@, s.entries.ix_set_of(kind), kind));
    assert forall|i: int| 0 <= i < s.entries@.len() implies !ent_due(#[trigger] s.entries@[i], kind) by {
        assert(!avl::has_key(s.entries.ix_set_of(kind), s.entries@[i].id));
    }
}

/// A pending RESET_STREAM is a frame `poll_frames` owes.
proof fn lemma_reset_due(s: Streams, id: u64)
    requires
        s.wf(),
        s.reset_pending(id) is Some,
    ensures
        s.tx_due(),
{
    let k = choose|k: int| 0 <= k < s.entries@.len() && (#[trigger] s.entries@[k]).id == id;
    assert(ent_ctl(s.entries@[k]));
}

/// A pending STOP_SENDING is a frame `poll_frames` owes.
proof fn lemma_stop_due(s: Streams, id: u64)
    requires
        s.wf(),
        s.stop_pending(id) is Some,
    ensures
        s.tx_due(),
{
    let k = choose|k: int| 0 <= k < s.entries@.len() && (#[trigger] s.entries@[k]).id == id;
    assert(ent_ctl(s.entries@[k]));
}

/// Nothing owed: no RESET_STREAM or STOP_SENDING pending either.
proof fn lemma_tx_clear(s: Streams)
    requires
        s.wf(),
        !s.tx_due(),
    ensures
        s.tx_clear(),
{
    assert forall|id: u64| #[trigger] s.reset_pending(id) is None by {
        if s.reset_pending(id) is Some {
            lemma_reset_due(s, id);
        }
    }
    assert forall|id: u64| #[trigger] s.stop_pending(id) is None by {
        if s.stop_pending(id) is Some {
            lemma_stop_due(s, id);
        }
    }
}

/// What `tx_clear` says of the entries and the credit.
pub(super) proof fn lemma_clear_of(s: Streams)
    requires
        s.tx_clear(),
    ensures
        s.conn_recv.pending_spec() is None,
        forall|bidi: bool| #[trigger] s.ids.pending_max_streams_spec(bidi) is None,
        forall|i: int| 0 <= i < s.entries@.len() ==> !ent_ctl(#[trigger] s.entries@[i]) && !ent_own(s.entries@[i]) && (ent_dat(s.entries@[i])
            ==> !new_goes(s)),
{
    assert forall|bidi: bool| #[trigger] s.ids.pending_max_streams_spec(bidi) is None by {
        assert(bidi == true || bidi == false);
    }
}

/// A table with no entry and no MAX_DATA or MAX_STREAMS pending owes nothing (`Streams::new`).
pub(super) proof fn lemma_clear_empty(s: Streams)
    requires
        s.wf(),
        s.entries@.len() == 0,
        s.conn_recv.pending_spec() is None,
        s.ids.pending_max_streams_spec(true) is None,
        s.ids.pending_max_streams_spec(false) is None,
    ensures
        s.tx_clear(),
{
    lemma_tx_clear(s);
}

impl Streams {
    /// ruling POLLC-R1: a frame `poll_frames` owes now: MAX_DATA, a MAX_STREAMS, an entry's RESET_STREAM,
    /// STOP_SENDING or MAX_STREAM_DATA (RFC 9000 §3.1, §3.5, §4.1, §4.6), owed STREAM data (a lost range or a lone FIN,
    /// §13.3), or new STREAM bytes within the stream's credit and the connection's (`new_goes`, §4.1).
    pub closed spec fn tx_due(&self) -> bool {
        ||| self.conn_recv.pending_spec() is Some
        ||| self.ids.pending_max_streams_spec(true) is Some
        ||| self.ids.pending_max_streams_spec(false) is Some
        ||| exists|i: int|
            0 <= i < self.entries@.len() && (ent_ctl(#[trigger] self.entries@[i]) || ent_own(self.entries@[i]) || (
            ent_dat(self.entries@[i]) && new_goes(*self)))
    }

    /// ruling POLLC-R1: nothing owed (`tx_due`); in particular no RESET_STREAM and no STOP_SENDING pending on any
    /// stream (ruling POLLC-R1's per-call half: the next transmit with room sends them).
    pub open spec fn tx_clear(&self) -> bool {
        &&& !self.tx_due()
        &&& forall|id: u64| #[trigger] self.reset_pending(id) is None
        &&& forall|id: u64| #[trigger] self.stop_pending(id) is None
    }
}

/// A part's per-call height terms within the round's constants.
proof fn lemma_part_room(p: SendStream)
    requires
        p.wf(),
    ensures
        crate::ranges::c_rs() * (p.ht() + 1) <= crate::ranges::c_rs() * 127,
        c_ss1() * (p.ht() + 1) + c_ss2() * crate::ranges::MAX_FLUSH <= c_ss1() * 127 + c_ss2() * crate::ranges::MAX_FLUSH,
{
    p.lemma_ht_le();
    assert(crate::ranges::c_rs() * (p.ht() + 1) <= crate::ranges::c_rs() * 127) by (nonlinear_arith)
        requires
            p.ht() <= 126,
    ;
    assert(c_ss1() * (p.ht() + 1) <= c_ss1() * 127) by (nonlinear_arith)
        requires
            p.ht() <= 126,
    ;
}

/// A round's budget is left: `b0` covered the fixed part and `c + 1` per byte of room, and the rounds so far spent at
/// most `c + 1` per byte taken.
proof fn lemma_rnd_room(b0: nat, u: nat, r0: nat, r: nat, c: nat)
    requires
        b0 >= c + (c + 1) * r0,
        b0 - u <= (c + 1) * (r0 - r),
        r <= r0,
    ensures
        u >= c + (c + 1) * r,
        u >= c + r,
{
    assert((c + 1) * r0 == (c + 1) * (r0 - r) + (c + 1) * r) by (nonlinear_arith)
        requires
            r <= r0,
    ;
    assert(r <= (c + 1) * r) by (nonlinear_arith);
}

/// A sending round spent at most `c` and its bytes, and took at least one byte.
proof fn lemma_rnd_step(b0: nat, u0: nat, u1: nat, r0: nat, r: nat, r1: nat, c: nat)
    requires
        b0 - u0 <= (c + 1) * (r0 - r),
        u0 - u1 <= c + (r - r1),
        r1 < r <= r0,
    ensures
        b0 - u1 <= (c + 1) * (r0 - r1),
{
    assert((c + 1) * (r0 - r1) == (c + 1) * (r0 - r) + (c + 1) * (r - r1)) by (nonlinear_arith)
        requires
            r1 < r <= r0,
    ;
    assert(c + (r - r1) <= (c + 1) * (r - r1)) by (nonlinear_arith)
        requires
            r1 < r,
    ;
}

/// `poll_stream` on the Budget API: each round is `c_poll_it()` and the bytes it copies, which its frame takes from the
/// room; the last round sends nothing.
#[verifier::spinoff_prover]
fn poll_stream_b(
    p: &mut SendStream,
    id: u64,
    cs: &mut SendCredit,
    room: &mut usize,
    out: &mut Vec<Frame>,
    Ghost(s0): Ghost<Streams>,
    Ghost(pre): Ghost<Seq<Frame>>,
    Ghost(budget): Ghost<nat>,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        old(p).wf(),
        old(cs).wf(),
        id <= VARINT_MAX,
        part_of(s0, id, *old(p)),
        match s0.tx_part(id) {
            Some(q) => !no_data(q.state()),
            None => false,
        },
        out_ok(s0, pre, budget, old(out)@, *old(room)),
        old(bud).n() >= c_poll_it() + (c_poll_it() + 1) * *old(room),
    ensures
        tx_polled(*old(p), *final(p), framed(frames_view(final(out)@.skip(old(out)@.len() as int)), Claim::End { id })),
        cuts_from(*old(p), *final(p), id, frames_view(final(out)@.skip(old(out)@.len() as int))),
        final(p).cap_spec() == old(p).cap_spec(),
        final(p).td_nodes() == old(p).td_nodes(),
        final(p).td_window() == old(p).td_window(),
        final(p).wf(),
        no_data(final(p).state()) ==> no_data(old(p).state()),
        final(cs).wf(),
        final(p).max_spec() == old(p).max_spec(),
        final(p).reset_spec() == old(p).reset_spec(),
        final(p).fin_written_spec() == old(p).fin_written_spec(),
        final(p).all_written() == old(p).all_written(),
        final(cs).max_spec() == old(cs).max_spec(),
        final(p).sent_end_spec() - old(p).sent_end_spec() == final(cs).used_spec() - old(cs).used_spec(),
        final(p).sent_end_spec() >= old(p).sent_end_spec(),
        final(p).held_spec() <= old(p).held_spec(),
        out_ok(s0, pre, budget, final(out)@, *final(room)),
        final(out)@.len() >= old(out)@.len(),
        final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
        streamed(final(out)@, old(out)@.len() as int, id, old(p).sent_end_spec(), final(p).sent_end_spec()),
        gained(old(p).flight_spec(), final(p).flight_spec(), frames_view(final(out)@.skip(old(out)@.len() as int)), id),
        *final(room) <= *old(room),
        old(bud).n() - final(bud).n() <= c_poll_it() + (c_poll_it() + 1) * (*old(room) - *final(room)),
        // ruling POLLC-R1: nothing sent, nothing changed; and owed data, or new bytes with `FLOOR` of connection
        // credit, goes out given a record slot and `POLL_MIN` bytes of room.
        final(out)@.len() == old(out)@.len() ==> *final(p) == *old(p) && *final(cs) == *old(cs) && *final(room)
            == *old(room),
        old(out)@.len() < crate::sent::MAX_REC_FRAMES && *old(room) >= POLL_MIN && part_due(*old(p), *old(cs))
            ==> final(out)@.len() > old(out)@.len(),
        sized() ==> final(bud).asked() <= old(bud).asked() + 432 * (final(out)@.len() - old(out)@.len()) + (*old(room) - *final(room)),
{
    hide(out_ok);
    proof {
        if sized() {
            lemma_sized();
        }
    }
    proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
    let ghost p0 = *p;
    let ghost c0 = *cs;
    let ghost o0 = out@;
    let ghost r0: nat = *room as nat;
    let ghost b0 = bud.n();
    let ghost cc: nat = c_poll_it();
    proof {
        assert(out@.subrange(0, o0.len() as int) =~= o0);
        assert(frames_view(o0.skip(o0.len() as int)) =~= Seq::<SpecFrame>::empty());
        lemma_gained_empty(p0.flight_spec(), id);
        lemma_cuts_none(p0, id);
        p0.lemma_due_next();
    }
    loop
        invariant_except_break
            b0 - bud.n() <= (cc + 1) * (r0 - *room),
        invariant
            out@.len() == o0.len() ==> *p == p0 && *cs == c0 && *room == r0,
            (p0.data_owed_spec() || p0.dat_due_spec()) ==> p0.next_off_spec() is Some && !no_data(p0.state()),
            p.cap_spec() == p0.cap_spec(),
            p.td_nodes() == p0.td_nodes(),
            p.td_window() == p0.td_window(),
            p.wf(),
            no_data(p.state()) ==> no_data(p0.state()),
            cs.wf(),
            id <= VARINT_MAX,
            match s0.tx_part(id) {
                Some(q) => !no_data(q.state()),
                None => false,
            },
            out_ok(s0, pre, budget, out@, *room),
            p.max_spec() == p0.max_spec(),
            p.reset_spec() == p0.reset_spec(),
            tx_polled(p0, *p, framed(frames_view(out@.skip(o0.len() as int)), Claim::End { id })),
            cuts_from(p0, *p, id, frames_view(out@.skip(o0.len() as int))),
            p.fin_written_spec() == p0.fin_written_spec(),
            p.all_written() == p0.all_written(),
            part_of(s0, id, *p),
            cs.max_spec() == c0.max_spec(),
            p.sent_end_spec() - p0.sent_end_spec() == cs.used_spec() - c0.used_spec(),
            p.sent_end_spec() >= p0.sent_end_spec(),
            p.held_spec() <= p0.held_spec(),
            out@.len() >= o0.len(),
            out@.subrange(0, o0.len() as int) == o0,
            streamed(out@, o0.len() as int, id, p0.sent_end_spec(), p.sent_end_spec()),
            gained(p0.flight_spec(), p.flight_spec(), frames_view(out@.skip(o0.len() as int)), id),
            *room <= r0,
            sized() ==> bud.asked() <= old(bud).asked() + 432 * (out@.len() - o0.len()) + (r0 - *room),
            cc == c_poll_it(),
            b0 == old(bud).n(),
            b0 >= cc + (cc + 1) * r0,
        ensures
            b0 - bud.n() <= cc + (cc + 1) * (r0 - *room),
            out@.len() == o0.len() ==> *p == p0 && *cs == c0 && *room == r0,
            !(out@.len() == o0.len() && o0.len() < crate::sent::MAX_REC_FRAMES && r0 >= POLL_MIN && part_due(p0, c0)),
        decreases *room,
    {
        let ghost u0 = bud.n();
        let ghost m0: nat = *room as nat;
        proof {
            lemma_rnd_room(b0, u0, r0, m0, cc);
            lemma_part_room(*p);
        }
        // `next_off` Some does not mean `poll_data` sends: loop on what `poll_data` returns.
        let off = match p.next_off_b(Tracked(bud)) {
            Some(o) => o,
            None => break,
        };
        proof {
            p.lemma_wf();
        }
        let hdr: usize = 1 + varint_len(id) + if off > 0 {
            varint_len(off)
        } else {
            0
        };
        if *room < hdr + 1 {
            break;
        }
        let best = best_fit(*room, hdr, p.want_b(Tracked(bud)));
        let ghost ps = p.sent_end_spec();
        let ghost ob = out@;
        let ghost pf = p.flight_spec();
        let ghost pm = *p;
        if !poll_chunk_b(p, id, off, hdr, best, cs, room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud)) {
            break;
        }
        proof {
            lemma_rnd_step(b0, u0, bud.n(), r0, m0, *room as nat, cc);
            lemma_framed_push(frames_view(ob.skip(o0.len() as int)), out@.last()@, Claim::End { id });
            lemma_streamed_push(ob, o0, id, p0.sent_end_spec(), ps, p.sent_end_spec(), out@.last());
            assert(ob.push(out@.last()) =~= out@);
            assert(frames_view(out@.skip(o0.len() as int)) =~= frames_view(ob.skip(o0.len() as int)) + seq![
                out@.last()@,
            ]);
            lemma_cuts_add(p0, pm, *p, id, frames_view(ob.skip(o0.len() as int)), seq![out@.last()@]);
            lemma_gained_trans(p0.flight_spec(), pf, p.flight_spec(), frames_view(ob.skip(o0.len() as int)), seq![
                out@.last()@,
            ], id);
        }
    }
}

/// `poll_chunk` on the Budget API: `poll_data_b`'s worker at height at most 126, and the bytes it copies, which the
/// frame takes from the room.
#[verifier::spinoff_prover]
fn poll_chunk_b(
    p: &mut SendStream,
    id: u64,
    off: u64,
    hdr: usize,
    best: u64,
    cs: &mut SendCredit,
    room: &mut usize,
    out: &mut Vec<Frame>,
    Ghost(s0): Ghost<Streams>,
    Ghost(pre): Ghost<Seq<Frame>>,
    Ghost(budget): Ghost<nat>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (sent: bool)
    requires
        old(p).wf(),
        old(cs).wf(),
        id <= VARINT_MAX,
        part_of(s0, id, *old(p)),
        match s0.tx_part(id) {
            Some(q) => !no_data(q.state()),
            None => false,
        },
        out_ok(s0, pre, budget, old(out)@, *old(room)),
        old(p).next_off_spec() == Some(off),
        hdr == 1 + rfc_varint_min_len(id) + if off > 0 {
            rfc_varint_min_len(off)
        } else {
            0
        },
        best <= VARINT_MAX,
        hdr + rfc_varint_min_len(best) + best <= *old(room),
        old(bud).n() >= c_ss1() * 127 + c_ss2() * crate::ranges::MAX_FLUSH + best,
    ensures
        no_data(final(p).state()) ==> no_data(old(p).state()),
        tx_polled(*old(p), *final(p), sent && says(final(out)@.last()@, Claim::End { id })),
        sent ==> cuts_from(*old(p), *final(p), id, seq![final(out)@.last()@]),
        final(p).cap_spec() == old(p).cap_spec(),
        final(p).td_nodes() == old(p).td_nodes(),
        final(p).td_window() == old(p).td_window(),
        final(p).wf(),
        final(cs).wf(),
        final(p).max_spec() == old(p).max_spec(),
        final(p).reset_spec() == old(p).reset_spec(),
        final(p).fin_written_spec() == old(p).fin_written_spec(),
        final(p).all_written() == old(p).all_written(),
        final(cs).max_spec() == old(cs).max_spec(),
        final(p).sent_end_spec() - old(p).sent_end_spec() == final(cs).used_spec() - old(cs).used_spec(),
        final(p).sent_end_spec() >= old(p).sent_end_spec(),
        final(p).held_spec() <= old(p).held_spec(),
        out_ok(s0, pre, budget, final(out)@, *final(room)),
        !sent ==> final(out)@ == old(out)@ && *final(p) == *old(p) && *final(cs) == *old(cs),
        // ruling POLLC-R1: owed data, or new bytes with `FLOOR` of connection credit, goes out given a record slot
        // and room for `2 · FLOOR` bytes or all it wants.
        old(out)@.len() < crate::sent::MAX_REC_FRAMES && (best >= 2 * crate::ranges::FLOOR || best >= old(p).want_spec()) && (
        old(p).data_owed_spec() || old(p).dat_goes(old(cs).available_spec())) ==> sent,
        sent ==> *final(room) < *old(room) && final(out)@.len() == old(out)@.len() + 1 && final(out)@.drop_last()
            == old(out)@ && (final(out)@.last()@ matches SpecFrame::Stream { stream_id, offset, data, .. }
            && stream_id == id && offset + data.len() <= final(p).sent_end_spec() && (final(p).sent_end_spec()
            == old(p).sent_end_spec() || offset + data.len() == final(p).sent_end_spec())),
        sent ==> gained(old(p).flight_spec(), final(p).flight_spec(), seq![final(out)@.last()@], id),
        !sent ==> *final(room) == *old(room),
        old(bud).n() - final(bud).n() <= c_ss1() * 127 + c_ss2() * crate::ranges::MAX_FLUSH + (*old(room)
            - *final(room)),
        sized() ==> final(bud).asked() <= old(bud).asked() + (if sent { 432 + (*old(room) - *final(room)) } else { 0 }),
{
    hide(out_ok);
    proof {
        if sized() {
            lemma_sized();
        }
    }
    proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
    proof {
        cs.lemma_wf();
        lemma_part_room(*p);
    }
    // D19: the packet's frame cap (`out_ok`).
    if out.len() >= crate::sent::MAX_REC_FRAMES {
        return false;
    }
    let ghost p0 = *p;
    match p.poll_data_b(best, cs.available(), Tracked(bud)) {
        None => false,
        Some(c) => {
            let ghost cv = c@;
            proof {
                p.lemma_wf();
                lemma_stream_frame_len(id, cv.off, cv.data, cv.fin);
                lemma_vlen_mono(cv.data.len() as u64, best);
            }
            //= https://www.rfc-editor.org/rfc/rfc9000#section-19.9
            //# The sum of
            //# the final sizes on all streams -- including streams in terminal
            //# states -- MUST NOT exceed the value advertised by a receiver.
            cs.consume(c.new_bytes);
            let n = c.data.len();
            let len = hdr + varint_len(n as u64) + n;
            let f = Frame::Stream { stream_id: id, offset: c.off, data: c.data, fin: c.fin };
            proof {
                assert(f@ == SpecFrame::Stream { stream_id: id, offset: cv.off, data: cv.data, fin: cv.fin });
                lemma_out_push(s0, pre, budget, out@, *room, f, (*room - len) as usize);
            }
            *room = *room - len;
            let ghost ob = out@;
            proof { Budget::ask(bud, frame_push()); }
            out.push(f);
            proof {
                assert(out@.drop_last() =~= ob);
                p0.lemma_wf();
                lemma_says_end(id, cv.off, cv.data, cv.fin);
                lemma_gained_one(p0.flight_spec(), p.flight_spec(), out@.last()@, id);
                lemma_cuts_one(p0, *p, id, cv, out@.last()@);
                assert(p0.ended_spec() || cv.fin ==> p.ended_spec());
            }
            true
        },
    }
}

/// Three passes that sent nothing with room for it (`sa` after the second, `sf` after the third): each left the state as it
/// found it, and found nothing owed.
#[verifier::spinoff_prover]
proof fn lemma_none_due(s0: Streams, sa: Streams, sf: Streams)
    requires
        s0.wf(),
        sa.wf(),
        s0.conn_recv.pending_spec() is None,
        s0.ids.pending_max_streams_spec(true) is None,
        s0.ids.pending_max_streams_spec(false) is None,
        forall|x: u64| !(#[trigger] avl::has_key(s0.entries.ix_set_of(0), x)),
        forall|x: u64| !(#[trigger] avl::has_key(s0.entries.ix_set_of(1), x)),
        new_goes(sa) ==> forall|x: u64| !(#[trigger] avl::has_key(sa.entries.ix_set_of(2), x)),
        sa.entries@ == s0.entries@ && sa.conn_send == s0.conn_send,
        sf.entries@ == s0.entries@ && sf.conn_send == s0.conn_send && sf.ids == s0.ids && sf.conn_recv == s0.conn_recv,
    ensures
        !sf.tx_due(),
{
    lemma_set_empty(s0, 0);
    lemma_set_empty(s0, 1);
    if new_goes(s0) {
        lemma_set_empty(sa, 2);
    }
}

/// `poll_frames_b`'s contract, from what its three passes did (`sf`): only the cursor moves after them.
proof fn lemma_poll_end(s0: Streams, sf: Streams, s1: Streams, budget: usize, pre: Seq<Frame>, out: Seq<Frame>)
    requires
        kept(s0, sf),
        Streams::poll_frames_ensures(s0, sf, budget, pre, out),
        hist_sent(s0, sf, ISet::empty(), None, frame_set(frames_view(out.skip(pre.len() as int)))),
        forall|j: u64| #[trigger] sf.rx_spec(j).taken == s0.rx_spec(j).taken,
        forall|j: u64| #[trigger] sf.rx_spec(j).stop_ev == s0.rx_spec(j).stop_ev,
        s1 == (Streams { cursor: s1.cursor, ..sf }),
        pre.len() < crate::sent::MAX_REC_FRAMES && budget >= POLL_MIN && out.len() == pre.len() ==> !sf.tx_due(),
    ensures
        inits_kept(s0, s1),
        Streams::poll_frames_ensures(s0, s1, budget, pre, out),
        peer_step(s0, s1, Seq::<SpecStreamEvent>::empty()),
        hist_sent(s0, s1, ISet::empty(), None, frame_set(frames_view(out.skip(pre.len() as int)))),
        pre.len() < crate::sent::MAX_REC_FRAMES && budget >= POLL_MIN && out.len() == pre.len() ==> s1.tx_clear(),
{
    lemma_cursor_post(s0, sf, s1, budget, pre, out);
    assert(s1.tx_due() == sf.tx_due());
    if pre.len() < crate::sent::MAX_REC_FRAMES && budget >= POLL_MIN && out.len() == pre.len() {
        lemma_tx_clear(s1);
    }
    lemma_peer_step_same_rx(s0, s1);
    lemma_sent_quiet(s0, sf, s1, ISet::empty(), None, frame_set(frames_view(out.skip(pre.len() as int))));
}

impl Streams {
    /// `poll_frames` on the Budget API (ruling POLLC-R1). MAX_DATA and the MAX_STREAMS first, then three passes
    /// round robin by stream id from the cursor, each picking from one of the map's pending sets in O(log n) (quinn's
    /// `StreamsState::pending`, quiche's `flushable` / `reset` / `stopped` / `almost_full` sets): the control frames,
    /// the owed STREAM data, then the new STREAM bytes. A call costs `c_poll(budget)`, and when it returns nothing with
    /// a record slot and `POLL_MIN` bytes of room, nothing is owed (`tx_due`). The cursor moves past the last stream
    /// that sent STREAM data.
    #[verifier::spinoff_prover]
    pub fn poll_frames_b(&mut self, budget: usize, out: &mut Vec<Frame>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(out)@.len() <= crate::sent::MAX_REC_FRAMES,
            old(self).wf(),
            !old(self).failed_spec(),
            old(bud).n() >= c_poll(budget as nat),
        ensures
            // QS-4b (QS4-R3): the advertised stream windows unchanged.
            inits_kept(*old(self), *final(self)),
            // §4.1, §4.6: the credit record stands.
            grants_kept(*old(self), *final(self)),
            Self::poll_frames_ensures(*old(self), *final(self), budget, old(out)@, final(out)@),
            // QS-4: no receive history changes and nothing pushed (a MAX_STREAMS commit may raise the peer limits).
            peer_step(*old(self), *final(self), Seq::<SpecStreamEvent>::empty()),
            hist_sent(*old(self), *final(self), ISet::empty(), None, frame_set(frames_view(final(out)@.skip(old(out)@.len() as int)))),
            old(bud).n() - final(bud).n() <= c_poll(budget as nat),
            // ruling POLLC-R1: nothing returned with a record slot and `POLL_MIN` bytes of room: nothing is owed.
            old(out)@.len() < crate::sent::MAX_REC_FRAMES && budget >= POLL_MIN && final(out)@.len() == old(out)@.len()
                ==> final(self).tx_clear(),
            sized() ==> final(bud).asked() <= old(bud).asked() + 1824 + budget + 736 * (final(out)@.len() - old(out)@.len()),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let ghost pre = out@;
        let ghost b = budget as nat;
        let mut room = budget;
        proof {
            lemma_out_init(s0, pre, b, room);
            lemma_credit_tx_none(s0, pre.len() as int, pre);
            lemma_poll_costs();
        }
        let c = self.cursor;
        self.poll_ctrl_b(c, &mut room, out, Ghost(s0), Ghost(pre), Ghost(b), Tracked(bud));
        let ghost sm = *self;
        let ghost om = out@;
        let ghost rm: nat = room as nat;
        proof {
            lemma_flights_same(s0, sm);
            assert(pre.len() <= om.len() && om.subrange(0, pre.len() as int) == pre);
            lemma_no_piece(om, pre.len() as int);
            lemma_tx_gained_same(s0, sm, frames_view(om.skip(pre.len() as int)));
            reveal(out_ok);
            assert(rm <= b);
            assert((c_poll_it() + 1) * rm <= (c_poll_it() + 1) * b) by (nonlinear_arith)
                requires
                    rm <= b,
            ;
            assert forall|j: int| 0 <= j < sm.entries@.len() && !(false && lap_passed(c, false, c, (
            #[trigger] sm.entries@[j]).id)) implies sstate(sm.entries@[j]) == sstate(s0.entries@[j]) by {}
        }
        let a = self.poll_lap_b(1, c, (false, false, c), &mut room, out, Ghost(s0), Ghost(pre), Ghost(b), Tracked(bud));
        let ghost sa = *self;
        let ghost oa = out@;
        let ghost ra: nat = room as nat;
        proof {
            assert((c_poll_it() + 1) * (rm - ra) <= (c_poll_it() + 1) * rm && (c_poll_it() + 1) * ra + (c_poll_it()
                + 1) * (rm - ra) == (c_poll_it() + 1) * rm) by (nonlinear_arith)
                requires
                    ra <= rm,
            ;
        }
        let bb = self.poll_lap_b(2, c, a, &mut room, out, Ghost(s0), Ghost(pre), Ghost(b), Tracked(bud));
        proof {
            assert((c_poll_it() + 1) * (ra - room) <= (c_poll_it() + 1) * ra) by (nonlinear_arith)
                requires
                    room <= ra,
            ;
            lemma_poll_joined(s0, sm, sa, *self, pre, om, oa, out@);
            lemma_poll_post(s0, *self, pre, b, out@, room);
            assert(pre.len() < crate::sent::MAX_REC_FRAMES && budget >= POLL_MIN && out@.len() == pre.len() ==> !self.tx_due()) by {
                if pre.len() < crate::sent::MAX_REC_FRAMES && budget >= POLL_MIN && out@.len() == pre.len() {
                    assert(sm == s0);
                    lemma_none_due(s0, sa, *self);
                }
            }
        }
        let ghost sf = *self;
        self.cursor = if bb.0 {
            bb.2
        } else if a.0 {
            a.2
        } else {
            c
        };
        proof {
            lemma_poll_end(s0, sf, *self, budget, pre, out@);
        }
    }

    /// ruling POLLC-R1: the connection's control frames (MAX_DATA, the two MAX_STREAMS), then the entries' (split from
    /// `poll_frames_b` for the rlimit). Nothing sent with a record slot and `CTL_MIN` bytes of room: none is owed.
    pub(super) fn poll_ctrl_b(
        &mut self,
        c: u64,
        room: &mut usize,
        out: &mut Vec<Frame>,
        Ghost(s0): Ghost<Streams>,
        Ghost(pre): Ghost<Seq<Frame>>,
        Ghost(budget): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            credit_tx(s0, *old(self), pre.len() as int, old(out)@),
            no_piece(old(out)@, pre.len() as int),
            old(bud).n() >= c_pctl(),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            credit_tx(s0, *final(self), pre.len() as int, final(out)@),
            no_piece(final(out)@, pre.len() as int),
            old(bud).n() - final(bud).n() <= c_pctl(),
            final(out)@.len() >= old(out)@.len(),
            final(out)@.len() == old(out)@.len() ==> *final(self) == *old(self) && *final(room) == *old(room),
            final(out)@.len() == old(out)@.len() && old(out)@.len() < crate::sent::MAX_REC_FRAMES && *old(room) >= CTL_MIN
                ==> old(self).conn_recv.pending_spec() is None && old(self).ids.pending_max_streams_spec(true) is None
                && old(self).ids.pending_max_streams_spec(false) is None && forall|x: u64|
                !(#[trigger] avl::has_key(old(self).entries.ix_set_of(0), x)),
            sized() ==> final(bud).asked() <= old(bud).asked() + 1440 + 736 * (final(out)@.len() - old(out)@.len()),
    {
        proof {
            if sized() {
                lemma_sized();
            }
        }
        tick(Tracked(bud), 1);
        self.poll_max_data(room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
        tick(Tracked(bud), 1);
        self.poll_max_streams(true, room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
        tick(Tracked(bud), 1);
        self.poll_max_streams(false, room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
        self.poll_ctls_b(c, room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
    }

    /// ruling POLLC-R1: the control frames of the entries in the `ctl` set, round robin from stream id `c`: each round
    /// takes the least id at least the cursor (else the least), sends what of its RESET_STREAM, STOP_SENDING and
    /// MAX_STREAM_DATA fits and moves past it; a round that sends nothing ends the pass.
    pub(super) fn poll_ctls_b(
        &mut self,
        c: u64,
        room: &mut usize,
        out: &mut Vec<Frame>,
        Ghost(s0): Ghost<Streams>,
        Ghost(pre): Ghost<Seq<Frame>>,
        Ghost(budget): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            credit_tx(s0, *old(self), pre.len() as int, old(out)@),
            no_piece(old(out)@, pre.len() as int),
            old(bud).n() >= n_rounds() * c_cround(),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            credit_tx(s0, *final(self), pre.len() as int, final(out)@),
            no_piece(final(out)@, pre.len() as int),
            old(bud).n() - final(bud).n() <= n_rounds() * c_cround(),
            final(out)@.len() >= old(out)@.len(),
            final(out)@.len() == old(out)@.len() ==> *final(self) == *old(self) && *final(room) == *old(room),
            final(out)@.len() == old(out)@.len() && old(out)@.len() < crate::sent::MAX_REC_FRAMES && *old(room) >= CTL_MIN
                ==> forall|x: u64| !(#[trigger] avl::has_key(old(self).entries.ix_set_of(0), x)),
            sized() ==> final(bud).asked() <= old(bud).asked() + 192 + 736 * (final(out)@.len() - old(out)@.len()),
    {
        let ghost sa = *self;
        let ghost o0 = out@;
        let ghost r0 = *room;
        let ghost b0 = bud.n();
        let ghost mut n: nat = 0;
        let mut cur = c;
        loop
            invariant_except_break
                b0 - bud.n() <= n * c_cround(),
                sized() ==> bud.asked() <= old(bud).asked() + 736 * (out@.len() - o0.len()),
            invariant
                kept(s0, *self),
                sends_same(s0, *self),
                out_ok(s0, pre, budget, out@, *room),
                out_tx(*self, pre.len() as int, out@),
                credit_tx(s0, *self, pre.len() as int, out@),
                no_piece(out@, pre.len() as int),
                o0 == old(out)@,
                sa == *old(self),
                r0 == *old(room),
                b0 == old(bud).n(),
                b0 >= n_rounds() * c_cround(),
                o0.len() + n <= out@.len(),
                out@.len() == o0.len() ==> *self == sa && *room == r0 && cur == c,
            ensures
                kept(s0, *self),
                sends_same(s0, *self),
                out_ok(s0, pre, budget, out@, *room),
                out_tx(*self, pre.len() as int, out@),
                credit_tx(s0, *self, pre.len() as int, out@),
                no_piece(out@, pre.len() as int),
                b0 - bud.n() <= n_rounds() * c_cround(),
                sized() ==> bud.asked() <= old(bud).asked() + 192 + 736 * (out@.len() - o0.len()),
                out@.len() >= o0.len(),
                out@.len() == o0.len() ==> *self == sa && *room == r0,
                out@.len() == o0.len() && o0.len() < crate::sent::MAX_REC_FRAMES && r0 >= CTL_MIN ==> forall|x: u64|
                    !(#[trigger] avl::has_key(sa.entries.ix_set_of(0), x)),
            decreases crate::sent::MAX_REC_FRAMES - out@.len(),
        {
            proof {
                reveal(out_ok);
                lemma_round(b0, bud.n(), n, out@.len() as nat, o0.len() as nat, c_cround(), 0);
                lemma_entries_bound(*self);
            }
            if out.len() >= crate::sent::MAX_REC_FRAMES || *room < CTL_MIN {
                break;
            }
            // The round's spending, within `c_cround` (so a break here stays within `n_rounds` rounds).
            let ghost bt = bud.n();
            tick(Tracked(bud), 1);
            let k = match self.entries.em_ge_b(0, cur, Tracked(bud)) {
                Some(k) => k,
                None => match self.entries.em_ge_b(0, 0, Tracked(bud)) {
                    Some(k) => k,
                    None => {
                        proof {
                            if out@.len() == o0.len() {
                                assert forall|x: u64| !(#[trigger] avl::has_key(sa.entries.ix_set_of(0), x)) by {
                                    if avl::has_key(sa.entries.ix_set_of(0), x) {
                                        assert(x < 0);
                                    }
                                }
                            }
                            assert(bt - bud.n() <= c_cround());
                        }
                        break;
                    },
                },
            };
            let ghost mut i: int = 0;
            proof {
                i = lemma_key_entry(*self, 0, k);
                lemma_id_bound(*self, i);
            }
            let o1 = out.len();
            let ghost sb = *self;
            let ghost rb = *room;
            self.ctl_round_b(k, Ghost(i as usize), room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
            if out.len() == o1 {
                proof {
                    // The entry owes one of the three (`ent_ctl`), and each sends when owed.
                    assert(ent_ctl(sb.entries@[i]));
                    assert(bt - bud.n() <= c_cround());
                }
                break;
            }
            cur = k + 1;
            proof {
                n = n + 1;
            }
        }
    }

    /// ruling POLLC-R1: one STREAM pass over pending set `kind` (1: owed data, 2: new bytes), round robin from stream
    /// id `c`: each round takes the least id at least the cursor, wrapping once to the start, skipping none, and
    /// serves it (`poll_stream_at_b`); a round that sends nothing, or reaches a stream the pass `a` (any, wrapped,
    /// cursor) already served, ends it. Each stream is served at most once per call. Returns its own (any, wrapped,
    /// cursor).
    pub(super) fn poll_lap_b(
        &mut self,
        kind: u8,
        c: u64,
        a: (bool, bool, u64),
        room: &mut usize,
        out: &mut Vec<Frame>,
        Ghost(s0): Ghost<Streams>,
        Ghost(pre): Ghost<Seq<Frame>>,
        Ghost(budget): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (r: (bool, bool, u64))
        requires
            kind == 1 || kind == 2,
            kept(s0, *old(self)),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            credit_tx(s0, *old(self), pre.len() as int, old(out)@),
            forall|j: int|
                0 <= j < old(self).entries@.len() && !(a.0 && lap_passed(c, a.1, a.2, (
                #[trigger] old(self).entries@[j]).id)) ==> sstate(old(self).entries@[j]) == sstate(s0.entries@[j]),
            old(bud).n() >= n_rounds() * c_sround() + (c_poll_it() + 1) * *old(room),
        ensures
            kept(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            credit_tx(s0, *final(self), pre.len() as int, final(out)@),
            tx_gained(*old(self), *final(self), frames_view(final(out)@.skip(old(out)@.len() as int))),
            final(out)@.len() >= old(out)@.len(),
            final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
            *final(room) <= *old(room),
            old(bud).n() - final(bud).n() <= n_rounds() * c_sround() + (c_poll_it() + 1) * (*old(room) - *final(room)),
            forall|j: int|
                0 <= j < final(self).entries@.len() && !(a.0 && lap_passed(c, a.1, a.2, (
                #[trigger] final(self).entries@[j]).id)) && !(r.0 && lap_passed(c, r.1, r.2, final(self).entries@[j].id))
                    ==> sstate(final(self).entries@[j]) == sstate(s0.entries@[j]),
            final(self).ids == old(self).ids,
            final(self).conn_recv == old(self).conn_recv,
            r.0 == (final(out)@.len() > old(out)@.len()),
            final(out)@.len() == old(out)@.len() ==> final(self).entries@ == old(self).entries@ && final(self).conn_send
                == old(self).conn_send && *final(room) == *old(room),
            final(out)@.len() == old(out)@.len() && old(out)@.len() < crate::sent::MAX_REC_FRAMES && *old(room) >= POLL_MIN
                && !a.0 && (kind == 1 || new_goes(*old(self))) ==> forall|x: u64|
                !(#[trigger] avl::has_key(old(self).entries.ix_set_of(kind as int), x)),
            sized() ==> final(bud).asked() <= old(bud).asked() + 192 + 624 * (final(out)@.len() - old(out)@.len()) + (*old(room) - *final(room)),
    {
        hide(out_ok);
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost sa = *self;
        let ghost o0 = out@;
        let ghost r0: nat = *room as nat;
        let ghost b0 = bud.n();
        let ghost w0: nat = (c_poll_it() + 1) * r0;
        let ghost mut n: nat = 0;
        proof {
            assert(frames_view(o0.skip(o0.len() as int)) =~= Seq::<SpecFrame>::empty());
            lemma_frame_pieces_none(Seq::<SpecFrame>::empty());
            lemma_tx_gained_same(sa, sa, Seq::<SpecFrame>::empty());
            assert(o0.subrange(0, o0.len() as int) =~= o0);
        }
        let mut wr = false;
        let mut cur = c;
        let mut any = false;
        loop
            invariant_except_break
                b0 - bud.n() <= n * c_sround() + (w0 - (c_poll_it() + 1) * *room),
                out@.len() == o0.len() ==> !wr && cur == c && *self == sa,
                sized() ==> bud.asked() <= old(bud).asked() + 624 * (out@.len() - o0.len()) + (r0 - *room),
            invariant
                kind == 1 || kind == 2,
                kept(s0, *self),
                out_ok(s0, pre, budget, out@, *room),
                out_tx(*self, pre.len() as int, out@),
                credit_tx(s0, *self, pre.len() as int, out@),
                tx_gained(sa, *self, frames_view(out@.skip(o0.len() as int))),
                out@.len() >= o0.len(),
                out@.subrange(0, o0.len() as int) == o0,
                *room <= r0,
                o0 == old(out)@,
                sa == *old(self),
                r0 == *old(room),
                b0 == old(bud).n(),
                w0 == (c_poll_it() + 1) * r0,
                b0 >= n_rounds() * c_sround() + w0,
                o0.len() + n <= out@.len(),
                !wr ==> c <= cur,
                forall|j: int|
                    0 <= j < self.entries@.len() && !(a.0 && lap_passed(c, a.1, a.2, (#[trigger] self.entries@[j]).id))
                        && !(any && lap_passed(c, wr, cur, self.entries@[j].id)) ==> sstate(self.entries@[j]) == sstate(
                        s0.entries@[j]),
                self.ids == sa.ids,
                self.conn_recv == sa.conn_recv,
                any == (out@.len() > o0.len()),
                out@.len() == o0.len() ==> self.entries@ == sa.entries@ && self.conn_send == sa.conn_send && *room == r0,
            ensures
                kept(s0, *self),
                out_ok(s0, pre, budget, out@, *room),
                out_tx(*self, pre.len() as int, out@),
                credit_tx(s0, *self, pre.len() as int, out@),
                tx_gained(sa, *self, frames_view(out@.skip(o0.len() as int))),
                out@.len() >= o0.len(),
                out@.subrange(0, o0.len() as int) == o0,
                *room <= r0,
                b0 - bud.n() <= n_rounds() * c_sround() + (w0 - (c_poll_it() + 1) * *room),
                sized() ==> bud.asked() <= old(bud).asked() + 192 + 624 * (out@.len() - o0.len()) + (r0 - *room),
                forall|j: int|
                    0 <= j < self.entries@.len() && !(a.0 && lap_passed(c, a.1, a.2, (#[trigger] self.entries@[j]).id))
                        && !(any && lap_passed(c, wr, cur, self.entries@[j].id)) ==> sstate(self.entries@[j]) == sstate(
                        s0.entries@[j]),
                self.ids == sa.ids,
                self.conn_recv == sa.conn_recv,
                any == (out@.len() > o0.len()),
                out@.len() == o0.len() ==> self.entries@ == sa.entries@ && self.conn_send == sa.conn_send && *room == r0,
                out@.len() == o0.len() && o0.len() < crate::sent::MAX_REC_FRAMES && r0 >= POLL_MIN && !a.0 && (kind == 1
                    || new_goes(sa)) ==> forall|x: u64|
                    !(#[trigger] avl::has_key(sa.entries.ix_set_of(kind as int), x)),
            decreases crate::sent::MAX_REC_FRAMES - out@.len(),
        {
            proof {
                reveal(out_ok);
                assert((c_poll_it() + 1) * *room <= w0) by (nonlinear_arith)
                    requires
                        *room <= r0,
                        w0 == (c_poll_it() + 1) * r0,
                ;
                lemma_round(b0, bud.n(), n, out@.len() as nat, o0.len() as nat, c_sround(), w0);
                lemma_entries_bound(*self);
            }
            if out.len() >= crate::sent::MAX_REC_FRAMES || *room < POLL_MIN {
                break;
            }
            // The round's spending, within `c_sround` and its bytes (so a break here stays within `n_rounds` rounds).
            let ghost bt = bud.n();
            let ghost rt = *room;
            tick(Tracked(bud), 1);
            let mut pick: Option<u64> = None;
            if !wr {
                pick = self.entries.em_ge_b(kind, cur, Tracked(bud));
                if pick.is_none() {
                    wr = true;
                    cur = 0;
                }
            }
            if pick.is_none() {
                match self.entries.em_ge_b(kind, cur, Tracked(bud)) {
                    Some(k) => if k < c {
                        pick = Some(k);
                    },
                    None => {},
                }
            }
            let k = match pick {
                Some(k) => k,
                None => {
                    proof {
                        if out@.len() == o0.len() {
                            assert forall|x: u64| !(#[trigger] avl::has_key(sa.entries.ix_set_of(kind as int), x)) by {
                                if avl::has_key(sa.entries.ix_set_of(kind as int), x) {
                                    assert(x < c);
                                }
                            }
                        }
                        assert(bt - bud.n() <= c_sround());
                    }
                    break;
                },
            };
            if a.0 && (if !a.1 {
                c <= k && k < a.2
            } else {
                c <= k || k < a.2
            }) {
                proof {
                    assert(bt - bud.n() <= c_sround());
                }
                break;
            }
            let ghost mut i: int = 0;
            proof {
                i = lemma_lap_key(*self, kind as int, k);
                assert(!lap_passed(c, wr, cur, k));
            }
            let o1 = out.len();
            let ghost sb = *self;
            let ghost ob = out@;
            let ghost m0: nat = *room as nat;
            proof {
                assert((c_poll_it() + 1) * m0 <= w0) by (nonlinear_arith)
                    requires
                        m0 <= r0,
                        w0 == (c_poll_it() + 1) * r0,
                ;
            }
            self.poll_stream_at_b(k, Ghost(i as usize), room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
            proof {
                lemma_skip_split(o0, ob, out@);
                lemma_tx_gained_trans(sa, sb, *self, frames_view(ob.skip(o0.len() as int)), frames_view(
                    out@.skip(ob.len() as int),
                ));
                assert((c_poll_it() + 1) * m0 - (c_poll_it() + 1) * *room == (c_poll_it() + 1) * (m0 - *room))
                    by (nonlinear_arith)
                    requires
                        *room <= m0,
                ;
            }
            if out.len() == o1 {
                proof {
                    // The entry is due in the set, so it sends (`poll_stream_at_b`).
                    assert(ent_due(sb.entries@[i], kind as int));
                    assert(*room == rt);
                    assert(bt - bud.n() <= c_sround());
                }
                break;
            }
            any = true;
            cur = k + 1;
            proof {
                assert(m0 == rt);
                assert(bt - bud.n() <= c_sround() + (c_poll_it() + 1) * (m0 - *room));
                n = n + 1;
            }
        }
        proof {
            assert((c_poll_it() + 1) * r0 - (c_poll_it() + 1) * *room == (c_poll_it() + 1) * (r0 - *room))
                by (nonlinear_arith)
                requires
                    *room <= r0,
            ;
        }
        (any, wr, cur)
    }

    /// Entry `i`'s (stream `k`'s) control frame of scan `kind`, if pending and it fits, and its commit: the entry's
    /// read and the commit's two swaps.
    /// Entry `i`'s (stream `k`'s) three control steps (`ctl_at_b`): RESET_STREAM, STOP_SENDING, MAX_STREAM_DATA.
    pub(super) fn ctl_round_b(
        &mut self,
        k: u64,
        Ghost(i): Ghost<usize>,
        room: &mut usize,
        out: &mut Vec<Frame>,
        Ghost(s0): Ghost<Streams>,
        Ghost(pre): Ghost<Seq<Frame>>,
        Ghost(budget): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            credit_tx(s0, *old(self), pre.len() as int, old(out)@),
            no_piece(old(out)@, pre.len() as int),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            old(bud).n() >= 9 * c_swap(),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            credit_tx(s0, *final(self), pre.len() as int, final(out)@),
            no_piece(final(out)@, pre.len() as int),
            old(bud).n() - final(bud).n() <= 9 * c_swap(),
            final(out)@.len() >= old(out)@.len(),
            final(out)@.len() == old(out)@.len() ==> *final(self) == *old(self) && *final(room) == *old(room),
            old(out)@.len() < crate::sent::MAX_REC_FRAMES && *old(room) >= CTL_MIN && ent_ctl(old(self).entries@[i as int])
                ==> final(out)@.len() > old(out)@.len(),
            sized() ==> final(bud).asked() <= old(bud).asked() + 192 + 544 * (final(out)@.len() - old(out)@.len()),
    {
        let ghost e = self.entries@[i as int];
        self.ctl_at_b(0, k, Ghost(i), room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
        self.ctl_at_b(1, k, Ghost(i), room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
        self.ctl_at_b(2, k, Ghost(i), room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
        proof {
            assert(ent_ctl(e) ==> ctl_owed(e, 0) || ctl_owed(e, 1) || ctl_owed(e, 2));
        }
    }

    pub(super) fn ctl_at_b(
        &mut self,
        kind: u8,
        k: u64,
        Ghost(i): Ghost<usize>,
        room: &mut usize,
        out: &mut Vec<Frame>,
        Ghost(s0): Ghost<Streams>,
        Ghost(pre): Ghost<Seq<Frame>>,
        Ghost(budget): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            credit_tx(s0, *old(self), pre.len() as int, old(out)@),
            no_piece(old(out)@, pre.len() as int),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            old(bud).n() >= 3 * c_swap(),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            credit_tx(s0, *final(self), pre.len() as int, final(out)@),
            no_piece(final(out)@, pre.len() as int),
            old(bud).n() - final(bud).n() <= 3 * c_swap(),
            // ruling POLLC-R1: the frame of scan `kind` goes out when pending, given a record slot and `CTL_MIN`
            // bytes of room; nothing sent, nothing changed.
            final(out)@.len() >= old(out)@.len(),
            final(out)@.len() == old(out)@.len() ==> *final(self) == *old(self) && *final(room) == *old(room),
            old(out)@.len() < crate::sent::MAX_REC_FRAMES && *old(room) >= CTL_MIN && ctl_owed(
                old(self).entries@[i as int],
                kind as int,
            ) ==> final(out)@.len() > old(out)@.len(),
            sized() ==> final(bud).asked() <= old(bud).asked() + 64 + 544 * (final(out)@.len() - old(out)@.len()),
    {
        if kind == 0 {
            self.ctl_reset_b(k, Ghost(i), room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
        } else if kind == 1 {
            self.ctl_stop_b(k, Ghost(i), room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
        } else {
            self.ctl_credit_b(k, Ghost(i), room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
        }
    }

    /// `ctl_at_b`'s RESET_STREAM (split from it for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn ctl_reset_b(
        &mut self,
        k: u64,
        Ghost(i): Ghost<usize>,
        room: &mut usize,
        out: &mut Vec<Frame>,
        Ghost(s0): Ghost<Streams>,
        Ghost(pre): Ghost<Seq<Frame>>,
        Ghost(budget): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            credit_tx(s0, *old(self), pre.len() as int, old(out)@),
            no_piece(old(out)@, pre.len() as int),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            old(bud).n() >= 3 * c_swap(),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            credit_tx(s0, *final(self), pre.len() as int, final(out)@),
            no_piece(final(out)@, pre.len() as int),
            old(bud).n() - final(bud).n() <= 3 * c_swap(),
            // ruling POLLC-R1: the frame of scan `kind` goes out when pending, given a record slot and `CTL_MIN`
            // bytes of room; nothing sent, nothing changed.
            final(out)@.len() >= old(out)@.len(),
            final(out)@.len() == old(out)@.len() ==> *final(self) == *old(self) && *final(room) == *old(room),
            old(out)@.len() < crate::sent::MAX_REC_FRAMES && *old(room) >= CTL_MIN && ctl_owed(
                old(self).entries@[i as int],
                0,
            ) ==> final(out)@.len() > old(out)@.len(),
            sized() ==> final(bud).asked() <= old(bud).asked() + 64 + 544 * (final(out)@.len() - old(out)@.len()),
    {
        proof {
            if sized() {
                lemma_sized();
            }
        }
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        proof {
            lemma_entries_bound(*self);
            lemma_id_bound(*self, i as int);
            assert(entry_ok(self.entries@[i as int], self.rx_bidi, self.rx_uni));
        }
        let id = k;
        let ent = self.entries.em_get_b(k, Ghost(i), Tracked(bud));
        let pr = match &ent.send {
            Some(p) => p.pending_reset(),
            None => None,
        };
        if let Some((code, fs)) = pr {
            proof {
                let p = self.entries@[i as int].send->0;
                p.lemma_wf();
                assert(self.resets@.contains_key(id) && self.resets@[id].0 == code);
            lemma_cut_owed(s0, *self, i as int);
                lemma_part_at(*self, i as int);
            }
            proof {
                lemma_ctl_frame_len((Frame::ResetStream { stream_id: id, error_code: code, final_size: fs })@);
            }
            let ghost oo = out@;
            proof { Budget::ask(bud, ctl_scratch()); }
            if emit(
                Frame::ResetStream { stream_id: id, error_code: code, final_size: fs },
                room,
                out,
                Ghost(s0),
                Ghost(pre),
                Ghost(budget),
                Ghost(*self),
            ) {
                let ghost sm = *self;
                self.marks = Ghost(self.marks@.sent(out@.last()@));
                proof {
                    Budget::ask(bud, frame_push());
                    lemma_ctl_marked(s0, sm, *self, pre.len() as int, oo, out@, RecFrame::ResetStream { id, code, final_size: fs }, Some(id));
                }
                self.commit_reset_at_b(k, Ghost(i), Ghost(s0), Ghost(pre.len() as int), Ghost(out@), Tracked(bud));
            }
        }
    }

    /// `ctl_at_b`'s STOP_SENDING (split from it for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn ctl_stop_b(
        &mut self,
        k: u64,
        Ghost(i): Ghost<usize>,
        room: &mut usize,
        out: &mut Vec<Frame>,
        Ghost(s0): Ghost<Streams>,
        Ghost(pre): Ghost<Seq<Frame>>,
        Ghost(budget): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            credit_tx(s0, *old(self), pre.len() as int, old(out)@),
            no_piece(old(out)@, pre.len() as int),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            old(bud).n() >= 3 * c_swap(),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            credit_tx(s0, *final(self), pre.len() as int, final(out)@),
            no_piece(final(out)@, pre.len() as int),
            old(bud).n() - final(bud).n() <= 3 * c_swap(),
            // ruling POLLC-R1: the frame of scan `kind` goes out when pending, given a record slot and `CTL_MIN`
            // bytes of room; nothing sent, nothing changed.
            final(out)@.len() >= old(out)@.len(),
            final(out)@.len() == old(out)@.len() ==> *final(self) == *old(self) && *final(room) == *old(room),
            old(out)@.len() < crate::sent::MAX_REC_FRAMES && *old(room) >= CTL_MIN && ctl_owed(
                old(self).entries@[i as int],
                1,
            ) ==> final(out)@.len() > old(out)@.len(),
            sized() ==> final(bud).asked() <= old(bud).asked() + 64 + 544 * (final(out)@.len() - old(out)@.len()),
    {
        proof {
            if sized() {
                lemma_sized();
            }
        }
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        proof {
            lemma_entries_bound(*self);
            lemma_id_bound(*self, i as int);
            assert(entry_ok(self.entries@[i as int], self.rx_bidi, self.rx_uni));
        }
        let id = k;
        let ent = self.entries.em_get_b(k, Ghost(i), Tracked(bud));
        let ps = match &ent.recv {
            Some(r) => r.pending_stop(),
            None => None,
        };
        if let Some(code) = ps {
            proof {
                self.entries@[i as int].recv->0.lemma_wf();
                lemma_rx_part_at(*self, i as int);
                assert(rx_part_kept(s0.rx_spec(id), self.rx_spec(id)));
            }
            proof {
                lemma_ctl_frame_len((Frame::StopSending { stream_id: id, error_code: code })@);
            }
            let ghost oo = out@;
            proof { Budget::ask(bud, ctl_scratch()); }
            if emit(
                Frame::StopSending { stream_id: id, error_code: code },
                room,
                out,
                Ghost(s0),
                Ghost(pre),
                Ghost(budget),
                Ghost(*self),
            ) {
                let ghost sm = *self;
                self.marks = Ghost(self.marks@.sent(out@.last()@));
                proof {
                    Budget::ask(bud, frame_push());
                    lemma_ctl_marked(s0, sm, *self, pre.len() as int, oo, out@, RecFrame::StopSending { id, code }, None);
                }
                self.recv_op_at_b(k, Ghost(i), 0, Ghost(s0), Ghost(pre.len() as int), Ghost(out@), Tracked(bud));
            }
        }
    }

    /// `ctl_at_b`'s MAX_STREAM_DATA (split from it for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn ctl_credit_b(
        &mut self,
        k: u64,
        Ghost(i): Ghost<usize>,
        room: &mut usize,
        out: &mut Vec<Frame>,
        Ghost(s0): Ghost<Streams>,
        Ghost(pre): Ghost<Seq<Frame>>,
        Ghost(budget): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            credit_tx(s0, *old(self), pre.len() as int, old(out)@),
            no_piece(old(out)@, pre.len() as int),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            old(bud).n() >= 3 * c_swap(),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            credit_tx(s0, *final(self), pre.len() as int, final(out)@),
            no_piece(final(out)@, pre.len() as int),
            old(bud).n() - final(bud).n() <= 3 * c_swap(),
            // ruling POLLC-R1: the frame of scan `kind` goes out when pending, given a record slot and `CTL_MIN`
            // bytes of room; nothing sent, nothing changed.
            final(out)@.len() >= old(out)@.len(),
            final(out)@.len() == old(out)@.len() ==> *final(self) == *old(self) && *final(room) == *old(room),
            old(out)@.len() < crate::sent::MAX_REC_FRAMES && *old(room) >= CTL_MIN && ctl_owed(
                old(self).entries@[i as int],
                2,
            ) ==> final(out)@.len() > old(out)@.len(),
            sized() ==> final(bud).asked() <= old(bud).asked() + 64 + 544 * (final(out)@.len() - old(out)@.len()),
    {
        proof {
            if sized() {
                lemma_sized();
            }
        }
        proof {
            lemma_entries_bound(*self);
            lemma_id_bound(*self, i as int);
            assert(entry_ok(self.entries@[i as int], self.rx_bidi, self.rx_uni)) by { reveal(wf_entries); }
        }
        let id = k;
        let ent = self.entries.em_get_b(k, Ghost(i), Tracked(bud));
        let pc = match &ent.recv {
            Some(r) => r.pending_credit(),
            None => None,
        };
        if let Some(v) = pc {
            proof {
                lemma_rx_entry(s0, *self, i as int);
                self.entries@[i as int].recv->0.lemma_wf();
            }
            proof {
                lemma_ctl_frame_len((Frame::MaxStreamData { stream_id: id, max: v })@);
            }
            let ghost oo = out@;
            proof { Budget::ask(bud, ctl_scratch()); }
            if emit(
                Frame::MaxStreamData { stream_id: id, max: v },
                room,
                out,
                Ghost(s0),
                Ghost(pre),
                Ghost(budget),
                Ghost(*self),
            ) {
                proof {
                    Budget::ask(bud, frame_push());
                    assert(out@.drop_last() =~= oo);
                }
                self.recv_op_at_b(k, Ghost(i), 1, Ghost(s0), Ghost(pre.len() as int), Ghost(out@), Tracked(bud));
            }
        }
    }

    /// `commit_reset_at` on the Budget API: the entry's two swaps.
    pub(super) fn commit_reset_at_b(
        &mut self,
        k: u64,
        Ghost(i): Ghost<usize>,
        Ghost(s0): Ghost<Streams>,
        Ghost(n): Ghost<int>,
        Ghost(o): Ghost<Seq<Frame>>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            out_tx(*old(self), n, o),
            0 <= n <= o.len(),
            old(self).entries@[i as int].send matches Some(p) ==> (p.pending_reset_spec() matches Some(c)
                ==> old(self).marks@.has(is(RecFrame::ResetStream { id: k, code: c.0, final_size: c.1 }))),
            credit_tx(s0, *old(self), n, o),
            old(bud).n() >= 2 * c_swap(),
        ensures
            tidy_kept(*old(self), *final(self)),
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_tx(*final(self), n, o),
            credit_tx(s0, *final(self), n, o),
            old(bud).n() - final(bud).n() <= 2 * c_swap(),
            final(bud).asked() <= old(bud).asked() + 6 * avl::node_bytes::<()>(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s1 = *self;
        proof {
            lemma_entries_bound(*self);
        }
        let mut e = Entry { id: k, recv: None, send: None, queued: false, released: false };
        self.entries.em_swap_b(k, Ghost(i), &mut e, Tracked(bud));
        proof {
            assert(entry_ok(e, s1.rx_bidi, s1.rx_uni));
        }
        if let Some(mut p) = e.send.take() {
            p.commit_reset();
            e.send = Some(p);
        }
        let ghost ne = e;
        self.entries.em_swap_b(k, Ghost(i), &mut e, Tracked(bud));
        proof {
            assert(self.entries@ == s1.entries@.update(i as int, ne));
            lemma_tidy_update(s1, *self, i as int, ne);
            lemma_told_ent(s1, i as int);
            lemma_swap_same_rx(s1, *self, i as int, ne);
            lemma_swap_kept(s0, s1, *self, i as int, ne);
            lemma_tx_grows(s1, *self, i as int, n, o);
            lemma_same_rx_limits(s1, *self, ne.id);
            assert(o.subrange(0, o.len() as int) =~= o);
            lemma_credit_tx_other(s0, s1, *self, n, o, o);
        }
    }

    /// `poll_stream_at` on the Budget API: the entry's two swaps and `poll_stream_b`.
    pub(super) fn poll_stream_at_b(
        &mut self,
        k: u64,
        Ghost(i): Ghost<usize>,
        room: &mut usize,
        out: &mut Vec<Frame>,
        Ghost(s0): Ghost<Streams>,
        Ghost(pre): Ghost<Seq<Frame>>,
        Ghost(budget): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            kept(s0, *old(self)),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            old(self).entries@[i as int].send matches Some(p) && !no_data(p.state()),
            sstate(old(self).entries@[i as int]) == sstate(s0.entries@[i as int]),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            credit_tx(s0, *old(self), pre.len() as int, old(out)@),
            old(bud).n() >= 2 * c_swap() + c_poll_it() + (c_poll_it() + 1) * *old(room),
        ensures
            kept(s0, *final(self)),
            forall|k: int|
                0 <= k < final(self).entries@.len() && k != i ==> #[trigger] final(self).entries@[k]
                    == old(self).entries@[k],
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            credit_tx(s0, *final(self), pre.len() as int, final(out)@),
            tx_gained(*old(self), *final(self), frames_view(final(out)@.skip(old(out)@.len() as int))),
            final(out)@.len() >= old(out)@.len(),
            final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
            *final(room) <= *old(room),
            old(bud).n() - final(bud).n() <= 2 * c_swap() + c_poll_it() + (c_poll_it() + 1) * (*old(room)
                - *final(room)),
            // ruling POLLC-R1: nothing sent, nothing changed; owed data, or new bytes with `FLOOR` of connection
            // credit, goes out given a record slot and `POLL_MIN` bytes of room.
            final(self).ids == old(self).ids,
            final(self).conn_recv == old(self).conn_recv,
            final(out)@.len() == old(out)@.len() ==> final(self).entries@ == old(self).entries@ && final(self).conn_send
                == old(self).conn_send && *final(room) == *old(room),
            old(out)@.len() < crate::sent::MAX_REC_FRAMES && *old(room) >= POLL_MIN && (old(self).entries@[i as int].send
                matches Some(p) && part_due(p, old(self).conn_send)) ==> final(out)@.len() > old(out)@.len(),
            sized() ==> final(bud).asked() <= old(bud).asked() + 192 + 432 * (final(out)@.len() - old(out)@.len()) + (*old(room) - *final(room)),
    {
        hide(out_ok);
        proof {
            if sized() {
                lemma_sized();
            }
        }
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s1 = *self;
        proof {
            assert(pre.len() <= out@.len()) by {
                reveal(out_ok);
            }
            lemma_id_bound(s1, i as int);
            lemma_part_at(s0, i as int);
            assert(s0.entries@[i as int].id == s1.entries@[i as int].id);
        }
        let id = k;
        let ghost o0 = out@;
        let ghost r0: nat = *room as nat;
        proof {
            lemma_entries_bound(*self);
        }
        let mut e = Entry { id: k, recv: None, send: None, queued: false, released: false };
        self.entries.em_swap_b(k, Ghost(i), &mut e, Tracked(bud));
        let ghost e0 = e;
        proof {
            assert(entry_ok(e, s1.rx_bidi, s1.rx_uni));
            lemma_part_of(s0, s1, i as int);
        }
        if let Some(mut p) = e.send.take() {
            let cs = &mut self.conn_send;
            poll_stream_b(&mut p, id, cs, room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
            e.send = Some(p);
            self.ends = Ghost(self.ends@.insert(k, p.sent_end_spec() as nat));
            self.marks = Ghost(self.marks@.sents(frames_view(out@.skip(o0.len() as int))));
            proof {
                lemma_told_ent(s1, i as int);
                lemma_told_polled(id, e0.send->0, p, s1.marks@, frames_view(out@.skip(o0.len() as int)));
            }
        }
        let ghost ne = e;
        proof {
            assert((c_poll_it() + 1) * (r0 - *room) <= (c_poll_it() + 1) * r0) by (nonlinear_arith)
                requires
                    *room <= r0,
            ;
        }
        self.entries.em_swap_b(k, Ghost(i), &mut e, Tracked(bud));
        proof {
            assert(self.entries@ == s1.entries@.update(i as int, ne));
            lemma_tidy_update(s1, *self, i as int, ne);
            assert(ne.recv == s1.entries@[i as int].recv);
            if let Some(r) = ne.recv {
                assert(s1.rtr@.insert(id, r.trace()) =~= s1.rtr@);
            }
            lemma_swap(s1, *self, i as int, ne);
            lemma_swap_kept(s0, s1, *self, i as int, ne);
            lemma_tx_grows(s1, *self, i as int, pre.len() as int, o0);
            lemma_part_at(*self, i as int);
            lemma_out_tx_stream(*self, pre.len() as int, o0, out@, id, e0.send->0.sent_end_spec());
            lemma_streamed_top(out@, o0.len() as int, id, e0.send->0.sent_end_spec(), ne.send->0.sent_end_spec());
            lemma_same_rx_limits(s1, *self, id);
            lemma_credit_tx_other(s0, s1, *self, pre.len() as int, o0, out@);
            lemma_tx_gained_at(s1, *self, i as int, ne, frames_view(out@.skip(o0.len() as int)));
            if out@.len() == o0.len() {
                assert(ne == e0);
                assert(self.entries@ =~= s1.entries@);
            }
        }
    }
}

} // verus!
