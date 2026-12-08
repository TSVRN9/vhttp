use super::*;

verus! {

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
        &&& forall|j: u64| #[trigger] new.reset_code(j) == old.reset_code(j)
        &&& forall|j: u64| #[trigger] new.is_removed(j) == old.is_removed(j)
        &&& forall|j: u64| #[trigger] new.rx_spec(j).events == old.rx_spec(j).events
        // D10 (b): each stream's flight gains exactly the pieces of the STREAM frames returned for it.
        &&& tx_gained(old, new, frames_view(new_out.skip(old_out.len() as int)))
        &&& forall|j: u64| #[trigger] new.send_reset(j) == old.send_reset(j)
    }

    /// Appends what is due, in order, while it fits in `budget` encoded bytes: every pending
    /// RESET_STREAM, STOP_SENDING, MAX_DATA, MAX_STREAM_DATA, MAX_STREAMS (bidi, then uni),
    /// then STREAM chunks in entry order. A control frame that does not fit stays pending.
    /// The frames returned count as sent: each must later be reported to `on_frame_acked` or
    /// `on_frame_lost`.
    #[verifier::spinoff_prover]
    pub fn poll_frames(&mut self, budget: usize, out: &mut Vec<Frame>)
        requires
            old(out)@.len() <= crate::sent::MAX_REC_FRAMES,
            old(self).wf(),
            !old(self).failed_spec(),
        ensures
            // QS-4b (QS4-R3): the advertised stream windows unchanged.
            inits_kept(*old(self), *final(self)),
            Self::poll_frames_ensures(*old(self), *final(self), budget, old(out)@, final(out)@),
            // QS-4: no receive history changes and nothing pushed (a MAX_STREAMS commit may raise the peer limits).
            peer_step(*old(self), *final(self), Seq::<SpecStreamEvent>::empty()),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let ghost pre = out@;
        let ghost b = budget as nat;
        let mut room = budget;
        proof {
            lemma_out_init(s0, pre, b, room);
        }
        self.poll_control(&mut room, out, Ghost(s0), Ghost(pre), Ghost(b));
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
            lemma_poll_post(s0, *self, pre, b, out@, room);
            lemma_skip_split(pre, om, out@);
            lemma_tx_gained_trans(s0, sm, *self, frames_view(om.skip(pre.len() as int)), frames_view(
                out@.skip(om.len() as int),
            ));
            assert forall|j: u64| #[trigger] self.send_reset(j) == s0.send_reset(j) by {
                assert(self.reset_code(j) == s0.reset_code(j));
            }
        }
        proof {
            lemma_peer_step_quiet(s0, *self, Seq::<SpecStreamEvent>::empty());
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
    )
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            no_piece(old(out)@, pre.len() as int),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            no_piece(final(out)@, pre.len() as int),
    {
        self.poll_resets(room, out, Ghost(s0), Ghost(pre), Ghost(budget));
        self.poll_stops(room, out, Ghost(s0), Ghost(pre), Ghost(budget));
        self.poll_max_data(room, out, Ghost(s0), Ghost(pre), Ghost(budget));
        self.poll_credits(room, out, Ghost(s0), Ghost(pre), Ghost(budget));
        self.poll_max_streams(true, room, out, Ghost(s0), Ghost(pre), Ghost(budget));
        self.poll_max_streams(false, room, out, Ghost(s0), Ghost(pre), Ghost(budget));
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
            no_piece(old(out)@, pre.len() as int),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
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
                proof {
                    let p = self.entries@[i as int].send->0;
                    p.lemma_wf();
                    assert(self.resets@.contains_key(id) && self.resets@[id] == code);
                    lemma_part_at(*self, i as int);
                }
                if emit(
                    Frame::ResetStream { stream_id: id, error_code: code, final_size: fs },
                    room,
                    out,
                    Ghost(s0),
                    Ghost(pre),
                    Ghost(budget),
                    Ghost(*self),
                ) {
                    self.commit_reset_at(k, Ghost(i), Ghost(s0), Ghost(pre.len() as int), Ghost(out@));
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
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_tx(*final(self), n, o),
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
            lemma_swap_same_rx(s1, *self, i as int, ne);
            lemma_swap_kept(s0, s1, *self, i as int, ne);
            lemma_tx_grows(s1, *self, i as int, n, o);
        }
    }

    /// Every pending STOP_SENDING.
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
            no_piece(old(out)@, pre.len() as int),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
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
            let ps = match &ent.recv {
                Some(r) => r.pending_stop(),
                None => None,
            };
            if let Some(code) = ps {
                proof {
                    self.entries@[i as int].recv->0.lemma_wf();
                }
                if emit(
                    Frame::StopSending { stream_id: id, error_code: code },
                    room,
                    out,
                    Ghost(s0),
                    Ghost(pre),
                    Ghost(budget),
                    Ghost(*self),
                ) {
                    self.recv_op_at(k, Ghost(i), 0, Ghost(s0), Ghost(pre.len() as int), Ghost(out@));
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
        ensures
            out_tx(*final(self), n, o),
            kept(s0, *final(self)),
            sends_same(s0, *old(self)) ==> sends_same(s0, *final(self)),
            final(self).ids == old(self).ids,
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
                SpecRecvIn::Stop
            };
            if op == 0 {
                r.commit_stop();
            } else if op == 1 {
                if r.pending_credit().is_some() {
                    r.commit_credit();
                }
            } else if op == 2 {
                r.stop_lost();
            } else {
                r.credit_lost();
            }
            proof {
                lemma_ctl(r0, r, inp);
            }
            self.rtr = Ghost(self.rtr@.insert(id, r.trace()));
            e.recv = Some(r);
        }
        let ghost ne = e;
        let _ = self.entries.em_swap(k, Ghost(i), &mut e);
        proof {
            assert(self.entries@ == s1.entries@.update(i as int, ne));
            lemma_recv_op_post(s0, s1, *self, i as int, e0, ne, n, o, op != 1);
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
    )
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            no_piece(old(out)@, pre.len() as int),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            no_piece(final(out)@, pre.len() as int),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        if let Some(v) = self.conn_recv.pending() {
            proof {
                self.conn_recv.lemma_wf();
            }
            let f = Frame::MaxData(v);
            if emit(f, room, out, Ghost(s0), Ghost(pre), Ghost(budget), Ghost(*self)) {
                let ghost s1 = *self;
                self.conn_recv.commit();
                proof {
                    lemma_max_data_kept(s0, s1, *self, pre.len() as int, out@);
                }
            }
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-4.2
    //# Therefore, a receiver MUST NOT wait for a
    //# STREAM_DATA_BLOCKED or DATA_BLOCKED frame before sending a
    //# MAX_STREAM_DATA or MAX_DATA frame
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
            no_piece(old(out)@, pre.len() as int),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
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
                if emit(
                    Frame::MaxStreamData { stream_id: id, max: v },
                    room,
                    out,
                    Ghost(s0),
                    Ghost(pre),
                    Ghost(budget),
                    Ghost(*self),
                ) {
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
    )
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            no_piece(old(out)@, pre.len() as int),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            no_piece(final(out)@, pre.len() as int),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        if let Some(v) = self.ids.pending_max_streams(bidi) {
            let f = Frame::MaxStreams { bidi, max: v };
            if emit(f, room, out, Ghost(s0), Ghost(pre), Ghost(budget), Ghost(*self)) {
                let ghost s1 = *self;
                self.ids.commit_max_streams(bidi);
                proof {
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
        ensures
            kept(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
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
        ensures
            kept(s0, *final(self)),
            forall|k: int|
                0 <= k < final(self).entries@.len() && k != i ==> #[trigger] final(self).entries@[k]
                    == old(self).entries@[k],
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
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
        }
        if let Some(mut p) = e.send.take() {
            let cs = &mut self.conn_send;
            poll_stream(&mut p, id, cs, room, out, Ghost(s0), Ghost(pre), Ghost(budget));
            e.send = Some(p);
        }
        let ghost ne = e;
        let _ = self.entries.em_swap(k, Ghost(i), &mut e);
        proof {
            assert(self.entries@ == s1.entries@.update(i as int, ne));
            assert(ne.recv == s1.entries@[i as int].recv);
            if let Some(r) = ne.recv {
                assert(s1.rtr@.insert(id, r.trace()) =~= s1.rtr@);
            }
            lemma_swap(s1, *self, i as int, ne);
            lemma_swap_kept(s0, s1, *self, i as int, ne);
            lemma_tx_grows(s1, *self, i as int, pre.len() as int, o0);
            lemma_part_at(*self, i as int);
            lemma_out_tx_stream(*self, pre.len() as int, o0, out@, id);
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
            old(bud).n() >= 2 * c_swap(),
        ensures
            out_tx(*final(self), n, o),
            kept(s0, *final(self)),
            sends_same(s0, *old(self)) ==> sends_same(s0, *final(self)),
            final(self).ids == old(self).ids,
            forall|j: u64| j != old(self).entries@[i as int].id ==> #[trigger] final(self).rx_trace(
                j,
            ) == old(self).rx_trace(j),
            op != 1 ==> forall|j: u64| #[trigger] final(self).rx_trace(j) == old(self).rx_trace(j),
            final(self).td_weight() == old(self).td_weight(),
            old(bud).n() - final(bud).n() <= 2 * c_swap(),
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
                SpecRecvIn::Stop
            };
            if op == 0 {
                r.commit_stop();
            } else if op == 1 {
                if r.pending_credit().is_some() {
                    r.commit_credit();
                }
            } else if op == 2 {
                r.stop_lost();
            } else {
                r.credit_lost();
            }
            proof {
                lemma_ctl(r0, r, inp);
            }
            self.rtr = Ghost(self.rtr@.insert(id, r.trace()));
            e.recv = Some(r);
        }
        let ghost ne = e;
        self.entries.em_swap_b(k, Ghost(i), &mut e, Tracked(bud));
        proof {
            assert(self.entries@ == s1.entries@.update(i as int, ne));
            lemma_recv_op_post(s0, s1, *self, i as int, e0, ne, n, o, op != 1);
        }
    }

}

// ---- `poll_frames` on the Budget API: each call's scans visit at most `POLL_SPAN` entries each, resuming from the
// cursor, so the call costs a constant and one round per byte of room (rule 7: O(d) with d the budget given).

/// The entries each of `poll_frames_b`'s scans visits per call.
pub const POLL_SPAN: u64 = 16;

/// One poll round's fixed work: `next_off_b` and `want_b` at height at most 126, and `poll_data_b`'s worker
/// (`c_ack_part()` covers it). The round's copy is charged by the bytes it takes from the room.
pub open spec fn c_poll_it() -> nat {
    2 * crate::ranges::c_rs() * 127 + c_ack_part()
}

/// One entry visited by a scan: the step, its read, its commit's two swaps, and the move to the next entry.
pub open spec fn c_pent() -> nat {
    4 * c_swap() + 1
}

/// One control scan: the cursor's descent and `POLL_SPAN` entries.
pub open spec fn c_pscan() -> nat {
    c_swap() + POLL_SPAN as nat * c_pent()
}

/// The control frames: three scans, and MAX_DATA's and the two MAX_STREAMS' steps.
pub open spec fn c_pctl() -> nat {
    3 * c_pscan() + 3
}

/// The STREAM scan's fixed part: the cursor's descent and `POLL_SPAN` entries, each with its last (unsending) round.
pub open spec fn c_psend() -> nat {
    c_swap() + POLL_SPAN as nat * (c_pent() + c_poll_it())
}

/// `poll_frames_b`'s cost at `budget` bytes: the scans' constant, and a round (with its bytes) per byte of room.
pub open spec fn c_poll(budget: nat) -> nat {
    c_pctl() + c_psend() + (c_poll_it() + 1) * budget
}

/// The poll chain's constants as numbers (for conn's transmit budget).
pub proof fn lemma_poll_costs()
    ensures
        c_poll_it() == 76285,
        c_pent() == 45,
        c_pscan() == 731,
        c_pctl() == 2196,
        c_psend() == 1221291,
{
    assert(c_poll_it() == 76285) by (compute_only);
    assert(c_pent() == 45) by (compute_only);
    assert(c_pscan() == 731) by (compute_only);
    assert(c_pctl() == 2196) by (compute_only);
    assert(c_psend() == 1221291) by (compute_only);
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

/// A scan's entry is within its share: `b0` covered `n0` entries at `e` each (and `a`), `k < n0` were visited, and the
/// rest of the bound is `w` more.
proof fn lemma_scan_room(b0: nat, u: nat, a: nat, k: nat, n0: nat, e: nat, w0: nat, w: nat)
    requires
        b0 >= a + n0 * e + w0,
        b0 - u <= a + k * e + (w0 - w),
        k < n0,
        w <= w0,
    ensures
        u >= e + w,
{
    assert(n0 * e >= (k + 1) * e) by (nonlinear_arith)
        requires
            k < n0,
    ;
    assert((k + 1) * e == k * e + e) by (nonlinear_arith);
}

/// One more entry visited, at most `e` and the room it took past it.
proof fn lemma_scan_step(b0: nat, u0: nat, u1: nat, a: nat, k: nat, k1: nat, e: nat, w0: nat, w: nat, w1: nat)
    requires
        b0 - u0 <= a + k * e + (w0 - w),
        u0 - u1 <= e + (w - w1),
        w1 <= w <= w0,
        k1 == k + 1,
    ensures
        b0 - u1 <= a + k1 * e + (w0 - w1),
{
    assert(k1 * e == k * e + e) by (nonlinear_arith)
        requires
            k1 == k + 1,
    ;
}

/// The scans' bound within `POLL_SPAN` entries.
proof fn lemma_scan_end(k: nat, e: nat)
    requires
        k <= POLL_SPAN,
    ensures
        k * e <= POLL_SPAN as nat * e,
{
    assert(k * e <= POLL_SPAN as nat * e) by (nonlinear_arith)
        requires
            k <= POLL_SPAN,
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
        match s0.tx_part(id) {
            Some(q) => !no_data(q.state()),
            None => false,
        },
        out_ok(s0, pre, budget, old(out)@, *old(room)),
        old(bud).n() >= c_poll_it() + (c_poll_it() + 1) * *old(room),
    ensures
        final(p).cap_spec() == old(p).cap_spec(),
        final(p).td_nodes() == old(p).td_nodes(),
        final(p).td_window() == old(p).td_window(),
        final(p).wf(),
        final(cs).wf(),
        final(p).reset_spec() == old(p).reset_spec(),
        final(p).fin_written_spec() == old(p).fin_written_spec(),
        final(cs).max_spec() == old(cs).max_spec(),
        final(p).sent_end_spec() - old(p).sent_end_spec() == final(cs).used_spec() - old(cs).used_spec(),
        final(p).sent_end_spec() >= old(p).sent_end_spec(),
        final(p).held_spec() <= old(p).held_spec(),
        out_ok(s0, pre, budget, final(out)@, *final(room)),
        final(out)@.len() >= old(out)@.len(),
        final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
        streamed(final(out)@, old(out)@.len() as int, id, final(p).sent_end_spec()),
        gained(old(p).flight_spec(), final(p).flight_spec(), frames_view(final(out)@.skip(old(out)@.len() as int)), id),
        *final(room) <= *old(room),
        old(bud).n() - final(bud).n() <= c_poll_it() + (c_poll_it() + 1) * (*old(room) - *final(room)),
{
    hide(out_ok);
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
    }
    loop
        invariant_except_break
            b0 - bud.n() <= (cc + 1) * (r0 - *room),
        invariant
            p.cap_spec() == p0.cap_spec(),
            p.td_nodes() == p0.td_nodes(),
            p.td_window() == p0.td_window(),
            p.wf(),
            cs.wf(),
            id <= VARINT_MAX,
            match s0.tx_part(id) {
                Some(q) => !no_data(q.state()),
                None => false,
            },
            out_ok(s0, pre, budget, out@, *room),
            p.reset_spec() == p0.reset_spec(),
            p.fin_written_spec() == p0.fin_written_spec(),
            cs.max_spec() == c0.max_spec(),
            p.sent_end_spec() - p0.sent_end_spec() == cs.used_spec() - c0.used_spec(),
            p.sent_end_spec() >= p0.sent_end_spec(),
            p.held_spec() <= p0.held_spec(),
            out@.len() >= o0.len(),
            out@.subrange(0, o0.len() as int) == o0,
            streamed(out@, o0.len() as int, id, p.sent_end_spec()),
            gained(p0.flight_spec(), p.flight_spec(), frames_view(out@.skip(o0.len() as int)), id),
            *room <= r0,
            cc == c_poll_it(),
            b0 == old(bud).n(),
            b0 >= cc + (cc + 1) * r0,
        ensures
            b0 - bud.n() <= cc + (cc + 1) * (r0 - *room),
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
        if !poll_chunk_b(p, id, off, hdr, best, cs, room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud)) {
            break;
        }
        proof {
            lemma_rnd_step(b0, u0, bud.n(), r0, m0, *room as nat, cc);
            lemma_streamed_push(ob, o0, id, ps, p.sent_end_spec(), out@.last());
            assert(ob.push(out@.last()) =~= out@);
            assert(frames_view(out@.skip(o0.len() as int)) =~= frames_view(ob.skip(o0.len() as int)) + seq![
                out@.last()@,
            ]);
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
        final(p).cap_spec() == old(p).cap_spec(),
        final(p).td_nodes() == old(p).td_nodes(),
        final(p).td_window() == old(p).td_window(),
        final(p).wf(),
        final(cs).wf(),
        final(p).reset_spec() == old(p).reset_spec(),
        final(p).fin_written_spec() == old(p).fin_written_spec(),
        final(cs).max_spec() == old(cs).max_spec(),
        final(p).sent_end_spec() - old(p).sent_end_spec() == final(cs).used_spec() - old(cs).used_spec(),
        final(p).sent_end_spec() >= old(p).sent_end_spec(),
        final(p).held_spec() <= old(p).held_spec(),
        out_ok(s0, pre, budget, final(out)@, *final(room)),
        !sent ==> final(out)@ == old(out)@ && *final(p) == *old(p),
        sent ==> *final(room) < *old(room) && final(out)@.len() == old(out)@.len() + 1 && final(out)@.drop_last()
            == old(out)@ && (final(out)@.last()@ matches SpecFrame::Stream { stream_id, offset, data, .. }
            && stream_id == id && offset + data.len() <= final(p).sent_end_spec()),
        sent ==> gained(old(p).flight_spec(), final(p).flight_spec(), seq![final(out)@.last()@], id),
        !sent ==> *final(room) == *old(room),
        old(bud).n() - final(bud).n() <= c_ss1() * 127 + c_ss2() * crate::ranges::MAX_FLUSH + (*old(room)
            - *final(room)),
{
    hide(out_ok);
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
            out.push(f);
            proof {
                assert(out@.drop_last() =~= ob);
                p0.lemma_wf();
                lemma_gained_one(p0.flight_spec(), p.flight_spec(), out@.last()@, id);
            }
            true
        },
    }
}

impl Streams {
    /// `poll_frames` on the Budget API. Each scan resumes at the cursor and visits at most `POLL_SPAN` entries, so a
    /// call costs `c_poll(budget)`, input-only (the relation makes no completeness claim; the cursor moves past what
    /// the STREAM scan visited, and wraps to the start after the last entry).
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
            Self::poll_frames_ensures(*old(self), *final(self), budget, old(out)@, final(out)@),
            // QS-4: no receive history changes and nothing pushed (a MAX_STREAMS commit may raise the peer limits).
            peer_step(*old(self), *final(self), Seq::<SpecStreamEvent>::empty()),
            old(bud).n() - final(bud).n() <= c_poll(budget as nat),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let ghost pre = out@;
        let ghost b = budget as nat;
        let ghost b0 = bud.n();
        let mut room = budget;
        proof {
            lemma_out_init(s0, pre, b, room);
        }
        let c = self.cursor;
        self.poll_control_b(c, &mut room, out, Ghost(s0), Ghost(pre), Ghost(b), Tracked(bud));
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
        }
        let nc = self.poll_streams_b(c, &mut room, out, Ghost(s0), Ghost(pre), Ghost(b), Tracked(bud));
        proof {
            assert((c_poll_it() + 1) * (rm - room) <= (c_poll_it() + 1) * rm) by (nonlinear_arith)
                requires
                    room <= rm,
            ;
            lemma_poll_post(s0, *self, pre, b, out@, room);
            lemma_skip_split(pre, om, out@);
            lemma_tx_gained_trans(s0, sm, *self, frames_view(om.skip(pre.len() as int)), frames_view(
                out@.skip(om.len() as int),
            ));
            assert forall|j: u64| #[trigger] self.send_reset(j) == s0.send_reset(j) by {
                assert(self.reset_code(j) == s0.reset_code(j));
            }
        }
        let ghost sf = *self;
        self.cursor = nc;
        proof {
            lemma_cursor_post(s0, sf, *self, budget, pre, out@);
        }
        proof {
            lemma_peer_step_quiet(s0, *self, Seq::<SpecStreamEvent>::empty());
        }
    }

    /// `poll_control` on the Budget API, its scans resuming at stream id `c`.
    pub(super) fn poll_control_b(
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
            no_piece(old(out)@, pre.len() as int),
            old(bud).n() >= c_pctl(),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            no_piece(final(out)@, pre.len() as int),
            old(bud).n() - final(bud).n() <= c_pctl(),
    {
        self.poll_scan_b(0, c, room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
        self.poll_scan_b(1, c, room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
        tick(Tracked(bud), 1);
        self.poll_max_data(room, out, Ghost(s0), Ghost(pre), Ghost(budget));
        self.poll_scan_b(2, c, room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
        tick(Tracked(bud), 1);
        self.poll_max_streams(true, room, out, Ghost(s0), Ghost(pre), Ghost(budget));
        tick(Tracked(bud), 1);
        self.poll_max_streams(false, room, out, Ghost(s0), Ghost(pre), Ghost(budget));
    }

    /// One control scan (`kind` 0: RESET_STREAM, 1: STOP_SENDING, 2: MAX_STREAM_DATA) over at most `POLL_SPAN`
    /// entries from the first whose id is at least `c`.
    pub(super) fn poll_scan_b(
        &mut self,
        kind: u8,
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
            no_piece(old(out)@, pre.len() as int),
            old(bud).n() >= c_pscan(),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            no_piece(final(out)@, pre.len() as int),
            old(bud).n() - final(bud).n() <= c_pscan(),
    {
        proof {
            lemma_entries_bound(*self);
        }
        let ghost b0 = bud.n();
        let (mut cur, Ghost(i0)) = self.entries.em_from_b(c, Tracked(bud));
        let ghost mut i: usize = i0;
        let mut n: u64 = 0;
        while n < POLL_SPAN && cur.is_some()
            invariant
                cur matches Some(k) ==> i < s0.entries@.len() && s0.entries@[i as int].id == k,
                kept(s0, *self),
                sends_same(s0, *self),
                out_ok(s0, pre, budget, out@, *room),
                out_tx(*self, pre.len() as int, out@),
                no_piece(out@, pre.len() as int),
                n <= POLL_SPAN,
                b0 == old(bud).n(),
                b0 >= c_pscan(),
                b0 - bud.n() <= c_swap() + n as nat * c_pent(),
            decreases POLL_SPAN - n,
        {
            let ghost u0 = bud.n();
            proof {
                lemma_scan_room(b0, u0, c_swap(), n as nat, POLL_SPAN as nat, c_pent(), 0, 0);
                lemma_entries_bound(*self);
            }
            tick(Tracked(bud), 1);
            let k = cur.unwrap();
            self.ctl_at_b(kind, k, Ghost(i), room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
            proof {
                lemma_entries_bound(*self);
            }
            let nx = self.entries.em_next_b(k, Ghost(i), Tracked(bud));
            cur = nx;
            n = n + 1;
            proof {
                i = (i + 1) as usize;
                lemma_scan_step(b0, u0, bud.n(), c_swap(), (n - 1) as nat, n as nat, c_pent(), 0, 0, 0);
            }
        }
        proof {
            lemma_scan_end(n as nat, c_pent());
        }
    }

    /// Entry `i`'s (stream `k`'s) control frame of scan `kind`, if pending and it fits, and its commit: the entry's
    /// read and the commit's two swaps.
    #[verifier::spinoff_prover]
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
            no_piece(old(out)@, pre.len() as int),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            old(bud).n() >= 3 * c_swap(),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            no_piece(final(out)@, pre.len() as int),
            old(bud).n() - final(bud).n() <= 3 * c_swap(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        proof {
            lemma_entries_bound(*self);
            lemma_id_bound(*self, i as int);
            assert(entry_ok(self.entries@[i as int], self.rx_bidi, self.rx_uni));
        }
        let id = k;
        let ent = self.entries.em_get_b(k, Ghost(i), Tracked(bud));
        if kind == 0 {
            let pr = match &ent.send {
                Some(p) => p.pending_reset(),
                None => None,
            };
            if let Some((code, fs)) = pr {
                proof {
                    let p = self.entries@[i as int].send->0;
                    p.lemma_wf();
                    assert(self.resets@.contains_key(id) && self.resets@[id] == code);
                    lemma_part_at(*self, i as int);
                }
                if emit(
                    Frame::ResetStream { stream_id: id, error_code: code, final_size: fs },
                    room,
                    out,
                    Ghost(s0),
                    Ghost(pre),
                    Ghost(budget),
                    Ghost(*self),
                ) {
                    self.commit_reset_at_b(k, Ghost(i), Ghost(s0), Ghost(pre.len() as int), Ghost(out@), Tracked(bud));
                }
            }
        } else if kind == 1 {
            let ps = match &ent.recv {
                Some(r) => r.pending_stop(),
                None => None,
            };
            if let Some(code) = ps {
                proof {
                    self.entries@[i as int].recv->0.lemma_wf();
                }
                if emit(
                    Frame::StopSending { stream_id: id, error_code: code },
                    room,
                    out,
                    Ghost(s0),
                    Ghost(pre),
                    Ghost(budget),
                    Ghost(*self),
                ) {
                    self.recv_op_at_b(k, Ghost(i), 0, Ghost(s0), Ghost(pre.len() as int), Ghost(out@), Tracked(bud));
                }
            }
        } else {
            let pc = match &ent.recv {
                Some(r) => r.pending_credit(),
                None => None,
            };
            if let Some(v) = pc {
                proof {
                    lemma_rx_entry(s0, *self, i as int);
                    self.entries@[i as int].recv->0.lemma_wf();
                }
                if emit(
                    Frame::MaxStreamData { stream_id: id, max: v },
                    room,
                    out,
                    Ghost(s0),
                    Ghost(pre),
                    Ghost(budget),
                    Ghost(*self),
                ) {
                    self.recv_op_at_b(k, Ghost(i), 1, Ghost(s0), Ghost(pre.len() as int), Ghost(out@), Tracked(bud));
                }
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
            old(bud).n() >= 2 * c_swap(),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_tx(*final(self), n, o),
            old(bud).n() - final(bud).n() <= 2 * c_swap(),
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
            lemma_swap_same_rx(s1, *self, i as int, ne);
            lemma_swap_kept(s0, s1, *self, i as int, ne);
            lemma_tx_grows(s1, *self, i as int, n, o);
        }
    }

    /// `poll_streams` on the Budget API: at most `POLL_SPAN` entries from the first whose id is at least `c`. Returns
    /// where the next call resumes: the first entry not visited, or 0 (the start) past the last.
    pub(super) fn poll_streams_b(
        &mut self,
        c: u64,
        room: &mut usize,
        out: &mut Vec<Frame>,
        Ghost(s0): Ghost<Streams>,
        Ghost(pre): Ghost<Seq<Frame>>,
        Ghost(budget): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (nc: u64)
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            old(bud).n() >= c_psend() + (c_poll_it() + 1) * *old(room),
        ensures
            kept(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            tx_gained(*old(self), *final(self), frames_view(final(out)@.skip(old(out)@.len() as int))),
            final(out)@.len() >= old(out)@.len(),
            final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
            *final(room) <= *old(room),
            old(bud).n() - final(bud).n() <= c_psend() + (c_poll_it() + 1) * (*old(room) - *final(room)),
    {
        hide(out_ok);
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost sa = *self;
        let ghost oa = out@;
        let ghost b0 = bud.n();
        let ghost r0: nat = *room as nat;
        let ghost e: nat = c_pent() + c_poll_it();
        proof {
            assert(frames_view(oa.skip(oa.len() as int)) =~= Seq::<SpecFrame>::empty());
            lemma_frame_pieces_none(Seq::<SpecFrame>::empty());
            lemma_tx_gained_same(sa, sa, Seq::<SpecFrame>::empty());
            assert(oa.subrange(0, oa.len() as int) =~= oa);
            lemma_entries_bound(*self);
        }
        let (mut cur, Ghost(i0)) = self.entries.em_from_b(c, Tracked(bud));
        let ghost mut i: usize = i0;
        let mut n: u64 = 0;
        while n < POLL_SPAN && cur.is_some()
            invariant
                cur matches Some(k) ==> i < s0.entries@.len() && s0.entries@[i as int].id == k,
                tx_gained(sa, *self, frames_view(out@.skip(oa.len() as int))),
                out@.len() >= oa.len(),
                out@.subrange(0, oa.len() as int) == oa,
                kept(s0, *self),
                forall|k: int|
                    0 <= k < self.entries@.len() && !(i0 <= k < i) ==> sstate(#[trigger] self.entries@[k])
                        == sstate(s0.entries@[k]),
                i0 <= i,
                out_ok(s0, pre, budget, out@, *room),
                out_tx(*self, pre.len() as int, out@),
                n <= POLL_SPAN,
                *room <= r0,
                e == c_pent() + c_poll_it(),
                b0 == old(bud).n(),
                b0 >= c_swap() + POLL_SPAN as nat * e + (c_poll_it() + 1) * r0,
                b0 - bud.n() <= c_swap() + n as nat * e + ((c_poll_it() + 1) * r0 - (c_poll_it() + 1) * *room),
            decreases POLL_SPAN - n,
        {
            let ghost u0 = bud.n();
            let ghost m0: nat = *room as nat;
            proof {
                assert((c_poll_it() + 1) * m0 <= (c_poll_it() + 1) * r0) by (nonlinear_arith)
                    requires
                        m0 <= r0,
                ;
                lemma_scan_room(b0, u0, c_swap(), n as nat, POLL_SPAN as nat, e, (c_poll_it() + 1) * r0, (c_poll_it()
                    + 1) * m0);
                lemma_entries_bound(*self);
            }
            tick(Tracked(bud), 1);
            let k = cur.unwrap();
            proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
            proof {
                lemma_id_bound(*self, i as int);
                assert(entry_ok(self.entries@[i as int], self.rx_bidi, self.rx_uni));
            }
            let ent = self.entries.em_get_b(k, Ghost(i), Tracked(bud));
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
                self.poll_stream_at_b(k, Ghost(i), room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
                proof {
                    lemma_skip_split(oa, ob, out@);
                    lemma_tx_gained_trans(sa, sb, *self, frames_view(ob.skip(oa.len() as int)), frames_view(
                        out@.skip(ob.len() as int),
                    ));
                }
            }
            proof {
                lemma_entries_bound(*self);
                assert((c_poll_it() + 1) * m0 - (c_poll_it() + 1) * *room == (c_poll_it() + 1) * (m0 - *room)
                    && (c_poll_it() + 1) * *room <= (c_poll_it() + 1) * m0) by (nonlinear_arith)
                    requires
                        *room <= m0,
                ;
            }
            let nx = self.entries.em_next_b(k, Ghost(i), Tracked(bud));
            cur = nx;
            n = n + 1;
            proof {
                i = (i + 1) as usize;
                lemma_scan_step(b0, u0, bud.n(), c_swap(), (n - 1) as nat, n as nat, e, (c_poll_it() + 1) * r0, (
                    c_poll_it() + 1) * m0, (c_poll_it() + 1) * *room as nat);
            }
        }
        proof {
            lemma_scan_end(n as nat, e);
            assert((c_poll_it() + 1) * r0 - (c_poll_it() + 1) * *room == (c_poll_it() + 1) * (r0 - *room))
                by (nonlinear_arith)
                requires
                    *room <= r0,
            ;
        }
        match cur {
            Some(k) => k,
            None => 0,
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
            old(bud).n() >= 2 * c_swap() + c_poll_it() + (c_poll_it() + 1) * *old(room),
        ensures
            kept(s0, *final(self)),
            forall|k: int|
                0 <= k < final(self).entries@.len() && k != i ==> #[trigger] final(self).entries@[k]
                    == old(self).entries@[k],
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            tx_gained(*old(self), *final(self), frames_view(final(out)@.skip(old(out)@.len() as int))),
            final(out)@.len() >= old(out)@.len(),
            final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
            *final(room) <= *old(room),
            old(bud).n() - final(bud).n() <= 2 * c_swap() + c_poll_it() + (c_poll_it() + 1) * (*old(room)
                - *final(room)),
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
        let ghost r0: nat = *room as nat;
        proof {
            lemma_entries_bound(*self);
        }
        let mut e = Entry { id: k, recv: None, send: None, queued: false, released: false };
        self.entries.em_swap_b(k, Ghost(i), &mut e, Tracked(bud));
        let ghost e0 = e;
        proof {
            assert(entry_ok(e, s1.rx_bidi, s1.rx_uni));
        }
        if let Some(mut p) = e.send.take() {
            let cs = &mut self.conn_send;
            poll_stream_b(&mut p, id, cs, room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
            e.send = Some(p);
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
            assert(ne.recv == s1.entries@[i as int].recv);
            if let Some(r) = ne.recv {
                assert(s1.rtr@.insert(id, r.trace()) =~= s1.rtr@);
            }
            lemma_swap(s1, *self, i as int, ne);
            lemma_swap_kept(s0, s1, *self, i as int, ne);
            lemma_tx_grows(s1, *self, i as int, pre.len() as int, o0);
            lemma_part_at(*self, i as int);
            lemma_out_tx_stream(*self, pre.len() as int, o0, out@, id);
            lemma_tx_gained_at(s1, *self, i as int, ne, frames_view(out@.skip(o0.len() as int)));
        }
    }
}

} // verus!
