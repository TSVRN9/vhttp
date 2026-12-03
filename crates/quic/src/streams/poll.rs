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
            old(self).wf(),
            !old(self).failed_spec(),
        ensures
            Self::poll_frames_ensures(*old(self), *final(self), budget, old(out)@, final(out)@),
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
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                kept(s0, *self),
                sends_same(s0, *self),
                out_ok(s0, pre, budget, out@, *room),
                out_tx(*self, pre.len() as int, out@),
                no_piece(out@, pre.len() as int),
            decreases self.entries@.len() - i,
        {
            proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
            proof {
                lemma_id_bound(*self, i as int);
                assert(entry_ok(self.entries@[i as int], self.rx_bidi, self.rx_uni));
            }
            let id = self.entries[i].id;
            let pr = match &self.entries[i].send {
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
                    self.commit_reset_at(i, Ghost(s0), Ghost(pre.len() as int), Ghost(out@));
                }
            }
            i += 1;
        }
    }

    pub(super) fn commit_reset_at(
        &mut self,
        i: usize,
        Ghost(s0): Ghost<Streams>,
        Ghost(n): Ghost<int>,
        Ghost(o): Ghost<Seq<Frame>>,
    )
        requires
            kept(s0, *old(self)),
            sends_same(s0, *old(self)),
            i < old(self).entries@.len(),
            out_tx(*old(self), n, o),
        ensures
            kept(s0, *final(self)),
            sends_same(s0, *final(self)),
            out_tx(*final(self), n, o),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s1 = *self;
        let mut e = Entry { id: 0, recv: None, send: None, queued: false };
        self.entries.set_and_swap(i, &mut e);
        proof {
            assert(entry_ok(e, s1.rx_bidi, s1.rx_uni));
        }
        if let Some(mut p) = e.send.take() {
            p.commit_reset();
            e.send = Some(p);
        }
        let ghost ne = e;
        self.entries.set_and_swap(i, &mut e);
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
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                kept(s0, *self),
                sends_same(s0, *self),
                out_ok(s0, pre, budget, out@, *room),
                out_tx(*self, pre.len() as int, out@),
                no_piece(out@, pre.len() as int),
            decreases self.entries@.len() - i,
        {
            proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
            proof {
                lemma_id_bound(*self, i as int);
                assert(entry_ok(self.entries@[i as int], self.rx_bidi, self.rx_uni));
            }
            let id = self.entries[i].id;
            let ps = match &self.entries[i].recv {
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
                    self.recv_op_at(i, 0, Ghost(s0), Ghost(pre.len() as int), Ghost(out@));
                }
            }
            i += 1;
        }
    }

    /// A control operation on entry `i`'s receiving part: 0 `commit_stop`, 1 `commit_credit`
    /// (if pending), 2 `stop_lost`, 3 `credit_lost`.
    #[verifier::spinoff_prover]
    pub(super) fn recv_op_at(
        &mut self,
        i: usize,
        op: u8,
        Ghost(s0): Ghost<Streams>,
        Ghost(n): Ghost<int>,
        Ghost(o): Ghost<Seq<Frame>>,
    )
        requires
            kept(s0, *old(self)),
            i < old(self).entries@.len(),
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
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s1 = *self;
        let ghost id = self.entries@[i as int].id;
        let mut e = Entry { id: 0, recv: None, send: None, queued: false };
        self.entries.set_and_swap(i, &mut e);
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
        self.entries.set_and_swap(i, &mut e);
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
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                kept(s0, *self),
                sends_same(s0, *self),
                out_ok(s0, pre, budget, out@, *room),
                out_tx(*self, pre.len() as int, out@),
                no_piece(out@, pre.len() as int),
            decreases self.entries@.len() - i,
        {
            let id = self.entries[i].id;
            let pc = match &self.entries[i].recv {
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
                    self.recv_op_at(i, 1, Ghost(s0), Ghost(pre.len() as int), Ghost(out@));
                }
            }
            i += 1;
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
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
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
            proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
            proof {
                lemma_id_bound(*self, i as int);
                assert(entry_ok(self.entries@[i as int], self.rx_bidi, self.rx_uni));
            }
            let open = match &self.entries[i].send {
                Some(p) => match p.state_exec() {
                    SendState::Ready | SendState::Send | SendState::DataSent => true,
                    _ => false,
                },
                None => false,
            };
            if open {
                let ghost sb = *self;
                let ghost ob = out@;
                self.poll_stream_at(i, room, out, Ghost(s0), Ghost(pre), Ghost(budget));
                proof {
                    lemma_skip_split(oa, ob, out@);
                    lemma_tx_gained_trans(sa, sb, *self, frames_view(ob.skip(oa.len() as int)), frames_view(
                        out@.skip(ob.len() as int),
                    ));
                }
            }
            i += 1;
        }
    }

    pub(super) fn poll_stream_at(
        &mut self,
        i: usize,
        room: &mut usize,
        out: &mut Vec<Frame>,
        Ghost(s0): Ghost<Streams>,
        Ghost(pre): Ghost<Seq<Frame>>,
        Ghost(budget): Ghost<nat>,
    )
        requires
            kept(s0, *old(self)),
            i < old(self).entries@.len(),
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
        let id = self.entries[i].id;
        let ghost o0 = out@;
        let mut e = Entry { id: 0, recv: None, send: None, queued: false };
        self.entries.set_and_swap(i, &mut e);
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
        self.entries.set_and_swap(i, &mut e);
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


// ---- The transmit budget (FD-7 lane conn): `poll_frames`'s chain on the budget.

/// One poll round's fixed work: `next_off_b` and `want_b` at height at most 126, and `poll_data_b`'s worker
/// (`c_ack_part()` covers it). The round's copy is at most the room left, added by its callers.
pub open spec fn c_poll_it() -> nat {
    2 * crate::ranges::c_rs() * 127 + c_ack_part()
}

/// A part's per-call height terms within the round's constants.
proof fn lemma_part_room(p: SendStream)
    requires
        p.wf(),
    ensures
        crate::ranges::c_rs() * (p.ht() + 1) <= crate::ranges::c_rs() * 127,
        c_ss1() * (p.ht() + 1) + c_ss2() * crate::ranges::MAX_FLUSH <= c_ack_part(),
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

proof fn lemma_poll_room(b0: nat, u: nat, r0: nat, r: nat, c: nat)
    requires
        b0 >= (r0 + 1) * c,
        b0 - u <= (r0 - r) * c,
        r <= r0,
    ensures
        u >= c,
{
    assert(u >= c) by (nonlinear_arith)
        requires
            b0 >= (r0 + 1) * c,
            b0 - u <= (r0 - r) * c,
            r <= r0,
    ;
}

proof fn lemma_poll_step(b0: nat, u0: nat, u1: nat, r0: nat, r: nat, r1: nat, c: nat)
    requires
        b0 - u0 <= (r0 - r) * c,
        u0 - u1 <= c,
        r1 < r <= r0,
    ensures
        b0 - u1 <= (r0 - r1) * c,
{
    assert(b0 - u1 <= (r0 - r1) * c) by (nonlinear_arith)
        requires
            b0 - u0 <= (r0 - r) * c,
            u0 - u1 <= c,
            r1 < r <= r0,
    ;
}

proof fn lemma_poll_end(b0: nat, u0: nat, u1: nat, r0: nat, r: nat, c: nat)
    requires
        b0 - u0 <= (r0 - r) * c,
        u0 - u1 <= c,
        r <= r0,
    ensures
        b0 - u1 <= (r0 - r + 1) * c,
{
    assert(b0 - u1 <= (r0 - r + 1) * c) by (nonlinear_arith)
        requires
            b0 - u0 <= (r0 - r) * c,
            u0 - u1 <= c,
            r <= r0,
    ;
}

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
        old(bud).n() >= (*old(room) + 1) * (c_poll_it() + *old(room)),
    ensures
        final(p).td_nodes() == old(p).td_nodes(),
        final(p).td_window() == old(p).td_window(),
        final(p).wf(),
        final(cs).wf(),
        final(p).reset_spec() == old(p).reset_spec(),
        final(cs).max_spec() == old(cs).max_spec(),
        final(p).sent_end_spec() - old(p).sent_end_spec() == final(cs).used_spec() - old(cs).used_spec(),
        final(p).sent_end_spec() >= old(p).sent_end_spec(),
        final(p).held_spec() <= old(p).held_spec(),
        out_ok(s0, pre, budget, final(out)@, *final(room)),
        final(out)@.len() >= old(out)@.len(),
        final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
        streamed(final(out)@, old(out)@.len() as int, id, final(p).sent_end_spec()),
        gained(old(p).flight_spec(), final(p).flight_spec(), frames_view(final(out)@.skip(old(out)@.len() as int)), id),
        // Each round: `next_off_b`, `want_b`, `poll_chunk_b` (`c_poll_it()` and at most the room); a sending round
        // shrinks the room, the last round ends the loop.
        *final(room) <= *old(room),
        old(bud).n() - final(bud).n() <= (*old(room) - *final(room) + 1) * (c_poll_it() + *old(room)),
{
    hide(out_ok);
    proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
    proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
    let ghost p0 = *p;
    let ghost c0 = *cs;
    let ghost o0 = out@;
    let ghost r0: nat = *room as nat;
    let ghost b0 = bud.n();
    let ghost cc: nat = c_poll_it() + r0;
    proof {
        assert(out@.subrange(0, o0.len() as int) =~= o0);
        assert(frames_view(o0.skip(o0.len() as int)) =~= Seq::<SpecFrame>::empty());
        lemma_gained_empty(p0.flight_spec(), id);
    }
    loop
        invariant_except_break
            b0 - bud.n() <= (r0 - *room) * cc,
        invariant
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
            cs.max_spec() == c0.max_spec(),
            p.sent_end_spec() - p0.sent_end_spec() == cs.used_spec() - c0.used_spec(),
            p.sent_end_spec() >= p0.sent_end_spec(),
            p.held_spec() <= p0.held_spec(),
            out@.len() >= o0.len(),
            out@.subrange(0, o0.len() as int) == o0,
            streamed(out@, o0.len() as int, id, p.sent_end_spec()),
            gained(p0.flight_spec(), p.flight_spec(), frames_view(out@.skip(o0.len() as int)), id),
            *room <= r0,
            cc == c_poll_it() + r0,
            b0 == old(bud).n(),
            b0 >= (r0 + 1) * cc,
        ensures
            b0 - bud.n() <= (r0 - *room + 1) * cc,
        decreases *room,
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost u0 = bud.n();
        let ghost m0: nat = *room as nat;
        proof {
            lemma_poll_room(b0, u0, r0, m0, cc);
            lemma_part_room(*p);
        }
        // `next_off` Some does not mean `poll_data` sends: loop on what `poll_data` returns.
        let off = match p.next_off_b(Tracked(bud)) {
            Some(o) => o,
            None => {
                proof {
                    lemma_poll_end(b0, u0, bud.n(), r0, m0, cc);
                }
                break;
            },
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
            proof {
                lemma_poll_end(b0, u0, bud.n(), r0, m0, cc);
            }
            break;
        }
        let best = best_fit(*room, hdr, p.want_b(Tracked(bud)));
        let ghost ps = p.sent_end_spec();
        let ghost ob = out@;
        let ghost pf = p.flight_spec();
        if !poll_chunk_b(p, id, off, hdr, best, cs, room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud)) {
            proof {
                lemma_poll_end(b0, u0, bud.n(), r0, m0, cc);
            }
            break;
        }
        proof {
            lemma_poll_step(b0, u0, bud.n(), r0, m0, *room as nat, cc);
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

/// One `poll_data` of `p` at `off`, sized `best`, appended to `out` as a STREAM frame of stream `id` (split from
/// `poll_stream` for the rlimit). `false`: nothing sent, nothing changed.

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
        old(bud).n() >= c_ack_part() + best,
    ensures
        final(p).td_nodes() == old(p).td_nodes(),
        final(p).td_window() == old(p).td_window(),
        final(p).wf(),
        final(cs).wf(),
        final(p).reset_spec() == old(p).reset_spec(),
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
        // `poll_data_b` at height at most 126 (`lemma_ack_cost_le`'s bound covers it).
        old(bud).n() - final(bud).n() <= c_ack_part() + best,
{
    hide(out_ok);
    proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
    proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
    proof {
        cs.lemma_wf();
        lemma_part_room(*p);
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



proof fn lemma_streams_room(b0: nat, u: nat, r0: nat, r: nat, n: nat, i: nat, cp: nat)
    requires
        b0 >= (r0 + n) * (cp + r0),
        b0 - u <= (r0 - r + i) * (cp + r0),
        r <= r0,
        i < n,
    ensures
        u >= (r + 1) * (cp + r),
{
    assert(u >= (r + 1) * (cp + r0)) by (nonlinear_arith)
        requires
            b0 >= (r0 + n) * (cp + r0),
            b0 - u <= (r0 - r + i) * (cp + r0),
            r <= r0,
            i < n,
    ;
    assert((r + 1) * (cp + r) <= (r + 1) * (cp + r0)) by (nonlinear_arith)
        requires
            r <= r0,
    ;
}

proof fn lemma_streams_step(b0: nat, u0: nat, u1: nat, r0: nat, r: nat, r1: nat, i: nat, cp: nat)
    requires
        b0 - u0 <= (r0 - r + i) * (cp + r0),
        u0 - u1 <= (r - r1 + 1) * (cp + r),
        r1 <= r <= r0,
    ensures
        b0 - u1 <= (r0 - r1 + i + 1) * (cp + r0),
{
    assert((r - r1 + 1) * (cp + r) <= (r - r1 + 1) * (cp + r0)) by (nonlinear_arith)
        requires
            r1 <= r <= r0,
    ;
    assert((r0 - r + i) * (cp + r0) + (r - r1 + 1) * (cp + r0) == (r0 - r1 + i + 1) * (cp + r0)) by (nonlinear_arith)
        requires
            r1 <= r <= r0,
    ;
}

/// The streams' rounds from a room within `b` are within `b`'s.
proof fn lemma_poll_mono(r0: nat, rf: nat, n: nat, b: nat, cp: nat)
    requires
        r0 <= b,
        rf <= r0,
    ensures
        (r0 + n) * (cp + r0) <= (b + n) * (cp + b),
        (r0 - rf + n) * (cp + r0) <= (b + n) * (cp + b),
{
    assert((r0 + n) * (cp + r0) <= (b + n) * (cp + b)) by (nonlinear_arith)
        requires
            r0 <= b,
    ;
    assert((r0 - rf + n) * (cp + r0) <= (r0 + n) * (cp + r0)) by (nonlinear_arith)
        requires
            rf <= r0,
    ;
}

// ---- The transmit budget's Streams half.
impl Streams {
    pub(super) fn poll_stream_at_b(
        &mut self,
        i: usize,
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
            old(self).entries@[i as int].send matches Some(p) && !no_data(p.state()),
            sstate(old(self).entries@[i as int]) == sstate(s0.entries@[i as int]),
            out_ok(s0, pre, budget, old(out)@, *old(room)),
            out_tx(*old(self), pre.len() as int, old(out)@),
            old(bud).n() >= (*old(room) + 1) * (c_poll_it() + *old(room)),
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
            old(bud).n() - final(bud).n() <= (*old(room) - *final(room) + 1) * (c_poll_it() + *old(room)),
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
        let id = self.entries[i].id;
        let ghost o0 = out@;
        let mut e = Entry { id: 0, recv: None, send: None, queued: false };
        self.entries.set_and_swap(i, &mut e);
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
        self.entries.set_and_swap(i, &mut e);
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

    pub(super) fn poll_streams_b(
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
            old(bud).n() >= (*old(room) + old(self).entries@.len()) * (c_poll_it() + *old(room)),
        ensures
            kept(s0, *final(self)),
            out_ok(s0, pre, budget, final(out)@, *final(room)),
            out_tx(*final(self), pre.len() as int, final(out)@),
            tx_gained(*old(self), *final(self), frames_view(final(out)@.skip(old(out)@.len() as int))),
            final(out)@.len() >= old(out)@.len(),
            final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
            *final(room) <= *old(room),
            // Each sending stream's rounds telescope on the room; one more round per stream polled.
            old(bud).n() - final(bud).n() <= (*old(room) - *final(room) + old(self).entries@.len()) * (c_poll_it() + *old(room)),
    {
        hide(out_ok);
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost sa = *self;
        let ghost oa = out@;
        let ghost r0: nat = *room as nat;
        let ghost b0 = bud.n();
        let ghost n0 = self.entries@.len();
        proof {
            assert(frames_view(oa.skip(oa.len() as int)) =~= Seq::<SpecFrame>::empty());
            lemma_frame_pieces_none(Seq::<SpecFrame>::empty());
            lemma_tx_gained_same(sa, sa, Seq::<SpecFrame>::empty());
            assert(oa.subrange(0, oa.len() as int) =~= oa);
        }
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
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
                self.entries@.len() == n0,
                i <= n0,
                *room <= r0,
                b0 == old(bud).n(),
                b0 >= (r0 + n0) * (c_poll_it() + r0),
                b0 - bud.n() <= (r0 - *room + i) * (c_poll_it() + r0),
            decreases self.entries@.len() - i,
        {
            proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
            proof {
                lemma_id_bound(*self, i as int);
                assert(entry_ok(self.entries@[i as int], self.rx_bidi, self.rx_uni));
            }
            let open = match &self.entries[i].send {
                Some(p) => match p.state_exec() {
                    SendState::Ready | SendState::Send | SendState::DataSent => true,
                    _ => false,
                },
                None => false,
            };
            let ghost u0 = bud.n();
            let ghost m0: nat = *room as nat;
            if open {
                let ghost sb = *self;
                let ghost ob = out@;
                proof {
                    lemma_streams_room(b0, u0, r0, m0, n0, i as nat, c_poll_it());
                }
                self.poll_stream_at_b(i, room, out, Ghost(s0), Ghost(pre), Ghost(budget), Tracked(bud));
                proof {
                    lemma_streams_step(b0, u0, bud.n(), r0, m0, *room as nat, i as nat, c_poll_it());
                    lemma_skip_split(oa, ob, out@);
                    lemma_tx_gained_trans(sa, sb, *self, frames_view(ob.skip(oa.len() as int)), frames_view(
                        out@.skip(ob.len() as int),
                    ));
                }
            } else {
                proof {
                    lemma_streams_step(b0, u0, u0, r0, m0, m0, i as nat, c_poll_it());
                }
            }
            i += 1;
        }
    }

    #[verifier::spinoff_prover]
    pub fn poll_frames_b(&mut self, budget: usize, out: &mut Vec<Frame>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !old(self).failed_spec(),
            old(bud).n() >= (budget + old(self).n_entries()) * (c_poll_it() + budget),
        ensures
            Self::poll_frames_ensures(*old(self), *final(self), budget, old(out)@, final(out)@),
            // The transmit budget (FD-7 lane conn): per stream polled one round more than its frames' room.
            old(bud).n() - final(bud).n() <= (budget + old(self).n_entries()) * (c_poll_it() + budget),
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
        let ghost rm: nat = room as nat;
        proof {
            reveal(out_ok);
            lemma_poll_mono(rm, 0, sm.entries@.len(), budget as nat, c_poll_it());
            assert(sm.entries@.len() == s0.entries@.len());
        }
        self.poll_streams_b(&mut room, out, Ghost(s0), Ghost(pre), Ghost(b), Tracked(bud));
        proof {
            lemma_poll_mono(rm, room as nat, sm.entries@.len(), budget as nat, c_poll_it());
        }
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
    }
}

} // verus!
