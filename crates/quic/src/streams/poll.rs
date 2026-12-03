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
        let mut e = Entry { id: k, recv: None, send: None, queued: false };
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
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s1 = *self;
        let ghost id = self.entries@[i as int].id;
        proof {
            lemma_entries_bound(*self);
        }
        let mut e = Entry { id: k, recv: None, send: None, queued: false };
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
        let mut e = Entry { id: k, recv: None, send: None, queued: false };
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
            old(bud).n() - final(bud).n() <= 2 * c_swap(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s1 = *self;
        let ghost id = self.entries@[i as int].id;
        proof {
            lemma_entries_bound(*self);
        }
        let mut e = Entry { id: k, recv: None, send: None, queued: false };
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

} // verus!
