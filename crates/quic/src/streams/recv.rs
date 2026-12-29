use super::*;
use super::spent;

verus! {

broadcast use {crate::streams::hist::lemma_tops_self, crate::streams::hist::lemma_tops_steps};

impl Streams {
    /// The exec form of `rfc_stream_frame_check`.
    pub(super) fn check(&self, f: &Frame, id: u64) -> (r: Option<u64>)
        requires
            self.wf(),
            frame_stream_id(f@) == Some(id),
        ensures
            r == rfc_stream_frame_check(self.ids, f@),
            r matches Some(c) ==> stream_check_allowed_err(self.ids, f@, c),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let senders = match f {
            Frame::Stream { .. }
            | Frame::ResetStream { .. }
            | Frame::StreamDataBlocked { .. } => true,
            _ => false,
        };
        match stream_kind(id) {
            StreamKind::ServerBidi => Some(STREAM_STATE_ERROR),
            StreamKind::ServerUni => if senders || !self.ids.local_uni_created(id) {
                Some(STREAM_STATE_ERROR)
            } else {
                None
            },
            StreamKind::ClientUni => if !senders {
                Some(STREAM_STATE_ERROR)
            } else if id / 4 >= self.ids.peer_limit(false) {
                Some(STREAM_LIMIT_ERROR)
            } else {
                None
            },
            StreamKind::ClientBidi => if id / 4 >= self.ids.peer_limit(true) {
                Some(STREAM_LIMIT_ERROR)
            } else {
                None
            },
        }
    }

    /// STREAM or RESET_STREAM `f` to entry `i`'s receiving part, then the connection credit.
    pub(super) fn apply_recv(&mut self, k: u64, Ghost(i): Ghost<usize>, f: &Frame, ev: &mut Vec<StreamEvent>) -> (r: (Result<(), u64>, Ghost<nat>))
        requires
            old(self).wf(),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            frame_wf(f@),
            frame_recv_in(f@) is Some,
            frame_stream_id(f@) == Some(old(self).entries@[i as int].id),
            old(self).entries@[i as int].id % 4 == 0 || old(self).entries@[i as int].id % 4 == 2,
        ensures
            r.0 is Err ==> tidy_kept(*old(self), *final(self)),
            tidy_but(*old(self), *final(self), Some(k)),
            final(self).fins == old(self).fins,
            final(self).released == old(self).released,
            final(self).grants == old(self).grants,
            final(self).ends == old(self).ends,
            final(self).wf(),
            final(self).entries@.len() == old(self).entries@.len(),
            final(self).entries@[i as int].id == old(self).entries@[i as int].id,
            final(self).ids == old(self).ids,
            final(self).removed == old(self).removed,
            final(self).resets == old(self).resets,
            final(self).failed == old(self).failed,
            final(self).tx_held() == old(self).tx_held(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_kept(*old(self), *final(self)),
            grants_kept(*old(self), *final(self)),
            r.0 == rx_outcome(*old(self), f@),
            r.0 is Err ==> final(ev)@ == old(ev)@,
            r.0 is Ok ==> event_views(final(ev)@) == event_views(old(ev)@) + frame_events(
                *old(self),
                *final(self),
                f@,
            ),
            forall|j: u64| #[trigger]
                final(self).rx_trace(j) == rx_trace_after(*old(self), f@, r.0, j),
            tx_kept_but(*old(self), *final(self), None),
            r.1@ <= c_feed(f@) + 2 * c_swap(),
            // Rule 5: the frame's own violation (RFC 9000 §4.1, §4.5), a RESET_STREAM judged as a FIN at its Final Size.
            r.0 matches Err(c) ==> recv_allowed_err(
                old(self).rx_window(k),
                old(self).rx_trace(k),
                frame_end(f@),
                0,
                frame_final(f@),
                old(self).conn_room() as nat,
                c,
            ),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        proof {
            self.lemma_rx_outcome_err(f@);
        }
        let ghost s0 = *self;
        let ghost id = self.entries@[i as int].id;
        let ghost a = self.entries@;
        let mut e = Entry { id: k, recv: None, send: None, queued: false, released: false };
        proof {
            lemma_entries_bound(s0);
        }
        let Ghost(cw1) = self.entries.em_swap(k, Ghost(i), &mut e);
        let ghost e0 = e;
        proof {
            assert(e0 == a[i as int]);
            assert(entry_ok(e0, s0.rx_bidi, s0.rx_uni));
            assert(!s0.removed@.contains(id));
            self.conn_recv.lemma_wf();
        }
        proof {
            lemma_queue_ok(a, s0.q);
            lemma_qinv_facts(a, s0.q@);
            assert(eready(e0) ==> e0.queued);
        }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-4.5
        //# The receiver MUST use the final size of the stream to
        //# account for all bytes sent on the stream in its connection-level flow
        //# controller.
        // The stream reports only the growth of its final size, else high-water mark (`counted`),
        // so duplicate bytes count once; the connection credit we return is what it retired.
        let room = self.conn_recv.limit() - self.conn_counted;
        let (res, dt, enq, Ghost(c)) = feed_entry(&mut e, f, room, ev);
        let xid = e.id;
        let ghost tr = e.recv->0.trace();
        let ghost ne = e;
        let Ghost(cw2) = self.entries.em_swap(k, Ghost(i), &mut e);
        proof {
            assert(self.entries@ == a.update(i as int, ne));
            lemma_tidy_update(s0, *self, i as int, ne);
            lemma_enqueue(s0, i as int, ne, enq);
        }
        // D13: bytes or the FIN left undelivered queue the stream, once.
        if enq {
            self.q.push(xid);
        }
        proof {
            lemma_queue_ok(self.entries@, self.q);
        }
        let r = match res {
            Ok(n) => {
                proof {
                    lemma_recv_ok(s0, i as int, ne, n);
                }
                self.conn_counted = self.conn_counted + n;
                let spent = self.conn_counted >= self.conn_recv.limit();
                let ghost cr0 = self.conn_recv;
                self.conn_recv.on_consumed(dt, spent);
                proof {
                    RecvCredit::lemma_consumed_room(cr0, self.conn_recv, dt, self.conn_counted);
                    spent::lemma_spent_fed(a, i as int, ne, cr0, self.conn_recv, s0.conn_counted, self.conn_counted, dt);
                }
                self.rtr = Ghost(self.rtr@.insert(id, tr));
                proof {
                    assert(forall|j: u64| #[trigger]
                        self.rx_trace(j) == rx_trace_after(s0, f@, Ok(()), j));
                }
                Ok(())
            },
            Err(c) => {
                proof {
                    assert(ne == e0);
                    assert(self.entries@ =~= a);
                }
                Err(c)
            },
        };
        proof {
            assert(ne.send == e0.send);
            if r is Err { lemma_tidy_same(s0, *self); }
            lemma_tidy_update(s0, *self, i as int, ne);
            lemma_told_conn(s0);
            lemma_grants_update(s0, *self, i as int, ne);
            lemma_swap_flight(s0, *self, i as int, ne);
        }
        (r, Ghost(c + cw1 + cw2))
    }

    /// `deliver_some`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn deliver_some_ensures(old: Streams, new: Streams, budget: u64, old_ev: Seq<StreamEvent>, new_ev: Seq<StreamEvent>, r: Ghost<nat>) -> bool {
        // E6 (turns.rs): what waits to be handed over is a delivery nearer.
        &&& turn_served(old, new)
        &&& new.wf()
        &&& !new.failed_spec()
        &&& new.conn_recv_spec().window_spec() == old.conn_recv_spec().window_spec()
        &&& new.tx_held() <= old.tx_held()
        &&& tx_kept_but(old, new, None)
        &&& new.measure() <= old.measure()
        &&& old.stream_backlog_spec() ==> new.measure() < old.measure()
        &&& !old.stream_backlog_spec() ==> new == old && new_ev == old_ev
        // QS-G (G9): the events queued weigh at most the budget plus one (one `Data` event).
        &&& h3s_events_load(ev_pushed(old_ev, new_ev)) <= budget as nat + 1
        &&& r@ <= c_rd() * (budget + budget as nat / (PAGE as nat) + 2) + budget + c_dmap() + c_rempty()
            + c_sfree()
    }

    /// Works the stream at the queue's head (9b2 D13, D10 (e)): pops its id, hands at most `budget` bytes (or its
    /// FIN) to `ev`, frees at most `budget` units of its sending part's teardown slot, re-queues it while bytes, the
    /// FIN or slot nodes are left, and removes the entry once all its parts are terminal and its slot is empty. One
    /// queue entry per call, so the call lowers `measure` while the queue is non-empty. Costs the delivery, the
    /// reaping, the id lookup (`c_find`), the entry's two swaps and the removal's read (`c_swap`), and the entry's removal
    /// (`c_rm`) with its buffers: the
    /// receiving part's ring (`c_rempty`: terminal, so no page) and the sending part's queue (`c_sfree`; its sets and
    /// slot are empty then).
    pub fn deliver_some(&mut self, budget: u64, ev: &mut Vec<StreamEvent>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            !old(self).failed_spec(),
            crate::avl::c_pop() * 127 + 2 <= budget,
            budget >= crate::conn::B_PUMP,
        ensures
            // QS-4b (QS4-R3): the advertised stream windows unchanged.
            inits_kept(*old(self), *final(self)),
            // §4.1, §4.6: the credit record stands.
            grants_kept(*old(self), *final(self)),
            Self::deliver_some_ensures(*old(self), *final(self), budget, old(ev)@, final(ev)@, r),
            // QS-4: the events delivered extend the head stream's receive history (RFC 9000 §3.2); a removal follows
            // its terminal event.
            peer_step(*old(self), *final(self), ev_pushed(old(ev)@, final(ev)@)),
            told_same(*old(self), *final(self)),
            hist_served(*old(self), *final(self)),
            ev_appended(old(ev)@, final(ev)@),
            peer_limits_kept(*old(self), *final(self)),
            // T4: what received frames are judged by is unchanged.
            rx_judges_kept(*old(self), *final(self)),
            local_uni_kept(*old(self), *final(self)),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let ghost ev0 = ev@;
        proof {
            lemma_deliver_none(s0, ev0);
            lemma_ev_load_none(ev0);
        }
        proof {
            lemma_queue_ok(self.entries@, self.q);
            lemma_qinv_facts(self.entries@, self.q@);
            self.q.lemma_len();
        }
        let x = match self.q.front() {
            None => {
                proof {
                    lemma_turn_idle(s0);
                }
                return Ghost(0);
            },
            Some(x) => x,
        };
        let (found, Ghost(i), Ghost(cf)) = self.find(x);
        if !found {
            proof {
                assert(qd(s0.entries@, x));
                let j = choose|j: int| 0 <= j < s0.entries@.len() && (#[trigger] s0.entries@[j]).id == x
                    && s0.entries@[j].queued;
                assert(has_id(s0.entries@, x));
            }
            return Ghost(0);  // unreachable: a queued id is a live entry's (`qinv`)
        }
        proof {
            lemma_entries_bound(s0);
        }
        let k = x;
        let Ghost(c) = self.deliver_at_head(k, Ghost(i), budget, ev);
        let ghost s2 = *self;
        let (Ghost(cr), Ghost(cg0)) = self.gc(k, Ghost(i));
        let ghost cg = cr + cg0;
        proof {
            lemma_gc_one(cg, s2.n_entries(), self.n_entries());
            lemma_tidy_gc(s0, s2, *self, k);
            lemma_deliver_step(s0, s2, *self, x, ev0, ev@);
        }
        // The lookup, then the entry's removal and its buffers (`gc`).
        Ghost(c + cf + cg)
    }

    /// `deliver_some` on entry `i`, the queue's head: pops it, delivers at most `budget` bytes, reaps at most
    /// `budget` units of its slot, and re-queues it while bytes, the FIN or slot nodes are left (split for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn deliver_at_head(&mut self, k: u64, Ghost(i): Ghost<usize>, budget: u64, ev: &mut Vec<StreamEvent>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            !old(self).failed_spec(),
            crate::avl::c_pop() * 127 + 2 <= budget,
            budget >= crate::conn::B_PUMP,
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            old(self).q@.len() > 0,
            old(self).q@[0] == old(self).entries@[i as int].id,
        ensures
            tidy_but(*old(self), *final(self), Some(k)),
            final(self).wf(),
            !final(self).failed_spec(),
            final(self).entries@.len() == old(self).entries@.len(),
            final(self).entries@[i as int].id == old(self).entries@[i as int].id,
            final(self).ids == old(self).ids,
            final(self).removed == old(self).removed,
            final(self).resets == old(self).resets,
            final(self).rx_conn == old(self).rx_conn,
            qs4_head_kept(*old(self), *final(self)),
            told_same(*old(self), *final(self)),
            turn_served(*old(self), *final(self)),
            grants_kept(*old(self), *final(self)),
            final(self).conn_recv_spec().window_spec() == old(self).conn_recv_spec().window_spec(),
            final(self).tx_held() <= old(self).tx_held(),
            tx_kept_but(*old(self), *final(self), None),
            final(self).measure() < old(self).measure(),
            head_step(*old(self), *final(self), old(self).entries@[i as int].id, old(ev)@, final(ev)@),
            h3s_events_load(ev_pushed(old(ev)@, final(ev)@)) <= budget as nat + 1,
            r@ <= c_rd() * (budget + budget as nat / (PAGE as nat) + 2) + 1 + budget + 2 * c_swap(),
    {
        hide(head_step);
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let ghost ev0 = ev@;
        let ghost a = self.entries@;
        let ghost x = a[i as int].id;
        proof {
            lemma_queue_ok(a, s0.q);
            lemma_qinv_facts(a, s0.q@);
            assert(qd(a, x));
            let j = choose|j: int| 0 <= j < a.len() && (#[trigger] a[j]).id == x && a[j].queued;
            assert(entry_ok(a[j], s0.rx_bidi, s0.rx_uni));
            assert(j == i as int);
            assert(entry_ok(a[i as int], s0.rx_bidi, s0.rx_uni));
            self.conn_recv.lemma_wf();
            self.q.lemma_len();
        }
        let _ = self.q.pop();
        let mut e = Entry { id: k, recv: None, send: None, queued: false, released: false };
        proof {
            lemma_entries_bound(s0);
        }
        let Ghost(cw1) = self.entries.em_swap(k, Ghost(i), &mut e);
        let ghost e0 = e;
        let xid = e.id;
        let has_recv = e.recv.is_some();
        let (dt, Ghost(c), ready) = if has_recv {
            deliver_entry(&mut e, budget, ev)
        } else {
            (0, Ghost(0), false)
        };
        let ghost e1 = e;
        // The sending part's slot (D10 (e)).
        let mut td = false;
        let mut cr: Ghost<nat> = Ghost(0);
        if let Some(mut p) = e.send.take() {
            cr = p.reap(budget);
            td = p.has_td();
            e.send = Some(p);
        }
        let Ghost(c2) = cr;
        e.queued = ready || td;
        let ghost ne = e;
        let Ghost(cw2) = self.entries.em_swap(k, Ghost(i), &mut e);
        proof {
            assert(e0 == a[i as int]);
            assert(self.entries@ == a.update(i as int, ne));
            lemma_head_ok(s0, i as int, e1, ne);
            if let Some(p) = ne.send {
                p.lemma_same_but_td(e1.send->0);
            }
        }
        let spent = self.conn_counted >= self.conn_recv.limit();
        let ghost cr0 = self.conn_recv;
        self.conn_recv.on_consumed(dt, spent);
        proof {
            assert(e0 == a[i as int]);
            RecvCredit::lemma_consumed_room(cr0, self.conn_recv, dt, self.conn_counted);
            spent::lemma_spent_fed(a, i as int, ne, cr0, self.conn_recv, self.conn_counted, self.conn_counted, dt);
        }
        if has_recv {
            self.rtr = Ghost(self.rtr@.insert(x, ne.recv->0.trace()));
        }
        self.q.push_if(xid, ready || td);
        proof {
            assert(ids_distinct(a));
            lemma_qinv_set(a, i as int, ne, s0.q@, self.q@);
            lemma_queue_ok(self.entries@, self.q);
            assert forall|j: u64| j != x implies #[trigger] self.rx_spec(j) == s0.rx_spec(j) by {
                assert(self.rx_trace(j) == s0.rx_trace(j));
            }
            lemma_head_measure(s0, *self, i as int, ne);
            assert(stop_of(ne) == stop_of(e0)) by {
                if e0.send is Some {
                    ne.send->0.lemma_same_but_td(e0.send->0);
                }
            }
            lemma_told_conn(s0);
            lemma_grants_update(s0, *self, i as int, ne);
            lemma_swap_flight(s0, *self, i as int, ne);
        }
        proof {
            lemma_tidy_update(s0, *self, i as int, ne);
            lemma_head_step(s0, *self, x, e0.recv->0, ne.recv->0, ev0, ev@, has_recv);
            lemma_turn_served(s0, *self, i as int, budget as nat);
            if !has_recv {
                lemma_ev_load_none(ev0);
            }
        }
        Ghost(c + c2 + cw1 + cw2)
    }

    /// STOP_SENDING or MAX_STREAM_DATA `f` to entry `i`'s sending part.
    #[verifier::spinoff_prover]
    pub(super) fn apply_send(&mut self, k: u64, Ghost(i): Ghost<usize>, f: &Frame, ev: &mut Vec<StreamEvent>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            frame_wf(f@),
            f@ is StopSending || f@ is MaxStreamData,
            frame_stream_id(f@) == Some(old(self).entries@[i as int].id),
            old(self).entries@[i as int].id % 4 == 0 || old(self).entries@[i as int].id % 4 == 3,
        ensures
            tidy_but(*old(self), *final(self), Some(k)),
            told_same(*old(self), *final(self)),
            final(self).fins == old(self).fins,
            final(self).released == old(self).released,
            final(self).grants@ == grants_after(old(self).grants@, f@),
            final(self).ends == old(self).ends,
            final(self).wf(),
            final(self).entries@.len() == old(self).entries@.len(),
            final(self).entries@[i as int].id == old(self).entries@[i as int].id,
            final(self).ids == old(self).ids,
            final(self).removed == old(self).removed,
            final(self).failed == old(self).failed,
            final(self).rx_bidi == old(self).rx_bidi,
            final(self).rx_uni == old(self).rx_uni,
            final(self).conn_recv == old(self).conn_recv,
            // EVCAP-R2b: a fresh reset of a peer bidirectional stream queues its `StopSending` on the receiving part.
            forall|j: u64| #[trigger] final(self).rx_trace(j) == old(self).rx_trace(j) + stop_ins(*old(self), *final(self), f@, j),
            final(self).tx_held() <= old(self).tx_held(),
            final(self).rx_conn == old(self).rx_conn,
            event_views(final(ev)@) == event_views(old(ev)@) + frame_events(
                *old(self),
                *final(self),
                f@,
            ),
            forall|j: u64| #[trigger] old(self).send_reset(j) ==> final(self).send_reset(j),
            forall|j: u64| #[trigger]
                final(self).send_reset(j) && !old(self).send_reset(j) ==> f@ is StopSending
                    && frame_stream_id(f@) == Some(j),
            codes_kept(*old(self), *final(self)),
            stops_from(*old(self), *final(self), iset![f@]),
            forall|j: u64| #[trigger] final(self).reset_ours(j) ==> old(self).reset_ours(j),
            ({
                let e = old(self).entries@[i as int];
                match f@ {
                    SpecFrame::StopSending { stream_id, error_code } => (e.send is Some && (
                    e.send->0.state() is Ready || e.send->0.state() is Send
                        || e.send->0.state() is DataSent)) ==> final(self).reset_code(stream_id)
                        == Some(crate::send_stream::echo_code(error_code)),
                    _ => true,
                }
            }),
            line_kept(old(self).q@, final(self).q@),
            tops_kept(*old(self), *final(self)),
            tx_kept_but(*old(self), *final(self), None),
            // A STOP_SENDING's reset frees the old queue's buffers.
            r@ <= (if f@ is StopSending {
                c_sfree()
            } else {
                0
            }) + 2 * c_swap(),
    {
        let ghost s0 = *self;
        let ghost mut work: nat = 0;
        let ghost id = self.entries@[i as int].id;
        let ghost a = self.entries@;
        let ghost ev0 = ev@;
        let mut e = Entry { id: k, recv: None, send: None, queued: false, released: false };
        proof {
            lemma_entries_bound(s0);
        }
        let Ghost(cw1) = self.entries.em_swap(k, Ghost(i), &mut e);
        let ghost e0 = e;
        proof {
            assert(e0 == a[i as int]);
            lemma_send_pre(s0, i as int);
            assert(entry_ok(e0, s0.rx_bidi, s0.rx_uni));
        }
        let (stop, Ghost(c)) = send_ctl(&mut e, f, ev, Ghost(s0.rx_bidi), Ghost(s0.rx_uni));
        let ghost stop_now = stop;
        proof {
            work = c;
            if stop {
                assert(!s0.resets@.contains_key(id)) by {
                    assert(e0.send->0.reset_spec() is None);
                }
                self.resets = Ghost(self.resets@.insert(id, (crate::send_stream::echo_code(f@->StopSending_error_code), false)));
                assert(iset![f@].contains(SpecFrame::StopSending { stream_id: id, error_code: f@->StopSending_error_code }));
            }
        }
        if let Frame::MaxStreamData { .. } = f {
            self.grants = Ghost(grants_after(s0.grants@, f@));
        }
        // A non-empty slot is queued, for `deliver_some` to reap (D10 (e)).
        let enq = !e.queued && match &e.send {
            Some(p) => p.has_td(),
            None => false,
        };
        if enq {
            e.queued = true;
        }
        let ghost ne = e;
        let xid = e.id;
        let ghost nrtr = match ne.recv {
            Some(r) => s0.rtr@.insert(id, r.trace()),
            None => s0.rtr@,
        };
        self.rtr = Ghost(nrtr);
        proof {
            lemma_reset_enqueue(s0, i as int, ne, enq);
        }
        let Ghost(cw2) = self.entries.em_swap(k, Ghost(i), &mut e);
        if enq {
            self.q.push(xid);
        }
        proof {
            assert(self.entries@ == a.update(i as int, ne));
            lemma_tidy_update(s0, *self, i as int, ne);
            // QS-4b: STOP_SENDING and MAX_STREAM_DATA leave the FIN written as it was.
            assert(fin_of(ne) == fin_of(e0));
            assert(ne.released == a[i as int].released);
            assert(self.released == s0.released);
            lemma_swap(s0, *self, i as int, ne);
            lemma_send_stop_trace(s0, *self, f@, id, e0, ne, stop_now);
            assert(val(ne, 9) <= val(e0, 9));
            let sp = s0.rx_spec(id);
            assert(sp.events.skip(sp.events.len() as int) =~= Seq::<SpecStreamEvent>::empty());
            if self.resets@ == s0.resets@ {
                assert(ev@ == ev0);
                assert(event_views(ev0) + Seq::<SpecStreamEvent>::empty() =~= event_views(ev0));
            } else {
                assert(event_views(ev@) =~= event_views(ev0).push(ev@.last()@));
            }
            assert(sflight(ne) == sflight(e0));
            lemma_swap_flight(s0, *self, i as int, ne);
        }
        Ghost(work + cw1 + cw2)
    }

    /// One of the five stream frames, naming stream `id`. Sets the latch on every `Err`. Returns its cost (`c_srx`).
    pub(super) fn stream_frame(&mut self, f: &Frame, id: u64, ev: &mut Vec<StreamEvent>) -> (r: (Result<(), u64>, Ghost<nat>))
        requires
            old(self).wf(),
            frame_wf(f@),
            frame_stream_id(f@) == Some(id),
        ensures
            tidy_kept(*old(self), *final(self)),
            final(self).wf(),
            r.0 is Err ==> final(self).failed_spec(),
            r.0 is Ok ==> final(self).failed_spec() == old(self).failed_spec(),
            final(self).tx_held() <= old(self).tx_held(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_kept(*old(self), *final(self)),
            rfc_stream_frame_check(old(self).ids_spec(), f@) is Some ==> *final(self) == old(
                self,
            ).latched(),
            frame_post(
                *old(self),
                *final(self),
                f@,
                event_views(old(ev)@),
                event_views(final(ev)@),
                r.0,
            ),
            r.1@ <= c_srx(f@),
            // Rule 5: the direction, creation and limit table (RFC 9000 §4.6, §19.4-§19.13), or the frame's flow control or
            // final size (§4.1, §4.5), a RESET_STREAM judged as a FIN at its Final Size.
            r.0 matches Err(c) ==> stream_check_allowed_err(old(self).ids_spec(), f@, c) || recv_allowed_err(
                old(self).rx_window(id),
                old(self).rx_trace(id),
                frame_end(f@),
                0,
                frame_final(f@),
                old(self).conn_room() as nat,
                c,
            ),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        proof {
            self.lemma_rx_outcome_err(f@);
        }
        let ghost s0 = *self;
        let ghost mut work: nat = 0;
        if let Some(c) = self.check(f, id) {
            self.failed = true;
            proof {
                assert(equiv(s0, *self));
                assert forall|j: u64| #[trigger] self.tx_out(j) == s0.tx_out(j) by {}
                lemma_tidy_same(s0, *self);
                lemma_post_refl(s0, f@, event_views(ev@), Err(c));
                lemma_post_after(s0, s0, *self, f@, event_views(ev@), event_views(ev@), Err(c));
            }
            return (Err(c), Ghost(work));
        }
        proof {
            self.ids.lemma_wf();
        }
        if id % 4 != 3 {
            let Ghost(co) = self.open_to(id);
            proof {
                self.lemma_n_entries();
                lemma_open_le(co, s0.n_entries(), self.n_entries());
                work = work + co;
            }
        }
        let ghost s1 = *self;
        proof {
            self.ids.lemma_wf();
            assert(equiv(s0, s1));
            assert(parts_kept(s0, s1));
            assert forall|j: u64| #[trigger] s1.tx_out(j) == s0.tx_out(j) by {}
        }
        let (r, Ghost(c)) = self.deliver(f, id, ev);
        let ghost s2 = *self;
        if r.is_err() {
            self.failed = true;
        }
        proof {
            work = work + c;
            if s1 == s0 { lemma_tidy_refl(s0); }
            lemma_tidy_same(s2, *self);
            lemma_tidy_trans(s0, s1, s2);
            lemma_tidy_trans(s0, s2, *self);
            lemma_post_before(s0, s1, s2, f@, event_views(old(ev)@), event_views(ev@), r);
            assert(equiv(s2, *self));
            assert(tops_kept(s2, *self));
            assert(tops_kept(s0, s1));
            assert(tops_kept(s0, s2));
            assert forall|j: u64| #[trigger] self.tx_out(j) == s2.tx_out(j) by {}
            lemma_post_after(s0, s2, *self, f@, event_views(old(ev)@), event_views(ev@), r);
        }
        (r, Ghost(work))
    }

    /// A stream frame that passed the table, its stream opened: to the stream's entry, if it
    /// still has one. Returns its cost (`c_srx`).
    pub(super) fn deliver(&mut self, f: &Frame, id: u64, ev: &mut Vec<StreamEvent>) -> (r: (Result<(), u64>, Ghost<nat>))
        requires
            old(self).wf(),
            frame_wf(f@),
            frame_stream_id(f@) == Some(id),
            rfc_stream_frame_check(old(self).ids_spec(), f@) is None,
            id % 4 == 0 || id % 4 == 2 ==> old(self).ids.peer_created_spec(id),
        ensures
            tidy_kept(*old(self), *final(self)),
            final(self).wf(),
            final(self).failed == old(self).failed,
            final(self).tx_held() <= old(self).tx_held(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_kept(*old(self), *final(self)),
            r.0 == rx_outcome(*old(self), f@),
            post_rest(
                *old(self),
                *final(self),
                f@,
                event_views(old(ev)@),
                event_views(final(ev)@),
                r.0,
            ),
            r.1@ <= c_find() + c_srx_at(f@),
            // Rule 5: the frame's own violation (RFC 9000 §4.1, §4.5), a RESET_STREAM judged as a FIN at its Final Size.
            r.0 matches Err(c) ==> recv_allowed_err(
                old(self).rx_window(id),
                old(self).rx_trace(id),
                frame_end(f@),
                0,
                frame_final(f@),
                old(self).conn_room() as nat,
                c,
            ),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        proof {
            self.lemma_rx_outcome_err(f@);
        }
        let ghost s0 = *self;
        let ghost ev0 = ev@;
        let ghost mut work: nat = 0;
        proof {
            self.ids.lemma_wf();
            let sp = s0.rx_spec(id);
            assert(sp.events.skip(sp.events.len() as int) =~= Seq::<SpecStreamEvent>::empty());
            assert(event_views(ev0) + Seq::<SpecStreamEvent>::empty() =~= event_views(ev0));
        }
        let (found, Ghost(i), Ghost(cf)) = self.find(id);
        proof {
            work = work + cf;
        }
        if !found {
            proof {
                assert(frame_recv_in(f@) is Some ==> s0.rtr@.contains_key(id));
            }
            self.note_grant(Ghost(f@));
            proof { lemma_tidy_same(s0, *self); }
            (Ok(()), Ghost(work))
        } else {
            let (r, Ghost(c)) = self.deliver_at(id, Ghost(i), f, ev);
            proof {
                work = work + c;
            }
            (r, Ghost(work))
        }
    }

    /// `deliver` to entry `i`, then `gc`; returns the part's cost and the removal's (`c_srx`).
    #[verifier::spinoff_prover]
    pub(super) fn deliver_at(&mut self, k: u64, Ghost(i): Ghost<usize>, f: &Frame, ev: &mut Vec<StreamEvent>) -> (r: (Result<(), u64>, Ghost<nat>))
        requires
            old(self).wf(),
            frame_wf(f@),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            frame_stream_id(f@) == Some(old(self).entries@[i as int].id),
            rfc_stream_frame_check(old(self).ids_spec(), f@) is None,
        ensures
            tidy_kept(*old(self), *final(self)),
            final(self).wf(),
            final(self).failed == old(self).failed,
            final(self).tx_held() <= old(self).tx_held(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_kept(*old(self), *final(self)),
            r.0 == rx_outcome(*old(self), f@),
            post_rest(
                *old(self),
                *final(self),
                f@,
                event_views(old(ev)@),
                event_views(final(ev)@),
                r.0,
            ),
            r.1@ <= c_srx_at(f@),
            // Rule 5: the frame's own violation (RFC 9000 §4.1, §4.5), a RESET_STREAM judged as a FIN at its Final Size.
            r.0 matches Err(c) ==> recv_allowed_err(
                old(self).rx_window(k),
                old(self).rx_trace(k),
                frame_end(f@),
                0,
                frame_final(f@),
                old(self).conn_room() as nat,
                c,
            ),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        proof {
            self.lemma_rx_outcome_err(f@);
        }
        let ghost s0 = *self;
        let ghost ev0 = ev@;
        let ghost mut work: nat = 0;
        let ghost id = self.entries@[i as int].id;
        proof {
            assert(entry_ok(self.entries@[i as int], self.rx_bidi, self.rx_uni));
            let sp = s0.rx_spec(id);
            assert(sp.events.skip(sp.events.len() as int) =~= Seq::<SpecStreamEvent>::empty());
            assert(event_views(ev0) + Seq::<SpecStreamEvent>::empty() =~= event_views(ev0));
        }
        let r = match f {
            Frame::Stream { .. } | Frame::ResetStream { .. } => {
                let (r, Ghost(c)) = self.apply_recv(k, Ghost(i), f, ev);
                proof {
                    work = work + c;
                }
                r
            },
            Frame::StopSending { .. } | Frame::MaxStreamData { .. } => {
                let Ghost(c) = self.apply_send(k, Ghost(i), f, ev);
                proof {
                    work = work + c;
                }
                Ok(())
            },
            _ => Ok(()),
        };
        let ghost s1 = *self;
        proof {
            if !(f@ is Stream || f@ is ResetStream || f@ is StopSending || f@ is MaxStreamData) { lemma_tidy_weak(s0, *self, k); }
            lemma_part_at(s0, i as int);
            assert forall|j: u64| #[trigger] s1.is_removed(j) == s0.is_removed(j) by {}
            assert forall|b: bool| #[trigger] s1.peer_closed(b) == s0.peer_closed(b) by {}
            assert forall|j: u64| #[trigger] s1.rx_trace(j) == rx_trace_after(s0, f@, r, j) + stop_ins(s0, s1, f@, j) by {
                if f@ is Stream || f@ is ResetStream {
                    assert(stop_ins(s0, s1, f@, j) =~= Seq::<SpecRecvIn>::empty());
                    assert(rx_trace_after(s0, f@, r, j) + Seq::<SpecRecvIn>::empty() =~= rx_trace_after(s0, f@, r, j));
                } else if !(f@ is StopSending || f@ is MaxStreamData) {
                    assert(stop_ins(s0, s1, f@, j) =~= Seq::<SpecRecvIn>::empty());
                    assert(s0.rx_trace(j) + Seq::<SpecRecvIn>::empty() =~= s0.rx_trace(j));
                }
            }
            assert forall|j: u64| #[trigger] s1.reset_ours(j) implies s0.reset_ours(j) by {
                assert(s1.reset_rec(j) is Some);
            }
            assert(post_rest(s0, s1, f@, event_views(ev0), event_views(ev@), r));
            assert(tops_kept(s0, s1));
        }
        if r.is_ok() {
            let Ghost(cg) = self.gc_after(
                k,
                Ghost(i),
                Ghost(s0),
                Ghost(f@),
                Ghost(event_views(ev0)),
                Ghost(event_views(ev@)),
                Ghost(r),
            );
            proof {
                lemma_tidy_gc(s0, s1, *self, k);
                work = work + cg;
            }
        } else {
            assert(tidy_kept(s0, *self));
        }
        (r, Ghost(work))
    }

    /// Records `f`, a frame for a stream with no entry left: a credit frame binds nothing any more.
    pub(super) fn note_grant(&mut self, Ghost(f): Ghost<SpecFrame>)
        requires
            old(self).wf(),
            !(f is MaxData) && !(f is MaxStreams),
            f matches SpecFrame::MaxStreamData { stream_id, .. } ==> created(old(self).ids, stream_id) && !has_id(
                old(self).entries@,
                stream_id,
            ),
        ensures
            final(self).wf(),
            *final(self) == (Streams { grants: Ghost(grants_after(old(self).grants@, f)), ..*old(self) }),
    {
        let ghost s0 = *self;
        self.grants = Ghost(grants_after(s0.grants@, f));
        proof {
            lemma_told_conn(s0);
            lemma_grants_push(s0, *self, f);
        }
    }

    /// `deliver_at`'s `gc` of entry `i` once its frame applied (split for the rlimit).
    pub(super) fn gc_after(
        &mut self,
        k: u64,
        Ghost(i): Ghost<usize>,
        Ghost(s0): Ghost<Streams>,
        Ghost(f): Ghost<SpecFrame>,
        Ghost(ev0): Ghost<Seq<SpecStreamEvent>>,
        Ghost(ev1): Ghost<Seq<SpecStreamEvent>>,
        Ghost(r): Ghost<Result<(), u64>>,
    ) -> (c: Ghost<nat>)
        requires
            old(self).wf(),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            frame_stream_id(f) == Some(old(self).entries@[i as int].id),
            post_rest(s0, *old(self), f, ev0, ev1, r),
            forall|j: u64| #[trigger] old(self).is_removed(j) == s0.is_removed(j),
            forall|b: bool| #[trigger] old(self).peer_closed(b) == s0.peer_closed(b),
        ensures
            tidy_kept(*old(self), *final(self)),
            !final(self).lingers(k),
            final(self).wf(),
            final(self).failed == old(self).failed,
            final(self).tx_held() <= old(self).tx_held(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_kept(*old(self), *final(self)),
            grants_kept(*old(self), *final(self)),
            post_rest(s0, *final(self), f, ev0, ev1, r),
            c@ <= c_swap() + c_gc(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s1 = *self;
        let ghost id = self.entries@[i as int].id;
        let (Ghost(cr), Ghost(cg0)) = self.gc(k, Ghost(i));
        let ghost cg = cr + cg0;
        proof {
            lemma_post_gc(s0, s1, *self, f, id, ev0, ev1, r);
            lemma_gc_one(cg, s1.n_entries(), self.n_entries());
        }
        Ghost(cg)
    }

    /// `on_frame`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn on_frame_ensures(old: Streams, new: Streams, f: &Frame, old_ev: Seq<StreamEvent>, new_ev: Seq<StreamEvent>, r: (Result<(), u64>, Ghost<nat>)) -> bool {
        &&& new.wf()
        &&& r.0 is Err <==> new.failed_spec()
        &&& new.tx_held() <= old.tx_held()
        &&& new.conn_recv_spec().window_spec() == old.conn_recv_spec().window_spec()
        &&& rfc_stream_frame_check(old.ids_spec(), f@) is Some ==> new == old.latched()
        &&& frame_post(
            old,
            new,
            f@,
            event_views(old_ev),
            event_views(new_ev),
            r.0,
        )
        &&& r.1@ <= c_srx(f@)
    }

    /// One frame of types 0x04, 0x05 or 0x08–0x17 from a 1-RTT packet. Its new events go to
    /// `ev`. Any `Err` is a connection error, and sets the latch. Returns its cost (`c_srx`, 9b2 Task 10d).
    pub fn on_frame(&mut self, f: &Frame, ev: &mut Vec<StreamEvent>) -> (r: (Result<(), u64>, Ghost<nat>))
        requires
            old(self).wf(),
            !old(self).failed_spec(),
            frame_wf(f@),
            is_stream_layer_frame(f@),
        ensures
            // QS-4b (QS4-R3): the advertised stream windows unchanged.
            inits_kept(*old(self), *final(self)),
            // T4: the peer opens no stream of ours.
            local_uni_kept(*old(self), *final(self)),
            Self::on_frame_ensures(*old(self), *final(self), f, old(ev)@, final(ev)@, r),
            // Rule 5: the direction, creation and limit table (RFC 9000 §4.6, §19.4-§19.13), or the frame's flow control or
            // final size (§4.1, §4.5), a RESET_STREAM judged as a FIN at its Final Size.
            r.0 matches Err(c) ==> stream_check_allowed_err(old(self).ids_spec(), f@, c) || recv_allowed_err(
                old(self).rx_window(frame_stream_id(f@)->0),
                old(self).rx_trace(frame_stream_id(f@)->0),
                frame_end(f@),
                0,
                frame_final(f@),
                old(self).conn_room() as nat,
                c,
            ),
            // QS-4: the frame's events extend its stream's receive history (RFC 9000 §3.2, §4.6).
            peer_step(*old(self), *final(self), ev_pushed(old(ev)@, final(ev)@)),
            told_same(*old(self), *final(self)),
            hist_step(*old(self), *final(self), iset![f@], None),
            // Master clause A1: an accepted frame's piece is the next one its stream holds.
            r.0 is Ok ==> rx_took(*old(self), *final(self), seq![f@]),
            ev_appended(old(ev)@, final(ev)@),
            peer_limits_kept(*old(self), *final(self)),
            // H34F-R14: the events appended weigh at most the frame's load.
            h3s_events_load(ev_pushed(old(ev)@, final(ev)@)) <= crate::crypto_count::frame_load(f@),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        proof {
            self.lemma_rx_outcome_err(f@);
        }
        let ghost q0 = *self;
        let ghost e0 = ev@;
        let ghost mut work: nat = 0;
        let r = match frame_id(f) {
            Some(id) => {
                let (r, Ghost(c)) = self.stream_frame(f, id, ev);
                proof {
                    work = work + c;
                }
                (r, Ghost(work))
            },
            None => {
                let ghost s0 = *self;
                match f {
                    Frame::MaxData(v) => {
                        self.conn_send.on_max(*v);
                        self.grants = Ghost(grants_after(s0.grants@, f@));
                        proof {
                            lemma_told_conn(s0);
                            lemma_grants_push(s0, *self, f@);
                        }
                    },
                    Frame::MaxStreams { bidi, max } => {
                        self.ids.on_max_streams(*bidi, *max);
                        self.grants = Ghost(grants_after(s0.grants@, f@));
                        proof {
                            assert forall|b: bool| #[trigger] self.ids.peer_opened_spec(b) == s0.ids.peer_opened_spec(b)
                                && self.ids.peer_credit_spec(b) == s0.ids.peer_credit_spec(b) by {}
                            s0.ids.lemma_wf();
                            self.ids.lemma_wf();
                            assert forall|y: u64| #[trigger] created(s0.ids, y) implies created(self.ids, y) by {}
                            lemma_told_conn(s0);
                            lemma_grants_push(s0, *self, f@);
                            lemma_ids_frame(s0, *self);
                        }
                    },
                    // DATA_BLOCKED, STREAMS_BLOCKED: nothing to do (§4.2, §4.6).
                    _ => {},
                }
                proof {
                    s0.ids.lemma_wf();
                    self.ids.lemma_wf();
                    lemma_tidy_same(s0, *self);
                    assert(forall|j: u64| #[trigger] self.rx_trace(j) == s0.rx_trace(j));
                    assert(forall|b: bool| #[trigger] self.peer_closed(b) == s0.peer_closed(b));
                    assert(event_views(ev@) + Seq::<SpecStreamEvent>::empty() =~= event_views(ev@));
                }
                (Ok(()), Ghost(work))
            },
        };
        proof {
            lemma_frame_step(q0, *self, f@, e0, ev@, r.0);
            if r.0 is Ok {
                lemma_frame_took(q0, *self, f@, event_views(e0), event_views(ev@), r.0);
            }
        }
        r
    }
}


// ---- The budget forms (FD-7, T17-template.md): `NAME_b` is `NAME` with its ghost cost ticked on `bud`.
/// The entry `i` at the queue's head: queued and in order (split from `deliver_at_head_b` for the rlimit).
proof fn lemma_head_at(s0: Streams, i: int)
    requires
        s0.wf(),
        0 <= i < s0.entries@.len(),
        s0.q@.len() > 0,
        s0.q@[0] == s0.entries@[i].id,
    ensures
        s0.q.wf(),
        qinv(s0.entries@, s0.q@),
        s0.entries@[i].queued,
        entry_ok(s0.entries@[i], s0.rx_bidi, s0.rx_uni),
{
    reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries);
    let a = s0.entries@;
    let x = a[i].id;
    lemma_queue_ok(a, s0.q);
    lemma_qinv_facts(a, s0.q@);
    assert(qd(a, x));
    let j = choose|j: int| 0 <= j < a.len() && (#[trigger] a[j]).id == x && a[j].queued;
    assert(entry_ok(a[j], s0.rx_bidi, s0.rx_uni));
    assert(j == i);
}

impl Streams {
    /// `deliver_some_b`'s postcondition but its cost, which its ensures states on the budget: `deliver_some_ensures` without `r`.
    pub open spec fn deliver_some_ensures_b(old: Streams, new: Streams, budget: u64, old_ev: Seq<StreamEvent>, new_ev: Seq<StreamEvent>) -> bool {
        // E6 (turns.rs): what waits to be handed over is a delivery nearer.
        &&& turn_served(old, new)
        &&& new.wf()
        &&& !new.failed_spec()
        &&& new.conn_recv_spec().window_spec() == old.conn_recv_spec().window_spec()
        &&& new.tx_held() <= old.tx_held()
        &&& tx_kept_but(old, new, None)
        &&& new.measure() <= old.measure()
        &&& old.stream_backlog_spec() ==> new.measure() < old.measure()
        &&& !old.stream_backlog_spec() ==> new == old && new_ev == old_ev
        // QS-G (G9): the events queued weigh at most the budget ticked for them plus one (one `Data` event).
        &&& h3s_events_load(ev_pushed(old_ev, new_ev)) <= budget as nat + 1
    }

    /// `on_frame_b`'s postcondition but its cost: `on_frame_ensures` without the cost.
    pub open spec fn on_frame_ensures_b(old: Streams, new: Streams, f: &Frame, old_ev: Seq<StreamEvent>, new_ev: Seq<StreamEvent>, r: Result<(), u64>) -> bool {
        &&& new.wf()
        &&& r is Err <==> new.failed_spec()
        &&& new.tx_held() <= old.tx_held()
        &&& new.conn_recv_spec().window_spec() == old.conn_recv_spec().window_spec()
        &&& rfc_stream_frame_check(old.ids_spec(), f@) is Some ==> new == old.latched()
        &&& frame_post(
            old,
            new,
            f@,
            event_views(old_ev),
            event_views(new_ev),
            r,
        )
    }

    pub(super) fn apply_recv_b(&mut self, k: u64, Ghost(i): Ghost<usize>, f: &Frame, ev: &mut Vec<StreamEvent>, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), u64>)
        requires
            old(self).wf(),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            frame_wf(f@),
            frame_recv_in(f@) is Some,
            frame_stream_id(f@) == Some(old(self).entries@[i as int].id),
            old(self).entries@[i as int].id % 4 == 0 || old(self).entries@[i as int].id % 4 == 2,
            old(bud).n() >= c_feed(f@) + 2 * c_swap(),
        ensures
            r is Err ==> tidy_kept(*old(self), *final(self)),
            tidy_but(*old(self), *final(self), Some(k)),
            final(bud).asked() <= old(bud).asked() + 6 * node_bytes::<()>() + feed_ask(f@),
            final(self).fins == old(self).fins,
            final(self).released == old(self).released,
            final(self).grants == old(self).grants,
            final(self).ends == old(self).ends,
            final(self).wf(),
            final(self).entries@.len() == old(self).entries@.len(),
            final(self).entries@[i as int].id == old(self).entries@[i as int].id,
            final(self).ids == old(self).ids,
            final(self).removed == old(self).removed,
            final(self).resets == old(self).resets,
            final(self).failed == old(self).failed,
            final(self).tx_held() == old(self).tx_held(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_kept(*old(self), *final(self)),
            grants_kept(*old(self), *final(self)),
            r == rx_outcome(*old(self), f@),
            r is Err ==> final(ev)@ == old(ev)@,
            r is Ok ==> event_views(final(ev)@) == event_views(old(ev)@) + frame_events(
                *old(self),
                *final(self),
                f@,
            ),
            forall|j: u64| #[trigger]
                final(self).rx_trace(j) == rx_trace_after(*old(self), f@, r, j),
            tx_kept_but(*old(self), *final(self), None),
            old(bud).n() - final(bud).n() <= c_feed(f@) + 2 * c_swap(),
            // Rule 5: the frame's own violation (RFC 9000 §4.1, §4.5), a RESET_STREAM judged as a FIN at its Final Size.
            r matches Err(c) ==> recv_allowed_err(
                old(self).rx_window(k),
                old(self).rx_trace(k),
                frame_end(f@),
                0,
                frame_final(f@),
                old(self).conn_room() as nat,
                c,
            ),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        proof {
            self.lemma_rx_outcome_err(f@);
        }
        let ghost s0 = *self;
        let ghost id = self.entries@[i as int].id;
        let ghost a = self.entries@;
        let mut e = Entry { id: k, recv: None, send: None, queued: false, released: false };
        proof {
            lemma_entries_bound(s0);
        }
        self.entries.em_swap_b(k, Ghost(i), &mut e, Tracked(bud));
        let ghost e0 = e;
        proof {
            assert(e0 == a[i as int]);
            assert(entry_ok(e0, s0.rx_bidi, s0.rx_uni));
            assert(!s0.removed@.contains(id));
            self.conn_recv.lemma_wf();
        }
        proof {
            lemma_queue_ok(a, s0.q);
            lemma_qinv_facts(a, s0.q@);
            assert(eready(e0) ==> e0.queued);
        }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-4.5
        //# The receiver MUST use the final size of the stream to
        //# account for all bytes sent on the stream in its connection-level flow
        //# controller.
        // The stream reports only the growth of its final size, else high-water mark (`counted`),
        // so duplicate bytes count once; the connection credit we return is what it retired.
        let room = self.conn_recv.limit() - self.conn_counted;
        let (res, dt, enq) = feed_entry_b(&mut e, f, room, ev, Tracked(bud));
        let xid = e.id;
        let ghost tr = e.recv->0.trace();
        let ghost ne = e;
        self.entries.em_swap_b(k, Ghost(i), &mut e, Tracked(bud));
        proof {
            assert(self.entries@ == a.update(i as int, ne));
            lemma_tidy_update(s0, *self, i as int, ne);
            lemma_enqueue(s0, i as int, ne, enq);
        }
        // D13: bytes or the FIN left undelivered queue the stream, once.
        if enq {
            self.q.push(xid);
        }
        proof {
            lemma_queue_ok(self.entries@, self.q);
        }
        let r = match res {
            Ok(n) => {
                proof {
                    lemma_recv_ok(s0, i as int, ne, n);
                }
                self.conn_counted = self.conn_counted + n;
                let spent = self.conn_counted >= self.conn_recv.limit();
                let ghost cr0 = self.conn_recv;
                self.conn_recv.on_consumed(dt, spent);
                proof {
                    RecvCredit::lemma_consumed_room(cr0, self.conn_recv, dt, self.conn_counted);
                    spent::lemma_spent_fed(a, i as int, ne, cr0, self.conn_recv, s0.conn_counted, self.conn_counted, dt);
                }
                self.rtr = Ghost(self.rtr@.insert(id, tr));
                proof {
                    assert(forall|j: u64| #[trigger]
                        self.rx_trace(j) == rx_trace_after(s0, f@, Ok(()), j));
                }
                Ok(())
            },
            Err(c) => {
                proof {
                    assert(ne == e0);
                    assert(self.entries@ =~= a);
                }
                Err(c)
            },
        };
        proof {
            assert(ne.send == e0.send);
            if r is Err { lemma_tidy_same(s0, *self); }
            lemma_tidy_update(s0, *self, i as int, ne);
            lemma_told_conn(s0);
            lemma_grants_update(s0, *self, i as int, ne);
            lemma_swap_flight(s0, *self, i as int, ne);
        }
        r
    }

    #[verifier::spinoff_prover]
    pub(super) fn deliver_at_head_b(&mut self, k: u64, Ghost(i): Ghost<usize>, budget: u64, ev: &mut Vec<StreamEvent>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !old(self).failed_spec(),
            crate::avl::c_pop() * 127 + 2 <= budget,
            budget >= crate::conn::B_PUMP,
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            old(self).q@.len() > 0,
            old(self).q@[0] == old(self).entries@[i as int].id,
            old(bud).n() >= c_rd() * (budget + budget as nat / (PAGE as nat) + 2) + 1 + budget + 2 * c_swap(),
        ensures
            tidy_but(*old(self), *final(self), Some(k)),
            final(bud).asked() <= old(bud).asked() + 6 * node_bytes::<()>() + budget,
            final(self).wf(),
            !final(self).failed_spec(),
            final(self).entries@.len() == old(self).entries@.len(),
            final(self).entries@[i as int].id == old(self).entries@[i as int].id,
            final(self).ids == old(self).ids,
            final(self).removed == old(self).removed,
            final(self).resets == old(self).resets,
            final(self).rx_conn == old(self).rx_conn,
            qs4_head_kept(*old(self), *final(self)),
            told_same(*old(self), *final(self)),
            turn_served(*old(self), *final(self)),
            grants_kept(*old(self), *final(self)),
            final(self).conn_recv_spec().window_spec() == old(self).conn_recv_spec().window_spec(),
            final(self).tx_held() <= old(self).tx_held(),
            tx_kept_but(*old(self), *final(self), None),
            final(self).measure() < old(self).measure(),
            head_step(*old(self), *final(self), old(self).entries@[i as int].id, old(ev)@, final(ev)@),
            h3s_events_load(ev_pushed(old(ev)@, final(ev)@)) <= budget as nat + 1,
            old(bud).n() - final(bud).n() <= c_rd() * (budget + budget as nat / (PAGE as nat) + 2) + 1 + budget + 2 * c_swap(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let ghost ev0 = ev@;
        let ghost a = self.entries@;
        let ghost x = a[i as int].id;
        proof {
            lemma_head_at(s0, i as int);
            self.conn_recv.lemma_wf();
            self.q.lemma_len();
        }
        let _ = self.q.pop();
        let mut e = Entry { id: k, recv: None, send: None, queued: false, released: false };
        proof {
            lemma_entries_bound(s0);
        }
        self.entries.em_swap_b(k, Ghost(i), &mut e, Tracked(bud));
        let ghost e0 = e;
        let xid = e.id;
        let has_recv = e.recv.is_some();
        let (dt, ready) = if has_recv {
            deliver_entry_b(&mut e, budget, ev, Tracked(bud))
        } else {
            (0, false)
        };
        let ghost e1 = e;
        // The sending part's slot (D10 (e)).
        let mut td = false;
        if let Some(mut p) = e.send.take() {
            p.reap_b(budget, Tracked(bud));
            td = p.has_td();
            e.send = Some(p);
        }
        e.queued = ready || td;
        let ghost ne = e;
        self.entries.em_swap_b(k, Ghost(i), &mut e, Tracked(bud));
        proof {
            assert(e0 == a[i as int]);
            assert(self.entries@ == a.update(i as int, ne));
            lemma_head_ok(s0, i as int, e1, ne);
            if let Some(p) = ne.send {
                p.lemma_same_but_td(e1.send->0);
            }
        }
        let spent = self.conn_counted >= self.conn_recv.limit();
        let ghost cr0 = self.conn_recv;
        self.conn_recv.on_consumed(dt, spent);
        proof {
            assert(e0 == a[i as int]);
            RecvCredit::lemma_consumed_room(cr0, self.conn_recv, dt, self.conn_counted);
            spent::lemma_spent_fed(a, i as int, ne, cr0, self.conn_recv, self.conn_counted, self.conn_counted, dt);
        }
        if has_recv {
            self.rtr = Ghost(self.rtr@.insert(x, ne.recv->0.trace()));
        }
        self.q.push_if(xid, ready || td);
        proof {
            assert(ids_distinct(a));
            lemma_qinv_set(a, i as int, ne, s0.q@, self.q@);
            lemma_queue_ok(self.entries@, self.q);
            assert forall|j: u64| j != x implies #[trigger] self.rx_spec(j) == s0.rx_spec(j) by {
                assert(self.rx_trace(j) == s0.rx_trace(j));
            }
            lemma_head_measure(s0, *self, i as int, ne);
            assert(stop_of(ne) == stop_of(e0)) by {
                if e0.send is Some {
                    ne.send->0.lemma_same_but_td(e0.send->0);
                }
            }
            lemma_told_conn(s0);
            lemma_grants_update(s0, *self, i as int, ne);
            lemma_swap_flight(s0, *self, i as int, ne);
        }
        proof {
            lemma_tidy_update(s0, *self, i as int, ne);
            lemma_head_step(s0, *self, x, e0.recv->0, ne.recv->0, ev0, ev@, has_recv);
            lemma_turn_served(s0, *self, i as int, budget as nat);
            if !has_recv {
                lemma_ev_load_none(ev0);
            }
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn apply_send_b(&mut self, k: u64, Ghost(i): Ghost<usize>, f: &Frame, ev: &mut Vec<StreamEvent>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            frame_wf(f@),
            f@ is StopSending || f@ is MaxStreamData,
            frame_stream_id(f@) == Some(old(self).entries@[i as int].id),
            old(self).entries@[i as int].id % 4 == 0 || old(self).entries@[i as int].id % 4 == 3,
            old(bud).n() >= (if f@ is StopSending {
                c_sfree()
            } else {
                0
            }) + 2 * c_swap(),
        ensures
            tidy_but(*old(self), *final(self), Some(k)),
            told_same(*old(self), *final(self)),
            final(bud).asked() <= old(bud).asked() + 6 * node_bytes::<()>(),
            final(self).fins == old(self).fins,
            final(self).released == old(self).released,
            final(self).grants@ == grants_after(old(self).grants@, f@),
            final(self).ends == old(self).ends,
            final(self).wf(),
            final(self).entries@.len() == old(self).entries@.len(),
            final(self).entries@[i as int].id == old(self).entries@[i as int].id,
            final(self).ids == old(self).ids,
            final(self).removed == old(self).removed,
            final(self).failed == old(self).failed,
            final(self).rx_bidi == old(self).rx_bidi,
            final(self).rx_uni == old(self).rx_uni,
            final(self).conn_recv == old(self).conn_recv,
            // EVCAP-R2b: a fresh reset of a peer bidirectional stream queues its `StopSending` on the receiving part.
            forall|j: u64| #[trigger] final(self).rx_trace(j) == old(self).rx_trace(j) + stop_ins(*old(self), *final(self), f@, j),
            final(self).tx_held() <= old(self).tx_held(),
            final(self).rx_conn == old(self).rx_conn,
            event_views(final(ev)@) == event_views(old(ev)@) + frame_events(
                *old(self),
                *final(self),
                f@,
            ),
            forall|j: u64| #[trigger] old(self).send_reset(j) ==> final(self).send_reset(j),
            forall|j: u64| #[trigger]
                final(self).send_reset(j) && !old(self).send_reset(j) ==> f@ is StopSending
                    && frame_stream_id(f@) == Some(j),
            codes_kept(*old(self), *final(self)),
            stops_from(*old(self), *final(self), iset![f@]),
            forall|j: u64| #[trigger] final(self).reset_ours(j) ==> old(self).reset_ours(j),
            ({
                let e = old(self).entries@[i as int];
                match f@ {
                    SpecFrame::StopSending { stream_id, error_code } => (e.send is Some && (
                    e.send->0.state() is Ready || e.send->0.state() is Send
                        || e.send->0.state() is DataSent)) ==> final(self).reset_code(stream_id)
                        == Some(crate::send_stream::echo_code(error_code)),
                    _ => true,
                }
            }),
            line_kept(old(self).q@, final(self).q@),
            tops_kept(*old(self), *final(self)),
            tx_kept_but(*old(self), *final(self), None),
            // A STOP_SENDING's reset frees the old queue's buffers.
            old(bud).n() - final(bud).n() <= (if f@ is StopSending {
                c_sfree()
            } else {
                0
            }) + 2 * c_swap(),
    {
        let ghost s0 = *self;
        let ghost id = self.entries@[i as int].id;
        let ghost a = self.entries@;
        let ghost ev0 = ev@;
        let mut e = Entry { id: k, recv: None, send: None, queued: false, released: false };
        proof {
            lemma_entries_bound(s0);
        }
        self.entries.em_swap_b(k, Ghost(i), &mut e, Tracked(bud));
        let ghost e0 = e;
        proof {
            assert(e0 == a[i as int]);
            lemma_send_pre(s0, i as int);
            assert(entry_ok(e0, s0.rx_bidi, s0.rx_uni));
        }
        let stop = send_ctl_b(&mut e, f, ev, Ghost(s0.rx_bidi), Ghost(s0.rx_uni), Tracked(bud));
        let ghost stop_now = stop;
        proof {
            if stop {
                assert(!s0.resets@.contains_key(id)) by {
                    assert(e0.send->0.reset_spec() is None);
                }
                self.resets = Ghost(self.resets@.insert(id, (crate::send_stream::echo_code(f@->StopSending_error_code), false)));
                assert(iset![f@].contains(SpecFrame::StopSending { stream_id: id, error_code: f@->StopSending_error_code }));
            }
        }
        if let Frame::MaxStreamData { .. } = f {
            self.grants = Ghost(grants_after(s0.grants@, f@));
        }
        // A non-empty slot is queued, for `deliver_some` to reap (D10 (e)).
        let enq = !e.queued && match &e.send {
            Some(p) => p.has_td(),
            None => false,
        };
        if enq {
            e.queued = true;
        }
        let ghost ne = e;
        let xid = e.id;
        let ghost nrtr = match ne.recv {
            Some(r) => s0.rtr@.insert(id, r.trace()),
            None => s0.rtr@,
        };
        self.rtr = Ghost(nrtr);
        proof {
            lemma_reset_enqueue(s0, i as int, ne, enq);
        }
        self.entries.em_swap_b(k, Ghost(i), &mut e, Tracked(bud));
        if enq {
            self.q.push(xid);
        }
        proof {
            assert(self.entries@ == a.update(i as int, ne));
            lemma_tidy_update(s0, *self, i as int, ne);
            // QS-4b: STOP_SENDING and MAX_STREAM_DATA leave the FIN written as it was.
            assert(fin_of(ne) == fin_of(e0));
            assert(ne.released == a[i as int].released);
            assert(self.released == s0.released);
            lemma_swap(s0, *self, i as int, ne);
            lemma_send_stop_trace(s0, *self, f@, id, e0, ne, stop_now);
            assert(val(ne, 9) <= val(e0, 9));
            let sp = s0.rx_spec(id);
            assert(sp.events.skip(sp.events.len() as int) =~= Seq::<SpecStreamEvent>::empty());
            if self.resets@ == s0.resets@ {
                assert(ev@ == ev0);
                assert(event_views(ev0) + Seq::<SpecStreamEvent>::empty() =~= event_views(ev0));
            } else {
                assert(event_views(ev@) =~= event_views(ev0).push(ev@.last()@));
            }
            lemma_swap_flight(s0, *self, i as int, ne);
        }
    }

    pub(super) fn stream_frame_b(&mut self, f: &Frame, id: u64, ev: &mut Vec<StreamEvent>, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), u64>)
        requires
            old(self).wf(),
            frame_wf(f@),
            frame_stream_id(f@) == Some(id),
            old(bud).n() >= c_srx(f@),
        ensures
            tidy_kept(*old(self), *final(self)),
            final(bud).asked() + final(self).open_ask() <= old(bud).asked() + old(self).open_ask() + 6 * node_bytes::<()>() + feed_ask(f@),
            final(self).wf(),
            r is Err ==> final(self).failed_spec(),
            r is Ok ==> final(self).failed_spec() == old(self).failed_spec(),
            final(self).tx_held() <= old(self).tx_held(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_kept(*old(self), *final(self)),
            rfc_stream_frame_check(old(self).ids_spec(), f@) is Some ==> *final(self) == old(
                self,
            ).latched(),
            frame_post(
                *old(self),
                *final(self),
                f@,
                event_views(old(ev)@),
                event_views(final(ev)@),
                r,
            ),
            old(bud).n() - final(bud).n() <= c_srx(f@),
            old(bud).n() + final(self).open_debt() <= final(bud).n() + c_sframe(f@) + old(self).open_debt(),
            // Rule 5: the direction, creation and limit table (RFC 9000 §4.6, §19.4-§19.13), or the frame's flow control or
            // final size (§4.1, §4.5), a RESET_STREAM judged as a FIN at its Final Size.
            r matches Err(c) ==> stream_check_allowed_err(old(self).ids_spec(), f@, c) || recv_allowed_err(
                old(self).rx_window(id),
                old(self).rx_trace(id),
                frame_end(f@),
                0,
                frame_final(f@),
                old(self).conn_room() as nat,
                c,
            ),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        proof {
            self.lemma_rx_outcome_err(f@);
        }
        let ghost s0 = *self;
        let ghost b0 = bud.n();
        if let Some(c) = self.check(f, id) {
            self.failed = true;
            proof {
                assert(equiv(s0, *self));
                assert forall|j: u64| #[trigger] self.tx_out(j) == s0.tx_out(j) by {}
                lemma_tidy_same(s0, *self);
                lemma_post_refl(s0, f@, event_views(ev@), Err(c));
                lemma_post_after(s0, s0, *self, f@, event_views(ev@), event_views(ev@), Err(c));
            }
            return Err(c);
        }
        proof {
            self.ids.lemma_wf();
        }
        if id % 4 != 3 {
            self.open_to_b(id, Tracked(bud));
            proof {
                self.lemma_n_entries();
                lemma_open_le_b(b0, bud.n(), s0.n_entries(), self.n_entries());
            }
        }
        let ghost s1 = *self;
        proof {
            self.ids.lemma_wf();
            assert(equiv(s0, s1));
            assert(parts_kept(s0, s1));
            assert forall|j: u64| #[trigger] s1.tx_out(j) == s0.tx_out(j) by {}
        }
        let r = self.deliver_b(f, id, ev, Tracked(bud));
        let ghost s2 = *self;
        if r.is_err() {
            self.failed = true;
        }
        proof {
            if s1 == s0 { lemma_tidy_refl(s0); }
            lemma_tidy_same(s2, *self);
            lemma_tidy_trans(s0, s1, s2);
            lemma_tidy_trans(s0, s2, *self);
            lemma_post_before(s0, s1, s2, f@, event_views(old(ev)@), event_views(ev@), r);
            assert(equiv(s2, *self));
            assert(tops_kept(s2, *self));
            assert(tops_kept(s0, s1));
            assert(tops_kept(s0, s2));
            assert forall|j: u64| #[trigger] self.tx_out(j) == s2.tx_out(j) by {}
            lemma_post_after(s0, s2, *self, f@, event_views(old(ev)@), event_views(ev@), r);
        }
        r
    }

    pub(super) fn deliver_b(&mut self, f: &Frame, id: u64, ev: &mut Vec<StreamEvent>, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), u64>)
        requires
            old(self).wf(),
            frame_wf(f@),
            frame_stream_id(f@) == Some(id),
            rfc_stream_frame_check(old(self).ids_spec(), f@) is None,
            id % 4 == 0 || id % 4 == 2 ==> old(self).ids.peer_created_spec(id),
            old(bud).n() >= c_find() + c_srx_at(f@),
        ensures
            tidy_kept(*old(self), *final(self)),
            final(bud).asked() <= old(bud).asked() + 6 * node_bytes::<()>() + feed_ask(f@),
            final(self).wf(),
            final(self).failed == old(self).failed,
            final(self).tx_held() <= old(self).tx_held(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_kept(*old(self), *final(self)),
            r == rx_outcome(*old(self), f@),
            post_rest(
                *old(self),
                *final(self),
                f@,
                event_views(old(ev)@),
                event_views(final(ev)@),
                r,
            ),
            old(bud).n() - final(bud).n() <= c_find() + c_srx_at(f@),
            opened_kept(*old(self), *final(self)),
            // Rule 5: the frame's own violation (RFC 9000 §4.1, §4.5), a RESET_STREAM judged as a FIN at its Final Size.
            r matches Err(c) ==> recv_allowed_err(
                old(self).rx_window(id),
                old(self).rx_trace(id),
                frame_end(f@),
                0,
                frame_final(f@),
                old(self).conn_room() as nat,
                c,
            ),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        proof {
            self.lemma_rx_outcome_err(f@);
        }
        let ghost s0 = *self;
        let ghost ev0 = ev@;
        proof {
            self.ids.lemma_wf();
            let sp = s0.rx_spec(id);
            assert(sp.events.skip(sp.events.len() as int) =~= Seq::<SpecStreamEvent>::empty());
            assert(event_views(ev0) + Seq::<SpecStreamEvent>::empty() =~= event_views(ev0));
        }
        let (found, Ghost(i)) = self.find_b(id, Tracked(bud));
        if !found {
            proof {
                assert(frame_recv_in(f@) is Some ==> s0.rtr@.contains_key(id));
            }
            self.note_grant(Ghost(f@));
            proof { lemma_tidy_same(s0, *self); }
            Ok(())
        } else {
            self.deliver_at_b(id, Ghost(i), f, ev, Tracked(bud))
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn deliver_at_b(&mut self, k: u64, Ghost(i): Ghost<usize>, f: &Frame, ev: &mut Vec<StreamEvent>, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), u64>)
        requires
            old(self).wf(),
            frame_wf(f@),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            frame_stream_id(f@) == Some(old(self).entries@[i as int].id),
            rfc_stream_frame_check(old(self).ids_spec(), f@) is None,
            old(bud).n() >= c_srx_at(f@),
        ensures
            tidy_kept(*old(self), *final(self)),
            final(bud).asked() <= old(bud).asked() + 6 * node_bytes::<()>() + feed_ask(f@),
            final(self).wf(),
            final(self).failed == old(self).failed,
            final(self).tx_held() <= old(self).tx_held(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_kept(*old(self), *final(self)),
            r == rx_outcome(*old(self), f@),
            post_rest(
                *old(self),
                *final(self),
                f@,
                event_views(old(ev)@),
                event_views(final(ev)@),
                r,
            ),
            old(bud).n() - final(bud).n() <= c_srx_at(f@),
            opened_kept(*old(self), *final(self)),
            // Rule 5: the frame's own violation (RFC 9000 §4.1, §4.5), a RESET_STREAM judged as a FIN at its Final Size.
            r matches Err(c) ==> recv_allowed_err(
                old(self).rx_window(k),
                old(self).rx_trace(k),
                frame_end(f@),
                0,
                frame_final(f@),
                old(self).conn_room() as nat,
                c,
            ),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        proof {
            self.lemma_rx_outcome_err(f@);
        }
        let ghost s0 = *self;
        let ghost ev0 = ev@;
        let ghost id = self.entries@[i as int].id;
        proof {
            assert(entry_ok(self.entries@[i as int], self.rx_bidi, self.rx_uni));
            let sp = s0.rx_spec(id);
            assert(sp.events.skip(sp.events.len() as int) =~= Seq::<SpecStreamEvent>::empty());
            assert(event_views(ev0) + Seq::<SpecStreamEvent>::empty() =~= event_views(ev0));
        }
        let r = match f {
            Frame::Stream { .. } | Frame::ResetStream { .. } => {
                self.apply_recv_b(k, Ghost(i), f, ev, Tracked(bud))
            },
            Frame::StopSending { .. } | Frame::MaxStreamData { .. } => {
                self.apply_send_b(k, Ghost(i), f, ev, Tracked(bud));
                Ok(())
            },
            _ => Ok(()),
        };
        let ghost s1 = *self;
        proof {
            if !(f@ is Stream || f@ is ResetStream || f@ is StopSending || f@ is MaxStreamData) { lemma_tidy_weak(s0, *self, k); }
            lemma_part_at(s0, i as int);
            assert forall|j: u64| #[trigger] s1.is_removed(j) == s0.is_removed(j) by {}
            assert forall|b: bool| #[trigger] s1.peer_closed(b) == s0.peer_closed(b) by {}
            assert forall|j: u64| #[trigger] s1.rx_trace(j) == rx_trace_after(s0, f@, r, j) + stop_ins(s0, s1, f@, j) by {
                if f@ is Stream || f@ is ResetStream {
                    assert(stop_ins(s0, s1, f@, j) =~= Seq::<SpecRecvIn>::empty());
                    assert(rx_trace_after(s0, f@, r, j) + Seq::<SpecRecvIn>::empty() =~= rx_trace_after(s0, f@, r, j));
                } else if !(f@ is StopSending || f@ is MaxStreamData) {
                    assert(stop_ins(s0, s1, f@, j) =~= Seq::<SpecRecvIn>::empty());
                    assert(s0.rx_trace(j) + Seq::<SpecRecvIn>::empty() =~= s0.rx_trace(j));
                }
            }
            assert forall|j: u64| #[trigger] s1.reset_ours(j) implies s0.reset_ours(j) by {
                assert(s1.reset_rec(j) is Some);
            }
            assert(post_rest(s0, s1, f@, event_views(ev0), event_views(ev@), r));
            assert(tops_kept(s0, s1));
        }
        if r.is_ok() {
            self.gc_after_b(
                k,
                Ghost(i),
                Ghost(s0),
                Ghost(f@),
                Ghost(event_views(ev0)),
                Ghost(event_views(ev@)),
                Ghost(r),
                Tracked(bud),
            );
            proof { lemma_tidy_gc(s0, s1, *self, k); }
        } else {
            assert(tidy_kept(s0, *self));
        }
        r
    }

    pub(super) fn gc_after_b(
        &mut self,
        k: u64,
        Ghost(i): Ghost<usize>,
        Ghost(s0): Ghost<Streams>,
        Ghost(f): Ghost<SpecFrame>,
        Ghost(ev0): Ghost<Seq<SpecStreamEvent>>,
        Ghost(ev1): Ghost<Seq<SpecStreamEvent>>,
        Ghost(r): Ghost<Result<(), u64>>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            frame_stream_id(f) == Some(old(self).entries@[i as int].id),
            post_rest(s0, *old(self), f, ev0, ev1, r),
            forall|j: u64| #[trigger] old(self).is_removed(j) == s0.is_removed(j),
            forall|b: bool| #[trigger] old(self).peer_closed(b) == s0.peer_closed(b),
            old(bud).n() >= c_swap() + c_gc(),
        ensures
            tidy_kept(*old(self), *final(self)),
            !final(self).lingers(k),
            final(bud).asked() <= old(bud).asked(),
            final(self).wf(),
            final(self).failed == old(self).failed,
            final(self).tx_held() <= old(self).tx_held(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_kept(*old(self), *final(self)),
            grants_kept(*old(self), *final(self)),
            post_rest(s0, *final(self), f, ev0, ev1, r),
            old(bud).n() - final(bud).n() <= c_swap() + c_gc(),
            opened_kept(*old(self), *final(self)),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s1 = *self;
        let ghost id = self.entries@[i as int].id;
        let ghost b0 = bud.n();
        self.gc_b(k, Ghost(i), Tracked(bud));
        proof {
            lemma_post_gc(s0, s1, *self, f, id, ev0, ev1, r);
            lemma_gc_one_b(b0, bud.n(), s1.n_entries(), self.n_entries());
        }
    }

    pub fn deliver_some_b(&mut self, budget: u64, ev: &mut Vec<StreamEvent>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !old(self).failed_spec(),
            crate::avl::c_pop() * 127 + 2 <= budget,
            budget >= crate::conn::B_PUMP,
            old(bud).n() >= c_rd() * (budget + budget as nat / (PAGE as nat) + 2) + budget + c_dmap()
                + c_rempty() + c_sfree(),
        ensures
            final(bud).asked() <= old(bud).asked() + 6 * node_bytes::<()>() + budget,
            // QS-4b (QS4-R3): the advertised stream windows unchanged.
            inits_kept(*old(self), *final(self)),
            // §4.1, §4.6: the credit record stands.
            grants_kept(*old(self), *final(self)),
            Self::deliver_some_ensures_b(*old(self), *final(self), budget, old(ev)@, final(ev)@),
            old(bud).n() - final(bud).n() <= c_rd() * (budget + budget as nat / (PAGE as nat) + 2) + budget
                + c_dmap() + c_rempty() + c_sfree(),
            // QS-4: as `deliver_some`.
            peer_step(*old(self), *final(self), ev_pushed(old(ev)@, final(ev)@)),
            told_same(*old(self), *final(self)),
            hist_served(*old(self), *final(self)),
            ev_appended(old(ev)@, final(ev)@),
            peer_limits_kept(*old(self), *final(self)),
            // T4: what received frames are judged by is unchanged.
            rx_judges_kept(*old(self), *final(self)),
            local_uni_kept(*old(self), *final(self)),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let ghost ev0 = ev@;
        proof {
            lemma_deliver_none(s0, ev0);
            lemma_ev_load_none(ev0);
        }
        proof {
            lemma_queue_ok(self.entries@, self.q);
            lemma_qinv_facts(self.entries@, self.q@);
            self.q.lemma_len();
        }
        let x = match self.q.front() {
            None => {
                proof {
                    lemma_turn_idle(s0);
                }
                return;
            },
            Some(x) => x,
        };
        let (found, Ghost(i)) = self.find_b(x, Tracked(bud));
        if !found {
            proof {
                assert(qd(s0.entries@, x));
                let j = choose|j: int| 0 <= j < s0.entries@.len() && (#[trigger] s0.entries@[j]).id == x
                    && s0.entries@[j].queued;
                assert(has_id(s0.entries@, x));
            }
            return;  // unreachable: a queued id is a live entry's (`qinv`)
        }
        proof {
            lemma_entries_bound(s0);
        }
        let k = x;
        self.deliver_at_head_b(k, Ghost(i), budget, ev, Tracked(bud));
        let ghost s2 = *self;
        let ghost b2 = bud.n();
        self.gc_b(k, Ghost(i), Tracked(bud));
        proof {
            lemma_gc_one_b(b2, bud.n(), s2.n_entries(), self.n_entries());
            lemma_tidy_gc(s0, s2, *self, k);
            lemma_deliver_step(s0, s2, *self, x, ev0, ev@);
        }
    }

    pub fn on_frame_b(&mut self, f: &Frame, ev: &mut Vec<StreamEvent>, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), u64>)
        requires
            old(self).wf(),
            !old(self).failed_spec(),
            frame_wf(f@),
            is_stream_layer_frame(f@),
            old(bud).n() >= c_srx(f@),
        ensures
            final(bud).asked() + final(self).open_ask() <= old(bud).asked() + old(self).open_ask() + 6 * node_bytes::<()>() + feed_ask(f@),
            // QS-4b (QS4-R3): the advertised stream windows unchanged.
            inits_kept(*old(self), *final(self)),
            // T4: the peer opens no stream of ours.
            local_uni_kept(*old(self), *final(self)),
            Self::on_frame_ensures_b(*old(self), *final(self), f, old(ev)@, final(ev)@, r),
            old(bud).n() - final(bud).n() <= c_srx(f@),
            // The opens paid from the peer's stream credit, the rest this frame's own.
            old(bud).n() + final(self).open_debt() <= final(bud).n() + c_sframe(f@) + old(self).open_debt(),
            // Rule 5: the direction, creation and limit table (RFC 9000 §4.6, §19.4-§19.13), or the frame's flow control or
            // final size (§4.1, §4.5), a RESET_STREAM judged as a FIN at its Final Size.
            r matches Err(c) ==> stream_check_allowed_err(old(self).ids_spec(), f@, c) || recv_allowed_err(
                old(self).rx_window(frame_stream_id(f@)->0),
                old(self).rx_trace(frame_stream_id(f@)->0),
                frame_end(f@),
                0,
                frame_final(f@),
                old(self).conn_room() as nat,
                c,
            ),
            // QS-4: as `on_frame`.
            peer_step(*old(self), *final(self), ev_pushed(old(ev)@, final(ev)@)),
            told_same(*old(self), *final(self)),
            hist_step(*old(self), *final(self), iset![f@], None),
            // Master clause A1: an accepted frame's piece is the next one its stream holds.
            r is Ok ==> rx_took(*old(self), *final(self), seq![f@]),
            ev_appended(old(ev)@, final(ev)@),
            peer_limits_kept(*old(self), *final(self)),
            // H34F-R14: the events appended weigh at most the frame's load.
            h3s_events_load(ev_pushed(old(ev)@, final(ev)@)) <= crate::crypto_count::frame_load(f@),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        proof {
            self.lemma_rx_outcome_err(f@);
        }
        let ghost q0 = *self;
        let ghost e0 = ev@;
        let r = match frame_id(f) {
            Some(id) => {
                self.stream_frame_b(f, id, ev, Tracked(bud))
            },
            None => {
                let ghost s0 = *self;
                match f {
                    Frame::MaxData(v) => {
                        self.conn_send.on_max(*v);
                        self.grants = Ghost(grants_after(s0.grants@, f@));
                        proof {
                            lemma_told_conn(s0);
                            lemma_grants_push(s0, *self, f@);
                        }
                    },
                    Frame::MaxStreams { bidi, max } => {
                        self.ids.on_max_streams(*bidi, *max);
                        self.grants = Ghost(grants_after(s0.grants@, f@));
                        proof {
                            assert forall|b: bool| #[trigger] self.ids.peer_opened_spec(b) == s0.ids.peer_opened_spec(b)
                                && self.ids.peer_credit_spec(b) == s0.ids.peer_credit_spec(b) by {}
                            s0.ids.lemma_wf();
                            self.ids.lemma_wf();
                            assert forall|y: u64| #[trigger] created(s0.ids, y) implies created(self.ids, y) by {}
                            lemma_told_conn(s0);
                            lemma_grants_push(s0, *self, f@);
                            lemma_ids_frame(s0, *self);
                        }
                    },
                    // DATA_BLOCKED, STREAMS_BLOCKED: nothing to do (§4.2, §4.6).
                    _ => {},
                }
                proof {
                    s0.ids.lemma_wf();
                    self.ids.lemma_wf();
                    lemma_tidy_same(s0, *self);
                    assert(forall|j: u64| #[trigger] self.rx_trace(j) == s0.rx_trace(j));
                    assert(forall|b: bool| #[trigger] self.peer_closed(b) == s0.peer_closed(b));
                    assert(event_views(ev@) + Seq::<SpecStreamEvent>::empty() =~= event_views(ev@));
                }
                Ok(())
            },
        };
        proof {
            lemma_frame_step(q0, *self, f@, e0, ev@, r);
            if r is Ok {
                lemma_frame_took(q0, *self, f@, event_views(e0), event_views(ev@), r);
            }
        }
        r
    }
}

/// A STOP_SENDING or MAX_STREAM_DATA `f` on entry `e`'s sending part (split from `apply_send` for the rlimit), whether it
/// freshly reset the part: then the peer's `StopSending` event is pushed and waits on the receiving part.
#[verifier::spinoff_prover]
fn send_ctl(e: &mut Entry, f: &Frame, ev: &mut Vec<StreamEvent>, Ghost(bidi): Ghost<u64>, Ghost(uni): Ghost<u64>) -> (r: (bool, Ghost<nat>))
    requires
        entry_ok(*old(e), bidi, uni),
        ent_ok(*old(e)),
        old(e).recv matches Some(r) ==> r.wf(),
        frame_wf(f@),
        f@ is StopSending || f@ is MaxStreamData,
        frame_stream_id(f@) == Some(old(e).id),
    ensures
        ent_claims_kept(*old(e), *final(e)),
        entry_ok(*final(e), bidi, uni),
        final(e).id == old(e).id,
        final(e).queued == old(e).queued,
        final(e).released == old(e).released,
        (final(e).recv is Some) == (old(e).recv is Some),
        (final(e).send is Some) == (old(e).send is Some),
        ent_ok(*final(e)),
        final(e).recv matches Some(r) ==> r.wf(),
        eready(*final(e)) ==> eready(*old(e)),
        etd(*old(e)) ==> etd(*final(e)),
        val(*final(e), 0) == val(*old(e), 0),
        val(*final(e), 1) == val(*old(e), 1),
        val(*final(e), 8) == val(*old(e), 8),
        val(*final(e), 9) <= val(*old(e), 9),
        // §4.1: only a MAX_STREAM_DATA moves the part's limit, and only up.
        old(e).send matches Some(p0) ==> final(e).send->0.max_spec() == (match f@ {
            SpecFrame::MaxStreamData { max, .. } if max > p0.max_spec() => max,
            _ => p0.max_spec(),
        }),
        fin_of(*final(e)) == fin_of(*old(e)),
        wrote_kept(*old(e), *final(e)),
        r.0 == (f@ is StopSending && (old(e).send matches Some(p) && (p.state() is Ready || p.state() is Send || p.state() is DataSent))),
        !r.0 ==> {
            &&& final(e).recv == old(e).recv
            &&& final(ev)@ == old(ev)@
            &&& old(e).send matches Some(p0) ==> final(e).send->0.reset_spec() == p0.reset_spec()
        },
        sflight(*final(e)) == sflight(*old(e)),
        spent::entry_lags(*old(e)) ==> spent::entry_lags(*final(e)),
        r.0 ==> {
            &&& old(e).send->0.reset_spec() is None
            &&& final(e).send->0.reset_spec() matches Some(c) && c.0 == crate::send_stream::echo_code(f@->StopSending_error_code)
            &&& final(ev)@ == old(ev)@.push(StreamEvent::StopSending { id: old(e).id, code: f@->StopSending_error_code })
            &&& old(e).recv matches Some(r0) ==> final(e).recv->0.trace() == r0.trace().push(SpecRecvIn::PeerStop)
        },
        r.1@ <= (if f@ is StopSending {
            c_sfree()
        } else {
            0
        }),
{
    let mut stop = false;
    let ghost mut work: nat = 0;
    if let Some(mut p) = e.send.take() {
        let ghost p0 = p;
        proof {
            p.lemma_wf();
            p.lemma_td();
            p.lemma_held();
        }
        match f {
            Frame::StopSending { stream_id, error_code } => {
                //= https://www.rfc-editor.org/rfc/rfc9000#section-3.5
                //# An endpoint that receives a STOP_SENDING frame
                //# MUST send a RESET_STREAM frame if the stream is in the "Ready" or
                //# "Send" state.
                // We reset in Data Sent too; `poll_frames` sends the RESET_STREAM.
                let (fresh, Ghost(c)) = p.on_stop_sending(*error_code);
                proof {
                    work = c;
                }
                stop = fresh;
                if stop {
                    ev.push(StreamEvent::StopSending { id: *stream_id, code: *error_code });
                    // EVCAP-R2b: the event waits for the application on the receiving part, so `gc` keeps the entry until
                    // it is taken.
                    peer_stop_entry(e);
                }
            },
            Frame::MaxStreamData { max, .. } => p.on_max_stream_data(*max),
            _ => {},
        }
        proof {
            if p.td_window() <= p0.peak_spec() {
                lemma_res_mono(p.td_window(), p0.peak_spec());
            }
        }
        e.send = Some(p);
    }
    (stop, Ghost(work))
}

/// A STOP_SENDING or MAX_STREAM_DATA `f` on entry `e`'s sending part (split from `apply_send_b` for the rlimit), whether it
/// freshly reset the part: then the peer's `StopSending` event is pushed and waits on the receiving part.
#[verifier::spinoff_prover]
fn send_ctl_b(e: &mut Entry, f: &Frame, ev: &mut Vec<StreamEvent>, Ghost(bidi): Ghost<u64>, Ghost(uni): Ghost<u64>, Tracked(bud): Tracked<&mut Budget>) -> (stop: bool)
    requires
        entry_ok(*old(e), bidi, uni),
        ent_ok(*old(e)),
        old(e).recv matches Some(r) ==> r.wf(),
        frame_wf(f@),
        f@ is StopSending || f@ is MaxStreamData,
        frame_stream_id(f@) == Some(old(e).id),
        old(bud).n() >= (if f@ is StopSending {
            c_sfree()
        } else {
            0
        }),
    ensures
        ent_claims_kept(*old(e), *final(e)),
        final(bud).asked() <= old(bud).asked(),
        entry_ok(*final(e), bidi, uni),
        final(e).id == old(e).id,
        final(e).queued == old(e).queued,
        final(e).released == old(e).released,
        (final(e).recv is Some) == (old(e).recv is Some),
        (final(e).send is Some) == (old(e).send is Some),
        ent_ok(*final(e)),
        final(e).recv matches Some(r) ==> r.wf(),
        eready(*final(e)) ==> eready(*old(e)),
        etd(*old(e)) ==> etd(*final(e)),
        val(*final(e), 0) == val(*old(e), 0),
        val(*final(e), 1) == val(*old(e), 1),
        val(*final(e), 8) == val(*old(e), 8),
        val(*final(e), 9) <= val(*old(e), 9),
        // §4.1: only a MAX_STREAM_DATA moves the part's limit, and only up.
        old(e).send matches Some(p0) ==> final(e).send->0.max_spec() == (match f@ {
            SpecFrame::MaxStreamData { max, .. } if max > p0.max_spec() => max,
            _ => p0.max_spec(),
        }),
        fin_of(*final(e)) == fin_of(*old(e)),
        wrote_kept(*old(e), *final(e)),
        stop == (f@ is StopSending && (old(e).send matches Some(p) && (p.state() is Ready || p.state() is Send || p.state() is DataSent))),
        !stop ==> {
            &&& final(e).recv == old(e).recv
            &&& final(ev)@ == old(ev)@
            &&& old(e).send matches Some(p0) ==> final(e).send->0.reset_spec() == p0.reset_spec()
        },
        sflight(*final(e)) == sflight(*old(e)),
        spent::entry_lags(*old(e)) ==> spent::entry_lags(*final(e)),
        stop ==> {
            &&& old(e).send->0.reset_spec() is None
            &&& final(e).send->0.reset_spec() matches Some(c) && c.0 == crate::send_stream::echo_code(f@->StopSending_error_code)
            &&& final(ev)@ == old(ev)@.push(StreamEvent::StopSending { id: old(e).id, code: f@->StopSending_error_code })
            &&& old(e).recv matches Some(r0) ==> final(e).recv->0.trace() == r0.trace().push(SpecRecvIn::PeerStop)
        },
        old(bud).n() - final(bud).n() <= (if f@ is StopSending {
            c_sfree()
        } else {
            0
        }),
{
    let mut stop = false;
    if let Some(mut p) = e.send.take() {
        let ghost p0 = p;
        proof {
            p.lemma_wf();
            p.lemma_td();
            p.lemma_held();
        }
        match f {
            Frame::StopSending { stream_id, error_code } => {
                //= https://www.rfc-editor.org/rfc/rfc9000#section-3.5
                //# An endpoint that receives a STOP_SENDING frame
                //# MUST send a RESET_STREAM frame if the stream is in the "Ready" or
                //# "Send" state.
                // We reset in Data Sent too; `poll_frames` sends the RESET_STREAM.
                stop = p.on_stop_sending_b(*error_code, Tracked(bud));
                if stop {
                    ev.push(StreamEvent::StopSending { id: *stream_id, code: *error_code });
                    // EVCAP-R2b: the event waits for the application on the receiving part, so `gc` keeps the entry until
                    // it is taken.
                    peer_stop_entry(e);
                }
            },
            Frame::MaxStreamData { max, .. } => p.on_max_stream_data(*max),
            _ => {},
        }
        proof {
            if p.td_window() <= p0.peak_spec() {
                lemma_res_mono(p.td_window(), p0.peak_spec());
            }
        }
        e.send = Some(p);
    }
    stop
}

/// EVCAP-R2b: a fresh STOP_SENDING's `PeerStop` on the entry's receiving part, if it has one (split from `apply_send`
/// for the rlimit).
fn peer_stop_entry(e: &mut Entry)
    requires
        old(e).recv matches Some(r) ==> r.wf(),
    ensures
        final(e).id == old(e).id,
        final(e).send == old(e).send,
        final(e).queued == old(e).queued,
        final(e).released == old(e).released,
        (final(e).recv is Some) == (old(e).recv is Some),
        old(e).recv matches Some(r0) ==> ({
            let r1 = final(e).recv->0;
            &&& r1.wf()
            &&& r1.id_spec() == r0.id_spec()
            &&& r1.window_spec() == r0.window_spec()
            &&& r1.trace() == r0.trace().push(SpecRecvIn::PeerStop)
            &&& r1.emitted() == r0.emitted()
            &&& r1.stop_code() == r0.stop_code()
            &&& r1.pending_stop_spec() == r0.pending_stop_spec()
            &&& r1.pending_credit_spec() == r0.pending_credit_spec()
            &&& r1.buffered_len_spec() == r0.buffered_len_spec()
            &&& r1.buffered_phys() == r0.buffered_phys()
            &&& r1.rfc() == (SpecRecv { stop_ev: true, ..r0.rfc() })
            &&& spent_ok(r0) ==> spent_ok(r1)
        }),
{
    if let Some(mut r) = e.recv.take() {
        r.peer_stop();
        e.recv = Some(r);
    }
}

} // verus!
