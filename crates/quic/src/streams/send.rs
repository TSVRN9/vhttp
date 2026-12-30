use super::*;
#[cfg(verus_keep_ghost)]
use crate::avl;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use crate::api::conn::allowed_stream_write_err;

verus! {

broadcast use {crate::streams::hist::lemma_tops_self, crate::streams::hist::lemma_tops_steps};

/// Entry `i` keeps its sending part: every stream's pieces in flight are as they were.
proof fn lemma_flights_of(s0: Streams, s1: Streams, i: int)
    requires
        s0.wf(),
        s1.wf(),
        0 <= i < s0.entries@.len(),
        s1.entries@.len() == s0.entries@.len(),
        s1.entries@[i].id == s0.entries@[i].id,
        s1.entries@[i].send == s0.entries@[i].send,
        s1.entries@ == s0.entries@.update(i, s1.entries@[i]),
        s1.resets == s0.resets,
    ensures
        forall|j: u64| #[trigger] s1.tx_out(j) == s0.tx_out(j),
{
    lemma_part_at(s0, i);
    lemma_part_at(s1, i);
    assert forall|j: u64| #[trigger] s1.tx_out(j) == s0.tx_out(j) by {
        if j != s0.entries@[i].id {
            lemma_part_other(s0, s1, i, j);
        }
    }
}

/// Entry `i` weighs in the backlog what it did.
proof fn lemma_stopped_backlog(s0: Streams, s1: Streams, i: int)
    requires
        0 <= i < s0.entries@.len(),
        s1.entries@ == s0.entries@.update(i, s1.entries@[i]),
        s1.entries@[i].id == s0.entries@[i].id,
        s1.q == s0.q,
        s1.rx_bidi == s0.rx_bidi && s1.rx_uni == s0.rx_uni,
        forall|j: u64| j != s0.entries@[i].id ==> #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
        rx_wt(s1.rx_spec(s0.entries@[i].id)) == rx_wt(s0.rx_spec(s0.entries@[i].id)),
    ensures
        s1.rx_backlog() == s0.rx_backlog(),
{
    assert forall|j: u64| #[trigger] rx_wt(s1.rx_spec(j)) == rx_wt(s0.rx_spec(j)) by {
        if j != s0.entries@[i].id {
            assert(s1.rx_trace(j) == s0.rx_trace(j) && s1.rx_window(j) == s0.rx_window(j));
        }
    }
    assert forall|k: int| 0 <= k < s0.entries@.len() implies #[trigger] s1.entries@[k].id == s0.entries@[k].id by {}
    lemma_backlog_pending(s0, s1);
}

/// `stop_sending_at`'s ensures, its receiving part gone from `r0` to `r1` by `RecvStream::stop` (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_stopped_at(s0: Streams, s1: Streams, i: int, id: u64, code: u64, e0: Entry, ne: Entry)
    requires
        rx_claims_kept(e0.recv->0, ne.recv->0),
        s0.wf(),
        !s0.failed_spec(),
        0 <= i < s0.entries@.len(),
        e0 == s0.entries@[i],
        e0.id == id,
        e0.recv is Some,
        ne == (Entry { recv: ne.recv, ..e0 }),
        ne.recv is Some,
        ne.recv->0.wf(),
        ne.recv->0.id_spec() == e0.recv->0.id_spec(),
        ne.recv->0.window_spec() == e0.recv->0.window_spec(),
        spent_ok(e0.recv->0) ==> spent_ok(ne.recv->0),
        ({
            let q = (e0.recv->0.rfc().state is Recv || e0.recv->0.rfc().state is SizeKnown) && !e0.recv->0.rfc().stopped;
            &&& q ==> ne.recv->0.trace() == e0.recv->0.trace().push(SpecRecvIn::Stop { code }) && ne.recv->0.stop_code() == Some(code)
                && ne.recv->0.pending_stop_spec() == Some(code)
            &&& !q ==> ne.recv == e0.recv
        }),
        s1.entries.wf(),
        s1.entries@ == s0.entries@.update(i, ne),
        s1.rtr@ == s0.rtr@.insert(id, ne.recv->0.trace()),
        s1 == (Streams { entries: s1.entries, rtr: s1.rtr, ..s0 }),
    ensures
        inits_kept(s0, s1),
        grants_kept(s0, s1),
        Streams::stop_sending_ensures(s0, s1, id, code),
        peer_stopped(s0, s1, id),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    s0.ids.lemma_wf();
    if s0.rx_live(id) {
        assert(s0.rtr@.contains_key(id));
    }
    assert(entry_ok(e0, s0.rx_bidi, s0.rx_uni));
    lemma_entries_bound(s0);
    lemma_ctl(e0.recv->0, ne.recv->0, SpecRecvIn::Stop { code });
        assert(s1.entries@ == s0.entries@.update(i, ne));
        lemma_swap(s0, s1, i, ne);
        lemma_part_at(s0, i);
        lemma_part_at(s1, i);
        lemma_rx_part_at(s1, i);
        lemma_swap_pending(s0, s1, i);
        assert(s0.rx_spec(id) == e0.recv->0.rfc());
        assert(s1.rx_spec(id) == ne.recv->0.rfc());
        e0.recv->0.lemma_wf();
        ne.recv->0.lemma_wf();
        lemma_flights_of(s0, s1, i);
    lemma_stopped_backlog(s0, s1, i);
    lemma_kept_of_flights(s0, s1);
    lemma_tidy_update(s0, s1, i, ne);
    lemma_stop_step(s0, s1, id, code);
}

impl Streams {
    /// How many more bytes `write` accepts on stream `id`: the most `d` that keeps the send queues'
    /// reservations within `MAX_SEND_BUFFER` (`id`'s part's `room_spec`, the other parts' reservations
    /// set aside; for a stream with no sending part, an empty queue's).
    pub closed spec fn send_room_spec(&self, id: u64) -> int {
        let b = MAX_SEND_BUFFER - self.tx_held();
        match self.tx_part(id) {
            Some(p) => p.room_spec((b + p.held_spec()) as nat) as int,
            None => res_room(b as nat, 0) as int,
        }
    }

    pub(super) proof fn lemma_room_is(&self, id: u64)
        ensures
            self.send_room_spec(id) == match self.tx_part(id) {
                Some(p) => p.room_spec((MAX_SEND_BUFFER - self.tx_held() + p.held_spec()) as nat) as int,
                None => res_room((MAX_SEND_BUFFER - self.tx_held()) as nat, 0) as int,
            },
    {
    }

    pub fn send_room(&self, id: u64) -> (r: u64)
        requires
            self.wf(),
        ensures
            r as int == self.send_room_spec(id),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        proof {
            lemma_entries_bound(*self);
            lemma_sum_prefix_le(self.entries@, 0);
            assert(self.entries@.take(0) =~= Seq::<Entry>::empty());
        }
        // The kept Σ of the reservations (`EntryMap::em_held`): O(1).
        let acc = self.entries.em_held();
        let free = MAX_SEND_BUFFER - acc;
        let (found, Ghost(k), _) = self.find(id);
        if found {
            if let Some(p) = &self.entry(id, Ghost(k)).0.send {
                proof {
                    lemma_part_at(*self, k as int);
                    lemma_sum_buf_le(self.entries@, k as int);
                    assert(entry_ok(self.entries@[k as int], self.rx_bidi, self.rx_uni));
                }
                return p.room(free + p.held());
            }
            proof {
                lemma_part_at(*self, k as int);
            }
        }
        fresh_room(free)
    }

    /// `send_room` on the Budget API: the lookup and one read.
    pub fn send_room_b(&self, id: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf(),
            old(bud).n() >= c_find() + c_swap(),
        ensures
            r as int == self.send_room_spec(id),
            old(bud).n() - final(bud).n() <= c_find() + c_swap(),
            final(bud).asked() <= old(bud).asked(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        proof {
            lemma_entries_bound(*self);
            lemma_sum_prefix_le(self.entries@, 0);
            assert(self.entries@.take(0) =~= Seq::<Entry>::empty());
        }
        // The kept Σ of the reservations (`EntryMap::em_held`): O(1).
        let acc = self.entries.em_held();
        let free = MAX_SEND_BUFFER - acc;
        let (found, Ghost(k)) = self.find_b(id, Tracked(bud));
        if found {
            if let Some(p) = &self.entry_b(id, Ghost(k), Tracked(bud)).send {
                proof {
                    lemma_part_at(*self, k as int);
                    lemma_sum_buf_le(self.entries@, k as int);
                    assert(entry_ok(self.entries@[k as int], self.rx_bidi, self.rx_uni));
                }
                return p.room(free + p.held());
            }
            proof {
                lemma_part_at(*self, k as int);
            }
        }
        fresh_room(free)
    }

    /// Our sending part of stream `id` has an entry and was reset: the lookup and one read.
    pub fn part_reset_b(&self, id: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(bud).n() >= c_find() + c_swap(),
        ensures
            r == self.part_reset(id),
            old(bud).n() - final(bud).n() <= c_find() + c_swap(),
            final(bud).asked() <= old(bud).asked(),
    {
        let (found, Ghost(k)) = self.find_b(id, Tracked(bud));
        if found {
            proof {
                lemma_part_at(*self, k as int);
            }
            if let Some(p) = &self.entry_b(id, Ghost(k), Tracked(bud)).send {
                return match p.state_exec() {
                    SendState::ResetSent | SendState::ResetRecvd => true,
                    _ => false,
                };
            }
        }
        false
    }

    /// Our sending part of stream `id` was reset and none of it was ever carried (its final size is 0): the lookup and two reads.
    pub fn part_reset_unsent_b(&self, id: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(bud).n() >= c_find() + c_swap(),
        ensures
            r == (self.part_reset(id) && (self.tx_part(id) matches Some(p) && p.sent_end_spec() == 0)),
            old(bud).n() - final(bud).n() <= c_find() + c_swap(),
            final(bud).asked() <= old(bud).asked(),
    {
        let (found, Ghost(k)) = self.find_b(id, Tracked(bud));
        if found {
            proof {
                lemma_part_at(*self, k as int);
            }
            if let Some(p) = &self.entry_b(id, Ghost(k), Tracked(bud)).send {
                return match p.state_exec() {
                    SendState::ResetSent | SendState::ResetRecvd => p.sent_end() == 0,
                    _ => false,
                };
            }
        }
        false
    }

    /// `part_unread`, executable: the lookup and two reads.
    pub fn part_unread_b(&self, id: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(bud).n() >= c_find() + c_swap(),
        ensures
            r == self.part_unread(id),
            old(bud).n() - final(bud).n() <= c_find() + c_swap(),
            final(bud).asked() <= old(bud).asked(),
    {
        let (found, Ghost(k)) = self.find_b(id, Tracked(bud));
        if found {
            proof {
                lemma_rx_part_at(*self, k as int);
            }
            let e = self.entry_b(id, Ghost(k), Tracked(bud));
            if let Some(p) = &e.recv {
                proof {
                    reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries);
                    assert(entry_ok(self.entries@[k as int], self.rx_bidi, self.rx_uni));
                }
                return p.unread_exec();
            }
        }
        false
    }

    /// `write`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn write_ensures(old: Streams, new: Streams, id: u64, data: &[u8], fin: bool, r: Result<(), ()>) -> bool {
        &&& new.wf()
        &&& !new.failed_spec()
        &&& r is Ok <==> match old.tx_part(id) {
            Some(p) => write_ok(p, data@.len()),
            None => old.uni_openable(id) && data@.len() <= VARINT_MAX,
        } && data@.len() <= old.send_room_spec(id)
        &&& r is Err ==> new == old
        &&& new.conn_recv_spec().window_spec() == old.conn_recv_spec().window_spec()
        &&& r is Ok ==> match new.tx_part(id) {
            Some(q) => q.all_written() == (match old.tx_part(id) {
                Some(p) => p.all_written(),
                None => Seq::<u8>::empty(),
            }) + data@ && q.fin_written_spec() == fin,
            None => false,
        }
        &&& forall|j: u64| #[trigger] new.reset_rec(j) == old.reset_rec(j)
        &&& forall|j: u64| #[trigger] new.rx_trace(j) == old.rx_trace(j)
        &&& forall|j: u64| #[trigger] new.is_removed(j) == old.is_removed(j)
        // D10 (b): no flight changes, a new part's included (re-review F2, F3).
        &&& forall|j: u64| #[trigger] new.tx_out(j) == old.tx_out(j)
        &&& tx_kept_but(old, new, None)
        &&& new.measure() == old.measure()
    }

    /// `reset`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn reset_ensures(old: Streams, new: Streams, id: u64, code: u64) -> bool {
        &&& new.wf()
        &&& !new.failed_spec()
        &&& new.tx_held() <= old.tx_held()
        &&& new.conn_recv_spec().window_spec() == old.conn_recv_spec().window_spec()
        &&& new.reset_rec(id) == match old.tx_part(id) {
            Some(p) => if p.state() is Ready || p.state() is Send || p.state() is DataSent {
                Some((code, true))
            } else {
                old.reset_rec(id)
            },
            None => old.reset_rec(id),
        }
        &&& forall|j: u64|
            j != id ==> #[trigger] new.reset_rec(j) == old.reset_rec(j)
        //= https://www.rfc-editor.org/rfc/rfc9000#section-3.1
        //# From any state that is one of "Ready", "Send", or "Data Sent", an
        //# application can signal that it wishes to abandon transmission of
        //# stream data.
        //
        //= https://www.rfc-editor.org/rfc/rfc9000#section-19.4
        //# An endpoint uses a RESET_STREAM frame (type=0x04) to abruptly
        //# terminate the sending part of a stream.
        // ruling RSF-R1: the part moves to Reset Sent with a RESET_STREAM pending, carrying `code` and the final size
        // (the bytes sent, §4.5).
        &&& match old.tx_part(id) {
            Some(p) => p.state() is Ready || p.state() is Send || p.state() is DataSent ==> new.reset_pending(id)
                == Some((code, p.sent_end_spec())),
            None => true,
        }
        &&& forall|j: u64| #[trigger] new.rx_trace(j) == old.rx_trace(j)
        &&& forall|j: u64| #[trigger] new.is_removed(j) == old.is_removed(j)
        // D10 (b): only `id` may change, and then it is reset (its flight emptied).
        &&& tx_kept_but(old, new, None)
        &&& forall|j: u64| #[trigger] old.send_reset(j) ==> new.send_reset(j)
        // The part's sets move to its slot (halving their weight) and it is queued for `deliver_some`'s reaping.
        &&& new.measure() <= old.measure()
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-11.2
    //# RESET_STREAM MUST only be instigated by the
    //# application protocol that uses QUIC.
    /// The application abandons sending on stream `id` with error `code`: RESET_STREAM is
    /// queued if the sending part exists and was not already reset or fully acknowledged.
    /// With the peer's STOP_SENDING (`on_frame`), this is the only way a reset is queued.
    pub fn reset(&mut self, id: u64, code: u64)
        requires
            old(self).wf(),
            !old(self).failed_spec(),
            code <= VARINT_MAX,
        ensures
            // QS-4b (QS4-R3): the advertised stream windows unchanged.
            inits_kept(*old(self), *final(self)),
            // §4.1, §4.6: the credit record stands.
            grants_kept(*old(self), *final(self)),
            Self::reset_ensures(*old(self), *final(self), id, code),
            // QS-4: no receive history changes, nothing pushed, the peer limits kept; QS-4b: the only send side it ends
            // is `id`'s, by our reset (RFC 9000 §3.1).
            peer_app(*old(self), *final(self), None, Some(id), None),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        proof { lemma_tidy_refl(s0); }
        let (found, Ghost(i), _) = self.find(id);
        if found {
            proof {
                lemma_part_at(s0, i as int);
                assert(entry_ok(s0.entries@[i as int], s0.rx_bidi, s0.rx_uni));
                lemma_entries_bound(s0);
            }
            let fresh = match &self.entry(id, Ghost(i)).0.send {
                Some(p) => match p.state_exec() {
                    SendState::Ready | SendState::Send | SendState::DataSent => true,
                    _ => false,
                },
                None => false,
            };
            if fresh {
                let mut e = Entry { id: id, recv: None, send: None, queued: false, released: false };
                let _ = self.entries.em_swap(id, Ghost(i), &mut e);
                let ghost e0 = e;
                if let Some(mut p) = e.send.take() {
                    let _ = p.reset(code);
                    e.send = Some(p);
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
                proof {
                    assert(e0 == s0.entries@[i as int]);
                    assert(entry_ok(e0, s0.rx_bidi, s0.rx_uni));
                    e0.send->0.lemma_td();
                    e0.send->0.lemma_held();
                    lemma_res_mono(ne.send->0.td_window(), e0.send->0.peak_spec());
                    assert(val(ne, 9) <= val(e0, 9));
                    lemma_wt(
                        ne.send->0.ranges_held(),
                        ne.send->0.td_nodes(),
                        e0.send->0.ranges_held(),
                        e0.send->0.td_nodes(),
                    );
                    assert(val(ne, 11) + (if enq { kw() } else { 0int }) <= val(e0, 11));
                    lemma_reset_enqueue(s0, i as int, ne, enq);
                }
                let _ = self.entries.em_swap(id, Ghost(i), &mut e);
                if enq {
                    self.q.push(id);
                }
                self.resets = Ghost(self.resets@.insert(id, (code, true)));
                proof {
                    assert(self.entries@ == s0.entries@.update(i as int, ne));
                    lemma_tidy_update(s0, *self, i as int, ne);
                    assert(ne.recv == s0.entries@[i as int].recv);
                    if let Some(r) = ne.recv {
                        assert(s0.rtr@.insert(id, r.trace()) =~= s0.rtr@);
                    }
                    lemma_swap(s0, *self, i as int, ne);
                    assert forall|j: u64| #[trigger] self.rx_trace(j) == s0.rx_trace(j) by {}
                    assert forall|j: u64| j != id implies #[trigger] self.tx_out(j) == s0.tx_out(j) by {
                        lemma_part_other(s0, *self, i as int, j);
                    }
                    assert(self.send_reset(id));
                    assert(codes_kept(s0, *self)) by {
                        lemma_send_pre(s0, i as int);
                        e0.send->0.lemma_wf();
                        assert(s0.reset_rec(id) is None);
                    }
                    lemma_tops_swap(s0, *self, i as int);
                    lemma_reset_measure(s0, *self, i as int, ne, enq);
                    lemma_part_at(*self, i as int);
                }
            }
        }
        proof {
            assert forall|x: u64| #[trigger] self.wrote(x) == s0.wrote(x) + write_on(None, x) by {
                assert(s0.wrote(x) + Seq::<u8>::empty() =~= s0.wrote(x));
            }
            lemma_app_step(s0, *self, None, Some(id), None);
        }
    }

    /// `flush`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn flush_ensures(old: Streams, new: Streams, id: u64) -> bool {
        &&& new.wf()
        &&& !new.failed_spec()
        &&& new.tx_held() == old.tx_held()
        &&& new.conn_recv_spec().window_spec() == old.conn_recv_spec().window_spec()
        &&& match old.tx_part(id) {
            Some(p) => new.tx_part(id) matches Some(q) && q.flush_point() == q.all_written().len()
                && q.all_written() == p.all_written() && q.fin_written_spec() == p.fin_written_spec()
                && q.state() == p.state() && q.sent_end_spec() == p.sent_end_spec() && q.reset_spec() == p.reset_spec()
                && q.held_spec() == p.held_spec() && q.flight_spec() == p.flight_spec(),
            None => new.tx_part(id) is None,
        }
        &&& forall|j: u64| j != id ==> #[trigger] new.tx_part(j) == old.tx_part(j)
        &&& forall|j: u64| #[trigger] new.tx_out(j) == old.tx_out(j)
        &&& tx_kept_but(old, new, None)
        &&& forall|j: u64| #[trigger] new.send_room_spec(j) == old.send_room_spec(j)
        &&& forall|j: u64| #[trigger] new.reset_rec(j) == old.reset_rec(j)
        &&& forall|j: u64| #[trigger] new.rx_trace(j) == old.rx_trace(j)
        &&& forall|j: u64| #[trigger] new.is_removed(j) == old.is_removed(j)
        &&& new.measure() == old.measure()
    }

    /// Stream `id`'s sending part, if any, is flushed (D10 (c)): its bytes written so far may go as a short piece.
    pub fn flush(&mut self, id: u64)
        requires
            old(self).wf(),
            !old(self).failed_spec(),
        ensures
            // QS-4b (QS4-R3): the advertised stream windows unchanged.
            inits_kept(*old(self), *final(self)),
            // §4.1, §4.6: the credit record stands.
            grants_kept(*old(self), *final(self)),
            Self::flush_ensures(*old(self), *final(self), id),
            // QS-4: no receive history changes, nothing pushed, the peer limits kept.
            peer_quiet(*old(self), *final(self)),
            told_same(*old(self), *final(self)),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        proof { lemma_tidy_refl(s0); }
        let (found, Ghost(i), _) = self.find(id);
        if found {
            proof {
                lemma_part_at(s0, i as int);
                assert(entry_ok(s0.entries@[i as int], s0.rx_bidi, s0.rx_uni));
                lemma_entries_bound(s0);
            }
            let mut e = Entry { id: id, recv: None, send: None, queued: false, released: false };
            let _ = self.entries.em_swap(id, Ghost(i), &mut e);
            if let Some(mut p) = e.send.take() {
                p.flush();
                e.send = Some(p);
            }
            let ghost ne = e;
            let _ = self.entries.em_swap(id, Ghost(i), &mut e);
            proof {
                assert(self.entries@ == s0.entries@.update(i as int, ne));
                lemma_tidy_update(s0, *self, i as int, ne);
                lemma_swap_same_rx(s0, *self, i as int, ne);
                lemma_part_at(*self, i as int);
                assert forall|j: u64| j != id implies #[trigger] self.tx_part(j) == s0.tx_part(j) by {
                    lemma_part_other(s0, *self, i as int, j);
                }
                assert(self.tx_held() == s0.tx_held()) by {
                    lemma_held_same(s0, *self, i as int);
                }
                assert forall|j: u64| #[trigger] self.send_room_spec(j) == s0.send_room_spec(j) by {
                    if j != id {
                        lemma_part_other(s0, *self, i as int, j);
                    }
                }
                assert forall|j: u64| #[trigger] self.tx_out(j) == s0.tx_out(j) by {
                    if j != id {
                        lemma_part_other(s0, *self, i as int, j);
                    }
                }
            }
        }
        proof {
            lemma_kept_of_flights(s0, *self);
            assert forall|k: int| 0 <= k < s0.entries@.len() implies #[trigger] self.entries@[k].id
                == s0.entries@[k].id by {}
            lemma_backlog_same(s0, *self);
        }
        proof {
            lemma_quiet_step(s0, *self);
        }
    }

    /// `flush` on the Budget API: the lookup and the entry's two swaps.
    pub fn flush_b(&mut self, id: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !old(self).failed_spec(),
            old(bud).n() >= c_find() + 2 * c_swap(),
        ensures
            // QS-4b (QS4-R3): the advertised stream windows unchanged.
            inits_kept(*old(self), *final(self)),
            // §4.1, §4.6: the credit record stands.
            grants_kept(*old(self), *final(self)),
            Self::flush_ensures(*old(self), *final(self), id),
            // QS-4: no receive history changes, nothing pushed, the peer limits kept.
            peer_quiet(*old(self), *final(self)),
            told_same(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= c_find() + 2 * c_swap(),
            final(bud).asked() <= old(bud).asked() + 6 * avl::node_bytes::<()>(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        proof { lemma_tidy_refl(s0); }
        let (found, Ghost(i)) = self.find_b(id, Tracked(bud));
        if found {
            proof {
                lemma_part_at(s0, i as int);
                assert(entry_ok(s0.entries@[i as int], s0.rx_bidi, s0.rx_uni));
                lemma_entries_bound(s0);
            }
            let mut e = Entry { id: id, recv: None, send: None, queued: false, released: false };
            self.entries.em_swap_b(id, Ghost(i), &mut e, Tracked(bud));
            if let Some(mut p) = e.send.take() {
                proof { Budget::ask(bud, 0); }
                p.flush();
                e.send = Some(p);
            }
            let ghost ne = e;
            self.entries.em_swap_b(id, Ghost(i), &mut e, Tracked(bud));
            proof {
                assert(self.entries@ == s0.entries@.update(i as int, ne));
                lemma_tidy_update(s0, *self, i as int, ne);
                lemma_swap_same_rx(s0, *self, i as int, ne);
                lemma_part_at(*self, i as int);
                assert forall|j: u64| j != id implies #[trigger] self.tx_part(j) == s0.tx_part(j) by {
                    lemma_part_other(s0, *self, i as int, j);
                }
                assert(self.tx_held() == s0.tx_held()) by {
                    lemma_held_same(s0, *self, i as int);
                }
                assert forall|j: u64| #[trigger] self.send_room_spec(j) == s0.send_room_spec(j) by {
                    if j != id {
                        lemma_part_other(s0, *self, i as int, j);
                    }
                }
                assert forall|j: u64| #[trigger] self.tx_out(j) == s0.tx_out(j) by {
                    if j != id {
                        lemma_part_other(s0, *self, i as int, j);
                    }
                }
            }
        }
        proof {
            lemma_kept_of_flights(s0, *self);
            assert forall|k: int| 0 <= k < s0.entries@.len() implies #[trigger] self.entries@[k].id
                == s0.entries@[k].id by {}
            lemma_backlog_same(s0, *self);
        }
        proof {
            lemma_quiet_step(s0, *self);
        }
    }

    /// `stop_sending`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn stop_sending_ensures(old: Streams, new: Streams, id: u64, code: u64) -> bool {
        &&& new.wf()
        &&& !new.failed_spec()
        &&& new.tx_held() <= old.tx_held()
        &&& new.conn_recv_spec().window_spec() == old.conn_recv_spec().window_spec()
        &&& forall|j: u64| j != id ==> #[trigger] new.rx_trace(j) == old.rx_trace(j)
        &&& new.rx_trace(id) == old.rx_trace(id) || new.rx_trace(id) == old.rx_trace(id).push(SpecRecvIn::Stop { code })
        // Only while data may still arrive (Recv or Size Known; `RecvStream::stop`, §3.5).
        &&& old.rx_live(id) && (old.rx_spec(id).state is Recv || old.rx_spec(id).state is SizeKnown)
            ==> new.rx_spec(id).stopped
        //= https://www.rfc-editor.org/rfc/rfc9000#section-19.5
        //# An endpoint uses a STOP_SENDING frame (type=0x05) to communicate
        //# that incoming data is being discarded on receipt per application
        //# request.
        // ruling RSF-R1: the first stop while data may still arrive pends STOP_SENDING with `code`.
        &&& old.rx_live(id) && (old.rx_spec(id).state is Recv || old.rx_spec(id).state is SizeKnown)
            && !old.rx_spec(id).stopped ==> new.stop_pending(id) == Some(code)
        // The code on record is the first stop's.
        &&& new.rx_spec(id).stop == old.rx_spec(id).stop || old.rx_spec(id).stop is None && new.rx_spec(id).stop == Some(code)
        // ruling RSF-R2: no stream's RESET_STREAM is lost, and no other stream's STOP_SENDING.
        &&& forall|j: u64| #[trigger] new.reset_pending(j) == old.reset_pending(j)
        &&& forall|j: u64| j != id ==> #[trigger] new.stop_pending(j) == old.stop_pending(j)
        &&& forall|j: u64| #[trigger] new.reset_rec(j) == old.reset_rec(j)
        &&& forall|j: u64| #[trigger] new.is_removed(j) == old.is_removed(j)
        &&& forall|j: u64| #[trigger] new.tx_out(j) == old.tx_out(j)
        &&& tx_kept_but(old, new, None)
        &&& new.measure() == old.measure()
    }

    /// The application stops reading stream `id` with error `code`: STOP_SENDING is queued if
    /// the receiving part exists and data may still arrive. No MAX_STREAM_DATA is sent for it
    /// afterwards; its `Data`/`Reset` events still come, up to the terminal one.
    pub fn stop_sending(&mut self, id: u64, code: u64)
        requires
            old(self).wf(),
            !old(self).failed_spec(),
            code <= VARINT_MAX,
        ensures
            // QS-4b (QS4-R3): the advertised stream windows unchanged.
            inits_kept(*old(self), *final(self)),
            // §4.1, §4.6: the credit record stands.
            grants_kept(*old(self), *final(self)),
            Self::stop_sending_ensures(*old(self), *final(self), id, code),
            // QS-4: no receive history changes, nothing pushed, the peer limits kept; no other stream is stopped.
            peer_stopped(*old(self), *final(self), id),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        proof { lemma_tidy_refl(s0); }
        proof {
            s0.ids.lemma_wf();
            if s0.rx_live(id) {
                assert(s0.rtr@.contains_key(id));
            }
        }
        let (found, Ghost(i), _) = self.find(id);
        if found {
            self.stop_sending_at(id, code, Ghost(i));
        } else {
            proof {
                lemma_tidy_refl(s0);
                lemma_kept_of_flights(s0, *self);
                lemma_stop_step(s0, *self, id, code);
            }
        }
    }

    /// `stop_sending` on stream `id`'s entry `i` (split out for the rlimit).
    fn stop_sending_at(&mut self, id: u64, code: u64, Ghost(i): Ghost<usize>)
        requires
            old(self).wf(),
            !old(self).failed_spec(),
            code <= VARINT_MAX,
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == id,
        ensures
            // QS-4b (QS4-R3): the advertised stream windows unchanged.
            inits_kept(*old(self), *final(self)),
            // §4.1, §4.6: the credit record stands.
            grants_kept(*old(self), *final(self)),
            Self::stop_sending_ensures(*old(self), *final(self), id, code),
            // QS-4: no receive history changes, nothing pushed, the peer limits kept; no other stream is stopped.
            peer_stopped(*old(self), *final(self), id),
    {
        let ghost s0 = *self;
        proof {
            reveal(wf_limits);
            reveal(wf_flow);
            reveal(wf_send_buf);
            reveal(wf_entries);
            s0.ids.lemma_wf();
            if s0.rx_live(id) {
                assert(s0.rtr@.contains_key(id));
            }
            lemma_entries_bound(s0);
            assert(entry_ok(s0.entries@[i as int], s0.rx_bidi, s0.rx_uni));
        }
        if self.entry(id, Ghost(i)).0.recv.is_none() {
            proof {
                lemma_tidy_refl(s0);
                lemma_kept_of_flights(s0, *self);
                lemma_stop_step(s0, *self, id, code);
            }
            return;
        }
        let mut e = Entry { id: id, recv: None, send: None, queued: false, released: false };
        let _ = self.entries.em_swap(id, Ghost(i), &mut e);
        let ghost e0 = e;
        if let Some(mut r) = e.recv.take() {
            let _ = r.stop(code);
            self.rtr = Ghost(self.rtr@.insert(id, r.trace()));
            e.recv = Some(r);
        }
        let ghost ne = e;
        let _ = self.entries.em_swap(id, Ghost(i), &mut e);
        proof {
            assert(self.entries@ == s0.entries@.update(i as int, ne));
            lemma_tidy_update(s0, *self, i as int, ne);
            lemma_stopped_at(s0, *self, i as int, id, code, e0, ne);
        }
    }
}


// ---- The budget forms (FD-7, T17-template.md): `NAME_b` is `NAME` with its callees' costs ticked on `bud`.
impl Streams {
    pub fn write_b(&mut self, id: u64, data: &[u8], fin: bool, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), ()>)
        requires
            old(self).wf(),
            !old(self).failed_spec(),
            old(bud).n() >= 2 * data@.len() + 2 * write_cap(*old(self), id) + 1 + c_find() + c_ins() + c_find() + 4 * c_swap(),
        ensures
            // QS-4b (QS4-R3): the advertised stream windows unchanged.
            inits_kept(*old(self), *final(self)),
            // §4.1, §4.6: the credit record stands.
            grants_kept(*old(self), *final(self)),
            Self::write_ensures(*old(self), *final(self), id, data, fin, r),
            // Rule 5: refused only when the stream takes no write (RFC 9000 §4.5, §4.6) of these bytes in the room left.
            r is Err ==> allowed_stream_write_err(true, match old(self).tx_part(id) {
                Some(p) => write_ok(p, data@.len()),
                None => old(self).uni_openable(id) && data@.len() <= VARINT_MAX,
            } && data@.len() <= old(self).send_room_spec(id)),
            // QS-4: no receive history changes, nothing pushed, the peer limits kept; QS-4b: the only send side it ends
            // is `id`'s, by our FIN (RFC 9000 §3.1).
            peer_app(*old(self), *final(self), if fin && r is Ok { Some(id) } else { None }, None, if r is Ok { Some((id, data@)) } else { None }),
            old(bud).n() - final(bud).n() <= 2 * data@.len() + 2 * write_cap(*old(self), id) + 1 + c_find() + c_ins() + c_find() + 4 * c_swap(),
            final(bud).asked() <= old(bud).asked() + 2 * write_cap(*old(self), id) + entry_node() + 6 * avl::node_bytes::<()>(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        proof {
            assert forall|x: u64| #[trigger] self.wrote(x) == self.wrote(x) + write_on(None, x) by {
                assert(self.wrote(x) + Seq::<u8>::empty() =~= self.wrote(x));
            }
            lemma_tidy_refl(*self);
            lemma_app_step(*self, *self, None, None, None);
        }
        // Before any swap, so a refusal changes nothing.
        if data.len() as u64 > self.send_room_b(id, Tracked(bud)) {
            return Err(());
        }
        let ghost s0 = *self;
        proof { lemma_tidy_refl(s0); }
        proof {
            assert(3 * c_swap() >= 3 * c_ixu()) by (compute_only);
        }
        let (found, Ghost(i)) = self.find_b(id, Tracked(bud));
        let r = if found {
            self.write_at_b(id, Ghost(i), data, fin, Tracked(bud))
        } else {
            self.write_new_b(id, data, fin, Tracked(bud))
        };
        proof {
            lemma_kept_of_flights(s0, *self);
        }
        proof {
            assert forall|x: u64| #[trigger] self.resets@.contains_key(x) == s0.resets@.contains_key(x) by {
                assert(self.reset_rec(x) == s0.reset_rec(x));
            }
            let ghost w = if r is Ok { Some((id, data@)) } else { None };
            assert forall|x: u64| #[trigger] self.wrote(x) == s0.wrote(x) + write_on(w, x) by {
                assert(s0.wrote(x) + Seq::<u8>::empty() =~= s0.wrote(x));
            }
            lemma_app_step(s0, *self, if fin && r is Ok { Some(id) } else { None }, None, w);
        }
        r
    }

    pub(super) fn write_at_b(&mut self, k: u64, Ghost(i): Ghost<usize>, data: &[u8], fin: bool, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), ()>)
        requires
            old(self).wf(),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == k,
            data@.len() <= old(self).send_room_spec(old(self).entries@[i as int].id),
            old(bud).n() >= 2 * data@.len() + 2 * write_cap(*old(self), old(self).entries@[i as int].id) + 1 + 3 * c_swap(),
        ensures
            tidy_kept(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= 2 * data@.len() + 2 * write_cap(*old(self), old(self).entries@[i as int].id) + 1
                + 3 * c_swap(),
            // Rule 5: the stream takes no write (RFC 9000 §4.5).
            r is Err ==> allowed_stream_write_err(true, match old(self).tx_part(k) {
                Some(p) => write_ok(p, data@.len()),
                None => old(self).uni_openable(k) && data@.len() <= VARINT_MAX,
            }),
            ({
                let id = old(self).entries@[i as int].id;
                &&& final(self).wf()
                &&& final(self).failed_spec() == old(self).failed_spec()
                &&& final(self).rx_conn == old(self).rx_conn
                &&& final(self).q == old(self).q
                &&& final(self).rx_bidi == old(self).rx_bidi
                &&& final(self).rx_uni == old(self).rx_uni
                &&& qs4_rx_kept(*old(self), *final(self))
                &&& told_same(*old(self), *final(self))
                &&& local_uni_grew(*old(self), *final(self))
                &&& grants_kept(*old(self), *final(self))
                // QS-4b: the FIN written is recorded.
                &&& final(self).fins@ == if r is Ok { hist_write(old(self).fins@, id, data@, fin) } else { old(self).fins@ }
                &&& final(self).released == old(self).released
                &&& r is Ok <==> match old(self).tx_part(id) {
                    Some(p) => write_ok(p, data@.len()),
                    None => old(self).uni_openable(id) && data@.len() <= VARINT_MAX,
                }
                &&& r is Err ==> *final(self) == *old(self)
                &&& r is Ok ==> match final(self).tx_part(id) {
                    Some(q) => q.all_written() == (match old(self).tx_part(id) {
                        Some(p) => p.all_written(),
                        None => Seq::<u8>::empty(),
                    }) + data@ && q.fin_written_spec() == fin,
                    None => false,
                }
                &&& forall|j: u64| #[trigger] final(self).reset_rec(j) == old(self).reset_rec(j)
                &&& forall|j: u64| #[trigger] final(self).rx_trace(j) == old(self).rx_trace(j)
                &&& forall|j: u64| #[trigger] final(self).is_removed(j) == old(self).is_removed(j)
                &&& forall|j: u64| #[trigger] final(self).tx_out(j) == old(self).tx_out(j)
                &&& final(self).td_weight() == old(self).td_weight()
                &&& final(self).rx_backlog() == old(self).rx_backlog()
            }),
            final(bud).asked() <= old(bud).asked() + 2 * write_cap(*old(self), k) + 6 * avl::node_bytes::<()>(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        proof { lemma_tidy_refl(s0); }
        let ghost id = self.entries@[i as int].id;
        proof {
            lemma_part_at(s0, i as int);
            assert(entry_ok(s0.entries@[i as int], s0.rx_bidi, s0.rx_uni));
            s0.ids.lemma_wf();
            assert(created(s0.ids, id));
        }
        proof {
            lemma_entries_bound(*self);
        }
        let ok = match &self.entry_b(k, Ghost(i), Tracked(bud)).send {
            Some(p) => p.writable(data.len()),
            None => false,
        };
        if !ok {
            return Err(());
        }
        proof {
            let p0 = s0.entries@[i as int].send->0;
            lemma_sum_buf_le(s0.entries@, i as int);
            assert(MAX_SEND_BUFFER <= byteq::queue::MAX_QUEUE) by (compute_only);
            p0.lemma_room((MAX_SEND_BUFFER - s0.tx_held() + p0.held_spec()) as nat, data@.len() as nat);
            p0.lemma_held();
        }
        let mut e = Entry { id: k, recv: None, send: None, queued: false, released: false };
        self.entries.em_swap_b(k, Ghost(i), &mut e, Tracked(bud));
        if let Some(mut p) = e.send.take() {
            let _ = p.write_b(data, fin, Tracked(bud));
            // Each write is a flush point, one the room cut short too: a wait with nothing in flight leaves no byte behind.
            SendStream::flush(&mut p);
            e.send = Some(p);
        }
        let ghost ne = e;
        self.entries.em_swap_b(k, Ghost(i), &mut e, Tracked(bud));
        self.fins = Ghost(hist_write(self.fins@, k, data@, fin));
        proof {
            lemma_wrote_part(s0.entries@, i as int, s0.resets@, s0.removed@, s0.fins@);
            assert(self.entries@ == s0.entries@.update(i as int, ne));
            lemma_tidy_update(s0, *self, i as int, ne);
            assert(ne.recv == s0.entries@[i as int].recv);
            if let Some(r) = ne.recv {
                assert(s0.rtr@.insert(id, r.trace()) =~= s0.rtr@);
            }
            lemma_swap(s0, *self, i as int, ne);
            assert forall|k: int| 0 <= k < s0.entries@.len() implies #[trigger] self.entries@[k].id
                == s0.entries@[k].id by {}
            lemma_backlog_same(s0, *self);
            lemma_part_at(*self, i as int);
            assert forall|j: u64| #[trigger] self.rx_trace(j) == s0.rx_trace(j) by {}
            assert forall|j: u64| #[trigger] self.tx_out(j) == s0.tx_out(j) by {
                if j != id {
                    lemma_part_other(s0, *self, i as int, j);
                }
            }
        }
        Ok(())
    }

    pub(super) fn write_new_b(&mut self, id: u64, data: &[u8], fin: bool, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), ()>)
        requires
            old(self).wf(),
            !has_id(old(self).entries@, id),
            data@.len() <= res_room((MAX_SEND_BUFFER - old(self).tx_held()) as nat, 0),
            old(bud).n() >= 2 * data@.len() + 2 * write_cap(*old(self), id) + 1 + c_ins() + 3 * c_ixu(),
        ensures
            tidy_kept(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= 2 * data@.len() + 2 * write_cap(*old(self), id) + 1 + c_ins() + 3 * c_ixu(),
            final(self).wf(),
            final(self).td_weight() == old(self).td_weight(),
            final(self).failed_spec() == old(self).failed_spec(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_rx_kept(*old(self), *final(self)),
            told_same(*old(self), *final(self)),
            local_uni_grew(*old(self), *final(self)),
            grants_kept(*old(self), *final(self)),
            // QS-4b: the FIN written is recorded.
            final(self).fins@ == if r is Ok { hist_write(old(self).fins@, id, data@, fin) } else { old(self).fins@ },
            final(self).released == old(self).released,
            final(self).grants == old(self).grants,
            final(self).q == old(self).q,
            final(self).rx_bidi == old(self).rx_bidi,
            final(self).rx_uni == old(self).rx_uni,
            r is Ok <==> old(self).uni_openable(id) && data@.len() <= VARINT_MAX,
            // Rule 5: no stream of ours, or past the peer's stream limit (RFC 9000 §4.6, §19.11).
            r is Err ==> allowed_stream_write_err(true, old(self).uni_openable(id) && data@.len() <= VARINT_MAX),
            r is Err ==> *final(self) == *old(self),
            r is Ok ==> match final(self).tx_part(id) {
                Some(q) => q.all_written() == Seq::<u8>::empty() + data@ && q.fin_written_spec()
                    == fin,
                None => false,
            },
            old(self).tx_part(id) is None,
            forall|j: u64| #[trigger] final(self).reset_rec(j) == old(self).reset_rec(j),
            forall|j: u64| #[trigger] final(self).rx_trace(j) == old(self).rx_trace(j),
            forall|j: u64| #[trigger] final(self).is_removed(j) == old(self).is_removed(j),
            forall|j: u64| #[trigger] final(self).tx_out(j) == old(self).tx_out(j),
            final(self).rx_backlog() == old(self).rx_backlog(),
            final(bud).asked() <= old(bud).asked() + 2 * write_cap(*old(self), id) + entry_node() + 3 * avl::node_bytes::<()>(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        proof { lemma_tidy_refl(s0); }
        proof {
            self.ids.lemma_wf();
        }
        if id % 4 != 3 || data.len() as u64 > VARINT_MAX {
            return Err(());
        }
        if !self.ids.open_local_uni(id) {
            return Err(());
        }
        // `lemma_push_local`'s premise on the peer's streams, while the context is small.
        let ghost ids1 = self.ids;
        proof {
            assert(peer_side_kept(s0.ids, ids1));
        }
        let mut p = SendStream::new(self.tx_uni);
        proof {
            lemma_sum_buf_nonneg(s0.entries@);
            assert(MAX_SEND_BUFFER <= byteq::queue::MAX_QUEUE) by (compute_only);
            p.lemma_room((MAX_SEND_BUFFER - s0.tx_held()) as nat, data@.len() as nat);
        }
        let _ = p.write_b(data, fin, Tracked(bud));
        SendStream::flush(&mut p);
        let e = Entry { id, recv: None, send: Some(p), queued: false, released: false };
        proof {
            lemma_entries_bound(s0);
        }
        let Ghost(r) = self.entries.em_insert_due_b(e, Tracked(bud));
        self.fins = Ghost(hist_write(self.fins@, id, data@, fin));
        self.ends = Ghost(self.ends@.insert(id, 0));
        proof {
            assert(!created(s0.ids, id));
            lemma_wrote_none(s0.ids, s0.fins@, id);
            lemma_wt(0, 0, 0, 0);
            assert(self.ids == ids1);
            lemma_push_local(s0, *self, r as int, e);
            lemma_tidy_insert(s0, *self, r as int, e);
            lemma_backlog_ins(s0, *self, r as int, e);
            lemma_ins_idx(s0.entries@, r as int, e);
            lemma_part_at(*self, r as int);
            assert(self.entries@[r as int] == e);
            assert forall|j: u64| #[trigger] self.tx_out(j) == s0.tx_out(j) by {
                if j != id && has_id(self.entries@, j) {
                    let k = choose|k: int| 0 <= k < self.entries@.len() && (#[trigger] self.entries@[k]).id == j;
                    let kk = if k < r { k } else { k - 1 };
                    assert(k != r);
                    assert(self.entries@[k] == s0.entries@[kk]);
                    lemma_part_at(*self, k);
                    lemma_part_at(s0, kk);
                } else if j != id && has_id(s0.entries@, j) {
                    let k = choose|k: int| 0 <= k < s0.entries@.len() && (#[trigger] s0.entries@[k]).id == j;
                    let kk = if k < r { k } else { k + 1 };
                    assert(self.entries@[kk] == s0.entries@[k]);
                }
            }
        }
        Ok(())
    }

    pub fn reset_b(&mut self, id: u64, code: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !old(self).failed_spec(),
            code <= VARINT_MAX,
            old(bud).n() >= c_sfree() + c_find() + 3 * c_swap(),
        ensures
            // QS-4b (QS4-R3): the advertised stream windows unchanged.
            inits_kept(*old(self), *final(self)),
            // §4.1, §4.6: the credit record stands.
            grants_kept(*old(self), *final(self)),
            Self::reset_ensures(*old(self), *final(self), id, code),
            // QS-4: no receive history changes, nothing pushed, the peer limits kept; QS-4b: the only send side it ends
            // is `id`'s, by our reset (RFC 9000 §3.1).
            peer_app(*old(self), *final(self), None, Some(id), None),
            old(bud).n() - final(bud).n() <= c_sfree() + c_find() + 3 * c_swap(),
            final(bud).asked() <= old(bud).asked() + 6 * avl::node_bytes::<()>(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        proof { lemma_tidy_refl(s0); }
        let (found, Ghost(i)) = self.find_b(id, Tracked(bud));
        if found {
            proof {
                lemma_part_at(s0, i as int);
                assert(entry_ok(s0.entries@[i as int], s0.rx_bidi, s0.rx_uni));
                lemma_entries_bound(s0);
            }
            let fresh = match &self.entry_b(id, Ghost(i), Tracked(bud)).send {
                Some(p) => match p.state_exec() {
                    SendState::Ready | SendState::Send | SendState::DataSent => true,
                    _ => false,
                },
                None => false,
            };
            if fresh {
                let mut e = Entry { id: id, recv: None, send: None, queued: false, released: false };
                self.entries.em_swap_b(id, Ghost(i), &mut e, Tracked(bud));
                let ghost e0 = e;
                if let Some(mut p) = e.send.take() {
                    let _ = p.reset_b(code, Tracked(bud));
                    e.send = Some(p);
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
                proof {
                    assert(e0 == s0.entries@[i as int]);
                    assert(entry_ok(e0, s0.rx_bidi, s0.rx_uni));
                    e0.send->0.lemma_td();
                    e0.send->0.lemma_held();
                    lemma_res_mono(ne.send->0.td_window(), e0.send->0.peak_spec());
                    assert(val(ne, 9) <= val(e0, 9));
                    lemma_wt(
                        ne.send->0.ranges_held(),
                        ne.send->0.td_nodes(),
                        e0.send->0.ranges_held(),
                        e0.send->0.td_nodes(),
                    );
                    assert(val(ne, 11) + (if enq { kw() } else { 0int }) <= val(e0, 11));
                    lemma_reset_enqueue(s0, i as int, ne, enq);
                }
                self.entries.em_swap_b(id, Ghost(i), &mut e, Tracked(bud));
                if enq {
                    self.q.push(id);
                }
                self.resets = Ghost(self.resets@.insert(id, (code, true)));
                proof {
                    assert(self.entries@ == s0.entries@.update(i as int, ne));
                    lemma_tidy_update(s0, *self, i as int, ne);
                    assert(ne.recv == s0.entries@[i as int].recv);
                    if let Some(r) = ne.recv {
                        assert(s0.rtr@.insert(id, r.trace()) =~= s0.rtr@);
                    }
                    lemma_swap(s0, *self, i as int, ne);
                    assert forall|j: u64| #[trigger] self.rx_trace(j) == s0.rx_trace(j) by {}
                    assert forall|j: u64| j != id implies #[trigger] self.tx_out(j) == s0.tx_out(j) by {
                        lemma_part_other(s0, *self, i as int, j);
                    }
                    assert(self.send_reset(id));
                    assert(codes_kept(s0, *self)) by {
                        lemma_send_pre(s0, i as int);
                        e0.send->0.lemma_wf();
                        assert(s0.reset_rec(id) is None);
                    }
                    lemma_tops_swap(s0, *self, i as int);
                    lemma_reset_measure(s0, *self, i as int, ne, enq);
                    lemma_part_at(*self, i as int);
                }
            }
        }
        proof {
            assert forall|x: u64| #[trigger] self.wrote(x) == s0.wrote(x) + write_on(None, x) by {
                assert(s0.wrote(x) + Seq::<u8>::empty() =~= s0.wrote(x));
            }
            lemma_app_step(s0, *self, None, Some(id), None);
        }
    }
}

} // verus!
