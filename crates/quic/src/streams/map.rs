use super::*;
#[cfg(verus_keep_ghost)]
use crate::avl;

verus! {

broadcast use {crate::streams::hist::lemma_tops_self, crate::streams::hist::lemma_tops_steps};

impl Streams {
    /// Whether stream `id` has an entry, and its rank if so: one map lookup (`c_find`).
    pub(super) fn find(&self, id: u64) -> (r: (bool, Ghost<usize>, Ghost<nat>))
        requires
            self.wf(),
        ensures
            r.0 == has_id(self.entries@, id),
            r.0 ==> r.1@ < self.entries@.len() && self.entries@[r.1@ as int].id == id,
            r.2@ <= c_find(),
    {
        proof {
            lemma_entries_bound(*self);
        }
        self.entries.em_find(id)
    }

    /// Entry `i` (stream `id`'s): one descent (`c_swap`).
    pub(super) fn entry(&self, id: u64, Ghost(i): Ghost<usize>) -> (r: (&Entry, Ghost<nat>))
        requires
            self.wf(),
            i < self.entries@.len(),
            self.entries@[i as int].id == id,
        ensures
            *r.0 == self.entries@[i as int],
            r.1@ <= c_swap(),
    {
        proof {
            lemma_entries_bound(*self);
        }
        self.entries.em_get(id, Ghost(i))
    }

    /// Opens peer stream `x`, the next of its type.
    pub(super) fn open_one(&mut self, x: u64) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            x <= VARINT_MAX,
            x % 4 == 0 || x % 4 == 2,
            x / 4 == old(self).ids.peer_opened_spec(x % 4 == 0),
            peer_id_allowed(x, old(self).ids.peer_limit_spec(x % 4 == 0)),
        ensures
            tidy_kept(*old(self), *final(self)),
            final(self).wf(),
            final(self).same_rest(*old(self)),
            final(self).tx_held() == old(self).tx_held(),
            final(self).ids.peer_opened_spec(x % 4 == 0) == x / 4 + 1,
            final(self).ids.peer_opened_spec(x % 4 != 0) == old(self).ids.peer_opened_spec(
                x % 4 != 0,
            ),
            forall|b: bool| #[trigger]
                final(self).ids.peer_credit_spec(b) == old(self).ids.peer_credit_spec(b),
            final(self).ids.local_uni_spec() == old(self).ids.local_uni_spec(),
            parts_kept(*old(self), *final(self)),
            forall|j: u64| #[trigger] final(self).tx_out(j) == old(self).tx_out(j),
            // §3.1: a stream the peer opens can be sent on.
            x % 4 == 0 ==> (final(self).tx_part(x) matches Some(p) && p.state() is Ready),
            final(self).n_entries() == old(self).n_entries() + 1,
            r@ <= c_open1(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        proof {
            lemma_entries_bound(s0);
            assert forall|k: int| 0 <= k < s0.entries@.len() implies (#[trigger] s0.entries@[k]).id != x by {
                assert(created(s0.ids, s0.entries@[k].id));
                s0.ids.lemma_wf();
            }
        }
        let bidi = x % 4 == 0;
        let _ = self.ids.on_peer_stream(x);
        proof {
            crate::ring::lemma_window_ok(self.rx_bidi);
            crate::ring::lemma_window_ok(self.rx_uni);
        }
        let recv = RecvStream::new(x, if bidi { self.rx_bidi } else { self.rx_uni });
        let send = if bidi {
            Some(SendStream::new(self.tx_bidi))
        } else {
            None
        };
        let e = Entry { id: x, recv: Some(recv), send, queued: false, released: false };
        let (Ghost(r), Ghost(c)) = self.entries.em_insert(e);
        self.rtr = Ghost(self.rtr@.insert(x, Seq::empty()));
        self.ends = Ghost(if bidi { self.ends@.insert(x, 0) } else { self.ends@ });
        proof {
            lemma_open_one(s0, *self, x, r as int, e);
            lemma_tidy_insert(s0, *self, r as int, e);
            lemma_part_push(s0, *self, r as int, e);
            lemma_part_at(*self, r as int);
            assert(self.entries@[r as int] == e);
            assert(!created(s0.ids, x)) by {
                s0.ids.lemma_wf();
            }
            lemma_push_flight(s0, *self, r as int, e);
        }
        // The map insert and the parts built (`c_pnew`).
        Ghost(c + c_pnew())
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-3.2
    //# Before a stream is created, all streams of the same type with lower-
    //# numbered stream IDs MUST be created.
    /// Opens peer stream `id` and every lower one of its type not yet open, one at a time.
    pub(super) fn open_to(&mut self, id: u64) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            id <= VARINT_MAX,
            id % 4 == 0 || id % 4 == 2,
            peer_id_allowed(id, old(self).ids.peer_limit_spec(id % 4 == 0)),
        ensures
            tidy_kept(*old(self), *final(self)),
            final(self).wf(),
            final(self).same_rest(*old(self)),
            final(self).tx_held() == old(self).tx_held(),
            final(self).ids.peer_created_spec(id),
            forall|b: bool| #[trigger]
                final(self).ids.peer_credit_spec(b) == old(self).ids.peer_credit_spec(b),
            final(self).ids.local_uni_spec() == old(self).ids.local_uni_spec(),
            parts_kept(*old(self), *final(self)),
            forall|j: u64| #[trigger] final(self).tx_out(j) == old(self).tx_out(j),
            id % 4 == 0 && !old(self).ids.peer_created_spec(id) ==> (final(self).tx_part(id) matches Some(p) && p.state() is Ready),
            old(self).n_entries() <= final(self).n_entries(),
            r@ <= (final(self).n_entries() - old(self).n_entries()) * c_open1(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let ghost mut work: nat = 0;
        let bidi = id % 4 == 0;
        proof {
            self.ids.lemma_wf();
            assert(MAX_STREAMS_LIMIT == 0x1000_0000_0000_0000) by (compute_only);
        }
        let mut x = 4 * self.ids.peer_opened(bidi) + id % 4;
        proof { lemma_tidy_refl(s0); }
        while x <= id
            invariant
                self.wf(),
                self.same_rest(s0),
                tidy_kept(s0, *self),
                self.tx_held() == s0.tx_held(),
                s0.wf(),
                id <= VARINT_MAX,
                id % 4 == 0 || id % 4 == 2,
                bidi == (id % 4 == 0),
                x == 4 * self.ids.peer_opened_spec(bidi) + id % 4,
                forall|b: bool| #[trigger]
                    self.ids.peer_credit_spec(b) == s0.ids.peer_credit_spec(b),
                self.ids.local_uni_spec() == s0.ids.local_uni_spec(),
                peer_id_allowed(id, s0.ids.peer_limit_spec(bidi)),
                parts_kept(s0, *self),
                forall|j: u64| #[trigger] self.tx_out(j) == s0.tx_out(j),
                bidi && !s0.ids.peer_created_spec(id) ==> x <= id + 4,
                x == id + 4 && bidi && !s0.ids.peer_created_spec(id) ==> (self.tx_part(id) matches Some(p) && p.state() is Ready),
                s0.n_entries() <= self.n_entries(),
                work <= (self.n_entries() - s0.n_entries()) * c_open1(),
            decreases id + 4 - x,
        {
            proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
            proof {
                self.ids.lemma_wf();
                s0.ids.lemma_wf();
            }
            let ghost s1 = *self;
            let Ghost(c) = self.open_one(x);
            proof {
                work = work + c;
                // one more insert added to the charge so far
                assert((s1.n_entries() - s0.n_entries()) * c_open1() + c_open1() == (self.n_entries() - s0.n_entries()) * c_open1()) by (nonlinear_arith)
                    requires
                        self.n_entries() == s1.n_entries() + 1,
                ;
                self.ids.lemma_wf();
                assert(MAX_STREAMS_LIMIT == 0x1000_0000_0000_0000) by (compute_only);
                lemma_tidy_trans(s0, s1, *self);
                assert forall|j: u64| #[trigger] self.rx_trace(j) == s0.rx_trace(j) by {
                    assert(self.rx_trace(j) == s1.rx_trace(j));
                }
                assert forall|j: u64| #[trigger] s0.tx_part(j) is Some implies self.tx_part(j)
                    == s0.tx_part(j) by {
                    assert(s1.tx_part(j) == s0.tx_part(j));
                }
                assert forall|j: u64| #[trigger] self.tx_out(j) == s0.tx_out(j) by {
                    assert(s1.tx_out(j) == s0.tx_out(j));
                }
            }
            x = x + 4;
        }
        proof {
            self.ids.lemma_wf();
        }
        Ghost(work)
    }

    /// `gc`'s removal of entry `i`, which nothing keeps: its cost.
    #[verifier::spinoff_prover]
    fn gc_remove(&mut self, id: u64, Ghost(i): Ghost<usize>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == id,
            crate::streams::tidy::done(old(self).entries@[i as int]),
            crate::streams::pend::ent_idle(old(self).entries@[i as int]),
        ensures
            tidy_kept(*old(self), *final(self)),
            !final(self).lingers(id),
            final(self).fins == old(self).fins,
            final(self).n_entries() <= old(self).n_entries() <= final(self).n_entries() + 1,
            // RFC 9000 §4.4: a stream's state goes only once each of its parts is terminal (§3.1, §3.2).
            final(self).n_entries() < old(self).n_entries() ==> ({
                let e = old(self).entries@[i as int];
                &&& e.recv matches Some(p) ==> crate::recv_stream::terminal(p.rfc().state)
                &&& e.send matches Some(p) ==> p.state() is DataRecvd || p.state() is ResetRecvd
            }),
            r@ <= (old(self).n_entries() - final(self).n_entries()) * c_gc(),
            final(self).wf(),
            final(self).same_traces(*old(self)),
            final(self).resets == old(self).resets,
            final(self).failed == old(self).failed,
            final(self).conn_recv == old(self).conn_recv,
            final(self).conn_counted == old(self).conn_counted,
            final(self).q == old(self).q,
            final(self).tx_held() <= old(self).tx_held(),
            final(self).td_weight() == old(self).td_weight(),
            final(self).measure() == old(self).measure(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_kept(*old(self), *final(self)),
            grants_kept(*old(self), *final(self)),
            ({
                let id = old(self).entries@[i as int].id;
                &&& forall|j: u64| #[trigger]
                    final(self).is_removed(j) == (old(self).is_removed(j) || (j == id
                        && final(self).is_removed(id)))
                &&& final(self).is_removed(id) ==> !old(self).is_removed(id) && (id % 4 == 0 || id
                    % 4 == 2)
                &&& forall|b: bool| #[trigger]
                    final(self).peer_closed(b) == old(self).peer_closed(b) || (
                    final(self).peer_closed(b) == old(self).peer_closed(b) + 1 && (id % 4 == 0)
                        == b && final(self).is_removed(id))
            }),
            tx_kept_but(*old(self), *final(self), None),
            // ruling RSF-R2: only an idle part is removed, so every stream's pending frames are as before.
            forall|j: u64| #[trigger] final(self).reset_pending(j) == old(self).reset_pending(j),
            forall|j: u64| #[trigger] final(self).stop_pending(j) == old(self).stop_pending(j),
    {
        hide(Streams::let_go);
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let ghost a = self.entries@;
        let ghost mut work: nat = 0;
        proof {
            assert(entry_ok(a[i as int], self.rx_bidi, self.rx_uni));
        }
        proof {
            lemma_entries_bound(s0);
        }
        let (e, Ghost(cm)) = self.entries.em_remove(id, Ghost(i));
        proof {
            assert(e == a[i as int]);
            self.ids.lemma_wf();
            lemma_sum_remove(a, i as int, 0);
            lemma_sum_remove(a, i as int, 1);
            lemma_sum_remove(a, i as int, 4);
            lemma_sum_remove(a, i as int, 6);
            lemma_sum_remove(a, i as int, 8);
            lemma_sum_kind_nonneg(a.remove(i as int), 4);
            lemma_sum_kind_nonneg(a.remove(i as int), 6);
            if let Some(r) = e.recv {
                r.lemma_wf();
                // Terminal, so nothing buffered and its ring holds no page (`c_rempty`).
                assert(r.buffered_phys() == 0);
            }
            // The sending part dropped holds no node: not queued, so its slot is empty; terminal, so its sets are.
            lemma_queue_ok(a, s0.q);
            lemma_qinv_facts(a, s0.q@);
            if let Some(p) = e.send {
                p.lemma_sets_idle();
                assert(p.td_nodes() == 0 && p.ranges_held() == 0);
                lemma_wt(0, 0, 0, 0);
            }
            lemma_sum_remove(a, i as int, 11);
            lemma_sum_w_nonneg(a);
            lemma_sum_w_nonneg(a.remove(i as int));
            lemma_entries_bound(s0);
            // The removal, the ring and the queue.
            work = work + cm + 1 + c_rempty() + c_sfree();
        }
        self.tx_gone = Ghost((self.tx_gone@ + val(e, 8)) as nat);
        if e.id % 4 != 3 {
            self.ids.on_peer_closed(e.id % 4 == 0);
            self.removed = Ghost(self.removed@.insert(e.id));
            self.gone = Ghost((self.gone@ + val(e, 0)) as nat);
        }
        proof {
            lemma_gc(s0, *self, i as int, e);
            lemma_gc_flight(s0, *self, i as int);
            lemma_gc_pending(s0, *self, i as int);
            // The cost ensures, stated (9b3 Task 10: avl's move to byteq changed the SMT context and Z3 lost it).
            assert(s0.n_entries() == self.n_entries() + 1);
            assert(work <= (s0.n_entries() - self.n_entries()) * c_gc()) by (nonlinear_arith)
                requires
                    s0.n_entries() - self.n_entries() == 1,
                    work <= c_gc(),
            ;
        }
        proof {
            lemma_gc_measure(s0, *self, i as int);
            lemma_tidy_swept(s0, *self, i as int);
            s0.ids.lemma_wf();
            self.ids.lemma_wf();
        }
        Ghost(work)
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-4.4
    //# Both endpoints MUST maintain flow control state
    //# for the stream in the unterminated direction until that direction
    //# enters a terminal state.
    // scope: For a bidirectional stream: the entry stays until all its parts are terminal; a unidirectional one has one part.
    /// Removes entry `i` once all its parts are terminal, it is not queued and (a peer stream) the application released it (H34-R1) (so its sending part's teardown slot is
    /// empty, `qinv`); a removed peer stream is re-credited (MAX_STREAMS), and its buffers are dropped: a terminal
    /// receiving part's ring, which holds no page (asserted below), so its slots visited and its vector freed
    /// (`c_rempty`), and the sending part's queue (its sets
    /// and slot are empty, asserted below: at most `c_sfree()`). Returns the removal's cost (`c_gc`, 0 when it removes
    /// nothing), so every caller charges it: `deliver_some`, the frame path and the ACK path (9b2 Task 10d item 5).
    #[verifier::spinoff_prover]
    pub(super) fn gc(&mut self, id: u64, Ghost(i): Ghost<usize>) -> (r: (Ghost<nat>, Ghost<nat>))
        requires
            old(self).wf(),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == id,
        ensures
            tidy_kept(*old(self), *final(self)),
            !final(self).lingers(id),
            final(self).fins == old(self).fins,
            final(self).n_entries() <= old(self).n_entries() <= final(self).n_entries() + 1,
            // RFC 9000 §4.4: a stream's state goes only once each of its parts is terminal (§3.1, §3.2).
            final(self).n_entries() < old(self).n_entries() ==> ({
                let e = old(self).entries@[i as int];
                &&& e.recv matches Some(p) ==> crate::recv_stream::terminal(p.rfc().state)
                &&& e.send matches Some(p) ==> p.state() is DataRecvd || p.state() is ResetRecvd
            }),
            r.0@ <= c_swap(),
            r.1@ <= (old(self).n_entries() - final(self).n_entries()) * c_gc(),
            final(self).wf(),
            final(self).same_traces(*old(self)),
            final(self).resets == old(self).resets,
            final(self).failed == old(self).failed,
            final(self).conn_recv == old(self).conn_recv,
            final(self).conn_counted == old(self).conn_counted,
            final(self).q == old(self).q,
            final(self).tx_held() <= old(self).tx_held(),
            final(self).td_weight() == old(self).td_weight(),
            final(self).measure() == old(self).measure(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_kept(*old(self), *final(self)),
            grants_kept(*old(self), *final(self)),
            ({
                let id = old(self).entries@[i as int].id;
                &&& forall|j: u64| #[trigger]
                    final(self).is_removed(j) == (old(self).is_removed(j) || (j == id
                        && final(self).is_removed(id)))
                &&& final(self).is_removed(id) ==> !old(self).is_removed(id) && (id % 4 == 0 || id
                    % 4 == 2)
                &&& forall|b: bool| #[trigger]
                    final(self).peer_closed(b) == old(self).peer_closed(b) || (
                    final(self).peer_closed(b) == old(self).peer_closed(b) + 1 && (id % 4 == 0)
                        == b && final(self).is_removed(id))
            }),
            tx_kept_but(*old(self), *final(self), None),
            // ruling RSF-R2: only an idle part is removed, so every stream's pending frames are as before.
            forall|j: u64| #[trigger] final(self).reset_pending(j) == old(self).reset_pending(j),
            forall|j: u64| #[trigger] final(self).stop_pending(j) == old(self).stop_pending(j),
    {
        hide(Streams::let_go);
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let ghost a = self.entries@;
        let ghost mut work: nat = 0;
        proof {
            assert(entry_ok(a[i as int], self.rx_bidi, self.rx_uni));
        }
        // A queued entry stays until `deliver_some` pops it (D13: every queued id is a live entry's).
        let (e, cr) = self.entry(id, Ghost(i));
        let done = {
            !e.queued && (e.released || e.id % 4 == 3) && (match &e.recv {
                // EVCAP-R3: and the application took every event of it, so no queued event outlives its entry.
                Some(r) => r.is_terminal() && r.queued_events() == 0 && !r.stop_queued(),
                None => true,
            }) && (match &e.send {
                Some(p) => p.is_terminal(),
                None => true,
            })
        };
        if done {
            let Ghost(w) = self.gc_remove(id, Ghost(i));
            return (cr, Ghost(w));
        }
        proof {
            lemma_gc_measure(s0, *self, i as int);
            lemma_tidy_swept(s0, *self, i as int);
            s0.ids.lemma_wf();
            self.ids.lemma_wf();
        }
        (cr, Ghost(work))
    }
}


/// `gc_b`'s cost: the look at the entry, and `c_gc` for the one it removes, if it does.
proof fn lemma_gc_cost(d: nat, spent: int)
    requires
        d == 0 && spent <= c_swap() || d == 1 && spent <= c_swap() + c_gc(),
    ensures
        spent <= c_swap() + d * c_gc(),
{
    assert(d * c_gc() == if d == 0 { 0 } else { c_gc() }) by (nonlinear_arith)
        requires
            d == 0 || d == 1,
    ;
}

// ---- The budget forms (FD-7, T17-template.md): `NAME_b` is `NAME` with its ghost cost ticked on `bud`.
impl Streams {
    #[verifier::spinoff_prover]
    pub(super) fn gc_b(&mut self, id: u64, Ghost(i): Ghost<usize>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == id,
            old(bud).n() >= c_swap() + c_gc(),
        ensures
            tidy_kept(*old(self), *final(self)),
            !final(self).lingers(id),
            final(bud).asked() <= old(bud).asked(),
            final(self).fins == old(self).fins,
            final(self).n_entries() <= old(self).n_entries() <= final(self).n_entries() + 1,
            old(bud).n() - final(bud).n() <= c_swap() + (old(self).n_entries() - final(self).n_entries()) * c_gc(),
            opened_kept(*old(self), *final(self)),
            final(self).wf(),
            final(self).same_traces(*old(self)),
            final(self).resets == old(self).resets,
            final(self).failed == old(self).failed,
            final(self).conn_recv == old(self).conn_recv,
            final(self).conn_counted == old(self).conn_counted,
            final(self).q == old(self).q,
            final(self).tx_held() <= old(self).tx_held(),
            final(self).td_weight() == old(self).td_weight(),
            final(self).measure() == old(self).measure(),
            final(self).rx_conn == old(self).rx_conn,
            qs4_kept(*old(self), *final(self)),
            grants_kept(*old(self), *final(self)),
            ({
                let id = old(self).entries@[i as int].id;
                &&& forall|j: u64| #[trigger]
                    final(self).is_removed(j) == (old(self).is_removed(j) || (j == id
                        && final(self).is_removed(id)))
                &&& final(self).is_removed(id) ==> !old(self).is_removed(id) && (id % 4 == 0 || id
                    % 4 == 2)
                &&& forall|b: bool| #[trigger]
                    final(self).peer_closed(b) == old(self).peer_closed(b) || (
                    final(self).peer_closed(b) == old(self).peer_closed(b) + 1 && (id % 4 == 0)
                        == b && final(self).is_removed(id))
            }),
            tx_kept_but(*old(self), *final(self), None),
            forall|j: u64| #[trigger] final(self).reset_pending(j) == old(self).reset_pending(j),
            forall|j: u64| #[trigger] final(self).stop_pending(j) == old(self).stop_pending(j),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let ghost a = self.entries@;
        let ghost b0 = bud.n();
        proof {
            assert(entry_ok(a[i as int], self.rx_bidi, self.rx_uni));
            lemma_entries_bound(s0);
        }
        // A queued entry stays until `deliver_some` pops it (D13: every queued id is a live entry's).
        let done = {
            let e = self.entry_b(id, Ghost(i), Tracked(bud));
            !e.queued && (e.released || e.id % 4 == 3) && (match &e.recv {
                // EVCAP-R3: and the application took every event of it, so no queued event outlives its entry.
                Some(r) => r.is_terminal() && r.queued_events() == 0 && !r.stop_queued(),
                None => true,
            }) && (match &e.send {
                Some(p) => p.is_terminal(),
                None => true,
            })
        };
        if done {
            // The ring and the queue, then the removal (`c_gc`).
            tick(Tracked(bud), (NP_MAX + 4) as u64);
            let e = self.entries.em_remove_b(id, Ghost(i), Tracked(bud));
            proof {
                assert(e == a[i as int]);
                self.ids.lemma_wf();
                lemma_sum_remove(a, i as int, 0);
                lemma_sum_remove(a, i as int, 1);
                lemma_sum_remove(a, i as int, 4);
                lemma_sum_remove(a, i as int, 6);
                lemma_sum_remove(a, i as int, 8);
                lemma_sum_kind_nonneg(a.remove(i as int), 4);
                lemma_sum_kind_nonneg(a.remove(i as int), 6);
                if let Some(r) = e.recv {
                    r.lemma_wf();
                    // Terminal, so nothing buffered and its ring holds no page (`c_rempty`).
                    assert(r.buffered_phys() == 0);
                }
                // The sending part dropped holds no node: not queued, so its slot is empty; terminal, so its sets are.
                lemma_queue_ok(a, s0.q);
                lemma_qinv_facts(a, s0.q@);
                if let Some(p) = e.send {
                    p.lemma_sets_idle();
                    assert(p.td_nodes() == 0 && p.ranges_held() == 0);
                    lemma_wt(0, 0, 0, 0);
                }
                lemma_sum_remove(a, i as int, 11);
                lemma_sum_w_nonneg(a);
                lemma_sum_w_nonneg(a.remove(i as int));
                lemma_entries_bound(s0);
            }
            self.tx_gone = Ghost((self.tx_gone@ + val(e, 8)) as nat);
            if e.id % 4 != 3 {
                self.ids.on_peer_closed(e.id % 4 == 0);
                self.removed = Ghost(self.removed@.insert(e.id));
                self.gone = Ghost((self.gone@ + val(e, 0)) as nat);
            }
            proof {
                lemma_gc(s0, *self, i as int, e);
                lemma_gc_flight(s0, *self, i as int);
                lemma_gc_pending(s0, *self, i as int);
                assert(s0.n_entries() == self.n_entries() + 1);
                lemma_gc_cost(1, b0 - bud.n());
            }
        } else {
            proof {
                lemma_gc_cost(0, b0 - bud.n());
            }
        }
        proof {
            lemma_gc_measure(s0, *self, i as int);
            lemma_tidy_swept(s0, *self, i as int);
            s0.ids.lemma_wf();
            self.ids.lemma_wf();
        }
    }

    /// `open_one` on the Budget API.
    pub(super) fn open_one_b(&mut self, x: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            x <= VARINT_MAX,
            x % 4 == 0 || x % 4 == 2,
            x / 4 == old(self).ids.peer_opened_spec(x % 4 == 0),
            peer_id_allowed(x, old(self).ids.peer_limit_spec(x % 4 == 0)),
            old(bud).n() >= c_open1(),
        ensures
            tidy_kept(*old(self), *final(self)),
            final(bud).asked() <= old(bud).asked() + node_bytes::<Entry>(),
            final(self).wf(),
            final(self).same_rest(*old(self)),
            final(self).tx_held() == old(self).tx_held(),
            final(self).ids.peer_opened_spec(x % 4 == 0) == x / 4 + 1,
            final(self).ids.peer_opened_spec(x % 4 != 0) == old(self).ids.peer_opened_spec(
                x % 4 != 0,
            ),
            forall|b: bool| #[trigger]
                final(self).ids.peer_credit_spec(b) == old(self).ids.peer_credit_spec(b),
            final(self).ids.local_uni_spec() == old(self).ids.local_uni_spec(),
            parts_kept(*old(self), *final(self)),
            forall|j: u64| #[trigger] final(self).tx_out(j) == old(self).tx_out(j),
            // §3.1: a stream the peer opens can be sent on.
            x % 4 == 0 ==> (final(self).tx_part(x) matches Some(p) && p.state() is Ready),
            final(self).n_entries() == old(self).n_entries() + 1,
            old(bud).n() - final(bud).n() <= c_open1(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        proof {
            lemma_entries_bound(s0);
            assert forall|k: int| 0 <= k < s0.entries@.len() implies (#[trigger] s0.entries@[k]).id != x by {
                assert(created(s0.ids, s0.entries@[k].id));
                s0.ids.lemma_wf();
            }
        }
        let bidi = x % 4 == 0;
        let _ = self.ids.on_peer_stream(x);
        proof {
            crate::ring::lemma_window_ok(self.rx_bidi);
            crate::ring::lemma_window_ok(self.rx_uni);
        }
        let recv = RecvStream::new(x, if bidi { self.rx_bidi } else { self.rx_uni });
        let send = if bidi {
            Some(SendStream::new(self.tx_bidi))
        } else {
            None
        };
        let e = Entry { id: x, recv: Some(recv), send, queued: false, released: false };
        // The parts built (`c_pnew`), then the map insert.
        tick(Tracked(bud), 2);
        let Ghost(r) = self.entries.em_insert_b(e, Tracked(bud));
        self.rtr = Ghost(self.rtr@.insert(x, Seq::empty()));
        self.ends = Ghost(if bidi { self.ends@.insert(x, 0) } else { self.ends@ });
        proof {
            lemma_open_one(s0, *self, x, r as int, e);
            lemma_tidy_insert(s0, *self, r as int, e);
            lemma_part_push(s0, *self, r as int, e);
            lemma_part_at(*self, r as int);
            assert(self.entries@[r as int] == e);
            assert(!created(s0.ids, x)) by {
                s0.ids.lemma_wf();
            }
            lemma_push_flight(s0, *self, r as int, e);
        }
    }

    /// `open_to` on the Budget API: within `c_open()`, charged `c_open1()` per stream opened.
    pub(super) fn open_to_b(&mut self, id: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            id <= VARINT_MAX,
            id % 4 == 0 || id % 4 == 2,
            peer_id_allowed(id, old(self).ids.peer_limit_spec(id % 4 == 0)),
            old(bud).n() >= c_open(),
        ensures
            tidy_kept(*old(self), *final(self)),
            final(bud).asked() + final(self).open_ask() <= old(bud).asked() + old(self).open_ask(),
            final(self).wf(),
            final(self).same_rest(*old(self)),
            final(self).tx_held() == old(self).tx_held(),
            final(self).ids.peer_created_spec(id),
            forall|b: bool| #[trigger]
                final(self).ids.peer_credit_spec(b) == old(self).ids.peer_credit_spec(b),
            final(self).ids.local_uni_spec() == old(self).ids.local_uni_spec(),
            parts_kept(*old(self), *final(self)),
            forall|j: u64| #[trigger] final(self).tx_out(j) == old(self).tx_out(j),
            id % 4 == 0 && !old(self).ids.peer_created_spec(id) ==> (final(self).tx_part(id) matches Some(p) && p.state() is Ready),
            old(self).n_entries() <= final(self).n_entries(),
            old(bud).n() - final(bud).n() <= (final(self).n_entries() - old(self).n_entries()) * c_open1(),
            old(bud).n() + final(self).open_debt() <= final(bud).n() + old(self).open_debt(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let ghost b0 = bud.n();
        let bidi = id % 4 == 0;
        proof {
            self.ids.lemma_wf();
            assert(MAX_STREAMS_LIMIT == 0x1000_0000_0000_0000) by (compute_only);
        }
        let mut x = 4 * self.ids.peer_opened(bidi) + id % 4;
        proof { lemma_tidy_refl(s0); }
        while x <= id
            invariant
                bud.asked() + self.open_ask() <= old(bud).asked() + s0.open_ask(),
                self.wf(),
                self.same_rest(s0),
                tidy_kept(s0, *self),
                self.tx_held() == s0.tx_held(),
                s0.wf(),
                id <= VARINT_MAX,
                id % 4 == 0 || id % 4 == 2,
                bidi == (id % 4 == 0),
                x == 4 * self.ids.peer_opened_spec(bidi) + id % 4,
                forall|b: bool| #[trigger]
                    self.ids.peer_credit_spec(b) == s0.ids.peer_credit_spec(b),
                self.ids.local_uni_spec() == s0.ids.local_uni_spec(),
                peer_id_allowed(id, s0.ids.peer_limit_spec(bidi)),
                parts_kept(s0, *self),
                forall|j: u64| #[trigger] self.tx_out(j) == s0.tx_out(j),
                bidi && !s0.ids.peer_created_spec(id) ==> x <= id + 4,
                x == id + 4 && bidi && !s0.ids.peer_created_spec(id) ==> (self.tx_part(id) matches Some(p) && p.state() is Ready),
                s0.n_entries() <= self.n_entries(),
                b0 >= c_open(),
                b0 - bud.n() <= (self.n_entries() - s0.n_entries()) * c_open1(),
                b0 + self.open_debt() <= bud.n() + s0.open_debt(),
            decreases id + 4 - x,
        {
            proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
            proof {
                self.ids.lemma_wf();
                s0.ids.lemma_wf();
            }
            let ghost s1 = *self;
            let ghost b1 = bud.n();
            proof {
                self.lemma_n_entries();
                lemma_open_room(b0, b1, s0.n_entries(), s1.n_entries());
            }
            self.open_one_b(x, Tracked(bud));
            proof {
                Streams::lemma_open_debt_step(s1, *self, bidi);
                lemma_ins_step_b(b0, b1, bud.n(), s0.n_entries(), s1.n_entries(), self.n_entries());
                self.ids.lemma_wf();
                assert(MAX_STREAMS_LIMIT == 0x1000_0000_0000_0000) by (compute_only);
                lemma_tidy_trans(s0, s1, *self);
                assert forall|j: u64| #[trigger] self.rx_trace(j) == s0.rx_trace(j) by {
                    assert(self.rx_trace(j) == s1.rx_trace(j));
                }
                assert forall|j: u64| #[trigger] s0.tx_part(j) is Some implies self.tx_part(j)
                    == s0.tx_part(j) by {
                    assert(s1.tx_part(j) == s0.tx_part(j));
                }
                assert forall|j: u64| #[trigger] self.tx_out(j) == s0.tx_out(j) by {
                    assert(s1.tx_out(j) == s0.tx_out(j));
                }
            }
            x = x + 4;
        }
        proof {
            self.ids.lemma_wf();
        }
    }

    pub(super) fn find_b(&self, id: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (bool, Ghost<usize>))
        requires
            self.wf(),
            old(bud).n() >= c_find(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            r.0 == has_id(self.entries@, id),
            r.0 ==> r.1@ < self.entries@.len() && self.entries@[r.1@ as int].id == id,
            old(bud).n() - final(bud).n() <= c_find(),
    {
        proof {
            lemma_entries_bound(*self);
        }
        self.entries.em_find_b(id, Tracked(bud))
    }

    pub(super) fn entry_b<'a>(&'a self, id: u64, Ghost(i): Ghost<usize>, Tracked(bud): Tracked<&mut Budget>) -> (r: &'a Entry)
        requires
            self.wf(),
            i < self.entries@.len(),
            self.entries@[i as int].id == id,
            old(bud).n() >= c_swap(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            *r == self.entries@[i as int],
            old(bud).n() - final(bud).n() <= c_swap(),
    {
        proof {
            lemma_entries_bound(*self);
        }
        self.entries.em_get_b(id, Ghost(i), Tracked(bud))
    }
}

} // verus!
