use super::*;

verus! {

impl Streams {
    /// The streams of a connection leaving Open, whole, in O(1) (D13): `backlog_step` frees them a bounded step at a
    /// time. Their measure is at most this one's sending weight plus one per possible entry and one.
    pub fn into_dead(self) -> (r: DeadStreams)
        requires
            self.wf(),
        ensures
            r.wf(),
            r.measure() <= self.td_weight() + max_entries() + 1,
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        proof {
            lemma_entries_bound(self);
            let s = self.entries@;
            assert forall|k: int| 0 <= k < s.len() implies dead_ok(#[trigger] s[k]) by {
                assert(entry_ok(s[k], self.rx_bidi, self.rx_uni));
                if let Some(p) = s[k].send {
                    lemma_sum_buf_le(s, k);
                    assert(MAX_SEND_BUFFER == 1048576) by (compute_only);
                    p.lemma_weight();
                }
            }
            lemma_sum_w_nonneg(s);
        }
        DeadStreams { entries: self.entries }
    }
}

impl DeadStreams {
    pub closed spec fn wf(&self) -> bool {
        &&& self.entries@.len() <= max_entries()
        &&& forall|k: int| 0 <= k < self.entries@.len() ==> dead_ok(#[trigger] self.entries@[k])
    }

    /// D13's measure for a closed connection's streams: one per entry and its sending part's weighted nodes, and one
    /// for the vectors themselves.
    pub closed spec fn measure(&self) -> nat {
        self.entries@.len() + sum(self.entries@, 11) as nat + 1
    }

    /// The measure's bound: the entries' and their parts' (`dead_ok`).
    pub proof fn lemma_measure(&self)
        requires
            self.wf(),
        ensures
            1 <= self.measure() <= max_entries() * (1 + 2058 * kw()) + 1,
            self.len_spec() == 0 ==> self.measure() == 1,
    {
        reveal(wf_limits);
        reveal(wf_flow);
        reveal(wf_send_buf);
    reveal(wf_entries);
        lemma_sum_w_le(self.entries@);
        lemma_sum_w_nonneg(self.entries@);
        let n = self.entries@.len() as int;
        assert(n + n * (2058 * kw()) <= max_entries() * (1 + 2058 * kw())) by (nonlinear_arith)
            requires
                n <= max_entries(),
                kw() > 0,
        ;
    }

    /// The entries left.
    pub closed spec fn len_spec(&self) -> nat {
        self.entries@.len()
    }

    /// Test support: the entries left.
    #[doc(hidden)]
    pub fn entries_left(&self) -> (r: usize)
        ensures
            r == self.len_spec(),
    {
        self.entries.len()
    }

    /// No entry is left.
    pub fn is_empty(&self) -> (r: bool)
        ensures
            r == (self.len_spec() == 0),
    {
        self.entries.len() == 0
    }

    /// `reap`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn reap_ensures(old: DeadStreams, new: DeadStreams, budget: u64, r: Ghost<nat>) -> bool {
        &&& new.wf()
        &&& new.measure() < old.measure()
        &&& r@ <= budget + c_dstep()
    }

    /// One bounded step on the last entry: its sending part's sets move to its slot (once, O(1)) and the slot is
    /// reaped within `budget`; an entry with no node left is dropped (its ring and queue, `c_dstep`). The measure falls.
    pub fn reap(&mut self, budget: u64) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).len_spec() > 0,
            crate::avl::c_pop() * 127 + 2 <= budget,
        ensures
            Self::reap_ensures(*old(self), *final(self), budget, r),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = self.entries@;
        let ghost mut work: nat = 0;
        let n = self.entries.len();
        let mut e = Entry { id: 0, recv: None, send: None, queued: false };
        self.entries.set_and_swap(n - 1, &mut e);
        let ghost e0 = e;
        proof {
            assert(e0 == s0[n - 1]);
            assert(dead_ok(e0));
            if let Some(q) = e0.send {
                q.lemma_td();
                if q.td_nodes() > 0 {
                    q.lemma_sets_idle();
                }
            }
        }
        let mut keep = false;
        if let Some(mut p) = e.send.take() {
            if !p.has_td() {
                let Ghost(c1) = p.retire();
                proof {
                    work = work + c1;
                }
            }
            let ghost p1 = p;
            if p.has_td() {
                let Ghost(c2) = p.reap(budget);
                proof {
                    p.lemma_same_but_td(p1);
                }
                proof {
                    work = work + c2;
                }
                keep = true;
            }
            e.send = Some(p);
        }
        let ghost ne = e;
        proof {
            if let Some(p) = ne.send {
                let q = e0.send->0;
                lemma_wt(p.ranges_held(), p.td_nodes(), q.ranges_held(), q.td_nodes());
            }
        }
        if keep {
            self.entries.set_and_swap(n - 1, &mut e);
            proof {
                assert(self.entries@ == s0.update(n - 1, ne));
                lemma_sum_update(s0, n - 1, ne, 11);
                assert forall|k: int| 0 <= k < self.entries@.len() implies dead_ok(#[trigger] self.entries@[k]) by {
                    if k != n - 1 {
                        assert(self.entries@[k] == s0[k]);
                    }
                }
            }
        } else {
            let _ = self.entries.pop();
            proof {
                // The entry goes with no node left: its ring and its queue are what drop.
                work = work + c_rfree() + c_sfree();
                assert(self.entries@ =~= s0.drop_last());
                assert(s0.drop_last() =~= s0.remove(n - 1));
                lemma_sum_remove(s0, n - 1, 11);
                if let Some(p) = ne.send {
                    assert(p.td_nodes() == 0);
                }
                assert forall|k: int| 0 <= k < self.entries@.len() implies dead_ok(#[trigger] self.entries@[k]) by {
                    assert(self.entries@[k] == s0[k]);
                }
            }
        }
        proof {
            lemma_sum_w_nonneg(s0);
            lemma_sum_w_nonneg(self.entries@);
        }
        Ghost(work)
    }
}


// ---- The budget forms (FD-7, T17-template.md): `NAME_b` is `NAME` with its ghost cost ticked on `bud`.
impl DeadStreams {
    pub fn reap_b(&mut self, budget: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).len_spec() > 0,
            crate::avl::c_pop() * 127 + 2 <= budget,
            old(bud).n() >= budget + c_dstep(),
        ensures
            final(self).wf(),
            final(self).measure() < old(self).measure(),
            old(bud).n() - final(bud).n() <= budget + c_dstep(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = self.entries@;
        let ghost b0 = bud.n();
        let n = self.entries.len();
        let mut e = Entry { id: 0, recv: None, send: None, queued: false };
        self.entries.set_and_swap(n - 1, &mut e);
        let ghost e0 = e;
        proof {
            assert(e0 == s0[n - 1]);
            assert(dead_ok(e0));
            if let Some(q) = e0.send {
                q.lemma_td();
                if q.td_nodes() > 0 {
                    q.lemma_sets_idle();
                }
            }
        }
        let mut keep = false;
        if let Some(mut p) = e.send.take() {
            if !p.has_td() {
                p.retire_b(Tracked(bud));
            }
            let ghost p1 = p;
            if p.has_td() {
                p.reap_b(budget, Tracked(bud));
                proof {
                    p.lemma_same_but_td(p1);
                }
                keep = true;
            }
            e.send = Some(p);
        }
        let ghost ne = e;
        proof {
            if let Some(p) = ne.send {
                let q = e0.send->0;
                lemma_wt(p.ranges_held(), p.td_nodes(), q.ranges_held(), q.td_nodes());
            }
        }
        if keep {
            self.entries.set_and_swap(n - 1, &mut e);
            proof {
                assert(self.entries@ == s0.update(n - 1, ne));
                lemma_sum_update(s0, n - 1, ne, 11);
                assert forall|k: int| 0 <= k < self.entries@.len() implies dead_ok(#[trigger] self.entries@[k]) by {
                    if k != n - 1 {
                        assert(self.entries@[k] == s0[k]);
                    }
                }
            }
        } else {
            // The entry goes with no node left: its ring and its queue are what drop (`c_rfree() + c_sfree()`).
            tick(Tracked(bud), (4 * NP_MAX + 3) as u64);
            let _ = self.entries.pop();
            proof {
                assert(self.entries@ =~= s0.drop_last());
                assert(s0.drop_last() =~= s0.remove(n - 1));
                lemma_sum_remove(s0, n - 1, 11);
                if let Some(p) = ne.send {
                    assert(p.td_nodes() == 0);
                }
                assert forall|k: int| 0 <= k < self.entries@.len() implies dead_ok(#[trigger] self.entries@[k]) by {
                    assert(self.entries@[k] == s0[k]);
                }
            }
        }
        proof {
            lemma_sum_w_nonneg(s0);
            lemma_sum_w_nonneg(self.entries@);
        }
    }
}

} // verus!
