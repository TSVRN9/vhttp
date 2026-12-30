use super::*;
use super::mem::*;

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
            r.heap_bytes() == self.heap_bytes(),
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
            self.lemma_ents_bytes_cap();
            self.entries.lemma_to_dead();
        }
        DeadStreams { entries: self.entries }
    }
}

impl DeadStreams {
    pub closed spec fn wf(&self) -> bool {
        &&& self.entries.wf_dead()
        &&& self.entries@.len() <= max_entries()
        &&& forall|k: int| 0 <= k < self.entries@.len() ==> dead_ok(#[trigger] self.entries@[k])
        // T7: the bytes held, carried from the open streams' bound (`reap` never raises an entry's).
        &&& ents_bytes(self.entries@) <= STREAMS_MEM_CAP as nat
    }

    /// D13's measure for a closed connection's streams: one per entry and its sending part's weighted nodes, and one
    /// for the vectors themselves.
    pub closed spec fn measure(&self) -> nat {
        self.entries@.len() + sum(self.entries@, 11) as nat + 1
    }

    /// The steps `reap_b` has left at most: one per entry, one per node of its sending part, one for the vectors.
    pub closed spec fn units(&self) -> nat {
        self.entries@.len() + sum(self.entries@, 20) as nat + 1
    }

    pub proof fn lemma_units(&self)
        requires
            self.wf(),
        ensures
            1 <= self.units() <= dead_units_max(),
    {
        lemma_sum_units(self.entries@);
        self.entries.lemma_wf();
        assert(self.entries@.len() * 2058 <= 111 * 2058);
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
        self.entries.lemma_wf();
        let n = self.entries@.len() as int;
        assert(n + n * (2058 * kw()) <= max_entries() * (1 + 2058 * kw())) by (nonlinear_arith)
            requires
                n <= max_entries(),
                kw() > 0,
        ;
    }

    /// The entries left.
    pub closed spec fn len_spec(&self) -> nat {
        self.entries.n_spec()
    }

    /// Test support: the entries left.
    #[doc(hidden)]
    pub fn entries_left(&self) -> (r: usize)
        ensures
            r == self.len_spec(),
    {
        self.entries.em_len()
    }

    /// No entry is left.
    pub fn is_empty(&self) -> (r: bool)
        ensures
            r == (self.len_spec() == 0),
    {
        self.entries.em_len() == 0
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
        let ghost o = *self;
        let ghost s0 = self.entries@;
        let ghost mut work: nat = 0;
        proof {
            self.entries.lemma_wf();
        }
        // The root: O(1) to reach, `join2` of its subtrees to remove (`c_rm_root`).
        let (k, Ghost(n)) = self.entries.em_root();
        let mut e = Entry { id: k, recv: None, send: None, queued: false, released: false };
        let Ghost(cw1) = self.entries.em_swap_dead(k, Ghost(n), &mut e);
        proof {
            work = work + cw1;
        }
        let ghost e0 = e;
        proof {
            assert(e0 == s0[n as int]);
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
                assert(p.heap_bytes() <= q.heap_bytes());
            }
            assert(ent_bytes(ne) <= ent_bytes(e0));
        }
        if keep {
            let Ghost(cw2) = self.entries.em_swap_dead(k, Ghost(n), &mut e);
            proof {
                work = work + cw2;
                lemma_reap_kept(o, *self, n as int, ne);
            }
        } else {
            let (_, Ghost(cj)) = self.entries.em_remove_root();
            proof {
                // The entry goes with no node left: its ring and its queue are what drop, and the root's removal.
                work = work + c_rfree() + c_sfree() + cj;
                assert(c_swap_d() == 11 && c_rm_root() == 341 && c_sfree() == 2 && c_dstep() == 4 * NP_MAX + 5);
                assert(crate::avl::c_pop() == 6);
                lemma_reap_dropped(o, *self, n as int);
            }
        }
        Ghost(work)
    }
}


/// `reap`'s and `reap_b`'s entry kept: the map `wf` again and its measure fallen (split out for the rlimit).
proof fn lemma_reap_kept(o: DeadStreams, s: DeadStreams, n: int, ne: Entry)
    requires
        o.wf(),
        s.entries.wf_dead(),
        0 <= n < o.entries@.len(),
        s.entries@ =~= o.entries@.update(n, ne),
        dead_ok(ne),
        ent_bytes(ne) <= ent_bytes(o.entries@[n]),
        val(ne, 11) < val(o.entries@[n], 11),
    ensures
        s.wf(),
        s.heap_bytes() <= o.heap_bytes(),
        s.measure() < o.measure(),
        s.units() < o.units(),
{
    lemma_sum_update(o.entries@, n, ne, 20);
    lemma_sum_units(o.entries@);
    lemma_sum_units(s.entries@);
    let (q, p) = (o.entries@[n].send, ne.send);
    let (r1, t1) = match p {
        Some(x) => (x.ranges_held(), x.td_nodes()),
        None => (0, 0),
    };
    let (r2, t2) = match q {
        Some(x) => (x.ranges_held(), x.td_nodes()),
        None => (0, 0),
    };
    lemma_wt(r1, t1, r2, t2);
    lemma_wt(r2, t2, r1, t1);
    lemma_wt(0, 0, r2, t2);
    assert(val(ne, 20) < val(o.entries@[n], 20));
    lemma_sum_update(o.entries@, n, ne, 11);
    lemma_ents_bytes_update(o.entries@, n, ne);
    lemma_dead_ok_update(o.entries@, n, ne);
    lemma_sum_w_nonneg(o.entries@);
    lemma_sum_w_nonneg(s.entries@);
}

/// `reap`'s and `reap_b`'s entry dropped: the map `wf` again and its measure fallen.
proof fn lemma_reap_dropped(o: DeadStreams, s: DeadStreams, n: int)
    requires
        o.wf(),
        s.entries.wf_dead(),
        0 <= n < o.entries@.len(),
        s.entries@ =~= o.entries@.remove(n),
    ensures
        s.wf(),
        s.heap_bytes() <= o.heap_bytes(),
        s.measure() < o.measure(),
        s.units() < o.units(),
{
    lemma_sum_remove(o.entries@, n, 20);
    lemma_dead_ok_remove(o.entries@, n);
    lemma_sum_units(o.entries@);
    lemma_sum_units(s.entries@);
    lemma_sum_remove(o.entries@, n, 11);
    lemma_ents_bytes_remove(o.entries@, n);
    lemma_dead_ok_remove(o.entries@, n);
    lemma_sum_w_nonneg(o.entries@);
    lemma_sum_w_nonneg(s.entries@);
    if let Some(q) = o.entries@[n].send {
        lemma_wt(q.ranges_held(), q.td_nodes(), 0, 0);
    }
}

/// `reap`'s entry kept: every entry still `dead_ok` (split out of `reap` for the rlimit).
proof fn lemma_dead_ok_update(s0: Seq<Entry>, n: int, ne: Entry)
    requires
        0 <= n < s0.len(),
        dead_ok(ne),
        forall|j: int| 0 <= j < s0.len() ==> dead_ok(#[trigger] s0[j]),
    ensures
        forall|j: int| 0 <= j < s0.len() ==> dead_ok(#[trigger] s0.update(n, ne)[j]),
{
}

/// `reap`'s entry dropped: every entry left still `dead_ok`.
proof fn lemma_dead_ok_remove(s0: Seq<Entry>, n: int)
    requires
        0 <= n < s0.len(),
        forall|j: int| 0 <= j < s0.len() ==> dead_ok(#[trigger] s0[j]),
    ensures
        forall|j: int| 0 <= j < s0.len() - 1 ==> dead_ok(#[trigger] s0.remove(n)[j]),
{
    assert forall|j: int| 0 <= j < s0.len() - 1 implies dead_ok(#[trigger] s0.remove(n)[j]) by {
        if j < n {
            assert(s0.remove(n)[j] == s0[j]);
        } else {
            assert(s0.remove(n)[j] == s0[j + 1]);
        }
    }
}

impl DeadStreams {
    /// T7: the bytes the closed connection's entry map holds.
    pub closed spec fn heap_bytes(&self) -> nat {
        let DeadStreams { entries } = *self;
        ents_bytes(entries@)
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
            final(bud).asked() <= old(bud).asked(),
            final(self).wf(),
            final(self).measure() < old(self).measure(),
            final(self).units() < old(self).units(),
            final(self).heap_bytes() <= old(self).heap_bytes(),
            old(bud).n() - final(bud).n() <= budget + c_dstep(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost o = *self;
        let ghost s0 = self.entries@;
        let ghost b0 = bud.n();
        proof {
            self.entries.lemma_wf();
        }
        // The root: O(1) to reach, `join2` of its subtrees to remove (`c_rm_root`).
        let (k, Ghost(n)) = self.entries.em_root();
        let mut e = Entry { id: k, recv: None, send: None, queued: false, released: false };
        self.entries.em_swap_dead_b(k, Ghost(n), &mut e, Tracked(bud));
        let ghost b1 = bud.n();
        let ghost e0 = e;
        proof {
            assert(e0 == s0[n as int]);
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
        let ghost b2 = bud.n();
        proof {
            if let Some(p) = ne.send {
                let q = e0.send->0;
                lemma_wt(p.ranges_held(), p.td_nodes(), q.ranges_held(), q.td_nodes());
                assert(p.heap_bytes() <= q.heap_bytes());
            }
            assert(ent_bytes(ne) <= ent_bytes(e0));
        }
        if keep {
            self.entries.em_swap_dead_b(k, Ghost(n), &mut e, Tracked(bud));
            proof {
                lemma_reap_kept(o, *self, n as int, ne);
            }
        } else {
            // The entry goes with no node left: its ring and its queue are what drop (`c_rfree() + c_sfree()`), and the
            // root's removal (`c_rm_root`).
            // The budget chain, stated (seed fragility, C11): one swap and at most a retire spent, the frees ticked here.
            proof {
                assert(b0 - b1 <= c_swap_d() && b1 - b2 <= c_sfree());
                assert(c_swap_d() == 11 && c_rm_root() == 341 && c_sfree() == 2 && c_dstep() == 4 * NP_MAX + 5);
            }
            tick(Tracked(bud), (4 * NP_MAX + 3) as u64);
            proof {
                assert(bud.n() >= c_rm_root());
            }
            let _ = self.entries.em_remove_root_b(Tracked(bud));
            proof {
                lemma_reap_dropped(o, *self, n as int);
            }
        }
    }
}

} // verus!
