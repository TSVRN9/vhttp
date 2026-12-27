use super::*;

verus! {

broadcast use {crate::streams::hist::lemma_tops_self, crate::streams::hist::lemma_tops_steps};

/// The most `release_b` charges: the lookup, the entry read, the flag's two descents (take the entry, put it back),
/// then `gc`'s (its own entry read and the removal).
pub open spec fn c_release() -> nat {
    c_find() + 4 * c_swap() + c_gc()
}

impl Streams {
    /// The application let go of peer stream `id` (H34-R1): its MAX_STREAMS credit may now return, once both its parts
    /// are terminal and it is not queued, which `gc` checks at once. No effect on a stream that is not an open peer
    /// stream or was released before. One lookup, at most two descents and one `gc`.
    pub fn release(&mut self, id: u64)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            release_step(*old(self), *final(self), id),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        if !(id % 4 == 0 || id % 4 == 2) {
            proof {
                lemma_release_noop(s0, id);
            }
            return;
        }
        proof {
            lemma_live_entry(s0, id);
        }
        let (found, Ghost(i), _) = self.find(id);
        if !found {
            proof {
                lemma_release_noop(s0, id);
            }
            return;
        }
        proof {
            assert(entry_ok(s0.entries@[i as int], s0.rx_bidi, s0.rx_uni));
            lemma_entries_bound(s0);
            assert(s0.entries@[i as int].id == id);
            assert(s0.entries@[i as int].released ==> s0.is_released(id));
        }
        if self.entry(id, Ghost(i)).0.released {
            proof {
                lemma_release_noop(s0, id);
            }
            return;
        }
        let mut e = Entry { id: id, recv: None, send: None, queued: false, released: false };
        let _ = self.entries.em_swap(id, Ghost(i), &mut e);
        e.released = true;
        let ghost ne = e;
        let _ = self.entries.em_swap(id, Ghost(i), &mut e);
        self.released = Ghost(self.released@.insert(id));
        let ghost s1 = *self;
        proof {
            assert(self.entries@ == s0.entries@.update(i as int, ne));
            lemma_tidy_update(s0, *self, i as int, ne);
            lemma_release(s0, s1, i as int, ne);
            lemma_send_swap_measure(s0, s1, i as int, ne);
            lemma_part_at(s0, i as int);
            lemma_part_at(s1, i as int);
            lemma_swap_pending(s0, s1, i as int);
            assert forall|j: u64| #[trigger] s1.tx_flight(j) == s0.tx_flight(j) by {
                if j != id {
                    lemma_part_other(s0, s1, i as int, j);
                }
            }
        }
        let _ = self.gc(id, Ghost(i));
        proof {
            assert(s0.rx_live(id));
            assert forall|j: u64| #[trigger] self.rx_trace(j) == s0.rx_trace(j) by {
                assert(s1.rx_trace(j) == s0.rx_trace(j));
            }
            assert forall|j: u64| #[trigger] self.is_removed(j) == (s0.is_removed(j) || (j == id && self.is_removed(
                id,
            ))) by {
                assert(s1.is_removed(j) == s0.is_removed(j));
            }
            assert forall|x: u64| #[trigger] self.is_released(x) == (s0.is_released(x) || (x == id && (id % 4 == 0
                || id % 4 == 2) && s0.rx_live(id))) by {
                assert(s1.is_released(x) == (s0.is_released(x) || x == id));
            }
            assert forall|j: u64| #[trigger] self.send_reset(j) == s0.send_reset(j) by {}
            lemma_grants_trans(s0, s1, *self);
            lemma_tidy_gc(s0, s1, *self, id);
            lemma_release_post(s0, *self, id);
        }
    }

    /// `release` on the Budget API: within `c_release()`.
    pub fn release_b(&mut self, id: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= c_release(),
        ensures
            final(bud).asked() <= old(bud).asked() + 6 * node_bytes::<()>(),
            final(self).wf(),
            release_step(*old(self), *final(self), id),
            old(bud).n() - final(bud).n() <= c_release(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let ghost b0 = bud.n();
        if !(id % 4 == 0 || id % 4 == 2) {
            proof {
                lemma_release_noop(s0, id);
            }
            return;
        }
        proof {
            lemma_live_entry(s0, id);
        }
        let (found, Ghost(i)) = self.find_b(id, Tracked(bud));
        if !found {
            proof {
                lemma_release_noop(s0, id);
            }
            return;
        }
        proof {
            assert(entry_ok(s0.entries@[i as int], s0.rx_bidi, s0.rx_uni));
            lemma_entries_bound(s0);
            assert(s0.entries@[i as int].id == id);
            assert(s0.entries@[i as int].released ==> s0.is_released(id));
        }
        if self.entry_b(id, Ghost(i), Tracked(bud)).released {
            proof {
                lemma_release_noop(s0, id);
            }
            return;
        }
        let mut e = Entry { id: id, recv: None, send: None, queued: false, released: false };
        let _ = self.entries.em_swap_b(id, Ghost(i), &mut e, Tracked(bud));
        e.released = true;
        let ghost ne = e;
        let _ = self.entries.em_swap_b(id, Ghost(i), &mut e, Tracked(bud));
        self.released = Ghost(self.released@.insert(id));
        let ghost s1 = *self;
        proof {
            assert(self.entries@ == s0.entries@.update(i as int, ne));
            lemma_tidy_update(s0, *self, i as int, ne);
            lemma_release(s0, s1, i as int, ne);
            lemma_send_swap_measure(s0, s1, i as int, ne);
            lemma_part_at(s0, i as int);
            lemma_part_at(s1, i as int);
            lemma_swap_pending(s0, s1, i as int);
            assert forall|j: u64| #[trigger] s1.tx_flight(j) == s0.tx_flight(j) by {
                if j != id {
                    lemma_part_other(s0, s1, i as int, j);
                }
            }
        }
        let _ = self.gc_b(id, Ghost(i), Tracked(bud));
        proof {
            assert(s0.rx_live(id));
            let d = (s1.n_entries() - self.n_entries()) as nat;
            assert(d * c_gc() <= c_gc()) by (nonlinear_arith)
                requires
                    d <= 1,
            ;
            assert(b0 - bud.n() <= c_release());
            assert forall|j: u64| #[trigger] self.rx_trace(j) == s0.rx_trace(j) by {
                assert(s1.rx_trace(j) == s0.rx_trace(j));
            }
            assert forall|j: u64| #[trigger] self.is_removed(j) == (s0.is_removed(j) || (j == id && self.is_removed(
                id,
            ))) by {
                assert(s1.is_removed(j) == s0.is_removed(j));
            }
            assert forall|x: u64| #[trigger] self.is_released(x) == (s0.is_released(x) || (x == id && (id % 4 == 0
                || id % 4 == 2) && s0.rx_live(id))) by {
                assert(s1.is_released(x) == (s0.is_released(x) || x == id));
            }
            assert forall|j: u64| #[trigger] self.send_reset(j) == s0.send_reset(j) by {}
            lemma_grants_trans(s0, s1, *self);
            lemma_tidy_gc(s0, s1, *self, id);
            lemma_release_post(s0, *self, id);
        }
    }
}

} // verus!
