//! h3's teardown (ruling QSG-R3, rule 7's move-aside-and-drain): `drain_step_b` closes the connection (no output; every
//! later call a no-op) and drops its lowest tracked request stream, or else its lowest uni stream, at a constant cost
//! per table level; `drop_empty` drops a connection that tracks none.
#[cfg(verus_keep_ghost)]
use crate::ask::*;
use super::*;
use crate::api_spec::h3_view::SpecH3;
use byteq::budget::{tick, Budget};

verus! {

/// The tables' key sets are within the stream credit (`counts_ok`).
pub(super) proof fn lemma_load_ok(c: H3Conn)
    requires
        c.wf(),
    ensures
        c.rstate@.dom().len() == seq(c.reqs).len(),
        c.rstate@.dom().finite(),
        c.uset@.len() == seq(c.unis).len(),
        c.rstate@.dom().len() <= H3_MAX_PEER_STREAMS,
        c.uset@.len() <= H3_MAX_PEER_UNI,
{
    lemma_tables_open(c.reqs, c.unis, c.rhist@, c.uhist@, c.rstate@, c.uset@);
    reveal(req_dom);
    reveal(uni_dom);
    lemma_tv_len(c.reqs);
    lemma_tv_len(c.unis);
}

/// `drain_step_b`'s charge: the first key, the take and the join (`c_map()` per level), the box and the entry.
pub open spec fn c_h3_drain(h: nat) -> nat {
    c_map() * (h + 1) + 1 + c_req_drop() + uni_tok::c_uni_drop()
}

impl H3Conn {
    /// Closes the connection and drops one tracked stream (QSG-R3); a connection tracking none is left alone.
    #[verifier::spinoff_prover]
    pub(super) fn drain_step_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= c_h3_drain(ht(old(self).reqs)),
            old(bud).n() >= c_h3_drain(ht(old(self).unis)),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() <= old(bud).asked() + m_put_box(),
            final(self).wf(),
            crate::api::h3_step_drain(old(self).spec_h3(), final(self).spec_h3()),
            old(bud).n() - final(bud).n() <= c_h3_drain(ht(old(self).reqs)) || old(bud).n() - final(bud).n() <= c_h3_drain(
                ht(old(self).unis),
            ),
    {
        let ghost c0 = *self;
        proof {
            lemma_tbl_sizes();
            lemma_load_ok(c0);
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
        }
        if self.reqs.is_none() && self.unis.is_none() {
            proof {
                assert(seq(c0.reqs).len() == 0);
                assert(seq(c0.unis).len() == 0);
                assert(crate::api::h3_droppable(c0.spec_h3())) by {
                    lemma_view_eq(c0);
                }
            }
            return;
        }
        self.closed = true;
        if self.reqs.is_some() {
            self.drain_req(Ghost(c0), Tracked(bud));
        } else {
            self.drain_uni(Ghost(c0), Tracked(bud));
        }
    }

    /// The request half of `drain_step_b`: its lowest request stream dropped.
    #[verifier::spinoff_prover]
    fn drain_req(&mut self, Ghost(c0): Ghost<H3Conn>, Tracked(bud): Tracked<&mut Budget>)
        requires
            c0.wf(),
            c0.reqs is Some,
            *old(self) == (H3Conn { closed: true, ..c0 }),
            old(bud).n() >= c_h3_drain(ht(c0.reqs)),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() <= old(bud).asked() + m_put_box(),
            final(self).wf(),
            crate::api::h3_step_drain(c0.spec_h3(), final(self).spec_h3()),
            old(bud).n() - final(bud).n() <= c_h3_drain(ht(c0.reqs)),
    {
        let ghost m0 = tv(self.reqs);
        let ghost h = ht(self.reqs);
        proof {
            lemma_tbl_sizes();
            lemma_load_ok(c0);
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            assert(seq(c0.reqs).len() > 0);
        }
        let id = match first_b(&self.reqs, Tracked(bud)) {
            Some((k, _)) => k,
            None => { return; },
        };
        proof {
            lemma_mview_has(seq(c0.reqs), id);
            assert(seq(c0.reqs)[0].0 == id);
            assert(m0.contains_key(id));
            lemma_req_get(m0, c0.rhist@, c0.rstate@, id);
        }
        let t = self.reqs.take();
        let (lo, got, hi) = req_take_w_b(t, id, Tracked(bud));
        let j = tbl_join_b(lo, hi, Ghost(id), Ghost(0), Ghost(h), Tracked(bud));
        self.reqs = j;
        self.rstate = Ghost(self.rstate@.remove(id));
        proof {
            lemma_req_del(m0, c0.rhist@, c0.rhist@, c0.rstate@, id);
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            lemma_load_ok(*self);
            assert(c0.rstate@.dom().remove(id) =~= self.rstate@.dom());
            assert(self.rstate@.submap_of(c0.rstate@));
            lemma_view_eq(c0);
            lemma_view_eq(*self);
            assert(self.spec_h3() == (SpecH3 { closed: true, rstate: self.rstate@, uset: c0.uset@, ..c0.spec_h3() }));
        }
        if let Some(b) = got {
            let e = *b;
            // The box, then the entry.
            tick(Tracked(bud), 1);
            drop_req_b(e, Tracked(bud));
        }
    }

    /// The uni half of `drain_step_b`: its lowest uni stream dropped (no request stream is left).
    #[verifier::spinoff_prover]
    fn drain_uni(&mut self, Ghost(c0): Ghost<H3Conn>, Tracked(bud): Tracked<&mut Budget>)
        requires
            c0.wf(),
            c0.reqs is None,
            c0.unis is Some,
            *old(self) == (H3Conn { closed: true, ..c0 }),
            old(bud).n() >= c_h3_drain(ht(c0.unis)),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() <= old(bud).asked() + m_put_box(),
            final(self).wf(),
            crate::api::h3_step_drain(c0.spec_h3(), final(self).spec_h3()),
            old(bud).n() - final(bud).n() <= c_h3_drain(ht(c0.unis)),
    {
        let ghost m0 = tv(self.unis);
        let ghost h = ht(self.unis);
        proof {
            lemma_tbl_sizes();
            lemma_load_ok(c0);
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            assert(seq(c0.unis).len() > 0);
        }
        let id = match first_b(&self.unis, Tracked(bud)) {
            Some((k, _)) => k,
            None => { return; },
        };
        proof {
            lemma_mview_has(seq(c0.unis), id);
            assert(seq(c0.unis)[0].0 == id);
            assert(m0.contains_key(id));
            lemma_uni_get(m0, c0.uhist@, c0.uset@, id);
        }
        let t = self.unis.take();
        let (lo, got, hi) = uni_take_w_b(t, id, Tracked(bud));
        let j = tbl_join_b(lo, hi, Ghost(id), Ghost(2), Ghost(h), Tracked(bud));
        self.unis = j;
        self.uset = Ghost(self.uset@.remove(id));
        proof {
            assert(self.uset@.subset_of(c0.uset@));
            lemma_uni_del(m0, c0.uhist@, c0.uhist@, c0.uset@, id);
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            lemma_load_ok(*self);
            lemma_view_eq(c0);
            lemma_view_eq(*self);
            assert(self.spec_h3() == (SpecH3 { closed: true, rstate: c0.rstate@, uset: self.uset@, ..c0.spec_h3() }));
        }
        if let Some(b) = got {
            let e = *b;
            proof {
                e.stream.lemma_live_mem();
            }
            // The box, then the machine.
            tick(Tracked(bud), 1);
            e.stream.discard(Tracked(bud));
        }
    }

    /// Whether the connection tracks no stream: both tables empty.
    pub(super) fn is_droppable_b(&self, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(bud).n() >= 1,
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(bud).asked() <= old(bud).asked(),
            r == (self.rstate@.dom().len() == 0 && self.uset@.len() == 0),
            old(bud).n() - final(bud).n() <= 1,
    {
        proof {
            lemma_load_ok(*self);
            if self.reqs is Some {
                assert(seq(self.reqs).len() > 0);
            }
            if self.unis is Some {
                assert(seq(self.unis).len() > 0);
            }
        }
        tick(Tracked(bud), 1);
        self.reqs.is_none() && self.unis.is_none()
    }

    /// Drops a connection that tracks no stream: its tables are empty, so only its own struct goes (QSG-R3).
    pub(super) fn drop_empty_b(&self, Tracked(bud): Tracked<&mut Budget>)
        requires
            self.wf(),
            self.rstate@.dom().len() == 0,
            self.uset@.len() == 0,
            old(bud).n() >= 1,
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= 1,
    {
        proof {
            lemma_load_ok(*self);
        }
        // Both trees are empty (`lemma_load_ok`), so dropping the struct frees nothing past it.
        tick(Tracked(bud), 1);
    }
}

} // verus!
