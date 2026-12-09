//! Polling.

use super::*;

verus! {

broadcast use crate::crx::lemma_crx_ok_closed;

impl Connection {
    /// Moves the stream events into `out`, in order, with no data copies.
    pub fn poll_stream_events(&mut self, out: &mut Vec<StreamEvent>)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            Self::poll_stream_events_ensures(*old(self), *final(self), *old(out), *final(out)),
            // H34F-R15: the streams take a `poll_steps` over the events handed over.
            conn_poll_step(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            self.poll_stream_events_body(out);
            proof {
                Connection::lemma_conn_polled(o, *self);
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); }
        r_rk
    }

    pub(super) fn poll_stream_events_body(&mut self, out: &mut Vec<StreamEvent>)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(out)@ == old(out)@ + old(self).events_spec(),
            final(self).events_spec().len() == 0,
            final(self).keeps_later(*old(self)),
            Connection::streams_polled(*old(self), *final(self)),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
            // H34F-R15: each event taken returns its bytes' credit and lets its stream deliver again.
            if let Some(s) = &mut self.streams {
                s.on_polled_all(&self.events);
            }
            // `append` empties the queue in place: its reservation (`EV_CAP`) stays.
            out.append(&mut self.events);
            proof {
                Connection::lemma_poll_wf(o, *self);
                self.lemma_keeps_streams(o);
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); }
        r_rk
    }

    /// Moves `cid_updates` into `out`, then brings the registered reset tokens in line with
    /// `peer_cids.used_tokens()`, every `RemoveToken` before any `AddToken`.
    pub fn poll_cid_updates(&mut self, out: &mut Vec<CidUpdate>)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            Self::poll_cid_updates_ensures(*old(self), *final(self), *old(out), *final(out)),
            final(self).budgeted() == old(self).budgeted(),
    {
        self.poll_cid_updates_body(out)
    }

    #[verifier::spinoff_prover]
    pub(super) fn poll_cid_updates_body(&mut self, out: &mut Vec<CidUpdate>)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).updates_spec().len() == 0,
            final(self).tokens_in_sync(),
            final(self).budgeted() == old(self).budgeted(),
            final(out)@.len() >= old(out)@.len() + old(self).updates_spec().len(),
            forall|i: int|
                0 <= i < old(self).updates_spec().len() ==> #[trigger] final(out)@[old(out)@.len()
                    + i] == old(self).updates_spec()[i],
            removes_before_adds(final(out)@.skip(old(out)@.len() as int)),
            tokens_changed(
                final(out)@.skip(old(out)@.len() as int),
                old(self).registered(),
                final(self).registered(),
            ),
            tokens_covered(
                final(out)@.skip(old(out)@.len() as int),
                old(self).registered(),
                final(self).registered(),
            ),
            final(self).keeps_later(*old(self)),
    {
        proof { reveal(parts::wf_parts); }
        let ghost o = *self;
        let ghost n0 = out@.len() as int;
        let ghost updates = self.cid_updates@;
        // Moved out in place, so the reservation stays (`accept`).
        out.append(&mut self.cid_updates);
        let ghost s0 = out@;
        let used = self.peer_cids.used_tokens();
        push_removes(&self.tokens_registered, &used, out);
        let ghost s1 = out@;
        push_adds(&self.tokens_registered, &used, out);
        let ghost s2 = out@;
        let ghost regs = self.tokens_registered@;
        self.tokens_registered = used;
        proof {
            self.peer_cids.lemma_wf();
            assert forall|t: [u8; 16]| #[trigger]
                reset_match(self.peer_cids.entries(), t@) implies used@.contains(t) by {
                let e = self.peer_cids.entries();
                let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).3 && tok_is(e[i].2, t@);
                let x = e[i].2->0;
                assert(x@ == t@);
                assert(x =~= t);
                assert(used@.contains(x));
            }
            assert forall|t: [u8; 16]| #[trigger] used@.contains(t) implies reset_match(
                self.peer_cids.entries(),
                t@,
            ) by {
                let j = choose|j: int| 0 <= j < used@.len() && used@[j] == t;
                assert(reset_match(self.peer_cids.entries(), used@[j]@));
            }
            let s = s2.skip(n0);
            assert forall|i: int, j: int|
                0 <= i < j < s.len() && #[trigger] s[i] is AddToken implies !(
                #[trigger] s[j] is RemoveToken) by {
                let a = n0 + i;
                let b = n0 + j;
                assert(s[i] == s2[a]);
                assert(s[j] == s2[b]);
                if a < s1.len() {
                    assert(s2[a] == s1[a]);
                    if a < s0.len() {
                        assert(s1[a] == s0[a]);
                        assert(s0[a] == updates[a - n0]);
                        assert(updates[a - n0] is Add || updates[a - n0] is Remove);
                    } else {
                        assert(s1[a] is RemoveToken);
                    }
                }
                assert(s2[b] is AddToken);
            }
            assert forall|i: int| 0 <= i < updates.len() implies #[trigger] s2[n0 + i] == updates[i] by {
                assert(s0[n0 + i] == updates[i]);
                assert(s1[n0 + i] == s0[n0 + i]);
                assert(s2[n0 + i] == s1[n0 + i]);
            }
            assert forall|i: int| 0 <= i < s.len() implies match #[trigger] s[i] {
                CidUpdate::RemoveToken(t) => regs.contains(t) && !used@.contains(t),
                CidUpdate::AddToken(t) => used@.contains(t) && !regs.contains(t),
                _ => true,
            } by {
                let a = n0 + i;
                assert(s[i] == s2[a]);
                if a < s1.len() {
                    assert(s2[a] == s1[a]);
                    if a < s0.len() {
                        assert(s1[a] == s0[a]);
                        assert(s0[a] == updates[a - n0]);
                        assert(updates[a - n0] is Add || updates[a - n0] is Remove);
                    }
                }
            }
            assert forall|i: int| 0 <= i < regs.len() && !used@.contains(regs[i]) implies s.contains(
                CidUpdate::RemoveToken(#[trigger] regs[i]),
            ) by {
                let w = choose|w: int|
                    s0.len() <= w < s1.len() && #[trigger] s1[w] == CidUpdate::RemoveToken(regs[i]);
                assert(s2[w] == s1[w]);
                assert(s[w - n0] == s2[w]);
            }
            assert forall|i: int| 0 <= i < used@.len() && !regs.contains(used@[i]) implies s.contains(
                CidUpdate::AddToken(#[trigger] used@[i]),
            ) by {
                let w = choose|w: int|
                    s1.len() <= w < s2.len() && #[trigger] s2[w] == CidUpdate::AddToken(used@[i]);
                assert(s[w - n0] == s2[w]);
            }
            assert(self.wf_cidq()) by {
                reveal(parts::wf_cidq);
                assert(o.wf_cidq());
            }
            self.lemma_keeps_streams(o);
        }
    }
}

} // verus!
