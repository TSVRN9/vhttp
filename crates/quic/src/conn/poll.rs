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
            *final(self) == (Connection { streams: final(self).streams, events: final(self).events, ..*old(self) }),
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
            // N11 over the views (`conn_step_poll_cid_updates`).
            final(self).view_spec().cids.routed_g == route_fold(old(self).view_spec().cids.routed_g,
                old(self).view_spec().cids.cid_updates),
            final(self).view_spec().cids.dirty_g == old(self).view_spec().cids.dirty_g + (if log_fresh(
                old(self).view_spec().cids.routed_g, old(self).view_spec().cids.cid_updates) { 0nat } else { 1nat }),
            old(self).view_spec().cids.dirty_g == 0 && log_fresh(old(self).view_spec().cids.routed_g,
                old(self).view_spec().cids.cid_updates) ==> route_valid(old(self).view_spec().cids.routed_g,
                old(self).view_spec().cids.cid_updates),
            forall|i: int| old(out)@.len() + old(self).view_spec().cids.cid_updates.len() <= i < final(out)@.len()
                ==> (#[trigger] final(out)@[i]) is AddToken || final(out)@[i] is RemoveToken,
            final(out)@.len() <= old(out)@.len() + old(self).view_spec().cids.cid_updates.len() + 2 * PEER_CID_CAP,
    {
        self.poll_cid_updates_body(out)
    }

    #[verifier::spinoff_prover]
    pub(super) fn poll_cid_updates_body(&mut self, out: &mut Vec<CidUpdate>)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            *final(self) == (Connection {
                cid_updates: final(self).cid_updates,
                tokens_registered: final(self).tokens_registered,
                add_mark: final(self).add_mark,
                od_add: final(self).od_add,
                routed_g: final(self).routed_g,
                dirty_g: final(self).dirty_g,
                ..*old(self)
            }),
            // N9: every issued CID's `Add` taken.
            final(self).add_mark@ == final(self).issued_g@.len() && final(self).od_add@ == Seq::<Seq<u8>>::empty(),
            final(out)@.len() <= old(out)@.len() + old(self).updates_spec().len() + 2 * PEER_CID_CAP,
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
            // N11 (cid_route.rs).
            final(self).routed_g@ == route_fold(old(self).routed_g@, old(self).updates_spec()),
            final(self).dirty_g@ == old(self).dirty_g@ + (if log_fresh(old(self).routed_g@, old(self).updates_spec()) {
                0nat
            } else {
                1nat
            }),
            old(self).dirty_g@ == 0 && log_fresh(old(self).routed_g@, old(self).updates_spec()) ==> route_valid(
                old(self).routed_g@,
                old(self).updates_spec(),
            ),
            forall|i: int| old(out)@.len() + old(self).updates_spec().len() <= i < final(out)@.len()
                ==> (#[trigger] final(out)@[i]) is AddToken || final(out)@[i] is RemoveToken,
    {
        proof { reveal(parts::wf_parts); }
        let ghost o = *self;
        let ghost n0 = out@.len() as int;
        let ghost updates = self.cid_updates@;
        // Moved out in place, so the reservation stays (`accept`).
        out.append(&mut self.cid_updates);
        self.add_mark = Ghost(self.issued_g@.len());
        self.od_add = Ghost(Seq::empty());
        self.routed_g = Ghost(route_fold(o.routed_g@, updates));
        let ghost dn: nat = o.dirty_g@ + (if log_fresh(o.routed_g@, updates) { 0nat } else { 1nat });
        self.dirty_g = Ghost(dn);
        let ghost s0 = out@;
        let used = self.sync_tokens();
        push_removes(&self.tokens_registered, &used, out);
        proof {
            self.peer_cids.lemma_wf();
            assert(o.wf_cidq());
        }
        let ghost s1 = out@;
        push_adds(&self.tokens_registered, &used, out);
        let ghost s2 = out@;
        let ghost regs = self.tokens_registered@;
        self.tokens_registered = used;
        proof {
            self.peer_cids.lemma_wf();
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
            assert forall|i: int| n0 + updates.len() <= i < s2.len() implies (#[trigger] s2[i]) is AddToken
                || s2[i] is RemoveToken by {
                if i < s1.len() {
                    assert(s2[i] == s1[i]);
                }
            }
            assert(self.wf_cidq() && (o.dirty_g@ == 0 && log_fresh(o.routed_g@, updates) ==> route_valid(o.routed_g@,
                updates))) by {
                reveal(parts::wf_cidq);
                assert(o.wf_cidq());
                o.local_cids.lemma_wf();
                lemma_route_poll_conn(o.routed_g@, o.dirty_g@ == 0, updates, o.live_i, o.ids@.odcid,
                    o.local_cids.active_spec());
            }
            self.lemma_keeps_streams(o);
        }
    }
}

impl Connection {
    /// The reset tokens the shell is to hold for this connection: the used tokens of the peer's active CIDs while not
    /// Closed, none once Closed (N8: RFC 9000 §10.2, a Closed connection's state is discarded, its reset tokens with
    /// it; quinn and quiche drop them with the connection).
    fn sync_tokens(&self) -> (r: Vec<[u8; 16]>)
        requires
            self.peer_cids.wf(),
        ensures
            r@.len() <= self.peer_cids.entries().len(),
            forall|t: [u8; 16]|
                #![trigger r@.contains(t)]
                #![trigger reset_match(self.peer_cids.entries(), t@)]
                r@.contains(t) <==> !(self.lc.phase_spec() is Closed) && reset_match(self.peer_cids.entries(), t@),
    {
        if matches!(self.lc.phase(), Phase::Closed) {
            return Vec::new();
        }
        let used = self.peer_cids.used_tokens();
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
        }
        used
    }
}

/// Moves `v`'s elements into `out` in order: popped into `tmp` (reversed), then popped from `tmp` into `out`. Each
/// element moves twice, no data is copied, and `v` keeps its reservation.
fn vec_into_cap<T: byteq::capvec::SlotType>(v: &mut Vec<T>, out: &mut CapVec<T>, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(out).wf(),
        old(out)@.len() + old(v)@.len() <= old(out).cap(),
        old(bud).n() >= 3 * old(v)@.len() + 1,
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + old(v)@,
        final(v)@ == Seq::<T>::empty(),
        old(bud).n() - final(bud).n() <= 3 * old(v)@.len() + 1,
{
    let ghost v0 = v@;
    let ghost o0 = out@;
    let ghost b0 = bud.n();
    let n = v.len();
    tick(Tracked(bud), 1);
    if n > 0 {
        tick(Tracked(bud), n as u64);
    }
    let mut tmp: CapVec<T> = CapVec::new(n);
    while v.len() > 0
        invariant
            tmp.wf(),
            tmp.cap() == n,
            n == v0.len(),
            v@ == v0.take(v@.len() as int),
            tmp@.len() + v@.len() == n,
            forall|i: int| 0 <= i < tmp@.len() ==> #[trigger] tmp@[i] == v0[n - 1 - i],
            bud.n() <= b0,
            b0 - bud.n() <= n + 1 + (n - v@.len()),
            b0 >= 3 * n + 1,
        decreases v@.len(),
    {
        let ghost vb = v@;
        let x = v.pop().unwrap();
        tick(Tracked(bud), 1);
        proof {
            assert(x == v0[vb.len() - 1]);
            assert(v@ =~= v0.take(v@.len() as int));
        }
        tmp.push(x);
    }
    while tmp.len() > 0
        invariant
            tmp.wf(),
            out.wf(),
            tmp.cap() == n,
            n == v0.len(),
            out.cap() == old(out).cap(),
            o0.len() + n <= out.cap(),
            v@ == Seq::<T>::empty(),
            out@ == o0 + v0.take(n - tmp@.len()),
            tmp@.len() <= n,
            forall|i: int| 0 <= i < tmp@.len() ==> #[trigger] tmp@[i] == v0[n - 1 - i],
            bud.n() <= b0,
            b0 - bud.n() <= n + 1 + n + (n - tmp@.len()),
            b0 >= 3 * n + 1,
        decreases tmp@.len(),
    {
        let ghost tb = tmp@;
        let x = tmp.pop().unwrap();
        tick(Tracked(bud), 1);
        proof {
            assert(x == v0[n - tb.len()]);
            assert(v0.take(n - tb.len() + 1) =~= v0.take(n - tb.len()).push(x));
        }
        out.push(x);
        proof {
            assert(out@ =~= o0 + v0.take(n - tmp@.len()));
        }
    }
    proof {
        assert(v0.take(n as int) =~= v0);
    }
}

impl Connection {
    /// `poll_stream_events` by move (ConnApi's form): the queued events, in order, in a `CapVec` of exactly their count.
    pub fn poll_stream_events_b(&mut self, Tracked(bud): Tracked<&mut Budget>) -> (r: CapVec<StreamEvent>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= 3 * old(self).events_spec().len() + 1,
        ensures
            final(self).wf(),
            final(self).settled(),
            r.wf(),
            crate::api_spec::conn_step::conn_step_poll_stream_events(old(self).view_spec(), final(self).view_spec(), Seq::empty(), r@),
            old(bud).n() - final(bud).n() <= 3 * old(self).events_spec().len() + 1,
            final(self).budgeted() == old(self).budgeted(),
    {
        let ghost o = *self;
        let n = self.events.len();
        let mut v: Vec<StreamEvent> = Vec::with_capacity(n);
        let ghost v0 = v;
        self.poll_stream_events_body(&mut v);
        proof {
            Connection::lemma_conn_polled(o, *self);
            lemma_rs_kept_view(o, *self);
            assert(v@ =~= o.events_spec());
        }
        let mut r: CapVec<StreamEvent> = CapVec::new(v.len());
        let ghost v1 = v;
        vec_into_cap(&mut v, &mut r, Tracked(bud));
        proof {
            assert(r@ =~= v1@);
            super::bridge::lemma_step_poll_stream_events(o, *self, v0, v1);
            assert(Seq::<StreamEvent>::empty() + r@ =~= r@);
        }
        r
    }

    /// `poll_cid_updates` by move (ConnApi's form): the routing updates, then the reset-token changes, in a `CapVec`
    /// of `cid_poll_bound` slots.
    pub fn poll_cid_updates_b(&mut self, Tracked(bud): Tracked<&mut Budget>) -> (r: CapVec<CidUpdate>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= 3 * (old(self).updates_spec().len() + 2 * PEER_CID_CAP) + 1,
        ensures
            final(self).wf(),
            final(self).settled(),
            r.wf(),
            r@.len() <= old(self).updates_spec().len() + 2 * PEER_CID_CAP,
            crate::api_spec::conn_step::conn_step_poll_cid_updates(old(self).view_spec(), final(self).view_spec(), Seq::empty(), r@),
            old(bud).n() - final(bud).n() <= 3 * (old(self).updates_spec().len() + 2 * PEER_CID_CAP) + 1,
            final(self).budgeted() == old(self).budgeted(),
    {
        let ghost o = *self;
        proof { self.lemma_cid_upd_len(); }
        let cap = self.cid_updates.len() + 2 * (PEER_CID_CAP as usize);
        let mut v: Vec<CidUpdate> = Vec::with_capacity(cap);
        let ghost v0 = v;
        self.poll_cid_updates_body(&mut v);
        proof {
            Connection::lemma_rs_kept_refl(o);
            assert(Connection::rs_kept(o, *self));
            lemma_rs_kept_view(o, *self);
        }
        let mut r: CapVec<CidUpdate> = CapVec::new(v.len());
        let ghost v1 = v;
        vec_into_cap(&mut v, &mut r, Tracked(bud));
        proof {
            assert(r@ =~= v1@);
            super::bridge::lemma_step_poll_cid_updates(o, *self, v0, v1);
            assert(Seq::<CidUpdate>::empty() + r@ =~= r@);
        }
        r
    }
}

} // verus!
