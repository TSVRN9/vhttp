//! Polling.

use byteq::list::List;
use super::*;

verus! {

/// `poll_stream_events_b`'s bound for `n` events: each is taken back to its stream (`Streams::on_polled`) and moved
/// four times (out of the queue, into the result by way of `list_into_cap`), and the result's slots; the
/// allocations and frees of the two buffers.
pub open spec fn c_poll_ev(n: nat) -> nat {
    n * crate::streams::c_polled() + 5 * n + 5
}

/// The reset tokens' part of `poll_cid_updates`: the tokens in use read off the peer's CIDs, then each of the two sets
/// (at most `PEER_CID_CAP` tokens each) looked up in the other.
pub open spec fn c_tok_sync() -> nat {
    (2 * PEER_CID_CAP + 1 + 2 * PEER_CID_CAP * (PEER_CID_CAP + 1)) as nat
}

/// `poll_cid_updates_b`'s bound for `n` queued updates.
pub open spec fn c_poll_cids(n: nat) -> nat {
    3 * (n + 2 * PEER_CID_CAP as nat) + n + 5 + c_tok_sync()
}

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed};

impl Connection {

    pub(super) fn poll_stream_events_body(&mut self, out: &mut List<StreamEvent>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= old(self).events_spec().len() * crate::streams::c_polled() + old(self).events_spec().len() + 1,
        ensures
            old(bud).n() - final(bud).n() <= old(self).events_spec().len() * crate::streams::c_polled() + old(
                self,
            ).events_spec().len() + 1,
            *final(self) == (Connection { streams: final(self).streams, events: final(self).events, ..*old(self) }),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            conn_rx_ended(old(self).view_spec(), final(self).view_spec()),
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
                s.on_polled_all(&self.events, Tracked(bud));
            }
            // `append` empties the queue in place: its reservation (`EV_CAP`) stays.
            out.append(&mut self.events, Tracked(bud));
            proof {
                Connection::lemma_poll_wf(o, *self);
                self.lemma_keeps_streams(o);
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); Connection::lemma_rx_ended_kept(o_rk, *self); }
        r_rk
    }

    #[verifier::spinoff_prover]
    pub(super) fn poll_cid_updates_body(&mut self, out: &mut List<CidUpdate>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= old(self).updates_spec().len() + 1 + c_tok_sync(),
        ensures
            old(bud).n() - final(bud).n() <= old(self).updates_spec().len() + 1 + c_tok_sync(),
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
        out.append(&mut self.cid_updates, Tracked(bud));
        self.add_mark = Ghost(self.issued_g@.len());
        self.od_add = Ghost(Seq::empty());
        self.routed_g = Ghost(route_fold(o.routed_g@, updates));
        let ghost dn: nat = o.dirty_g@ + (if log_fresh(o.routed_g@, updates) { 0nat } else { 1nat });
        self.dirty_g = Ghost(dn);
        let ghost s0 = out@;
        let used = self.sync_tokens(Tracked(bud));
        proof {
            reveal(parts::wf_cidq);
            assert(self.tokens_registered@.len() <= PEER_CID_CAP && used@.len() <= PEER_CID_CAP);
            let (a, b) = (self.tokens_registered@.len() as int, used@.len() as int);
            assert(a * (b + 1) <= PEER_CID_CAP * (PEER_CID_CAP + 1)) by (nonlinear_arith)
                requires
                    0 <= a <= PEER_CID_CAP,
                    0 <= b <= PEER_CID_CAP;
            assert(b * (a + 1) <= PEER_CID_CAP * (PEER_CID_CAP + 1)) by (nonlinear_arith)
                requires
                    0 <= a <= PEER_CID_CAP,
                    0 <= b <= PEER_CID_CAP;
        }
        push_removes(&self.tokens_registered, &used, out, Tracked(bud));
        proof {
            self.peer_cids.lemma_wf();
            assert(o.wf_cidq());
        }
        let ghost s1 = out@;
        push_adds(&self.tokens_registered, &used, out, Tracked(bud));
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
    fn sync_tokens(&self, Tracked(bud): Tracked<&mut Budget>) -> (r: CapVec<[u8; 16]>)
        requires
            self.peer_cids.wf(),
            old(bud).n() >= 2 * PEER_CID_CAP + 1,
        ensures
            r.wf(),
            r.cap() == PEER_CID_CAP,
            old(bud).n() - final(bud).n() <= 2 * PEER_CID_CAP + 1,
            r@.len() <= self.peer_cids.entries().len(),
            r@.len() <= PEER_CID_CAP,
            forall|t: [u8; 16]|
                #![trigger r@.contains(t)]
                #![trigger reset_match(self.peer_cids.entries(), t@)]
                r@.contains(t) <==> !(self.lc.phase_spec() is Closed) && reset_match(self.peer_cids.entries(), t@),
    {
        if matches!(self.lc.phase(), Phase::Closed) {
            return CapVec::with_slots_b(PEER_CID_CAP as usize, Tracked(bud));
        }
        proof {
            self.peer_cids.lemma_wf();
        }
        let used = self.peer_cids.used_tokens(Tracked(bud));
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

/// Moves `v`'s elements into `out` in order, a tick each, and frees `v`'s buffer.
fn list_into_cap<T: byteq::capvec::SlotType>(v: List<T>, out: &mut CapVec<T>, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(out).wf(),
        old(out)@.len() + v@.len() <= old(out).cap(),
        old(bud).n() >= v@.len(),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + v@,
        old(bud).n() - final(bud).n() <= v@.len(),
{
    let ghost v0 = v@;
    let ghost o0 = out@;
    let ghost b0 = bud.n();
    let mut f = v.feed();
    while f.left() > 0
        invariant
            out.wf(),
            out.cap() == old(out).cap(),
            o0.len() + v0.len() <= out.cap(),
            f@.len() <= v0.len(),
            f@ == v0.skip(v0.len() - f@.len()),
            out@ == o0 + v0.take(v0.len() - f@.len()),
            b0 - bud.n() <= v0.len() - f@.len(),
            b0 >= v0.len(),
        decreases f@.len(),
    {
        let ghost k = v0.len() - f@.len();
        tick(Tracked(bud), 1);
        match f.next() {
            Some(x) => {
                proof {
                    assert(x == v0[k]);
                    assert(v0.take(k + 1) =~= v0.take(k).push(x));
                }
                out.push(x);
                assert(out@ =~= o0 + v0.take(k + 1));
                assert(f@ =~= v0.skip(k + 1));
            },
            None => {},
        }
    }
    assert(v0.take(v0.len() as int) =~= v0);
    f.gone();
}

impl Connection {
    /// `poll_stream_events` by move (ConnApi's form): the queued events, in order, in a `CapVec` of exactly their count.
    pub fn poll_stream_events_b(&mut self, Tracked(bud): Tracked<&mut Budget>) -> (r: CapVec<StreamEvent>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_poll_ev(old(self).events_spec().len()),
        ensures
            final(self).wf(),
            final(self).settled(),
            r.wf(),
            crate::api_spec::conn_step::conn_step_poll_stream_events(old(self).view_spec(), final(self).view_spec(), Seq::empty(), r@),
            old(self).burst_live() ==> final(self).burst_live(),
            old(bud).n() - final(bud).n() <= c_poll_ev(old(self).events_spec().len()),
    {
        let ghost o = *self;
        let n = self.events.len();
        // The first buffer's allocation; the second's is `with_slots_b`'s.
        tick(Tracked(bud), 1);
        let mut v: List<StreamEvent> = List::with_capacity(n);
        let ghost v0 = v;
        self.poll_stream_events_body(&mut v, Tracked(bud));
        proof {
            Connection::lemma_conn_polled(o, *self);
            lemma_rs_kept_view(o, *self);
            assert(v@ =~= o.events_spec());
        }
        let mut r: CapVec<StreamEvent> = CapVec::with_slots_b(v.len(), Tracked(bud));
        let ghost v1 = v;
        list_into_cap(v, &mut r, Tracked(bud));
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
            old(bud).n() >= c_poll_cids(old(self).updates_spec().len()),
        ensures
            final(self).wf(),
            final(self).settled(),
            r.wf(),
            r@.len() <= old(self).updates_spec().len() + 2 * PEER_CID_CAP,
            crate::api_spec::conn_step::conn_step_poll_cid_updates(old(self).view_spec(), final(self).view_spec(), Seq::empty(), r@),
            old(self).burst_live() ==> final(self).burst_live(),
            old(bud).n() - final(bud).n() <= c_poll_cids(old(self).updates_spec().len()),
    {
        let ghost o = *self;
        proof { self.lemma_cid_upd_len(); }
        let cap = self.cid_updates.len() + 2 * (PEER_CID_CAP as usize);
        let mut v: List<CidUpdate> = List::with_capacity(cap);
        let ghost v0 = v;
        self.poll_cid_updates_body(&mut v, Tracked(bud));
        proof {
            Connection::lemma_rs_kept_refl(o);
            assert(Connection::rs_kept(o, *self));
            lemma_rs_kept_view(o, *self);
        }
        let mut r: CapVec<CidUpdate> = CapVec::with_slots_b(v.len(), Tracked(bud));
        let ghost v1 = v;
        list_into_cap(v, &mut r, Tracked(bud));
        proof {
            assert(r@ =~= v1@);
            Connection::lemma_rx_ended_kept(o, *self);
            super::bridge::lemma_step_poll_cid_updates(o, *self, v0, v1);
            assert(Seq::<CidUpdate>::empty() + r@ =~= r@);
        }
        r
    }
}

} // verus!
