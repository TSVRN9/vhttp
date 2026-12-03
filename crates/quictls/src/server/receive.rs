use vstd::prelude::*;

use super::*;

verus! {

impl<'a> QuicServer<'a> {
    /// A datagram for this connection: the pipeline, TLS, the coalesced 1-RTT packet once TLS
    /// completes on it, then HTTP/3.
    pub fn receive(&mut self, d: &[u8], path: PathId, now: u64, r: &Rand, app: &mut Vec<AppEvent>) -> (cost: Ghost<nat>)
        requires
            old(self).wf(),
            crypto_held_ok(old(self).conn_spec()),
        ensures
            final(self).wf(),
            final(self).one_rtt_forgotten(),
            app_grew(old(app)@, final(app)@),
            // The memory bound after the datagram (D6): TLS was handed at least what it added at each level it
            // reads, or the level is drained, or the connection closed and dropped its CRYPTO bytes; a slot holds
            // one retired store.
            crypto_held_ok(final(self).conn_spec()),
            // The pipeline half (`pipeline::receive`, then `refeed_one_rtt` once TLS completes on this datagram;
            // `c_pipe(d)` each), the CRYPTO reads handing TLS its bytes (two levels, then the refed 1-RTT one,
            // each linear in `d`), the stash copy (`2d + 1`, only when there was no refeed), and the retires of
            // completion and of a close. Excluded: TLS's own step (D14, 9b5), `h3.pump` (9b4), and the free of the
            // stash this one replaces (one `CapVec<u8>` buffer, uncharged: cat-C15-semantic-cost, 9b4).
            cost@ <= 2 * c_pipe(d.len() as nat) + 3 * (19 * d.len() + 5609) + 5 * c_retire(),
    {
        hide(spec_on_crypto);
        let ghost mut work: nat = 0;
        let was = self.h3.conn().handshake_complete();
        let ghost c0 = self.h3.conn_spec();
        let Ghost(cp) = quic::pipeline::receive(self.h3.conn_mut(), d, path, now, &r.conn, &self.keys);
        proof {
            work = work + cp;
        }
        // The datagram's own bytes, at most: a datagram past `MAX_FEED` opens no packet (`pipeline::receive`).
        let max = if d.len() <= MAX_FEED {
            d.len()
        } else {
            MAX_FEED
        };
        proof {
            let c = self.h3.conn_spec();
            Connection::lemma_crypto_kept_g_elim(c, c0, d.len() as nat);
            if d.len() > MAX_UDP_PAYLOAD {
                Connection::lemma_crypto_kept_elim(c, c0);
                lemma_loads_step(c, c0, 0);
            } else {
                lemma_loads_step(c, c0, d.len() as nat);
            }
            assert(held_ok_plus(c, max as nat)) by {
                assert forall|k: PacketKind| #[trigger] c.crypto_held(k) <= MAX_CRYPTO_BUFFER + max by {
                    assert(c0.crypto_held(k) <= MAX_CRYPTO_BUFFER);
                }
            }
        }
        self.sync_keys();
        let Ghost(c1) = self.tls_step(now, r, max);
        proof {
            work = work + c1;
            assert(work <= c_pipe(d.len() as nat) + 2 * (19 * d.len() + 5609) + 2 * c_retire());
        }
        let ghost mut refed = false;
        if !was && self.h3.conn().handshake_complete() {
            let Ghost(c2) = self.refeed(d, path, now, r, max);
            proof {
                work = work + c2;
                refed = true;
                lemma_pipe_mono(max as nat, d.len() as nat);
                assert(work <= 2 * c_pipe(d.len() as nat) + 3 * (19 * d.len() + 5609) + 2 * c_retire());
            }
        }
        // D13's stash: CRYPTO backlog left while the handshake is incomplete keeps this datagram, whose 1-RTT
        // packets had no keys, for `pump_backlog` to refeed once it completes there; a later datagram replaces it.
        let keep = !self.h3.conn().handshake_complete() && d.len() <= MAX_UDP_PAYLOAD && self.crypto_pending();
        if keep {
            let mut v: CapVec<u8> = CapVec::new(d.len());
            let Ghost(cs) = v.push_slice(d);
            proof {
                // The copy, and the buffer: its allocation and its `d` zero-filled bytes (ruling R8).
                work = work + cs + 1 + d.len() as nat;
            }
            self.stash = Some((v, path));
        } else {
            self.stash = None;
        }
        let Ghost(c3) = self.settle(app);
        proof {
            work = work + c3;
            assert(refed ==> !keep);
        }
        Ghost(work)
    }

    /// `receive`'s second pass, once TLS has completed on this datagram: the datagram again for its 1-RTT packet,
    /// then the 1-RTT CRYPTO bytes that packet added to TLS (split from `receive` for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn refeed(&mut self, d: &[u8], path: PathId, now: u64, r: &Rand, max: usize) -> (cost: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).conn_spec().live(PacketKind::OneRtt),
            max <= MAX_FEED,
            d.len() <= max || d.len() > MAX_UDP_PAYLOAD,
            old(self).conn_spec().phase_spec() is Open ==> crypto_held_ok(old(self).conn_spec()),
            loads_ok(old(self).conn_spec()),
        ensures
            final(self).wf(),
            final(self).one_rtt_forgotten() == old(self).one_rtt_forgotten(),
            final(self).conn_spec().live(PacketKind::OneRtt),
            final(self).conn_spec().phase_spec() is Open ==> old(self).conn_spec().phase_spec() is Open,
            final(self).conn_spec().phase_spec() is Open ==> crypto_held_ok(final(self).conn_spec()),
            loads_ok(final(self).conn_spec()),
            final(self).conn_spec().crypto_backlog() <= old(self).conn_spec().crypto_backlog() + (if d.len()
                <= MAX_UDP_PAYLOAD {
                d.len() as nat
            } else {
                0nat
            }),
            // The refeed's pipeline half (`refeed_one_rtt`, `c_pipe`), then the 1-RTT read (`feed`; the
            // handshake completed before, so no retire). Excluded: TLS's own step (D14, 9b5).
            cost@ <= c_pipe(max as nat) + 19 * max + 5609,
    {
        hide(spec_on_crypto);
        let ghost mut work: nat = 0;
        let ghost c1 = self.h3.conn_spec();
        // The same datagram and path as the first pass, with its own randomness: the first
        // pass's `on_datagram` reset the challenge slices it drew.
        let Ghost(cp) = refeed_one_rtt(self.h3.conn_mut(), d, path, now, &r.refeed, &self.keys);
        proof {
            if d.len() <= max {
                lemma_pipe_mono(d.len() as nat, max as nat);
            }
            work = work + cp;
        }
        proof {
            let c = self.h3.conn_spec();
            Connection::lemma_crypto_kept_g_elim(c, c1, d.len() as nat);
            if d.len() > MAX_UDP_PAYLOAD {
                Connection::lemma_crypto_kept_elim(c, c1);
            }
            if c1.phase_spec() is Open {
                if d.len() > MAX_UDP_PAYLOAD {
                    lemma_loads_step(c, c1, 0);
                } else {
                    lemma_loads_step(c, c1, d.len() as nat);
                }
            }
        }
        self.sync_keys();
        // The refed packet's 1-RTT CRYPTO bytes go to TLS now, not at the next datagram: any
        // such byte is unexpected_message, a close TLS requires at once. `r.tls` is not drawn
        // on: whatever this feed hands TLS, its answer is the same under any other randomness.
        proof {
            let cfg = self.hs.cfg_view();
            let tp = self.hs.tp_view();
            assert forall|st: SpecServerHs, data: Seq<u8>, r2: Seq<u8>| data.len() > 0 implies spec_on_crypto(
                cfg,
                tp,
                st,
                Level::OneRtt,
                data,
                r.tls@,
            ) == #[trigger] spec_on_crypto(cfg, tp, st, Level::OneRtt, data, r2) by {
                lemma_one_rtt_rand_free(cfg, tp, st, data, r.tls@, r2);
            }
        }
        let ghost c2 = self.h3.conn_spec();
        let (_, Ghost(w)) = self.feed(Level::OneRtt, now, r, true, max);
        proof {
            work = work + w;
        }
        proof {
            let c = self.h3.conn_spec();
            self.h3.lemma_conn_wf();
            Connection::lemma_dead_drained(c);
            Connection::lemma_held_facts(c);
            lemma_held_ok_of(c);
            assert(c.live(PacketKind::OneRtt));
            assert(loads_ok(c)) by {
                assert forall|k: PacketKind| #[trigger] c.crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD by {
                    assert(c2.crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD);
                }
            }
            if c.phase_spec() is Open {
                Connection::lemma_dead_drained(c1);
                assert forall|k: PacketKind| #[trigger] c.crypto_held(k) <= MAX_CRYPTO_BUFFER by {
                    if !(k is OneRtt) {
                        assert(crypto_drained(c, k));
                    } else {
                        assert(c1.crypto_held(k) <= MAX_CRYPTO_BUFFER);
                    }
                }
            }
        }
        Ghost(work)
    }

    /// `receive`'s and `pump_backlog`'s tail: SETTINGS goes out once 1-RTT is live, a closed connection's CRYPTO
    /// bytes are dropped, the keys synced.
    #[verifier::spinoff_prover]
    pub(super) fn settle(&mut self, app: &mut Vec<AppEvent>) -> (cost: Ghost<nat>)
        requires
            old(self).core_ok(),
            old(self).conn_spec().phase_spec() is Open ==> crypto_held_ok(old(self).conn_spec()),
            loads_ok(old(self).conn_spec()),
        ensures
            final(self).wf(),
            final(self).one_rtt_forgotten(),
            app_grew(old(app)@, final(app)@),
            crypto_held_ok(final(self).conn_spec()),
            final(self).conn_spec().crypto_backlog() <= old(self).conn_spec().crypto_backlog(),
            final(self).conn_spec().rx_measure() <= old(self).conn_spec().rx_measure(),
            final(self).conn_spec().phase_spec() is Open ==> old(self).conn_spec().phase_spec() is Open,
            final(self).stash == old(self).stash,
            // A close's retires (`drop_if_closed`). Excluded: `h3.pump` (9b4).
            cost@ <= 3 * c_retire(),
    {
        let ghost c2 = self.h3.conn_spec();
        self.h3.pump(app);
        proof {
            self.h3.conn_spec().lemma_keeps_crypto(c2);
            Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c2);
            self.h3.lemma_conn_wf();
            if self.h3.conn_spec().phase_spec() is Open {
                lemma_held_ok_kept(self.h3.conn_spec(), c2);
            }
            assert(loads_ok(self.h3.conn_spec())) by {
                assert forall|k: PacketKind| #[trigger] self.h3.conn_spec().crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD by {
                    assert(c2.crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD);
                }
            }
        }
        let Ghost(c) = self.drop_if_closed();
        self.forget_failed();
        self.sync_keys();
        Ghost(c)
    }

    /// Whether some level TLS reads holds unread CRYPTO bytes of an open connection (`crypto_pending_spec`).
    pub(super) fn crypto_pending(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self.conn_spec().phase_spec() is Open && self.crypto_pending_spec()),
    {
        let c = self.h3.conn();
        matches!(c.phase(), Phase::Open) && ((rank(self.level) == 0 && c.crypto_unread(PacketKind::Initial) > 0) || (
        rank(self.level) <= 1 && c.crypto_unread(PacketKind::Handshake) > 0) || c.crypto_unread(PacketKind::OneRtt) > 0)
    }
}

} // verus!
