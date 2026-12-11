use vstd::prelude::*;

use super::*;

verus! {

broadcast use quic::conn::lemma_rs_kept_measure;

impl<'a> QuicServer<'a> {
    /// D13: backlog left, `has_backlog_spec`.
    pub fn has_backlog(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.has_backlog_spec(),
    {
        reveal(wf_h3);
        let c = self.h3.conn();
        self.crypto_pending() || (matches!(c.phase(), Phase::Open) && c.has_stream_backlog()) || c.teardown_pending()
            || c.has_rec_backlog()
    }

    /// D13: one bounded step of backlog. Open or not, at most `B_PUMP` of teardown freed (key discard fills slots on
    /// an open connection too); then, if open, at most `B_PUMP` CRYPTO bytes to TLS through `feed`'s own path (the
    /// ClientHello or the client Finished can complete here); then `receive`'s tail: the stashed datagram refed if
    /// the handshake completed here, HTTP/3, a closed connection's CRYPTO bytes dropped, the keys synced. Returns its
    /// work and its progress `(delivered, freed)`: the CRYPTO backlog's drop across the CRYPTO step (the positions
    /// read for TLS), and the teardown nodes freed.
    #[verifier::spinoff_prover]
    pub fn pump_backlog(&mut self, now: u64, r: &Rand, app: &mut Vec<AppEvent>) -> (res: (
        Ghost<nat>,
        Ghost<(nat, nat, nat)>,
    ))
        requires
            old(self).wf(),
            crypto_held_ok(old(self).conn_spec()),
            !old(self).conn_spec().budgeted(),
        ensures
            Self::pump_backlog_ensures(*old(self), *final(self), old(app)@, final(app)@, res),
    {
        hide(Connection::backlog_step_ensures);
        reveal(wf_h3);
        reveal(wf_hs);
        reveal(wf_log);
        reveal(wf_init);
        reveal(wf_fed);
        reveal(wf_phase);
        reveal(wf_stash);
        let ghost mut work: nat = 0;
        let was = self.h3.conn().handshake_complete();
        let ghost c0 = self.h3.conn_spec();
        let ghost pu = self.pending_unread();
        proof {
            Connection::lemma_backlog_split(c0);
        }
        let Ghost(cf) = self.h3.conn_mut().backlog_step();
        let ghost c1 = self.h3.conn_spec();
        proof {
            work = work + cf;
            // The step's relation opened here once, as the facts used below (split for the rlimit).
            assert({
                &&& c1.wf()
                &&& c1.settled()
                &&& c0.crypto_td_total() > 0 ==> c1.crypto_backlog() < c0.crypto_backlog()
                &&& c0.crypto_td_total() > 0 ==> c1.crypto_td_total() < c0.crypto_td_total()
                &&& c1.crypto_td_total() <= c0.crypto_td_total()
                &&& c1.crypto_kept(c0)
                &&& c1.phase_spec() == c0.phase_spec()
                &&& forall|k: PacketKind| #[trigger] c1.crypto_contiguous_spec(k) == c0.crypto_contiguous_spec(k)
                &&& forall|k: PacketKind| #[trigger] c1.crypto_base_spec(k) == c0.crypto_base_spec(k)
                &&& forall|k: PacketKind| #[trigger] c1.live(k) == c0.live(k)
                &&& c1.peer_tp_known_spec() == c0.peer_tp_known_spec()
                &&& c1.rx_measure() <= c0.rx_measure()
                &&& c0.stream_backlog() ==> c1.rx_measure() < c0.rx_measure()
                &&& c0.crypto_td_total() == 0 && c0.td_pending() ==> c1.rx_measure() < c0.rx_measure()
                &&& cf <= B_PUMP + c_dsome()
            }) by {
                reveal(Connection::backlog_step_ensures);
            }
        }
        let ghost freed: nat = (c0.crypto_td_total() - c1.crypto_td_total()) as nat;
        let ghost popped: nat = (c0.rx_measure() - c1.rx_measure()) as nat;
        proof {
            self.h3.lemma_conn_wf();
            Connection::lemma_crypto_kept_elim(c1, c0);
            Connection::lemma_backlog_split(c1);
            lemma_held_ok_kept(c1, c0);
            assert(self.pending_unread() == pu);
        }
        self.sync_keys();
        let st = self.stash.take();
        let ghost cb = self.h3.conn_spec();
        proof { assert(!c1.budgeted()); assert(!cb.budgeted()); }
        if matches!(self.h3.conn().phase(), Phase::Open) {
            let Ghost(c) = self.pump_crypto(now, r, was);
            proof {
                work = work + c;
            }
        }
        let ghost c2 = self.h3.conn_spec();
        let ghost delivered: nat = (cb.crypto_backlog() - c2.crypto_backlog()) as nat;
        proof {
            assert(!c2.budgeted());
            self.h3.lemma_conn_wf();
            lemma_held_ok_of(c2);
            assert(loads_ok(c2)) by {
                assert forall|k: PacketKind| #[trigger] c2.crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD by {
                    assert(c1.crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD);
                }
            }
        }
        let mut keep = st;
        let ghost mut refed = false;
        if !was && self.h3.conn().handshake_complete() {
            if let Some((v, p)) = keep {
                let Ghost(cr) = self.refeed(v.as_slice(), p, now, r, v.len());
                proof {
                    refed = true;
                    lemma_refeed_cost(cr, v@.len());
                    work = work + cr;
                }
            }
            keep = None;
        }
        let ghost c3 = self.h3.conn_spec();
        proof { assert(!c3.budgeted()); }
        self.stash = keep;
        let Ghost(cs) = self.settle(app);
        proof {
            work = work + cs;
            let cfin = self.h3.conn_spec();
            assert(cfin.phase_spec() is Open ==> c0.phase_spec() is Open);
            if refed {
                assert(c3.crypto_backlog() <= c2.crypto_backlog() + MAX_UDP_PAYLOAD);
                // The refed datagram's STREAM frames: the backlog stays within its bound (D13 stash term).
                self.h3.lemma_conn_wf();
                cfin.lemma_rx_measure();
            } else {
                assert(c3.crypto_backlog() <= c2.crypto_backlog());
                assert(c3.rx_measure() <= c0.rx_measure());
            }
            // QC6CUT2-R4: the pre-cutover chain has no recovery (`!budgeted()`, kept by every op here).
            old(self).h3.conn_spec().lemma_rec_none_c();
            cfin.lemma_rec_none_c();
        }
        (Ghost(work), Ghost((delivered, freed, popped)))
    }

    /// The unread CRYPTO bytes at the level `pump_crypto` feeds: the lowest at or above TLS's with any.
    pub closed spec fn pending_unread(&self) -> nat {
        let c = self.h3.conn_spec();
        let ui = c.crypto_contiguous_spec(PacketKind::Initial) - c.crypto_base_spec(PacketKind::Initial);
        let uh = c.crypto_contiguous_spec(PacketKind::Handshake) - c.crypto_base_spec(PacketKind::Handshake);
        let u1 = c.crypto_contiguous_spec(PacketKind::OneRtt) - c.crypto_base_spec(PacketKind::OneRtt);
        if level_rank(self.level) == 0 && ui > 0 {
            ui as nat
        } else if level_rank(self.level) <= 1 && uh > 0 {
            uh as nat
        } else {
            if u1 > 0 { u1 as nat } else { 0 }
        }
    }

    /// `pump_backlog`'s CRYPTO step on an open connection: step 1 (`superseded`), then at most `B_PUMP` bytes of
    /// the lowest level at or above TLS's that has unread bytes, through `feed` (`key_changes`, `apply`). Returns its
    /// cost and the bytes handed to TLS.
    #[verifier::spinoff_prover]
    pub(super) fn pump_crypto(&mut self, now: u64, r: &Rand, was: bool) -> (cost: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).conn_spec().phase_spec() is Open,
            was == old(self).conn_spec().live(PacketKind::OneRtt),
            crypto_held_ok(old(self).conn_spec()),
        ensures
            final(self).wf(),
            final(self).conn_spec().out_log() == old(self).conn_spec().out_log(),
            final(self).hs@.phase is Failed && !(old(self).hs@.phase is Failed) && !was ==> final(self).keys_spec()[2] is None,
            was ==> final(self).keys_spec()[2] == old(self).keys_spec()[2],
            fed_kept(final(self).conn_spec(), old(self).conn_spec()),
            final(self).conn_spec().phase_spec() is Open ==> crypto_held_ok(final(self).conn_spec()),
            final(self).stash == old(self).stash,
            // The bytes handed to TLS leave the backlog: while unread bytes wait at a level TLS reads, at least
            // `min(B_PUMP, them)`, unless the connection closed.
            old(self).crypto_pending_spec() && final(self).conn_spec().phase_spec() is Open
                ==> final(self).conn_spec().crypto_backlog() + (if old(self).pending_unread() < B_PUMP {
                old(self).pending_unread()
            } else {
                B_PUMP as nat
            }) <= old(self).conn_spec().crypto_backlog(),
            // One level's read within `B_PUMP` bytes, and the completing call's retires (`feed`). Excluded: TLS's own
            // step (D14, 9b5).
            cost@ <= 19 * B_PUMP + 5609 + 2 * c_retire(),
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
    {
        reveal(wf_stash);
        reveal(wf_h3);
        let ghost mut work: nat = 0;
        let ghost c0 = self.h3.conn_spec();
        let ghost s0 = self.stash;
        proof {
            self.h3.lemma_conn_wf();
            Connection::lemma_dead_drained(c0);
            Connection::lemma_held_facts(c0);
        }
        let st = self.stash.take();
        if !self.superseded(now) {
            self.sync_keys();
            self.stash = st;
            return Ghost(work);
        }
        let max = B_PUMP as usize;
        let ui = self.h3.conn().crypto_unread(PacketKind::Initial);
        let uh = self.h3.conn().crypto_unread(PacketKind::Handshake);
        let u1 = self.h3.conn().crypto_unread(PacketKind::OneRtt);
        let ghost mut fed = false;
        if was {
            if u1 > 0 {
                let (_, Ghost(w), _) = self.feed(Level::OneRtt, now, r, was, max);
                proof {
                    work = work + w;
                    fed = true;
                }
            }
        } else if rank(self.level) == 0 && ui > 0 {
            let (_, Ghost(w), _) = self.feed(Level::Initial, now, r, was, max);
            proof {
                work = work + w;
                fed = true;
            }
        } else if rank(self.level) <= 1 && uh > 0 {
            let (_, Ghost(w), _) = self.feed(Level::Handshake, now, r, was, max);
            proof {
                work = work + w;
                fed = true;
            }
        }
        proof {
            // Unread bytes at a level TLS reads: OneRtt once complete (the others are discarded, so drained),
            // else Initial or Handshake (OneRtt is not live yet, so drained).
            if old(self).crypto_pending_spec() {
                if was {
                    assert(crypto_drained(c0, PacketKind::Initial));
                    assert(crypto_drained(c0, PacketKind::Handshake));
                } else {
                    assert(crypto_drained(c0, PacketKind::OneRtt));
                }
                assert(fed);
            }
            let c = self.h3.conn_spec();
            self.h3.lemma_conn_wf();
            Connection::lemma_held_facts(c);
            if c.phase_spec() is Open {
                lemma_held_ok_kept(c, c0);
            }
        }
        self.sync_keys();
        self.stash = st;
        Ghost(work)
    }

    /// A connection that is no longer open has its unread CRYPTO bytes dropped: TLS reads no more.
    #[verifier::spinoff_prover]
    pub(super) fn drop_if_closed(&mut self) -> (cost: Ghost<nat>)
        requires
            old(self).core_ok(),
            old(self).conn_spec().phase_spec() is Open ==> crypto_held_ok(old(self).conn_spec()),
            loads_ok(old(self).conn_spec()),
        ensures
            cost@ <= 3 * c_retire(),
            final(self).core_ok(),
            crypto_held_ok(final(self).conn_spec()),
            final(self).conn_spec().crypto_backlog() <= old(self).conn_spec().crypto_backlog(),
            final(self).conn_spec().rx_measure() <= old(self).conn_spec().rx_measure(),
            final(self).conn_spec().phase_spec() == old(self).conn_spec().phase_spec(),
            final(self).keys == old(self).keys,
            final(self).stash == old(self).stash,
            final(self).conn_spec().live(PacketKind::OneRtt) == old(self).conn_spec().live(PacketKind::OneRtt),
            !(old(self).conn_spec().phase_spec() is Open) ==> (forall|k: PacketKind|
                #[trigger] final(self).conn_spec().crypto_held(k) == 0),
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
    {
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        if matches!(self.h3.conn().phase(), Phase::Open) {
            return Ghost(0);
        }
        let ghost c0 = self.h3.conn_spec();
        let Ghost(c) = self.h3.conn_mut().crypto_drop();
        proof {
            Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c0);
            self.h3.lemma_conn_wf();
            Connection::lemma_held_facts(self.h3.conn_spec());
            lemma_held_ok_of(self.h3.conn_spec());
            assert(loads_ok(self.h3.conn_spec())) by {
                assert forall|k: PacketKind| #[trigger] self.h3.conn_spec().crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD by {
                    assert(c0.crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD);
                }
            }
        }
        Ghost(c)
    }

    /// A Closed connection's teardown before the shell drops it (D13; 9b2 Task 10b fix round 1): its CRYPTO stores
    /// (`drop_if_closed`) and its Initial and Handshake spaces' send contexts (`Connection::discard_closed`) move to
    /// their teardown slots in one bounded call, so `has_backlog` holds until `pump_backlog` has freed them and the
    /// shell drops nothing that holds them. A no-op unless Closed.
    pub fn retire_closed(&mut self) -> (cost: Ghost<nat>)
        requires
            old(self).wf(),
            crypto_held_ok(old(self).conn_spec()),
            !old(self).conn_spec().budgeted(),
        ensures
            Self::retire_closed_ensures(*old(self), *final(self), cost),
    {
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        let ghost mut work: nat = 0;
        let ghost q0 = *self;
        if self.h3.conn().is_closed() {
            proof {
                self.h3.lemma_conn_wf();
                lemma_held_ok_of(self.h3.conn_spec());
            }
            let Ghost(c1) = self.drop_if_closed();
            let ghost c1s = self.h3.conn_spec();
            let Ghost(c2) = self.h3.conn_mut().discard_closed();
            proof {
                work = work + c1 + c2;
                Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c1s);
                self.h3.lemma_conn_wf();
                lemma_held_ok_kept(self.h3.conn_spec(), c1s);
            }
        }
        self.forget_failed();
        self.sync_keys();
        proof {
            assert(self.h3 == q0.h3 || q0.h3.conn_spec().phase_spec() is Closed);
            // QC6CUT2-R4: the pre-cutover chain has no recovery (`!budgeted()`, kept by every op here).
            old(self).h3.conn_spec().lemma_rec_none_c();
            self.h3.conn_spec().lemma_rec_none_c();
        }
        Ghost(work)
    }
}


// ---- The budget forms (FD-7 lane quictls, L-PQ, T17-template): twins of the backlog path above.
impl<'a> QuicServer<'a> {
    pub(super) fn drop_if_closed_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).core_ok(),
            old(self).conn_spec().phase_spec() is Open ==> crypto_held_ok(old(self).conn_spec()),
            loads_ok(old(self).conn_spec()),
            old(bud).n() >= 3 * c_retire(),
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            final(self).conn_spec().rec_measure_spec() <= old(self).conn_spec().rec_measure_spec(),
            old(bud).n() - final(bud).n() <= 3 * c_retire(),
            final(self).core_ok(),
            crypto_held_ok(final(self).conn_spec()),
            final(self).conn_spec().crypto_backlog() <= old(self).conn_spec().crypto_backlog(),
            final(self).conn_spec().rx_measure() <= old(self).conn_spec().rx_measure(),
            final(self).conn_spec().phase_spec() == old(self).conn_spec().phase_spec(),
            final(self).keys == old(self).keys,
            final(self).stash == old(self).stash,
            final(self).conn_spec().live(PacketKind::OneRtt) == old(self).conn_spec().live(PacketKind::OneRtt),
            !(old(self).conn_spec().phase_spec() is Open) ==> (forall|k: PacketKind|
                #[trigger] final(self).conn_spec().crypto_held(k) == 0),
    {
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        if matches!(self.h3.conn().phase(), Phase::Open) {
            return;
        }
        let ghost c0 = self.h3.conn_spec();
        self.h3.conn_mut().crypto_drop_b(Tracked(bud));
        proof {
            Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c0);
            self.h3.lemma_conn_wf();
            Connection::lemma_held_facts(self.h3.conn_spec());
            lemma_held_ok_of(self.h3.conn_spec());
            assert(loads_ok(self.h3.conn_spec())) by {
                assert forall|k: PacketKind| #[trigger] self.h3.conn_spec().crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD by {
                    assert(c0.crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD);
                }
            }
        }
    }

    pub fn retire_closed_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            crypto_held_ok(old(self).conn_spec()),
            old(bud).n() >= 3 * c_retire() + 2 * c_disc_b(),
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            final(self).conn_spec().rec_measure_spec() <= old(self).conn_spec().rec_measure_spec(),
            Self::retire_closed_ensures_b(*old(self), *final(self)),
            // The three stores' retires and the two spaces' discards. Excluded, as `Connection::discard` names them:
            // each space's in-flight drain (`drain_inflight`) and recovery reset (`on_space_discarded`), the old receive
            // state's drop and the CID update's push (Q27), the cost sweep's other sites (owner 9b4).
            old(bud).n() - final(bud).n() <= 3 * c_retire() + 2 * c_disc_b(),
    {
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        let ghost q0 = *self;
        let ghost a0 = self.h3.conn_spec();
        if self.h3.conn().is_closed() {
            proof {
                self.h3.lemma_conn_wf();
                lemma_held_ok_of(self.h3.conn_spec());
            }
            self.drop_if_closed_b(Tracked(bud));
            let ghost c1s = self.h3.conn_spec();
            self.h3.conn_mut().discard_closed_b(Tracked(bud));
            proof {
                Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c1s);
                self.h3.lemma_conn_wf();
                lemma_held_ok_kept(self.h3.conn_spec(), c1s);
            }
        }
        let ghost m1 = self.h3.conn_spec();
        self.forget_failed();
        let ghost m2 = self.h3.conn_spec();
        self.sync_keys();
        proof {
            assert(self.h3 == q0.h3 || q0.h3.conn_spec().phase_spec() is Closed);
            // The recovery's weight does not rise (QC6CUT2-R4): the retires and discards keep `rs_kept`.
        }
    }

    /// One level's feed of `pump_crypto_b`: `feed_b` at `B_PUMP` bytes of `l`, and the memory bound kept. A separate
    /// fn: three feeds and their merged facts in one query were seed-brittle.
    #[verifier::spinoff_prover]
    pub(super) fn pump_feed_b(&mut self, l: Level, now: u64, r: &Rand, was: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).conn_spec().phase_spec() is Open,
            level_rank(l) >= level_rank(old(self).level),
            was ==> l is OneRtt,
            crypto_held_ok(old(self).conn_spec()),
            old(bud).n() >= 19 * B_PUMP + 5609 + 2 * c_disc_b(),
            was == old(self).conn_spec().live(PacketKind::OneRtt),
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            final(self).conn_spec().rec_measure_spec() <= old(self).conn_spec().rec_measure_spec(),
            final(self).wf(),
            final(self).conn_spec().out_log() == old(self).conn_spec().out_log(),
            final(self).hs@.phase is Failed && !(old(self).hs@.phase is Failed) && !was ==> final(self).keys_spec()[2] is None,
            was ==> final(self).keys@[2] == old(self).keys@[2],
            fed_kept(final(self).conn_spec(), old(self).conn_spec()),
            final(self).conn_spec().phase_spec() is Open ==> crypto_held_ok(final(self).conn_spec()),
            final(self).conn_spec().phase_spec() is Open ==> final(self).conn_spec().crypto_backlog() + (
            if (old(self).conn_spec().crypto_contiguous_spec(level_kind(l)) - old(self).conn_spec().crypto_base_spec(level_kind(l)))
                < B_PUMP {
                (old(self).conn_spec().crypto_contiguous_spec(level_kind(l)) - old(self).conn_spec().crypto_base_spec(level_kind(l))) as nat
            } else {
                B_PUMP as nat
            }) <= old(self).conn_spec().crypto_backlog(),
            old(bud).n() - final(bud).n() <= 19 * B_PUMP + 5609 + 2 * c_disc_b(),
    {
        reveal(wf_stash);
        reveal(wf_h3);
        let ghost c0 = self.h3.conn_spec();
        proof {
            self.h3.lemma_conn_wf();
            Connection::lemma_dead_drained(c0);
            Connection::lemma_held_facts(c0);
        }
        let _ = self.feed_b(l, now, r, was, B_PUMP as usize, Tracked(bud));
        proof {
            let c = self.h3.conn_spec();
            self.h3.lemma_conn_wf();
            Connection::lemma_held_facts(c);
            if c.phase_spec() is Open {
                lemma_held_ok_kept(c, c0);
            }
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn pump_crypto_b(&mut self, now: u64, r: &Rand, was: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).conn_spec().phase_spec() is Open,
            was == old(self).conn_spec().live(PacketKind::OneRtt),
            crypto_held_ok(old(self).conn_spec()),
            old(bud).n() >= 19 * B_PUMP + 5609 + 2 * c_disc_b(),
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            final(self).conn_spec().rec_measure_spec() <= old(self).conn_spec().rec_measure_spec(),
            final(self).wf(),
            final(self).conn_spec().out_log() == old(self).conn_spec().out_log(),
            final(self).hs@.phase is Failed && !(old(self).hs@.phase is Failed) && !was ==> final(self).keys_spec()[2] is None,
            was ==> final(self).keys_spec()[2] == old(self).keys_spec()[2],
            fed_kept(final(self).conn_spec(), old(self).conn_spec()),
            final(self).conn_spec().phase_spec() is Open ==> crypto_held_ok(final(self).conn_spec()),
            final(self).stash == old(self).stash,
            // The bytes handed to TLS leave the backlog: while unread bytes wait at a level TLS reads, at least
            // `min(B_PUMP, them)`, unless the connection closed.
            old(self).crypto_pending_spec() && final(self).conn_spec().phase_spec() is Open
                ==> final(self).conn_spec().crypto_backlog() + (if old(self).pending_unread() < B_PUMP {
                old(self).pending_unread()
            } else {
                B_PUMP as nat
            }) <= old(self).conn_spec().crypto_backlog(),
            // One level's read within `B_PUMP` bytes, and the completing call's retires (`feed`). Excluded: TLS's own
            // step (D14, 9b5).
            old(bud).n() - final(bud).n() <= 19 * B_PUMP + 5609 + 2 * c_disc_b(),
    {
        reveal(wf_stash);
        reveal(wf_h3);
        let ghost c0 = self.h3.conn_spec();
        let ghost s0 = self.stash;
        proof {
            self.h3.lemma_conn_wf();
            Connection::lemma_dead_drained(c0);
            Connection::lemma_held_facts(c0);
        }
        let st = self.stash.take();
        if !self.superseded(now) {
            self.sync_keys();
            self.stash = st;
            return;
        }
        let max = B_PUMP as usize;
        let ui = self.h3.conn().crypto_unread(PacketKind::Initial);
        let uh = self.h3.conn().crypto_unread(PacketKind::Handshake);
        let u1 = self.h3.conn().crypto_unread(PacketKind::OneRtt);
        let ghost lvl0 = self.level;
        let ghost mut fed = false;
        proof {
            // The level fed and its unread bytes, `pending_unread`'s value on the branch taken.
            Connection::lemma_dead_drained(c0);
            Connection::lemma_held_facts(c0);
            if was {
                assert(crypto_drained(c0, PacketKind::Initial));
                assert(crypto_drained(c0, PacketKind::Handshake));
            } else {
                assert(crypto_drained(c0, PacketKind::OneRtt));
            }
            if was && u1 > 0 {
                assert(old(self).pending_unread() == u1 as nat);
            }
            if !was && level_rank(self.level) == 0 && ui > 0 {
                assert(old(self).pending_unread() == ui as nat);
            }
            if !was && !(level_rank(self.level) == 0 && ui > 0) && level_rank(self.level) <= 1 && uh > 0 {
                assert(old(self).pending_unread() == uh as nat);
            }
        }
        if was {
            if u1 > 0 {
                self.pump_feed_b(Level::OneRtt, now, r, was, Tracked(bud));
                proof {
                    fed = true;
                }
            }
        } else if rank(self.level) == 0 && ui > 0 {
            self.pump_feed_b(Level::Initial, now, r, was, Tracked(bud));
            proof {
                fed = true;
            }
        } else if rank(self.level) <= 1 && uh > 0 {
            self.pump_feed_b(Level::Handshake, now, r, was, Tracked(bud));
            proof {
                fed = true;
            }
        }
        proof {
            lemma_pump_pending_fed(c0, level_rank(lvl0), was, ui, uh, u1, fed);
            if old(self).crypto_pending_spec() {
                assert(fed);
            }
            let c = self.h3.conn_spec();
            self.h3.lemma_conn_wf();
            Connection::lemma_held_facts(c);
            if c.phase_spec() is Open {
                lemma_held_ok_kept(c, c0);
            }
        }
        self.sync_keys();
        self.stash = st;
    }

    #[verifier::spinoff_prover]
    pub fn pump_backlog_b(&mut self, now: u64, r: &Rand, app: &mut Vec<AppEvent>, Tracked(bud): Tracked<&mut Budget>) -> (res: Ghost<(nat, nat, nat)>)
        requires
            old(self).conn_spec().budgeted(),
            old(self).wf(),
            crypto_held_ok(old(self).conn_spec()),
            old(bud).n() >= c_bstep() + (19 * B_PUMP + 5609 + 2 * c_disc_b()) + (x_open_datagram(MAX_UDP_PAYLOAD as nat)
                + c_pipe(MAX_UDP_PAYLOAD as nat) + 19 * MAX_UDP_PAYLOAD + 5609) + 3 * c_retire(),
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            final(self).conn_spec().rec_measure_spec() <= old(self).conn_spec().rec_measure_spec(),
            Self::pump_backlog_ensures_b(*old(self), *final(self), old(app)@, final(app)@, res),
            // Its budgets: `B_PUMP` of STREAM delivery, `B_PUMP` of the popped stream's send-side slot reaping and
            // `B_PUMP` of teardown (`Connection::backlog_step_b`, `B_PUMP + c_dsome()`), `B_PUMP`
            // CRYPTO bytes read and the completing call's retires, the refed datagram's opening
            // (`x_open_datagram`), pipeline half (`refeed_one_rtt_b`, `c_pipe`) and 1-RTT read, a close's retires. Excluded: TLS's own step (D14,
            // 9b5), `h3.pump` (9b4), and the drop of the refed stash (one `CapVec<u8>` buffer, uncharged:
            // cat-C15-semantic-cost, 9b4).
            old(bud).n() - final(bud).n() <= c_bstep() + (19 * B_PUMP + 5609 + 2 * c_disc_b()) + (x_open_datagram(MAX_UDP_PAYLOAD as nat)
                + c_pipe(MAX_UDP_PAYLOAD as nat) + 19 * MAX_UDP_PAYLOAD + 5609) + 3 * c_retire(),
    {
        hide(Connection::backlog_step_ensures_b);
        reveal(wf_h3);
        reveal(wf_hs);
        reveal(wf_log);
        reveal(wf_init);
        reveal(wf_fed);
        reveal(wf_phase);
        reveal(wf_stash);
        let ghost b0 = bud.n();
        let was = self.h3.conn().handshake_complete();
        let ghost c0 = self.h3.conn_spec();
        let ghost pu = self.pending_unread();
        proof {
            Connection::lemma_backlog_split(c0);
        }
        self.h3.conn_mut().backlog_step_b(Tracked(bud));
        let ghost c1 = self.h3.conn_spec();
        proof {
            // The step's relation opened once, as the facts used below (a lemma for the rlimit).
            lemma_bstep_facts(c0, c1);
        }
        let ghost freed: nat = (c0.crypto_td_total() - c1.crypto_td_total()) as nat;
        let ghost popped: nat = ((c0.rx_measure() - c1.rx_measure()) + (c0.rec_measure_spec() - c1.rec_measure_spec())) as nat;
        proof {
            self.h3.lemma_conn_wf();
            Connection::lemma_crypto_kept_elim(c1, c0);
            Connection::lemma_backlog_split(c1);
            lemma_held_ok_kept(c1, c0);
            assert(self.pending_unread() == pu);
        }
        self.sync_keys();
        let st = self.stash.take();
        let ghost cb = self.h3.conn_spec();
        if matches!(self.h3.conn().phase(), Phase::Open) {
            self.pump_crypto_b(now, r, was, Tracked(bud));
        } else {
        }
        let ghost c2 = self.h3.conn_spec();
        let ghost delivered: nat = (cb.crypto_backlog() - c2.crypto_backlog()) as nat;
        proof {
            self.h3.lemma_conn_wf();
            lemma_held_ok_of(c2);
            assert(loads_ok(c2)) by {
                assert forall|k: PacketKind| #[trigger] c2.crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD by {
                    assert(c1.crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD);
                }
            }
        }
        let mut keep = st;
        let ghost mut refed = false;
        if !was && self.h3.conn().handshake_complete() {
            if let Some((v, p)) = keep {
                let ghost u0 = bud.n();
                proof {
                    lemma_pipe_mono(v@.len(), MAX_UDP_PAYLOAD as nat);
                    assert(x_open_datagram(v@.len()) <= x_open_datagram(MAX_UDP_PAYLOAD as nat));
                }
                self.refeed_b(v.as_slice(), p, now, r, v.len(), Tracked(bud));
                proof {
                    refed = true;
                    assert(u0 - bud.n() <= x_open_datagram(MAX_UDP_PAYLOAD as nat) + c_pipe(MAX_UDP_PAYLOAD as nat) + 19 * MAX_UDP_PAYLOAD + 5609);
                }
            }
            keep = None;
        }
        let ghost c3 = self.h3.conn_spec();
        self.stash = keep;
        self.settle_b(app, Tracked(bud));
        proof {
            let cfin = self.h3.conn_spec();
            assert(cfin.phase_spec() is Open ==> c0.phase_spec() is Open);
            if refed {
                assert(c3.crypto_backlog() <= c2.crypto_backlog() + MAX_UDP_PAYLOAD);
                // The refed datagram's STREAM frames: the backlog stays within its bound (D13 stash term).
                self.h3.lemma_conn_wf();
                cfin.lemma_rx_measure();
            } else {
                assert(c3.crypto_backlog() <= c2.crypto_backlog());
                assert(c3.rx_measure() <= c0.rx_measure());
            }
            // The recovery's weight: the pump step lowers it (strictly while it has a backlog), every later call keeps it.
            assert(cb == c1);
        }
        Ghost((delivered, freed, popped))
    }
}

/// `backlog_step_b`'s relation, as the facts `pump_backlog_b` uses (out of its query for the rlimit).
proof fn lemma_bstep_facts(c0: Connection, c1: Connection)
    requires
        Connection::backlog_step_ensures_b(c0, c1),
    ensures
        ({
            &&& c1.wf()
            &&& c1.settled()
            &&& c0.crypto_td_total() > 0 ==> c1.crypto_backlog() < c0.crypto_backlog()
            &&& c0.crypto_td_total() > 0 ==> c1.crypto_td_total() < c0.crypto_td_total()
            &&& c1.crypto_td_total() <= c0.crypto_td_total()
            &&& c1.crypto_kept(c0)
            &&& c1.phase_spec() == c0.phase_spec()
            &&& forall|k: PacketKind| #[trigger] c1.crypto_contiguous_spec(k) == c0.crypto_contiguous_spec(k)
            &&& forall|k: PacketKind| #[trigger] c1.crypto_base_spec(k) == c0.crypto_base_spec(k)
            &&& forall|k: PacketKind| #[trigger] c1.live(k) == c0.live(k)
            &&& c1.peer_tp_known_spec() == c0.peer_tp_known_spec()
            &&& c1.rx_measure() <= c0.rx_measure()
            &&& c0.stream_backlog() ==> c1.rx_measure() < c0.rx_measure()
            &&& c0.crypto_td_total() == 0 && c0.td_pending() ==> c1.rx_measure() < c0.rx_measure()
        }),
{
}

/// `pump_crypto_b`'s fed test: unread bytes at a level TLS reads (`crypto_pending_spec`) mean one of the three
/// branches fed. A separate lemma: the branch merge and the discarded levels' facts in one query are seed-brittle.
proof fn lemma_pump_pending_fed(c0: Connection, lvl: nat, was: bool, ui: u64, uh: u64, u1: u64, fed: bool)
    requires
        c0.wf(),
        was == c0.live(PacketKind::OneRtt),
        ui == c0.crypto_contiguous_spec(PacketKind::Initial) - c0.crypto_base_spec(PacketKind::Initial),
        uh == c0.crypto_contiguous_spec(PacketKind::Handshake) - c0.crypto_base_spec(PacketKind::Handshake),
        u1 == c0.crypto_contiguous_spec(PacketKind::OneRtt) - c0.crypto_base_spec(PacketKind::OneRtt),
        fed == if was {
            u1 > 0
        } else {
            (lvl == 0 && ui > 0) || (lvl <= 1 && uh > 0)
        },
    ensures
        (lvl == 0 && c0.crypto_contiguous_spec(PacketKind::Initial) > c0.crypto_base_spec(PacketKind::Initial)
            || lvl <= 1 && c0.crypto_contiguous_spec(PacketKind::Handshake) > c0.crypto_base_spec(PacketKind::Handshake)
            || c0.crypto_contiguous_spec(PacketKind::OneRtt) > c0.crypto_base_spec(PacketKind::OneRtt)) ==> fed,
{
    Connection::lemma_dead_drained(c0);
    Connection::lemma_held_facts(c0);
    assert(was ==> crypto_drained(c0, PacketKind::Initial) && crypto_drained(c0, PacketKind::Handshake));
    assert(!was ==> crypto_drained(c0, PacketKind::OneRtt));
}

} // verus!
