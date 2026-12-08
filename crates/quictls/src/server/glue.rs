use vstd::prelude::*;

use super::*;

verus! {

broadcast use quic::conn::lemma_rs_kept_measure;

impl<'a> QuicServer<'a> {
    // `crypto_read` gives each `on_crypto` at most `max` of the buffered CRYPTO bytes, and
    // `theorem_reader_bound` keeps each TLS reader under `4 + MAX_HS_BODY`.
    /// The CRYPTO data of this datagram to TLS, at most `max` bytes per level, and TLS's events back. Before
    /// completion it feeds Initial and Handshake from TLS's level up; after, only OneRtt (1-RTT CRYPTO arrives only
    /// once complete: a 1-RTT packet is opened only then, RFC 9001 §5.7).
    #[verifier::spinoff_prover]
    pub(super) fn tls_step(&mut self, now: u64, r: &Rand, max: usize) -> (cost: Ghost<nat>)
        requires
            old(self).wf(),
            max <= MAX_FEED,
            held_ok_plus(old(self).conn_spec(), max as nat),
            loads_ok(old(self).conn_spec()),
        ensures
            final(self).wf(),
            final(self).conn_spec().out_log() == old(self).conn_spec().out_log(),
            fed_kept(final(self).conn_spec(), old(self).conn_spec()),
            loads_ok(final(self).conn_spec()),
            // No 1-RTT key survives a handshake that failed before completion (RFC 8446 §6).
            final(self).hs@.phase is Failed && !(old(self).hs@.phase is Failed) && !old(self).conn_spec().live(PacketKind::OneRtt) ==> final(self).keys_spec()[2] is None,
            // After completion the 1-RTT keys stay, so a CONNECTION_CLOSE for a TLS failure goes
            // out under them (Initial and Handshake are discarded by then).
            old(self).conn_spec().live(PacketKind::OneRtt) ==> final(self).keys_spec()[2] == old(self).keys_spec()[2],
            // §4.1.3: Initial data past what TLS had when it left Initial.
            !(old(self).level_spec() is Initial) && old(self).conn_spec().crypto_end_spec(PacketKind::Initial)
                > old(self).init_end && old(self).conn_spec().phase_spec() is Open ==> !(final(self).conn_spec().phase_spec() is Open),
            // D6's induction: what the datagram added is read, or the level is drained (levels not live are
            // drained by `Connection::wf`), so every level is back within `MAX_CRYPTO_BUFFER`.
            final(self).conn_spec().phase_spec() is Open ==> crypto_held_ok(final(self).conn_spec()),
            // The CRYPTO reads, at most two levels each linear in `max`, and the retires of the call that completes
            // (`feed`). Excluded: TLS's own step (D14, 9b5).
            cost@ <= 2 * (19 * max + 5609) + c_done(final(self).conn_spec(), old(self).conn_spec()),
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
    {
        reveal(wf_init);
        reveal(wf_h3);
        let ghost mut work: nat = 0;
        let ghost c0 = self.h3.conn_spec();
        proof {
            self.h3.lemma_conn_wf();
            Connection::lemma_dead_drained(c0);
            Connection::lemma_held_facts(c0);
        }
        let was = self.h3.conn().handshake_complete();
        if !self.superseded(now) {
            self.sync_keys();
            return Ghost(work);
        }
        if was {
            // Initial and Handshake are discarded (`lemma_dead_drained`); OneRtt is read here.
            let (ok, Ghost(w), _) = self.feed(Level::OneRtt, now, r, was, max);
            proof {
                work = work + w;
            }
            if !ok {
                self.sync_keys();
                return Ghost(work);
            }
            proof {
                let c = self.h3.conn_spec();
                self.h3.lemma_conn_wf();
                Connection::lemma_dead_drained(c);
                Connection::lemma_held_facts(c);
                if c.phase_spec() is Open {
                    assert(crypto_drained(c, PacketKind::Initial));
                    assert(crypto_drained(c, PacketKind::Handshake));
                }
            }
        } else {
            // OneRtt is not live yet, so drained (`lemma_dead_drained`).
            let ghost l0 = self.level;
            proof {
                assert(crypto_drained(c0, PacketKind::OneRtt));
            }
            if rank(self.level) == 0 {
                let (ok, Ghost(w), _) = self.feed(Level::Initial, now, r, was, max);
                proof {
                    work = work + w;
                }
                if !ok {
                    self.sync_keys();
                    return Ghost(work);
                }
            }
            let ghost c1 = self.h3.conn_spec();
            proof {
                // TLS past Initial: `superseded` found nothing unread there.
                if c1.phase_spec() is Open && !(l0 is Initial) {
                    assert(crypto_drained(c1, PacketKind::Initial));
                }
            }
            if rank(self.level) <= 1 {
                let (ok, Ghost(w), _) = self.feed(Level::Handshake, now, r, was, max);
                proof {
                    work = work + w;
                }
                if !ok {
                    self.sync_keys();
                    return Ghost(work);
                }
            }
            proof {
                let c = self.h3.conn_spec();
                self.h3.lemma_conn_wf();
                Connection::lemma_dead_drained(c);
                Connection::lemma_held_facts(c);
            }
        }
        self.sync_keys();
        Ghost(work)
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
    //# *  If the packet is from a previously installed encryption level, it
    //# MUST NOT contain data that extends past the end of previously
    //# received data in that flow.
    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
    //# Implementations MUST treat any
    //# violations of this requirement as a connection error of type
    //# PROTOCOL_VIOLATION.
    // Initial is the only level TLS leaves with its space still live: Handshake is discarded in
    // the call that leaves it, and its stream reset. Checked before `on_crypto`, which would say
    // 0x10a. Nothing at Initial is left to read: `core_ok` has `init_end <= crypto_base`.
    /// Step 1: once TLS has left Initial, Initial CRYPTO data past `init_end` closes with
    /// PROTOCOL_VIOLATION; a retransmission of old bytes does not.
    #[verifier::spinoff_prover]
    pub(super) fn superseded(&mut self, now: u64) -> (cont: bool)
        requires
            old(self).wf(),
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            final(self).conn_spec().rec_measure_spec() <= old(self).conn_spec().rec_measure_spec(),
            final(self).wf(),
            final(self).conn_spec().out_log() == old(self).conn_spec().out_log(),
            final(self).hs == old(self).hs,
            final(self).keys@[2] == old(self).keys@[2],
            final(self).level == old(self).level,
            !(old(self).level is Initial) && old(self).conn_spec().crypto_end_spec(PacketKind::Initial)
                > old(self).init_end && old(self).conn_spec().phase_spec() is Open ==> !cont && !(final(self).conn_spec().phase_spec() is Open),
            !cont ==> !(final(self).conn_spec().phase_spec() is Open),
            cont ==> final(self).h3 == old(self).h3,
            fed_kept(final(self).conn_spec(), old(self).conn_spec()),
            cont && !(old(self).level is Initial) ==> crypto_drained(final(self).conn_spec(), PacketKind::Initial),
            // Acceptance: a stop only for Initial data past the end of what was received before the
            // key change, with PROTOCOL_VIOLATION.
            !cont ==> !(old(self).level is Initial) && old(self).conn_spec().crypto_end_spec(PacketKind::Initial)
                > old(self).init_end,
            !cont && old(self).conn_spec().phase_spec() is Open ==> {
                &&& superseded_allowed_err(*old(self))
                &&& final(self).conn_spec().phase_spec() is Closing
                &&& final(self).conn_spec().close_spec() == Some((false, PROTOCOL_VIOLATION, Seq::<u8>::empty()))
            },
            // Rule 1b: every such datagram closes so.
            old(self).conn_spec().phase_spec() is Open && superseded_allowed_err(*old(self)) ==> !cont
                && final(self).conn_spec().phase_spec() is Closing && final(self).conn_spec().close_spec()
                == Some((false, PROTOCOL_VIOLATION, Seq::<u8>::empty())),
    {
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        if matches!(self.level, Level::Initial) {
            return true;
        }
        let e = self.h3.conn().crypto_end(PacketKind::Initial);
        let ghost c0 = self.h3.conn_spec();
        if e > self.init_end {
            proof {
                assert(c0.crypto_received(PacketKind::Initial, (e - 1) as nat));
            }
            shut(self.h3.conn_mut(), PROTOCOL_VIOLATION, now);
            proof {
                Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c0);
            }
            self.sync_keys();
            return false;
        }
        self.sync_keys();
        true
    }

    /// Step 2 for one level: at most `max` of its in-order CRYPTO bytes to TLS (D6: read lazily, into an exact
    /// buffer), then the events. False when the connection is to stop here (an error, or a close).
    #[verifier::spinoff_prover]
    pub(super) fn feed(&mut self, l: Level, now: u64, r: &Rand, was: bool, max: usize) -> (res: (bool, Ghost<nat>, Ghost<(QuicServer<'a>, Seq<u8>)>))
        requires
            old(self).wf(),
            level_rank(l) >= level_rank(old(self).level),
            was ==> l is OneRtt,
            max <= MAX_FEED,
        ensures
            final(self).wf(),
            final(self).conn_spec().out_log() == old(self).conn_spec().out_log(),
            res.0 && !(old(self).hs@.phase is Failed) ==> !(final(self).hs@.phase is Failed),
            final(self).hs@.phase is Failed && !(old(self).hs@.phase is Failed) && !was
                ==> final(self).keys@[2] is None,
            was ==> final(self).keys@[2] == old(self).keys@[2],
            !res.0 ==> !(final(self).conn_spec().phase_spec() is Open),
            fed_kept(final(self).conn_spec(), old(self).conn_spec()),
            // A level whose unread bytes fit `max` is drained; else `max` of them went.
            final(self).conn_spec().phase_spec() is Open && old(self).conn_spec().crypto_contiguous_spec(level_kind(l))
                <= old(self).conn_spec().crypto_base_spec(level_kind(l)) + max
                ==> crypto_drained(final(self).conn_spec(), level_kind(l)),
            old(self).conn_spec().phase_spec() is Open ==> final(self).conn_spec().crypto_backlog() + crypto_read_len(
                old(self).conn_spec(),
                level_kind(l),
                max as u64,
            ) <= old(self).conn_spec().crypto_backlog(),
            // D6's induction step: a level holding at most `max` more than `crypto_held_ok` allows is back within it.
            final(self).conn_spec().phase_spec() is Open && old(self).conn_spec().crypto_held(level_kind(l))
                <= MAX_CRYPTO_BUFFER + max ==> final(self).conn_spec().crypto_held(level_kind(l)) <= MAX_CRYPTO_BUFFER,
            res.0 && old(self).conn_spec().phase_spec() is Open ==> final(self).conn_spec().phase_spec() is Open,
            // Acceptance (P7 at `feed`): a stop only for a refusal `feed_allowed_err` names, on the witness: the server
            // after the read and the bytes read. That they are the level's next CRYPTO bytes is the transcript relation
            // (QT-7, the interface's named gap).
            !res.0 && old(self).conn_spec().phase_spec() is Open ==> final(self).conn_spec().phase_spec() is Closing
                && (final(self).conn_spec().close_spec() matches Some((false, code, why)) && why == Seq::<u8>::empty()
                && feed_allowed_err(res.2@.0, final(self).hs, old(self).hs.cfg_view(), old(self).hs.tp_view(), l, res.2@.1, r.tls@, code)),
            // The witness: TLS's state and level as `feed` found them, its connection as `feed` found it but for the
            // read (`read_same`), at most `max` bytes, counted at their level.
            res.2@.0.hs == old(self).hs && res.2@.0.level == old(self).level && res.2@.1.len() <= max,
            res.2@.0.conn_spec().phase_spec() == old(self).conn_spec().phase_spec(),
            res.2@.0.conn_spec().read_same(old(self).conn_spec()),
            tls_fed(res.2@.0, l) == tls_fed(*old(self), l) + (if l is OneRtt { 0 } else { res.2@.1.len() }),
            // The read and its buffer (`feed_read`), and the retires of the call that completes (`feed_tls`).
            // Excluded: TLS's own step (D14, 9b5), and the buffer's free (cat-C15-semantic-cost, 9b4).
            res.1@ <= 18 * max + 5608 + max + 1 + c_done(final(self).conn_spec(), old(self).conn_spec()),
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
    {
        let (b, Ghost(w)) = self.feed_read(l, max);
        let ghost sr = *self;
        if b.len() == 0 {
            return (true, Ghost(w), Ghost((sr, b@)));
        }
        let ghost c1 = self.h3.conn_spec();
        let (cont, Ghost(wt)) = self.feed_tls(l, &b, now, r, was);
        proof {
            assert(fed_kept(self.h3.conn_spec(), c1));
        }
        (cont, Ghost(w + wt), Ghost((sr, b@)))
    }

    /// `feed`'s read half: at most `max` of the level's in-order CRYPTO bytes, into an exact buffer, and the fed
    /// counts and keys after it (split from `feed` for the rlimit, Task 15 fix round).
    #[verifier::spinoff_prover]
    pub(super) fn feed_read(&mut self, l: Level, max: usize) -> (res: (CapVec<u8>, Ghost<nat>))
        requires
            old(self).wf(),
            level_rank(l) >= level_rank(old(self).level),
            max <= MAX_FEED,
        ensures
            final(self).conn_spec().phase_spec() == old(self).conn_spec().phase_spec(),
            final(self).conn_spec().read_same(old(self).conn_spec()),
            // The bytes read are counted at their level (`feed`'s acceptance witness).
            tls_fed(*final(self), l) == tls_fed(*old(self), l) + (if l is OneRtt { 0 } else { res.0@.len() }),
            final(self).wf(),
            final(self).hs == old(self).hs,
            final(self).level == old(self).level,
            final(self).keys@[2] == old(self).keys@[2],
            final(self).conn_spec().out_log() == old(self).conn_spec().out_log(),
            fed_kept(final(self).conn_spec(), old(self).conn_spec()),
            res.0.wf(),
            res.0@.len() <= max,
            res.0@.len() > 0 ==> final(self).conn_spec().phase_spec() is Open,
            final(self).conn_spec().phase_spec() is Open && old(self).conn_spec().crypto_contiguous_spec(level_kind(l))
                <= old(self).conn_spec().crypto_base_spec(level_kind(l)) + max
                ==> crypto_drained(final(self).conn_spec(), level_kind(l)),
            old(self).conn_spec().phase_spec() is Open ==> final(self).conn_spec().crypto_backlog() + crypto_read_len(
                old(self).conn_spec(),
                level_kind(l),
                max as u64,
            ) <= old(self).conn_spec().crypto_backlog(),
            final(self).conn_spec().phase_spec() is Open && old(self).conn_spec().crypto_held(level_kind(l))
                <= MAX_CRYPTO_BUFFER + max ==> final(self).conn_spec().crypto_held(level_kind(l)) <= MAX_CRYPTO_BUFFER,
            // The read's cost, linear in `max` (`Connection::crypto_read`), and the buffer: its allocation and its
            // `n <= max` zero-filled bytes (`CapVec::new(n)` is `vec![0; n]`, ruling R8; `1 + n`, as `receive`'s
            // stash). Excluded: the buffer's free (cat-C15-semantic-cost, 9b4).
            res.1@ <= 18 * max + 5608 + max + 1,
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
    {
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        let lk = kind(l);
        let u = self.h3.conn().crypto_unread(lk);
        let m = max as u64;
        let n = if m < u {
            m
        } else {
            u
        };
        let mut b: CapVec<u8> = CapVec::new(n as usize);
        let ghost c0 = self.h3.conn_spec();
        proof {
            self.h3.lemma_conn_wf();
            Connection::lemma_dead_drained(c0);
            Connection::lemma_held_facts(c0);
        }
        let Ghost(w) = self.h3.conn_mut().crypto_read(lk, m, &mut b);
        proof {
            let c1 = self.h3.conn_spec();
            self.h3.lemma_conn_wf();
            Connection::lemma_held_facts(c1);
        }
        // Bounds the count: what TLS has been handed is the stream up to the read offset.
        let _ = self.h3.conn().crypto_end(lk);
        proof {
            Connection::lemma_crypto_kept_but_elim(self.h3.conn_spec(), c0, Some(level_kind(l)));
        }
        proof {
            if b@.len() > 0 {
                assert(c0.phase_spec() is Open);
                if !c0.live(level_kind(l)) {
                    assert(crypto_drained(c0, level_kind(l)));
                }
            }
        }
        if b.len() > 0 {
            match l {
                Level::Initial => self.fed_i = self.fed_i + b.len() as u64,
                Level::Handshake => self.fed_h = self.fed_h + b.len() as u64,
                Level::OneRtt => {},
            }
        }
        self.sync_keys();
        // The read, and the buffer: its allocation and its `n` zero-filled bytes (ruling R8).
        (b, Ghost(w + 1 + n as nat))
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.8
    //# A TLS alert is converted into a QUIC connection error.  The
    //# AlertDescription value is added to 0x0100 to produce a QUIC error
    //# code from the range reserved for CRYPTO_ERROR; see Section 20.1 of
    //# [QUIC-TRANSPORT].
    /// `feed`'s TLS half: the bytes `feed` read go to TLS, logged, then its events (split from `feed` for the
    /// rlimit). False when the connection is to stop here.
    #[verifier::spinoff_prover]
    pub(super) fn feed_tls(&mut self, l: Level, b: &CapVec<u8>, now: u64, r: &Rand, was: bool) -> (res: (bool, Ghost<nat>))
        requires
            b.wf(),
            old(self).wf(),
            level_rank(l) >= level_rank(old(self).level),
            was ==> l is OneRtt,
            0 < b@.len() <= MAX_FEED,
            old(self).conn_spec().phase_spec() is Open,
        ensures
            final(self).wf(),
            final(self).conn_spec().out_log() == old(self).conn_spec().out_log(),
            res.0 && !(old(self).hs@.phase is Failed) ==> !(final(self).hs@.phase is Failed),
            final(self).hs@.phase is Failed && !(old(self).hs@.phase is Failed) && !was
                ==> final(self).keys@[2] is None,
            was ==> final(self).keys@[2] == old(self).keys@[2],
            !res.0 ==> !(final(self).conn_spec().phase_spec() is Open),
            fed_kept(final(self).conn_spec(), old(self).conn_spec()),
            res.0 ==> final(self).conn_spec().phase_spec() is Open,
            // Acceptance (P7): a stop only for a TLS alert `allowed_tls_err` allows, closed with
            // `report_code` of it, or for a refusal of its events' application (`feed_allowed_err`).
            !res.0 && old(self).conn_spec().phase_spec() is Open ==> final(self).conn_spec().phase_spec() is Closing
                && (final(self).conn_spec().close_spec() matches Some((false, code, why)) && why == Seq::<u8>::empty()
                && feed_allowed_err(*old(self), final(self).hs, old(self).hs.cfg_view(), old(self).hs.tp_view(), l, b@, r.tls@, code)),
            // Rule 6: every TLS failure closes so (RFC 9001 §4.8, RFC 8446 §6.2).
            spec_on_crypto(old(self).hs.cfg_view(), old(self).hs.tp_view(), old(self).hs@, l, b@, r.tls@).1 matches Err(e)
                ==> !res.0 && final(self).conn_spec().phase_spec() is Closing && final(self).conn_spec().close_spec() == Some(
                (false, report_code(e), Seq::<u8>::empty()),
            ),
            // The retires of the call that completes (`apply`).
            res.1@ <= c_done(final(self).conn_spec(), old(self).conn_spec()),
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
    {
        hide(spec_on_crypto);
        reveal(wf_h3);
        reveal(wf_hs);
        reveal(wf_log);
        reveal(wf_init);
        reveal(wf_fed);
        reveal(wf_phase);
        reveal(wf_stash);
        proof {
            self.lemma_push(TlsCall::Fed { level: l, current: self.level });
        }
        self.log = Ghost(self.log@.push(TlsCall::Fed { level: l, current: self.level }));
        let ghost h0 = self.hs@;
        let ghost cfg = self.hs.cfg_view();
        let ghost tp = self.hs.tp_view();
        proof {
            lemma_fed(cfg, tp, h0, l, b@, r.tls@);
        }
        // TLS's step consumes exactly the bytes `crypto_read` handed over, which `fed` counts.
        let ghost step = spec_on_crypto(cfg, tp, h0, l, b@, r.tls@);
        let (tr, ev) = self.hs.on_crypto_cv(l, b.as_slice(), &r.tls);
        match tr {
            Err(code) => {
                proof {
                    assert(step.1 is Err ==> self.hs@ == step.0);
                }
                //= https://www.rfc-editor.org/rfc/rfc8446#section-6
                //# Servers and
                //# clients MUST forget the secret values and keys established in failed
                //# connections, with the exception of the PSKs associated with session
                //# tickets, which SHOULD be discarded if possible.
                // TLS dropped its secrets (4b); the glue holds no traffic secret, only packet keys.
                // The 1-RTT keys go unless the handshake had completed, when the CONNECTION_CLOSE
                // needs them; Initial and Handshake keys stay until their space is discarded, for
                // the same reason (TRUSTED: secret lifetime). No PSK exists.
                if !was {
                    self.keys[2] = None;
                }
                let ghost c1 = self.h3.conn_spec();
                report(self.h3.conn_mut(), code, now);
                proof {
                    Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c1);
                }
                self.sync_keys();
                (false, Ghost(0))
            },
            Ok(()) => {
                proof {
                    assert(self.hs@ == step.0);
                }
                let ghost m = *self;
                let (ok, Ghost(c)) = self.apply(ev, now, r);
                proof {
                    lemma_apply_allowed_err_same(m, QuicServer { hs: self.hs, ..*old(self) }, evs_view(ev@));
                }
                (ok, Ghost(c))
            },
        }
    }

    /// TLS's events, in order. False when the connection is to stop here.
    #[verifier::spinoff_prover]
    pub(super) fn apply(&mut self, ev: CapVec<TlsEvent>, now: u64, r: &Rand) -> (res: (bool, Ghost<nat>))
        requires
            old(self).wf(),
            ev.wf(),
            forall|i: int| 0 <= i < evs_view(ev@).len() ==> !spec_send_level(#[trigger] evs_view(ev@)[i], Level::OneRtt),
            // `theorem_event_discipline`: one `PeerParams` at most, from a call that left the
            // ClientHello phases, so none were known before it (`core_ok`).
            forall|i: int| 0 <= i < evs_view(ev@).len() && #[trigger] evs_view(ev@)[i] is PeerParams
                ==> !old(self).conn_spec().peer_tp_known_spec() && old(self).hs@.phase is WaitFinished,
            forall|i: int, j: int|
                0 <= i < evs_view(ev@).len() && 0 <= j < evs_view(ev@).len() && #[trigger] evs_view(ev@)[i] is PeerParams
                    && #[trigger] evs_view(ev@)[j] is PeerParams ==> i == j,
            // `feed` hands TLS bytes only from an open connection.
            old(self).conn_spec().phase_spec() is Open,
        ensures
            final(self).wf(),
            final(self).conn_spec().out_log() == old(self).conn_spec().out_log(),
            final(self).hs == old(self).hs,
            !res.0 ==> !(final(self).conn_spec().phase_spec() is Open),
            fed_kept(final(self).conn_spec(), old(self).conn_spec()),
            res.0 ==> final(self).conn_spec().phase_spec() is Open,
            // Acceptance (the 9c lift): a stop only for a refusal `apply_allowed_err` names, with its code.
            !res.0 && old(self).conn_spec().phase_spec() is Open ==> final(self).conn_spec().phase_spec() is Closing
                && (final(self).conn_spec().close_spec() matches Some((false, code, why)) && why == Seq::<u8>::empty()
                && apply_allowed_err(*old(self), evs_view(ev@), code)),
            // The retires of the call that completes (`on_complete`).
            res.1@ <= c_done(final(self).conn_spec(), old(self).conn_spec()),
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
    {
        reveal(wf_fed);
        reveal(wf_h3);
        reveal(wf_init);
        let ghost mut work: nat = 0;
        if !self.key_changes(&ev, now) {
            self.sync_keys();
            return (false, Ghost(work));
        }
        proof {
            // The Initial offset is what TLS was handed (live), or the end (discarded).
            self.h3.lemma_conn_wf();
            Connection::lemma_dead_drained(self.conn_spec());
        }
        let mut i: usize = 0;
        while i < ev.len()
            invariant
                self.conn_spec().budgeted() == old(self).conn_spec().budgeted(),
                self.wf(),
                ev.wf(),
                self.conn_spec().out_log() == old(self).conn_spec().out_log(),
                self.hs == old(self).hs,
                forall|j: int| 0 <= j < evs_view(ev@).len() ==> !spec_send_level(#[trigger] evs_view(ev@)[j], Level::OneRtt),
                // `key_changes` saw nothing unread at Initial, and nothing is read or received here.
                (spec_key_events(evs_view(ev@)).0 || spec_key_events(evs_view(ev@)).1) && self.level is Initial
                    ==> self.conn_spec().crypto_end_spec(
                    PacketKind::Initial,
                ) <= self.conn_spec().crypto_base_spec(PacketKind::Initial) && self.conn_spec().crypto_end_spec(
                    PacketKind::Initial,
                ) <= self.fed_i,
                fed_kept(self.conn_spec(), old(self).conn_spec()),
                work <= c_done(self.conn_spec(), old(self).conn_spec()),
                i <= evs_view(ev@).len(),
                forall|j: int| i <= j < evs_view(ev@).len() && #[trigger] evs_view(ev@)[j] is PeerParams
                    ==> !self.conn_spec().peer_tp_known_spec() && self.hs@.phase is WaitFinished,
                forall|j: int, k: int|
                    0 <= j < evs_view(ev@).len() && 0 <= k < evs_view(ev@).len() && #[trigger] evs_view(ev@)[j] is PeerParams
                        && #[trigger] evs_view(ev@)[k] is PeerParams ==> j == k,
                // What the acceptance reads, as at entry until a `PeerParams` is applied or the connection completes (QT-2).
                self.conn_spec().phase_spec() is Open,
                !self.conn_spec().live(PacketKind::OneRtt) && (forall|j: int| 0 <= j < i ==> !(#[trigger] evs_view(ev@)[j] is PeerParams)) ==> {
                    &&& self.conn_spec().client_scid_spec() == old(self).conn_spec().client_scid_spec()
                    &&& self.conn_spec().peer_tp_known_spec() == old(self).conn_spec().peer_tp_known_spec()
                    &&& self.conn_spec().streams_known_spec() == old(self).conn_spec().streams_known_spec()
                },
                !self.conn_spec().live(PacketKind::OneRtt) && (exists|j: int| 0 <= j < i && #[trigger] evs_view(ev@)[j] is PeerParams)
                    ==> self.conn_spec().peer_tp_known_spec() && self.conn_spec().streams_known_spec(),
            decreases ev@.len() - i,
        {
            let ghost c0 = self.conn_spec();
            let ghost dv = evs_view(ev@);
            let ok = match ev.index(i) {
                TlsEvent::PeerParams(b) => {
                    proof {
                        assert(dv[i as int] == ev@[i as int].deep_view());
                        assert(dv[i as int] is PeerParams);
                    }
                    proof {
                        reveal(wf_h3);
                        reveal(wf_init);
                        self.h3.lemma_conn_wf();
                        Connection::lemma_complete_known(c0);
                        // A completed open connection has the parameters `on_params` requires absent.
                        assert(!c0.live(PacketKind::OneRtt));
                        assert forall|j: int| 0 <= j < i implies !(#[trigger] dv[j] is PeerParams) by {
                            if dv[j] is PeerParams {
                                assert(dv[i as int] is PeerParams);
                            }
                        }
                    }
                    let ok = self.on_params(b, now);
                    proof {
                        Connection::lemma_crypto_kept_base_elim(self.conn_spec(), c0);
                        assert forall|j: int| i < j < dv.len() implies !(#[trigger] dv[j] is PeerParams) by {
                            if dv[j] is PeerParams {
                                assert(dv[i as int] is PeerParams);
                            }
                        }
                        lemma_pp_at(dv, i as int);
                        if !ok {
                            // `on_params`'s refusal, on the connection the batch arrived to: the batch kept its client SCID.
                            assert(tp_allowed_err(c0, b@) == tp_allowed_err(old(self).conn_spec(), b@));
                            assert(dv[i as int] is PeerParams && tp_allowed_err(old(self).conn_spec(), dv[i as int]->PeerParams_0));
                        }
                    }
                    ok
                },
                TlsEvent::Send { level, data } => {
                    assert(evs_view(ev@)[i as int] == ev@[i as int].deep_view());
                    self.on_send(*level, data);
                    proof {
                        Connection::lemma_crypto_kept_elim(self.conn_spec(), c0);
                        lemma_pp_prefix(dv, i as int);
                    }
                    true
                },
                TlsEvent::Secrets { level, client, server } => {
                    proof {
                        assert(evs_view(ev@)[i as int] == ev@[i as int].deep_view());
                        if *level is Handshake {
                            assert(spec_secrets_level(evs_view(ev@)[i as int], Level::Handshake));
                        }
                    }
                    self.on_secrets(*level, client, server);
                    proof {
                        lemma_pp_prefix(dv, i as int);
                    }
                    true
                },
                TlsEvent::Complete => {
                    proof {
                        assert(evs_view(ev@)[i as int] == ev@[i as int].deep_view());
                        assert(evs_view(ev@)[i as int] is Complete);
                    }
                    let (ok, Ghost(c)) = self.on_complete(now, r);
                    proof {
                        work = work + c;
                    }
                    proof {
                        reveal(wf_init);
                        lemma_pp_prefix(dv, i as int);
                        if !ok {
                            // Not complete (`complete_allowed_err`); then no `PeerParams` preceded (it would have left the
                            // parameters known), and the connection the batch arrived to lacked them too, and was not
                            // complete (`fed_kept`).
                            assert(!c0.live(PacketKind::OneRtt));
                            if exists|j: int| 0 <= j < i && #[trigger] dv[j] is PeerParams {
                                assert(c0.peer_tp_known_spec() && c0.streams_known_spec());
                            }
                            assert(forall|j: int| 0 <= j < i ==> !(#[trigger] dv[j] is PeerParams));
                            assert(complete_allowed_err(old(self).conn_spec()));
                            assert(dv[i as int] is Complete && (forall|j: int| 0 <= j < i ==> !(#[trigger] dv[j] is PeerParams))
                                && complete_allowed_err(old(self).conn_spec()));
                        }
                    }
                    ok
                },
            };
            if !ok {
                self.sync_keys();
                return (false, Ghost(work));
            }
            i += 1;
        }
        self.sync_keys();
        (true, Ghost(work))
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
    //# When TLS
    //# provides keys for a higher encryption level, if there is data from
    //# a previous encryption level that TLS has not consumed, this MUST
    //# be treated as a connection error of type PROTOCOL_VIOLATION.
    //= https://www.rfc-editor.org/rfc/rfc8446#section-5.1
    //# -  Handshake messages MUST NOT span key changes.
    //= https://www.rfc-editor.org/rfc/rfc8446#section-5.1
    //# Implementations
    //# MUST verify that all messages immediately preceding a key change
    //# align with a record boundary; if not, then they MUST terminate the
    //# connection with an "unexpected_message" alert.
    // QUIC has no records: bytes left at the lower level when its keys change are the misaligned
    // message, and RFC 9001 §4.1.3 makes the error PROTOCOL_VIOLATION.
    //= https://www.rfc-editor.org/rfc/rfc8446#section-5.1
    //# Because the
    //# ClientHello, EndOfEarlyData, ServerHello, Finished, and KeyUpdate
    //# messages can immediately precede a key change, implementations
    //# MUST send these messages in alignment with a record boundary.
    // Each `Send` carries whole messages of one level, so ours always end at a key change.
    /// The bytes of level `l` (space `k`) TLS has not consumed: in its reader, and still in QUIC's
    /// reassembly buffer out of order.
    pub(super) open spec fn unread(&self, l: Level, k: PacketKind) -> nat {
        let c = self.h3.conn_spec();
        spec_reader(self.hs@, l).len() + if c.crypto_end_spec(k) > tls_fed(*self, l) {
            (c.crypto_end_spec(k) - tls_fed(*self, l)) as nat
        } else {
            0
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn unconsumed(&self, l: Level, k: PacketKind) -> (r: bool)
        requires
            self.core_ok(),
            !(l is OneRtt),
        ensures
            r == (self.unread(l, k) > 0),
            r == tls_unconsumed(*self, l, k),
    {
        reveal(wf_hs);
        reveal(wf_h3);
        let e = self.h3.conn().crypto_end(k);
        let f = match l {
            Level::Initial => self.fed_i,
            _ => self.fed_h,
        };
        proof {
            if e > f {
                assert(self.h3.conn_spec().crypto_received(k, (e - 1) as nat));
            }
        }
        self.hs.pending(l) || e > f
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
    //# When TLS
    //# provides keys for a higher encryption level, if there is data from
    //# a previous encryption level that TLS has not consumed, this MUST
    //# be treated as a connection error of type PROTOCOL_VIOLATION.
    /// The pre-checks: none of `ev` is applied if TLS moves past a level with bytes unread there.
    #[verifier::spinoff_prover]
    pub(super) fn key_changes(&mut self, ev: &CapVec<TlsEvent>, now: u64) -> (ok: bool)
        requires
            old(self).wf(),
            ev.wf(),
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            final(self).conn_spec().rec_measure_spec() <= old(self).conn_spec().rec_measure_spec(),
            final(self).level == old(self).level,
            final(self).fed_i == old(self).fed_i,
            final(self).wf(),
            final(self).conn_spec().out_log() == old(self).conn_spec().out_log(),
            final(self).hs == old(self).hs,
            ok ==> final(self).h3 == old(self).h3,
            ok && (spec_key_events(evs_view(ev@)).0 || spec_key_events(evs_view(ev@)).1) ==> old(self).unread(
                Level::Initial,
                PacketKind::Initial,
            ) == 0,
            !ok ==> !(final(self).conn_spec().phase_spec() is Open),
            fed_kept(final(self).conn_spec(), old(self).conn_spec()),
            // Acceptance: keys for a higher level (Handshake at `Secrets { Handshake }`, 1-RTT at
            // `Complete`) with a lower level's data not consumed, and PROTOCOL_VIOLATION.
            !ok && old(self).conn_spec().phase_spec() is Open ==> {
                &&& key_changes_allowed_err(*old(self), evs_view(ev@))
                &&& final(self).conn_spec().phase_spec() is Closing
                &&& final(self).conn_spec().close_spec() == Some((false, PROTOCOL_VIOLATION, Seq::<u8>::empty()))
            },
            // Rule 1b: every such batch closes so.
            old(self).conn_spec().phase_spec() is Open && key_changes_allowed_err(*old(self), evs_view(ev@)) ==> !ok
                && final(self).conn_spec().phase_spec() is Closing && final(self).conn_spec().close_spec() == Some(
                (false, PROTOCOL_VIOLATION, Seq::<u8>::empty()),
            ),
    {
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        let (to_hs, done) = key_events(ev);
        let ghost c0 = self.h3.conn_spec();
        // `Complete` gives 1-RTT keys, above Initial too: TLS leaves Initial there if the batch has
        // no `Secrets { Handshake }`.
        if (to_hs || done) && self.unconsumed(Level::Initial, PacketKind::Initial) {
            shut(self.h3.conn_mut(), PROTOCOL_VIOLATION, now);
            proof {
                Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c0);
            }
            self.sync_keys();
            return false;
        }
        if done && self.unconsumed(Level::Handshake, PacketKind::Handshake) {
            shut(self.h3.conn_mut(), PROTOCOL_VIOLATION, now);
            proof {
                Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c0);
            }
            self.sync_keys();
            return false;
        }
        if to_hs || done {
            let ghost c = TlsCall::KeyChange { lower: Level::Initial, unread: self.unread(Level::Initial, PacketKind::Initial) };
            proof {
                self.lemma_push(c);
            }
            self.log = Ghost(self.log@.push(c));
        }
        if done {
            let ghost c = TlsCall::KeyChange { lower: Level::Handshake, unread: self.unread(Level::Handshake, PacketKind::Handshake) };
            proof {
                self.lemma_push(c);
            }
            self.log = Ghost(self.log@.push(c));
        }
        self.sync_keys();
        true
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-7.4
    //# An endpoint MUST treat receipt of a transport parameter with an
    //# invalid value as a connection error of type
    //# TRANSPORT_PARAMETER_ERROR.
    //= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
    //# An endpoint MUST treat the absence of the
    //# initial_source_connection_id transport parameter from either endpoint
    //# or the absence of the original_destination_connection_id transport
    //# parameter from the server as a connection error of type
    //# TRANSPORT_PARAMETER_ERROR.
    /// `PeerParams`: the client's transport parameters. No keys are installed on a connection
    /// they closed.
    #[verifier::spinoff_prover]
    pub(super) fn on_params(&mut self, b: &Vec<u8>, now: u64) -> (ok: bool)
        requires
            old(self).wf(),
            // The first delivery (`apply`, from `theorem_event_discipline`).
            !old(self).conn_spec().peer_tp_known_spec(),
            old(self).hs@.phase is WaitFinished,
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            final(self).conn_spec().rec_measure_spec() <= old(self).conn_spec().rec_measure_spec(),
            final(self).fed_i == old(self).fed_i,
            final(self).wf(),
            final(self).conn_spec().out_log() == old(self).conn_spec().out_log(),
            final(self).hs == old(self).hs,
            final(self).level == old(self).level,
            ok ==> final(self).conn_spec().crypto_end_spec(PacketKind::Initial) == old(self).conn_spec().crypto_end_spec(PacketKind::Initial),
            final(self).conn_spec().crypto_kept_base(old(self).conn_spec()),
            !ok ==> !(final(self).conn_spec().phase_spec() is Open),
            // Accepted parameters are known, with their stream table (`apply`'s acceptance, QT-2).
            ok && old(self).conn_spec().phase_spec() is Open ==> final(self).conn_spec().phase_spec() is Open
                && final(self).conn_spec().peer_tp_known_spec() && final(self).conn_spec().streams_known_spec(),
            fed_kept(final(self).conn_spec(), old(self).conn_spec()),
            // Acceptance: a stop only for parameters RFC 9000 lets a server refuse, with
            // TRANSPORT_PARAMETER_ERROR.
            !ok && old(self).conn_spec().phase_spec() is Open ==> {
                &&& tp_allowed_err(old(self).conn_spec(), b@)
                &&& final(self).conn_spec().phase_spec() is Closing
                &&& final(self).conn_spec().close_spec() == Some((false, TRANSPORT_PARAMETER_ERROR, Seq::<u8>::empty()))
            },
            // Rule 1b: refusable parameters close so.
            old(self).conn_spec().phase_spec() is Open && (allowed_tp_err(b@) || tp_allowed_err(old(self).conn_spec(), b@)) ==> !ok
                && final(self).conn_spec().phase_spec() is Closing && final(self).conn_spec().close_spec() == Some(
                (false, TRANSPORT_PARAMETER_ERROR, Seq::<u8>::empty()),
            ),
    {
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        let ghost c0 = self.h3.conn_spec();
        // The §17.2 bound `tp_allowed_err` carries.
        let _ = self.h3.conn().client_scid_len();
        proof {
            lemma_tp_err_allowed(b@);
        }
        match parse_transport_params(b.as_slice(), true) {
            Err(_) => {
                shut(self.h3.conn_mut(), TRANSPORT_PARAMETER_ERROR, now);
                proof {
                    Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c0);
                    Connection::lemma_crypto_kept_to_base(self.h3.conn_spec(), c0);
                }
                self.sync_keys();
                false
            },
            Ok(t) => {
                proof {
                    theorem_peer_tp_wf(b@);
                }
                self.h3.conn_mut().on_peer_params(&t, now);
                proof {
                    Connection::lemma_crypto_kept_base_elim(self.h3.conn_spec(), c0);
                }
                if !matches!(self.h3.conn().phase(), Phase::Open) {
                    self.sync_keys();
                    return false;
                }
                self.sync_keys();
                true
            },
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-4
    //# If QUIC needs to retransmit that data, it MUST use
    //# the same keys even if TLS has already updated to newer keys.
    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.9
    //# If packets from a lower encryption level contain
    //# CRYPTO frames, frames that retransmit that data MUST be sent at the
    //# same encryption level.
    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.9
    //# Though an endpoint might retain older keys, new data MUST be sent at
    //# the highest currently available encryption level.
    // Each level's bytes go to that level's CRYPTO stream, which 3d sends and retransmits only in
    // that level's space, under that space's key slot. `theorem_event_discipline` orders every
    // `Send { Handshake }` after `Secrets { Handshake }`, and TLS sends Initial only before it
    // has Handshake keys: new data is at the highest level there is.
    /// `Send`: TLS's bytes for `l` to that level's CRYPTO stream.
    #[verifier::spinoff_prover]
    pub(super) fn on_send(&mut self, l: Level, data: &Vec<u8>)
        requires
            old(self).wf(),
            !(l is OneRtt),
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            final(self).conn_spec().rec_measure_spec() <= old(self).conn_spec().rec_measure_spec(),
            final(self).fed_i == old(self).fed_i,
            final(self).wf(),
            final(self).conn_spec().out_log() == old(self).conn_spec().out_log(),
            final(self).hs == old(self).hs,
            final(self).level == old(self).level,
            final(self).conn_spec().crypto_end_spec(PacketKind::Initial) == old(self).conn_spec().crypto_end_spec(PacketKind::Initial),
            final(self).conn_spec().crypto_kept(old(self).conn_spec()),
            fed_kept(final(self).conn_spec(), old(self).conn_spec()),
            // What `apply`'s acceptance reads stays (QT-2).
            final(self).conn_spec().client_scid_spec() == old(self).conn_spec().client_scid_spec(),
            final(self).conn_spec().peer_tp_known_spec() == old(self).conn_spec().peer_tp_known_spec(),
            final(self).conn_spec().streams_known_spec() == old(self).conn_spec().streams_known_spec(),
            final(self).conn_spec().phase_spec() == old(self).conn_spec().phase_spec(),
    {
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        let ghost c0 = self.h3.conn_spec();
        self.h3.conn_mut().crypto_write(kind(l), data.as_slice());
        proof {
            Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c0);
            Connection::lemma_hs_known_same(self.h3.conn_spec(), c0);
        }
        self.sync_keys();
    }

    /// TLS leaves Initial: `init_end` and `init_rx` record what the connection has received there.
    #[verifier::spinoff_prover]
    pub(super) fn leave_initial(&mut self)
        requires
            old(self).h3.wf(),
            old(self).h3.conn_spec().crypto_end_spec(PacketKind::Initial) <= old(self).h3.conn_spec().crypto_base_spec(
                PacketKind::Initial,
            ),
            old(self).h3.conn_spec().crypto_end_spec(PacketKind::Initial) == old(self).fed_i,
        ensures
            *final(self) == (QuicServer { init_end: final(self).init_end, init_rx: final(self).init_rx, ..*old(self) }),
            final(self).init_end == old(self).fed_i,
            final(self).init_rx@ == old(self).h3.conn_spec(),
            final(self).init_end == old(self).h3.conn_spec().crypto_end_spec(PacketKind::Initial),
            final(self).init_end <= old(self).h3.conn_spec().crypto_base_spec(PacketKind::Initial),
            forall|p: nat| #[trigger] final(self).init_rx@.crypto_received(PacketKind::Initial, p) ==> p < final(self).init_end,
            final(self).init_end > 0 ==> final(self).init_rx@.crypto_received(PacketKind::Initial, (final(self).init_end - 1) as nat),
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
    {
        reveal(wf_stash);
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_log);
        reveal(wf_hs);
        reveal(wf_h3);
        self.init_end = initial_end(self.h3.conn());
        self.init_rx = Ghost(self.h3.conn_spec());
    }

    /// `Secrets`: the packet keys of level `l`; at Handshake, TLS now receives there.
    #[verifier::spinoff_prover]
    pub(super) fn on_secrets(&mut self, l: Level, client: &[u8; 32], server: &[u8; 32])
        requires
            old(self).wf(),
            l is Handshake && old(self).level is Initial ==> old(self).conn_spec().crypto_end_spec(PacketKind::Initial)
                <= old(self).conn_spec().crypto_base_spec(PacketKind::Initial) && old(self).conn_spec().crypto_end_spec(
                PacketKind::Initial,
            ) <= old(self).fed_i,
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            final(self).conn_spec().rec_measure_spec() <= old(self).conn_spec().rec_measure_spec(),
            final(self).fed_i == old(self).fed_i,
            final(self).wf(),
            final(self).conn_spec().out_log() == old(self).conn_spec().out_log(),
            final(self).hs == old(self).hs,
            final(self).h3 == old(self).h3,
            !(l is Handshake) ==> final(self).level == old(self).level,
            l is Handshake ==> final(self).level is Handshake,
    {
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        let kp = KeyPair { rx: packet_keys(client), tx: packet_keys(server) };
        match l {
            Level::Initial => self.keys[0] = Some(kp),
            Level::Handshake => {
                if matches!(self.level, Level::Initial) {
                    // Everything TLS had at Initial (`key_changes` saw nothing unread there).
                    self.leave_initial();
                }
                self.keys[1] = Some(kp);
                self.level = Level::Handshake;
            },
            Level::OneRtt => self.keys[2] = Some(kp),
        }
        self.sync_keys();
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-20.1
    //# INTERNAL_ERROR (0x01):  The endpoint encountered an internal error
    //# and cannot continue with the connection.
    /// `Complete`: the handshake's end (`h3`, the only ALPN TLS negotiates). No more is applied to
    /// a connection it closed.
    #[verifier::spinoff_prover]
    pub(super) fn on_complete(&mut self, now: u64, r: &Rand) -> (res: (bool, Ghost<nat>))
        requires
            old(self).wf(),
            old(self).level is Initial ==> old(self).conn_spec().crypto_end_spec(PacketKind::Initial)
                <= old(self).conn_spec().crypto_base_spec(PacketKind::Initial) && old(self).conn_spec().crypto_end_spec(
                PacketKind::Initial,
            ) <= old(self).fed_i,
        ensures
            final(self).fed_i == old(self).fed_i,
            final(self).wf(),
            final(self).conn_spec().out_log() == old(self).conn_spec().out_log(),
            final(self).hs == old(self).hs,
            res.0 ==> final(self).level is OneRtt,
            !res.0 ==> final(self).level == old(self).level,
            !res.0 ==> !(final(self).conn_spec().phase_spec() is Open),
            fed_kept(final(self).conn_spec(), old(self).conn_spec()),
            final(self).conn_spec().peer_tp_known_spec() ==> old(self).conn_spec().peer_tp_known_spec(),
            res.0 ==> final(self).conn_spec().phase_spec() is Open,
            // Acceptance (P5): a stop only for a completion without the client's transport parameters, with
            // INTERNAL_ERROR (`quic::conn::complete_close_ok`; ALPN `h3` here).
            !res.0 && old(self).conn_spec().phase_spec() is Open ==> {
                &&& complete_allowed_err(old(self).conn_spec())
                &&& final(self).conn_spec().phase_spec() is Closing
                &&& final(self).conn_spec().close_spec() == Some((false, INTERNAL_ERROR, Seq::<u8>::empty()))
            },
            // Initial's and Handshake's retires, in the call that completes.
            res.1@ <= c_done(final(self).conn_spec(), old(self).conn_spec()),
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
    {
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        // `h3` (tls's `H3_ALPN`, the only ALPN TLS negotiates; a const assert in mod.rs pins the two equal).
        let h3: [u8; 2] = [0x68, 0x33];
        let alpn: &[u8] = &h3;
        // `on_handshake_complete` sets HANDSHAKE_DONE owed in the call that completes, so the next
        // `transmit` sends it (`rustls_quic_handshake` sees it in the next datagram).
        //= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.2
        //# The server MUST send a
        //# HANDSHAKE_DONE frame as soon as the handshake is complete.
        let ghost c0 = self.h3.conn_spec();
        assert(alpn@ =~= seq![0x68u8, 0x33u8]);
        let Ghost(c) = self.h3.conn_mut().on_handshake_complete(alpn, now, &r.complete);
        proof {
            Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c0);
        }
        if !matches!(self.h3.conn().phase(), Phase::Open) {
            self.sync_keys();
            return (false, Ghost(c));
        }
        if matches!(self.level, Level::Initial) {
            // TLS leaves Initial here (no `Secrets { Handshake }` before it): as `on_secrets` does.
            self.leave_initial();
        }
        // Only a completed connection: `core_ok` ties OneRtt to completion.
        self.level = Level::OneRtt;
        self.sync_keys();
        (true, Ghost(c))
    }
}


// ---- The budget forms (FD-7 lane quictls, L-PQ, T17-template): twins of the TLS glue above, on conn's `_b` twins.
// TLS's own step (D14) stays budget-less: `on_send`'s `crypto_write` is the TLS fill's (Task 24).
impl<'a> QuicServer<'a> {
    pub(super) fn feed_read_b(&mut self, l: Level, max: usize, Tracked(bud): Tracked<&mut Budget>) -> (res: CapVec<u8>)
        requires
            old(self).wf(),
            level_rank(l) >= level_rank(old(self).level),
            max <= MAX_FEED,
            old(bud).n() >= 18 * max + 5608 + max + 1,
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            final(self).conn_spec().rec_measure_spec() <= old(self).conn_spec().rec_measure_spec(),
            final(self).conn_spec().phase_spec() == old(self).conn_spec().phase_spec(),
            final(self).conn_spec().read_same(old(self).conn_spec()),
            // The bytes read are counted at their level (`feed`'s acceptance witness).
            tls_fed(*final(self), l) == tls_fed(*old(self), l) + (if l is OneRtt { 0 } else { res@.len() }),
            final(self).wf(),
            final(self).hs == old(self).hs,
            final(self).level == old(self).level,
            final(self).keys@[2] == old(self).keys@[2],
            final(self).conn_spec().out_log() == old(self).conn_spec().out_log(),
            fed_kept(final(self).conn_spec(), old(self).conn_spec()),
            res.wf(),
            res@.len() <= max,
            res@.len() > 0 ==> final(self).conn_spec().phase_spec() is Open,
            final(self).conn_spec().phase_spec() is Open && old(self).conn_spec().crypto_contiguous_spec(level_kind(l))
                <= old(self).conn_spec().crypto_base_spec(level_kind(l)) + max
                ==> crypto_drained(final(self).conn_spec(), level_kind(l)),
            old(self).conn_spec().phase_spec() is Open ==> final(self).conn_spec().crypto_backlog() + crypto_read_len(
                old(self).conn_spec(),
                level_kind(l),
                max as u64,
            ) <= old(self).conn_spec().crypto_backlog(),
            final(self).conn_spec().phase_spec() is Open && old(self).conn_spec().crypto_held(level_kind(l))
                <= MAX_CRYPTO_BUFFER + max ==> final(self).conn_spec().crypto_held(level_kind(l)) <= MAX_CRYPTO_BUFFER,
            // The read's cost, linear in `max` (`Connection::crypto_read`), and the buffer: its allocation and its
            // `n <= max` zero-filled bytes (`CapVec::new(n)` is `vec![0; n]`, ruling R8; `1 + n`, as `receive`'s
            // stash). Excluded: the buffer's free (cat-C15-semantic-cost, 9b4).
            old(bud).n() - final(bud).n() <= 18 * max + 5608 + max + 1,
    {
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        let lk = kind(l);
        let u = self.h3.conn().crypto_unread(lk);
        let m = max as u64;
        let n = if m < u {
            m
        } else {
            u
        };
        // The buffer: its allocation and its `n` zero-filled bytes (ruling R8).
        tick(Tracked(bud), 1 + n);
        let mut b: CapVec<u8> = CapVec::new(n as usize);
        let ghost c0 = self.h3.conn_spec();
        proof {
            self.h3.lemma_conn_wf();
            Connection::lemma_dead_drained(c0);
            Connection::lemma_held_facts(c0);
        }
        self.h3.conn_mut().crypto_read_b(lk, m, &mut b, Tracked(bud));
        proof {
            let c1 = self.h3.conn_spec();
            self.h3.lemma_conn_wf();
            Connection::lemma_held_facts(c1);
        }
        // Bounds the count: what TLS has been handed is the stream up to the read offset.
        let _ = self.h3.conn().crypto_end(lk);
        proof {
            Connection::lemma_crypto_kept_but_elim(self.h3.conn_spec(), c0, Some(level_kind(l)));
        }
        proof {
            if b@.len() > 0 {
                assert(c0.phase_spec() is Open);
                if !c0.live(level_kind(l)) {
                    assert(crypto_drained(c0, level_kind(l)));
                }
            }
        }
        if b.len() > 0 {
            match l {
                Level::Initial => self.fed_i = self.fed_i + b.len() as u64,
                Level::Handshake => self.fed_h = self.fed_h + b.len() as u64,
                Level::OneRtt => {},
            }
        }
        self.sync_keys();
        b
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.8
    //# A TLS alert is converted into a QUIC connection error.  The
    //# AlertDescription value is added to 0x0100 to produce a QUIC error
    //# code from the range reserved for CRYPTO_ERROR; see Section 20.1 of
    //# [QUIC-TRANSPORT].
    pub(super) fn feed_tls_b(&mut self, l: Level, b: &CapVec<u8>, now: u64, r: &Rand, was: bool, Tracked(bud): Tracked<&mut Budget>) -> (res: bool)
        requires
            b.wf(),
            old(self).wf(),
            level_rank(l) >= level_rank(old(self).level),
            was ==> l is OneRtt,
            0 < b@.len() <= MAX_FEED,
            old(self).conn_spec().phase_spec() is Open,
            old(bud).n() >= c_done_pre_b(old(self).conn_spec()),
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            final(self).conn_spec().rec_measure_spec() <= old(self).conn_spec().rec_measure_spec(),
            final(self).wf(),
            final(self).conn_spec().out_log() == old(self).conn_spec().out_log(),
            res && !(old(self).hs@.phase is Failed) ==> !(final(self).hs@.phase is Failed),
            final(self).hs@.phase is Failed && !(old(self).hs@.phase is Failed) && !was
                ==> final(self).keys@[2] is None,
            was ==> final(self).keys@[2] == old(self).keys@[2],
            !res ==> !(final(self).conn_spec().phase_spec() is Open),
            fed_kept(final(self).conn_spec(), old(self).conn_spec()),
            res ==> final(self).conn_spec().phase_spec() is Open,
            // Acceptance (P7): a stop only for a TLS alert `allowed_tls_err` allows, closed with
            // `report_code` of it, or for a refusal of its events' application (`feed_allowed_err`).
            !res && old(self).conn_spec().phase_spec() is Open ==> final(self).conn_spec().phase_spec() is Closing
                && (final(self).conn_spec().close_spec() matches Some((false, code, why)) && why == Seq::<u8>::empty()
                && feed_allowed_err(*old(self), final(self).hs, old(self).hs.cfg_view(), old(self).hs.tp_view(), l, b@, r.tls@, code)),
            // Rule 6: every TLS failure closes so (RFC 9001 §4.8, RFC 8446 §6.2).
            spec_on_crypto(old(self).hs.cfg_view(), old(self).hs.tp_view(), old(self).hs@, l, b@, r.tls@).1 matches Err(e)
                ==> !res && final(self).conn_spec().phase_spec() is Closing && final(self).conn_spec().close_spec() == Some(
                (false, report_code(e), Seq::<u8>::empty()),
            ),
            // The retires of the call that completes (`apply`).
            old(bud).n() - final(bud).n() <= c_done_b(final(self).conn_spec(), old(self).conn_spec()),
    {
        hide(spec_on_crypto);
        reveal(wf_h3);
        reveal(wf_hs);
        reveal(wf_log);
        reveal(wf_init);
        reveal(wf_fed);
        reveal(wf_phase);
        reveal(wf_stash);
        proof {
            self.lemma_push(TlsCall::Fed { level: l, current: self.level });
        }
        self.log = Ghost(self.log@.push(TlsCall::Fed { level: l, current: self.level }));
        let ghost h0 = self.hs@;
        let ghost cfg = self.hs.cfg_view();
        let ghost tp = self.hs.tp_view();
        proof {
            lemma_fed(cfg, tp, h0, l, b@, r.tls@);
        }
        // TLS's step consumes exactly the bytes `crypto_read` handed over, which `fed` counts.
        let ghost step = spec_on_crypto(cfg, tp, h0, l, b@, r.tls@);
        let (tr, ev) = self.hs.on_crypto_cv(l, b.as_slice(), &r.tls);
        match tr {
            Err(code) => {
                proof {
                    assert(step.1 is Err ==> self.hs@ == step.0);
                }
                //= https://www.rfc-editor.org/rfc/rfc8446#section-6
                //# Servers and
                //# clients MUST forget the secret values and keys established in failed
                //# connections, with the exception of the PSKs associated with session
                //# tickets, which SHOULD be discarded if possible.
                // TLS dropped its secrets (4b); the glue holds no traffic secret, only packet keys.
                // The 1-RTT keys go unless the handshake had completed, when the CONNECTION_CLOSE
                // needs them; Initial and Handshake keys stay until their space is discarded, for
                // the same reason (TRUSTED: secret lifetime). No PSK exists.
                if !was {
                    self.keys[2] = None;
                }
                let ghost c1 = self.h3.conn_spec();
                report(self.h3.conn_mut(), code, now);
                proof {
                    Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c1);
                }
                self.sync_keys();
                false
            },
            Ok(()) => {
                proof {
                    assert(self.hs@ == step.0);
                }
                let ghost m = *self;
                let ok = self.apply_b(ev, now, r, Tracked(bud));
                proof {
                    lemma_apply_allowed_err_same(m, QuicServer { hs: self.hs, ..*old(self) }, evs_view(ev@));
                }
                ok
            },
        }
    }

    pub(super) fn apply_b(&mut self, ev: CapVec<TlsEvent>, now: u64, r: &Rand, Tracked(bud): Tracked<&mut Budget>) -> (res: bool)
        requires
            old(self).wf(),
            ev.wf(),
            forall|i: int| 0 <= i < evs_view(ev@).len() ==> !spec_send_level(#[trigger] evs_view(ev@)[i], Level::OneRtt),
            // `theorem_event_discipline`: one `PeerParams` at most, from a call that left the
            // ClientHello phases, so none were known before it (`core_ok`).
            forall|i: int| 0 <= i < evs_view(ev@).len() && #[trigger] evs_view(ev@)[i] is PeerParams
                ==> !old(self).conn_spec().peer_tp_known_spec() && old(self).hs@.phase is WaitFinished,
            forall|i: int, j: int|
                0 <= i < evs_view(ev@).len() && 0 <= j < evs_view(ev@).len() && #[trigger] evs_view(ev@)[i] is PeerParams
                    && #[trigger] evs_view(ev@)[j] is PeerParams ==> i == j,
            // `feed` hands TLS bytes only from an open connection.
            old(self).conn_spec().phase_spec() is Open,
            old(bud).n() >= c_done_pre_b(old(self).conn_spec()),
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            final(self).conn_spec().rec_measure_spec() <= old(self).conn_spec().rec_measure_spec(),
            final(self).wf(),
            final(self).conn_spec().out_log() == old(self).conn_spec().out_log(),
            final(self).hs == old(self).hs,
            !res ==> !(final(self).conn_spec().phase_spec() is Open),
            fed_kept(final(self).conn_spec(), old(self).conn_spec()),
            res ==> final(self).conn_spec().phase_spec() is Open,
            // Acceptance (the 9c lift): a stop only for a refusal `apply_allowed_err` names, with its code.
            !res && old(self).conn_spec().phase_spec() is Open ==> final(self).conn_spec().phase_spec() is Closing
                && (final(self).conn_spec().close_spec() matches Some((false, code, why)) && why == Seq::<u8>::empty()
                && apply_allowed_err(*old(self), evs_view(ev@), code)),
            // The retires of the call that completes (`on_complete`).
            old(bud).n() - final(bud).n() <= c_done_b(final(self).conn_spec(), old(self).conn_spec()),
    {
        reveal(wf_fed);
        reveal(wf_h3);
        reveal(wf_init);
        let ghost b0 = bud.n();
        if !self.key_changes(&ev, now) {
            self.sync_keys();
            return false;
        }
        proof {
            // The Initial offset is what TLS was handed (live), or the end (discarded).
            self.h3.lemma_conn_wf();
            Connection::lemma_dead_drained(self.conn_spec());
        }
        let mut i: usize = 0;
        while i < ev.len()
            invariant
                self.conn_spec().budgeted() == old(self).conn_spec().budgeted(),
                self.conn_spec().rec_measure_spec() <= old(self).conn_spec().rec_measure_spec(),
                self.wf(),
                ev.wf(),
                self.conn_spec().out_log() == old(self).conn_spec().out_log(),
                self.hs == old(self).hs,
                forall|j: int| 0 <= j < evs_view(ev@).len() ==> !spec_send_level(#[trigger] evs_view(ev@)[j], Level::OneRtt),
                // `key_changes` saw nothing unread at Initial, and nothing is read or received here.
                (spec_key_events(evs_view(ev@)).0 || spec_key_events(evs_view(ev@)).1) && self.level is Initial
                    ==> self.conn_spec().crypto_end_spec(
                    PacketKind::Initial,
                ) <= self.conn_spec().crypto_base_spec(PacketKind::Initial) && self.conn_spec().crypto_end_spec(
                    PacketKind::Initial,
                ) <= self.fed_i,
                fed_kept(self.conn_spec(), old(self).conn_spec()),
                b0 == old(bud).n(),
                b0 >= c_done_pre_b(old(self).conn_spec()),
                b0 - bud.n() <= c_done_b(self.conn_spec(), old(self).conn_spec()),
                i <= evs_view(ev@).len(),
                forall|j: int| i <= j < evs_view(ev@).len() && #[trigger] evs_view(ev@)[j] is PeerParams
                    ==> !self.conn_spec().peer_tp_known_spec() && self.hs@.phase is WaitFinished,
                forall|j: int, k: int|
                    0 <= j < evs_view(ev@).len() && 0 <= k < evs_view(ev@).len() && #[trigger] evs_view(ev@)[j] is PeerParams
                        && #[trigger] evs_view(ev@)[k] is PeerParams ==> j == k,
                // What the acceptance reads, as at entry until a `PeerParams` is applied or the connection completes (QT-2).
                self.conn_spec().phase_spec() is Open,
                !self.conn_spec().live(PacketKind::OneRtt) && (forall|j: int| 0 <= j < i ==> !(#[trigger] evs_view(ev@)[j] is PeerParams)) ==> {
                    &&& self.conn_spec().client_scid_spec() == old(self).conn_spec().client_scid_spec()
                    &&& self.conn_spec().peer_tp_known_spec() == old(self).conn_spec().peer_tp_known_spec()
                    &&& self.conn_spec().streams_known_spec() == old(self).conn_spec().streams_known_spec()
                },
                !self.conn_spec().live(PacketKind::OneRtt) && (exists|j: int| 0 <= j < i && #[trigger] evs_view(ev@)[j] is PeerParams)
                    ==> self.conn_spec().peer_tp_known_spec() && self.conn_spec().streams_known_spec(),
            decreases ev@.len() - i,
        {
            let ghost c0 = self.conn_spec();
            let ghost dv = evs_view(ev@);
            let ok = match ev.index(i) {
                TlsEvent::PeerParams(b) => {
                    proof {
                        assert(dv[i as int] == ev@[i as int].deep_view());
                        assert(dv[i as int] is PeerParams);
                    }
                    proof {
                        reveal(wf_h3);
                        reveal(wf_init);
                        self.h3.lemma_conn_wf();
                        Connection::lemma_complete_known(c0);
                        // A completed open connection has the parameters `on_params` requires absent.
                        assert(!c0.live(PacketKind::OneRtt));
                        assert forall|j: int| 0 <= j < i implies !(#[trigger] dv[j] is PeerParams) by {
                            if dv[j] is PeerParams {
                                assert(dv[i as int] is PeerParams);
                            }
                        }
                    }
                    let ok = self.on_params(b, now);
                    proof {
                        Connection::lemma_crypto_kept_base_elim(self.conn_spec(), c0);
                        assert forall|j: int| i < j < dv.len() implies !(#[trigger] dv[j] is PeerParams) by {
                            if dv[j] is PeerParams {
                                assert(dv[i as int] is PeerParams);
                            }
                        }
                        lemma_pp_at(dv, i as int);
                        if !ok {
                            // `on_params`'s refusal, on the connection the batch arrived to: the batch kept its client SCID.
                            assert(tp_allowed_err(c0, b@) == tp_allowed_err(old(self).conn_spec(), b@));
                            assert(dv[i as int] is PeerParams && tp_allowed_err(old(self).conn_spec(), dv[i as int]->PeerParams_0));
                        }
                    }
                    ok
                },
                TlsEvent::Send { level, data } => {
                    assert(evs_view(ev@)[i as int] == ev@[i as int].deep_view());
                    self.on_send(*level, data);
                    proof {
                        Connection::lemma_crypto_kept_elim(self.conn_spec(), c0);
                        lemma_pp_prefix(dv, i as int);
                    }
                    true
                },
                TlsEvent::Secrets { level, client, server } => {
                    proof {
                        assert(evs_view(ev@)[i as int] == ev@[i as int].deep_view());
                        if *level is Handshake {
                            assert(spec_secrets_level(evs_view(ev@)[i as int], Level::Handshake));
                        }
                    }
                    self.on_secrets(*level, client, server);
                    proof {
                        lemma_pp_prefix(dv, i as int);
                    }
                    true
                },
                TlsEvent::Complete => {
                    proof {
                        assert(evs_view(ev@)[i as int] == ev@[i as int].deep_view());
                        assert(evs_view(ev@)[i as int] is Complete);
                    }
                    let ok = self.on_complete_b(now, r, Tracked(bud));
                    proof {
                        reveal(wf_init);
                        lemma_pp_prefix(dv, i as int);
                        if !ok {
                            // Not complete (`complete_allowed_err`); then no `PeerParams` preceded (it would have left the
                            // parameters known), and the connection the batch arrived to lacked them too, and was not
                            // complete (`fed_kept`).
                            assert(!c0.live(PacketKind::OneRtt));
                            if exists|j: int| 0 <= j < i && #[trigger] dv[j] is PeerParams {
                                assert(c0.peer_tp_known_spec() && c0.streams_known_spec());
                            }
                            assert(forall|j: int| 0 <= j < i ==> !(#[trigger] dv[j] is PeerParams));
                            assert(complete_allowed_err(old(self).conn_spec()));
                            assert(dv[i as int] is Complete && (forall|j: int| 0 <= j < i ==> !(#[trigger] dv[j] is PeerParams))
                                && complete_allowed_err(old(self).conn_spec()));
                        }
                    }
                    ok
                },
            };
            if !ok {
                self.sync_keys();
                return false;
            }
            i += 1;
        }
        self.sync_keys();
        true
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-20.1
    //# INTERNAL_ERROR (0x01):  The endpoint encountered an internal error
    //# and cannot continue with the connection.
    pub(super) fn on_complete_b(&mut self, now: u64, r: &Rand, Tracked(bud): Tracked<&mut Budget>) -> (res: bool)
        requires
            old(self).wf(),
            old(self).level is Initial ==> old(self).conn_spec().crypto_end_spec(PacketKind::Initial)
                <= old(self).conn_spec().crypto_base_spec(PacketKind::Initial) && old(self).conn_spec().crypto_end_spec(
                PacketKind::Initial,
            ) <= old(self).fed_i,
            old(bud).n() >= c_done_pre_b(old(self).conn_spec()),
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            final(self).conn_spec().rec_measure_spec() <= old(self).conn_spec().rec_measure_spec(),
            final(self).fed_i == old(self).fed_i,
            final(self).wf(),
            final(self).conn_spec().out_log() == old(self).conn_spec().out_log(),
            final(self).hs == old(self).hs,
            res ==> final(self).level is OneRtt,
            !res ==> final(self).level == old(self).level,
            !res ==> !(final(self).conn_spec().phase_spec() is Open),
            fed_kept(final(self).conn_spec(), old(self).conn_spec()),
            final(self).conn_spec().peer_tp_known_spec() ==> old(self).conn_spec().peer_tp_known_spec(),
            res ==> final(self).conn_spec().phase_spec() is Open,
            // Acceptance (P5): a stop only for a completion without the client's transport parameters, with
            // INTERNAL_ERROR (`quic::conn::complete_close_ok`; ALPN `h3` here).
            !res && old(self).conn_spec().phase_spec() is Open ==> {
                &&& complete_allowed_err(old(self).conn_spec())
                &&& final(self).conn_spec().phase_spec() is Closing
                &&& final(self).conn_spec().close_spec() == Some((false, INTERNAL_ERROR, Seq::<u8>::empty()))
            },
            // Initial's and Handshake's retires, in the call that completes.
            old(bud).n() - final(bud).n() <= c_done_b(final(self).conn_spec(), old(self).conn_spec()),
    {
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        // `h3` (tls's `H3_ALPN`, the only ALPN TLS negotiates; a const assert in mod.rs pins the two equal).
        let h3: [u8; 2] = [0x68, 0x33];
        let alpn: &[u8] = &h3;
        // `on_handshake_complete` sets HANDSHAKE_DONE owed in the call that completes, so the next
        // `transmit` sends it (`rustls_quic_handshake` sees it in the next datagram).
        //= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.2
        //# The server MUST send a
        //# HANDSHAKE_DONE frame as soon as the handshake is complete.
        let ghost c0 = self.h3.conn_spec();
        assert(alpn@ =~= seq![0x68u8, 0x33u8]);
        self.h3.conn_mut().on_handshake_complete_b(alpn, now, &r.complete, Tracked(bud));
        proof {
            Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c0);
        }
        if !matches!(self.h3.conn().phase(), Phase::Open) {
            self.sync_keys();
            return false;
        }
        if matches!(self.level, Level::Initial) {
            // TLS leaves Initial here (no `Secrets { Handshake }` before it): as `on_secrets` does.
            self.leave_initial();
        }
        // Only a completed connection: `core_ok` ties OneRtt to completion.
        self.level = Level::OneRtt;
        self.sync_keys();
        true
    }

    pub(super) fn feed_b(&mut self, l: Level, now: u64, r: &Rand, was: bool, max: usize, Tracked(bud): Tracked<&mut Budget>) -> (res: (bool, Ghost<(QuicServer<'a>, Seq<u8>)>))
        requires
            old(self).wf(),
            level_rank(l) >= level_rank(old(self).level),
            was ==> l is OneRtt,
            max <= MAX_FEED,
            old(bud).n() >= 18 * max + 5608 + max + 1 + c_done_pre_b(old(self).conn_spec()),
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            final(self).conn_spec().rec_measure_spec() <= old(self).conn_spec().rec_measure_spec(),
            final(self).wf(),
            final(self).conn_spec().out_log() == old(self).conn_spec().out_log(),
            res.0 && !(old(self).hs@.phase is Failed) ==> !(final(self).hs@.phase is Failed),
            final(self).hs@.phase is Failed && !(old(self).hs@.phase is Failed) && !was
                ==> final(self).keys@[2] is None,
            was ==> final(self).keys@[2] == old(self).keys@[2],
            !res.0 ==> !(final(self).conn_spec().phase_spec() is Open),
            fed_kept(final(self).conn_spec(), old(self).conn_spec()),
            // A level whose unread bytes fit `max` is drained; else `max` of them went.
            final(self).conn_spec().phase_spec() is Open && old(self).conn_spec().crypto_contiguous_spec(level_kind(l))
                <= old(self).conn_spec().crypto_base_spec(level_kind(l)) + max
                ==> crypto_drained(final(self).conn_spec(), level_kind(l)),
            old(self).conn_spec().phase_spec() is Open ==> final(self).conn_spec().crypto_backlog() + crypto_read_len(
                old(self).conn_spec(),
                level_kind(l),
                max as u64,
            ) <= old(self).conn_spec().crypto_backlog(),
            // D6's induction step: a level holding at most `max` more than `crypto_held_ok` allows is back within it.
            final(self).conn_spec().phase_spec() is Open && old(self).conn_spec().crypto_held(level_kind(l))
                <= MAX_CRYPTO_BUFFER + max ==> final(self).conn_spec().crypto_held(level_kind(l)) <= MAX_CRYPTO_BUFFER,
            res.0 && old(self).conn_spec().phase_spec() is Open ==> final(self).conn_spec().phase_spec() is Open,
            // Acceptance (P7 at `feed`): a stop only for a refusal `feed_allowed_err` names, on the witness: the server
            // after the read and the bytes read. That they are the level's next CRYPTO bytes is the transcript relation
            // (QT-7, the interface's named gap).
            !res.0 && old(self).conn_spec().phase_spec() is Open ==> final(self).conn_spec().phase_spec() is Closing
                && (final(self).conn_spec().close_spec() matches Some((false, code, why)) && why == Seq::<u8>::empty()
                && feed_allowed_err(res.1@.0, final(self).hs, old(self).hs.cfg_view(), old(self).hs.tp_view(), l, res.1@.1, r.tls@, code)),
            // The witness: TLS's state and level as `feed` found them, its connection as `feed` found it but for the
            // read (`read_same`), at most `max` bytes, counted at their level.
            res.1@.0.hs == old(self).hs && res.1@.0.level == old(self).level && res.1@.1.len() <= max,
            res.1@.0.conn_spec().phase_spec() == old(self).conn_spec().phase_spec(),
            res.1@.0.conn_spec().read_same(old(self).conn_spec()),
            tls_fed(res.1@.0, l) == tls_fed(*old(self), l) + (if l is OneRtt { 0 } else { res.1@.1.len() }),
            // The read and its buffer (`feed_read`), and the retires of the call that completes (`feed_tls`).
            // Excluded: TLS's own step (D14, 9b5), and the buffer's free (cat-C15-semantic-cost, 9b4).
            old(bud).n() - final(bud).n() <= 18 * max + 5608 + max + 1 + c_done_b(final(self).conn_spec(), old(self).conn_spec()),
    {
        let b = self.feed_read_b(l, max, Tracked(bud));
        let ghost sr = *self;
        if b.len() == 0 {
            return (true, Ghost((sr, b@)));
        }
        let ghost c1 = self.h3.conn_spec();
        let cont = self.feed_tls_b(l, &b, now, r, was, Tracked(bud));
        proof {
            assert(fed_kept(self.h3.conn_spec(), c1));
        }
        (cont, Ghost((sr, b@)))
    }

    pub(super) fn tls_step_b(&mut self, now: u64, r: &Rand, max: usize, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            max <= MAX_FEED,
            held_ok_plus(old(self).conn_spec(), max as nat),
            loads_ok(old(self).conn_spec()),
            old(bud).n() >= 2 * (19 * max + 5609) + c_done_pre_b(old(self).conn_spec()),
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            final(self).conn_spec().rec_measure_spec() <= old(self).conn_spec().rec_measure_spec(),
            final(self).wf(),
            final(self).conn_spec().out_log() == old(self).conn_spec().out_log(),
            fed_kept(final(self).conn_spec(), old(self).conn_spec()),
            loads_ok(final(self).conn_spec()),
            // No 1-RTT key survives a handshake that failed before completion (RFC 8446 §6).
            final(self).hs@.phase is Failed && !(old(self).hs@.phase is Failed) && !old(self).conn_spec().live(PacketKind::OneRtt) ==> final(self).keys_spec()[2] is None,
            // After completion the 1-RTT keys stay, so a CONNECTION_CLOSE for a TLS failure goes
            // out under them (Initial and Handshake are discarded by then).
            old(self).conn_spec().live(PacketKind::OneRtt) ==> final(self).keys_spec()[2] == old(self).keys_spec()[2],
            // §4.1.3: Initial data past what TLS had when it left Initial.
            !(old(self).level_spec() is Initial) && old(self).conn_spec().crypto_end_spec(PacketKind::Initial)
                > old(self).init_end && old(self).conn_spec().phase_spec() is Open ==> !(final(self).conn_spec().phase_spec() is Open),
            // D6's induction: what the datagram added is read, or the level is drained (levels not live are
            // drained by `Connection::wf`), so every level is back within `MAX_CRYPTO_BUFFER`.
            final(self).conn_spec().phase_spec() is Open ==> crypto_held_ok(final(self).conn_spec()),
            // The CRYPTO reads, at most two levels each linear in `max`, and the retires of the call that completes
            // (`feed`). Excluded: TLS's own step (D14, 9b5).
            old(bud).n() - final(bud).n() <= 2 * (19 * max + 5609) + c_done_b(final(self).conn_spec(), old(self).conn_spec()),
    {
        reveal(wf_init);
        reveal(wf_h3);
        let ghost c0 = self.h3.conn_spec();
        proof {
            self.h3.lemma_conn_wf();
            Connection::lemma_dead_drained(c0);
            Connection::lemma_held_facts(c0);
        }
        let was = self.h3.conn().handshake_complete();
        if !self.superseded(now) {
            self.sync_keys();
            return;
        }
        if was {
            // Initial and Handshake are discarded (`lemma_dead_drained`); OneRtt is read here.
            let (ok, _) = self.feed_b(Level::OneRtt, now, r, was, max, Tracked(bud));
            if !ok {
                self.sync_keys();
                return;
            }
            proof {
                let c = self.h3.conn_spec();
                self.h3.lemma_conn_wf();
                Connection::lemma_dead_drained(c);
                Connection::lemma_held_facts(c);
                if c.phase_spec() is Open {
                    assert(crypto_drained(c, PacketKind::Initial));
                    assert(crypto_drained(c, PacketKind::Handshake));
                }
            }
        } else {
            // OneRtt is not live yet, so drained (`lemma_dead_drained`).
            let ghost l0 = self.level;
            proof {
                assert(crypto_drained(c0, PacketKind::OneRtt));
            }
            if rank(self.level) == 0 {
                let (ok, _) = self.feed_b(Level::Initial, now, r, was, max, Tracked(bud));
                if !ok {
                    self.sync_keys();
                    return;
                }
            }
            let ghost c1 = self.h3.conn_spec();
            proof {
                // TLS past Initial: `superseded` found nothing unread there.
                if c1.phase_spec() is Open && !(l0 is Initial) {
                    assert(crypto_drained(c1, PacketKind::Initial));
                }
            }
            if rank(self.level) <= 1 {
                let (ok, _) = self.feed_b(Level::Handshake, now, r, was, max, Tracked(bud));
                if !ok {
                    self.sync_keys();
                    return;
                }
            }
            proof {
                let c = self.h3.conn_spec();
                self.h3.lemma_conn_wf();
                Connection::lemma_dead_drained(c);
                Connection::lemma_held_facts(c);
            }
        }
        self.sync_keys();
    }
}

} // verus!
