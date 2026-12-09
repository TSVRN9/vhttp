use vstd::prelude::*;

use super::*;

verus! {

impl<'a> QuicServer<'a> {
    /// The connection for the client Initial `d`, with TLS run on its CRYPTO data.
    #[verifier::spinoff_prover]
    pub fn accept(
        cfg: &'a ServerConfig,
        d: &[u8],
        path: PathId,
        now: u64,
        r: &Rand,
        local_tp: &TransportParams,
        app: &mut Vec<AppEvent>,
    ) -> (res: (Option<QuicServer<'a>>, Ghost<nat>))
        requires
            cfg.wf(),
        ensures
            Self::accept_ensures(old(app)@, final(app)@, d@, res),
    {
        let ghost mut work: nat = 0;
        let dcid = match initial_dcid(d) {
            Some(x) => x,
            None => return (None, Ghost(work)),
        };
        if dcid.len() > MAX_CID_LEN {
            return (None, Ghost(work));
        }
        let keys = [Some(initial_keys(dcid.as_slice())), None, None];
        // `accept_datagram` checks that the accepting packet's DCID is `dcid`: the connection's
        // odcid is the DCID these keys come from (Task 2).
        let (c, Ghost(cp)) = accept_datagram(d, path, now, &r.conn, local_tp, &keys);
        proof {
            work = work + cp;
        }
        let c = match c {
            Some(c) => c,
            None => return (None, Ghost(work)),
        };
        let ghost cs = c;
        let mut s = QuicServer::assemble(cfg, c, keys);
        // `accept_datagram` admits only a datagram within a UDP payload, so within `MAX_FEED`.
        let Ghost(cost) = s.accept_run(now, r, d.len(), app);
        proof {
            work = work + cost;
        }
        (Some(s), Ghost(work))
    }

    /// The server around the accepted connection `c`, TLS at its start (split from `accept` for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn assemble(cfg: &'a ServerConfig, c: Connection, keys: [Option<KeyPair>; 3]) -> (s: QuicServer<'a>)
        requires
            cfg.wf(),
            c.wf(),
            c.settled(),
            !c.peer_tp_known_spec(),
            c.phase_spec() is Open && c.live(PacketKind::Initial) ==> c.crypto_base_spec(PacketKind::Initial) == 0,
            c.phase_spec() is Open && c.live(PacketKind::Handshake) ==> c.crypto_base_spec(PacketKind::Handshake) == 0,
        ensures
            s.core_ok(),
            s.conn_spec() == c,
    {
        reveal(wf_stash);
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_log);
        reveal(wf_hs);
        reveal(wf_h3);
        let mut tp: Vec<u8> = Vec::new();
        serialize_server_params(c.local_params(), &mut tp);
        let ghost cs = c;
        QuicServer {
            h3: H3Server::new(c),
            hs: ServerHandshake::new(cfg, tp),
            keys,
            level: Level::Initial,
            init_end: 0,
            fed_i: 0,
            fed_h: 0,
            init_rx: Ghost(cs),
            stash: None,
            log: Ghost(Seq::empty()),
        }
    }

    /// `accept` once the server is built: TLS's first step on at most `max` bytes per level, which is all the
    /// accepting datagram added, then `accept_settle` (split from `accept` for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn accept_run(&mut self, now: u64, r: &Rand, max: usize, app: &mut Vec<AppEvent>) -> (cost: Ghost<nat>)
        requires
            old(self).core_ok(),
            max <= MAX_FEED,
            held_ok_plus(old(self).conn_spec(), max as nat),
            loads_ok(old(self).conn_spec()),
        ensures
            final(self).wf(),
            final(self).one_rtt_forgotten(),
            app_grew(old(app)@, final(app)@),
            crypto_held_ok(final(self).conn_spec()),
            // The CRYPTO reads and the completing call's retires (`tls_step`), then a close's retires.
            cost@ <= 2 * (19 * max + 5609) + 5 * c_retire(),
    {
        self.sync_keys();
        let Ghost(c1) = self.tls_step(now, r, max);
        let Ghost(c2) = self.accept_settle(app);
        let ghost mut work: nat = 0;
        proof {
            work = work + c1 + c2;
        }
        Ghost(work)
    }

    /// `accept` after TLS's first step: HTTP/3, then a closed connection's unread CRYPTO bytes
    /// dropped and the key slots synced (split from `accept` so that a missing step fails a named
    /// ensures here, not the rlimit there).
    #[verifier::spinoff_prover]
    pub(super) fn accept_settle(&mut self, app: &mut Vec<AppEvent>) -> (cost: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).conn_spec().phase_spec() is Open ==> crypto_held_ok(old(self).conn_spec()),
            loads_ok(old(self).conn_spec()),
        ensures
            final(self).wf(),
            final(self).one_rtt_forgotten(),
            app_grew(old(app)@, final(app)@),
            crypto_held_ok(final(self).conn_spec()),
            // A close's retires (`drop_if_closed`). Excluded: `h3.pump` (9b4).
            cost@ <= 3 * c_retire(),
    {
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        let ghost c0 = self.h3.conn_spec();
        self.h3.pump(app);
        proof {
            Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c0);
            self.h3.lemma_conn_wf();
            if self.h3.conn_spec().phase_spec() is Open {
                lemma_held_ok_kept(self.h3.conn_spec(), c0);
            }
            assert(loads_ok(self.h3.conn_spec())) by {
                assert forall|k: PacketKind| #[trigger] self.h3.conn_spec().crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD by {
                    assert(c0.crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD);
                }
            }
        }
        let Ghost(c) = self.drop_if_closed();
        self.forget_failed();
        self.sync_keys();
        Ghost(c)
    }
}


// ---- The budget forms (FD-7 lane quictls, L-PQ, T17-template): twins of the accept path above.
impl<'a> QuicServer<'a> {
    pub(super) fn accept_settle_b(&mut self, app: &mut Vec<AppEvent>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).conn_spec().phase_spec() is Open ==> crypto_held_ok(old(self).conn_spec()),
            loads_ok(old(self).conn_spec()),
            old(bud).n() >= 3 * c_retire(),
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            final(self).wf(),
            final(self).one_rtt_forgotten(),
            app_grew(old(app)@, final(app)@),
            crypto_held_ok(final(self).conn_spec()),
            // A close's retires (`drop_if_closed`). Excluded: `h3.pump` (9b4).
            old(bud).n() - final(bud).n() <= 3 * c_retire(),
    {
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        let ghost c0 = self.h3.conn_spec();
        self.h3.pump(app);
        proof {
            Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c0);
            self.h3.lemma_conn_wf();
            if self.h3.conn_spec().phase_spec() is Open {
                lemma_held_ok_kept(self.h3.conn_spec(), c0);
            }
            assert(loads_ok(self.h3.conn_spec())) by {
                assert forall|k: PacketKind| #[trigger] self.h3.conn_spec().crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD by {
                    assert(c0.crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD);
                }
            }
        }
        self.drop_if_closed_b(Tracked(bud));
        self.forget_failed();
        self.sync_keys();
    }

    pub(super) fn accept_run_b(&mut self, now: u64, r: &Rand, max: usize, app: &mut Vec<AppEvent>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).core_ok(),
            max <= MAX_FEED,
            held_ok_plus(old(self).conn_spec(), max as nat),
            loads_ok(old(self).conn_spec()),
            old(bud).n() >= 2 * (19 * max + 5609) + 3 * c_retire() + 2 * c_disc_b(),
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            final(self).wf(),
            final(self).one_rtt_forgotten(),
            app_grew(old(app)@, final(app)@),
            crypto_held_ok(final(self).conn_spec()),
            // The CRYPTO reads and the completing call's retires (`tls_step`), then a close's retires.
            old(bud).n() - final(bud).n() <= 2 * (19 * max + 5609) + 3 * c_retire() + 2 * c_disc_b(),
    {
        self.sync_keys();
        self.tls_step_b(now, r, max, Tracked(bud));
        self.accept_settle_b(app, Tracked(bud));
    }

    pub fn accept_b(
        cfg: &'a ServerConfig,
        d: &[u8],
        path: PathId,
        now: u64,
        r: &Rand,
        local_tp: &TransportParams,
        app: &mut Vec<AppEvent>,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (res: Option<QuicServer<'a>>)
        requires
            cfg.wf(),
            old(bud).n() >= x_initial_keys(MAX_CID_LEN as nat) + x_open_datagram(d@.len()) + c_pipe(d.len() as nat) + 2 + quic::api::cost::x_rec_new() + 2 * (19 * d.len() + 5609) + 3 * c_retire() + 2 * c_disc_b(),
        ensures
            res matches Some(s) ==> s.conn_spec().budgeted(),
            Self::accept_ensures_b(old(app)@, final(app)@, d@, res),
            // The Initial keys (`initial_keys_b`) and the datagram's opening (AEAD-COST), the pipeline half
            // (`accept_datagram_b`, `c_pipe(d)`, the connection's two send queues and its recovery), then TLS's
            // first step on the datagram's CRYPTO bytes (`accept_run_b`). Excluded: the rest of the connection's
            // construction (`Connection::accept`'s tables, the cost sweep's sites, 9b4), TLS's own step (D14, 9b5),
            // `h3.pump` (9b4).
            old(bud).n() - final(bud).n() <= x_initial_keys(MAX_CID_LEN as nat) + x_open_datagram(d@.len()) + c_pipe(d.len() as nat) + 2 + quic::api::cost::x_rec_new() + 2 * (19 * d.len() + 5609) + 3 * c_retire() + 2 * c_disc_b(),
    {
        let dcid = match initial_dcid(d) {
            Some(x) => x,
            None => return None,
        };
        if dcid.len() > MAX_CID_LEN {
            return None;
        }
        let keys = [Some(initial_keys_b(dcid.as_slice(), Tracked(bud))), None, None];
        // `accept_datagram` checks that the accepting packet's DCID is `dcid`: the connection's
        // odcid is the DCID these keys come from (Task 2).
        let c = accept_datagram_b(d, path, now, &r.conn, local_tp, &keys, Tracked(bud));
        let c = match c {
            Some(c) => c,
            None => return None,
        };
        let ghost cs = c;
        let mut s = QuicServer::assemble(cfg, c, keys);
        // `accept_datagram` admits only a datagram within a UDP payload, so within `MAX_FEED`.
        s.accept_run_b(now, r, d.len(), app, Tracked(bud));
        Some(s)
    }
}

} // verus!
