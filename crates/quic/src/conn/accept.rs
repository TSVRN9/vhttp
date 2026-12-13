//! Accept.

use super::*;

verus! {

broadcast use crate::crx::lemma_crx_ok_closed;

impl Connection {
    /// A connection for this client's first Initial. Nothing is processed or counted: the
    /// shell next calls `on_datagram` with the whole datagram.
    pub fn accept(
        first: &PlainPacket,
        datagram_len: usize,
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        local_tp: &TransportParams,
    ) -> (r: Option<Connection>)
        requires
            plain_wf(first@),
        ensures
            Self::accept_ensures(first, datagram_len, path, now, rand, local_tp, r),
            r matches Some(c) ==> !c.budgeted(),
    {
        Self::accept_body(first, datagram_len, path, now, rand, local_tp)
    }

    #[verifier::spinoff_prover]
    pub(super) fn accept_body(
        first: &PlainPacket,
        datagram_len: usize,
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        local_tp: &TransportParams,
    ) -> (r: Option<Connection>)
        requires
            plain_wf(first@),
        ensures
            r is None <==> (!(first.kind is Initial) || datagram_len < MIN_INITIAL_DATAGRAM
                || first.dcid@.len() < 8 || first.dcid@.len() > MAX_CID_LEN || first.scid@.len()
                > MAX_CID_LEN || !local_tp_ok(local_tp@)),
            r matches Some(c) ==> c.wf() && c.out_log() == Seq::<SpecOutDatagram>::empty(),
            r matches Some(c) ==> c.settled(),
            r matches Some(c) ==> c.paths.ids() == seq![path],
            r matches Some(c) ==> c.odcid_spec() == first.dcid@,
            //= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
            //# a mismatch between values received from a peer in these transport
            //# parameters and the value sent in the corresponding Destination or
            //# Source Connection ID fields of Initial packets.
            // The value `on_peer_params` checks initial_source_connection_id against: the Source
            // Connection ID field of the client's first Initial.
            r matches Some(c) ==> c.client_scid_spec() == first.scid@,
            // No transport parameters yet: TLS delivers them later (`on_peer_params`).
            r matches Some(c) ==> !c.peer_tp_known_spec(),
            r matches Some(c) ==> c.crypto_base_spec(PacketKind::Initial) == 0 && c.crypto_base_spec(PacketKind::Handshake) == 0,
            r matches Some(c) ==> c.crypto_backlog() == 0,
            // H34F-R8: no streams yet, none closed, no stream event.
            r matches Some(c) ==> c.streams_view() is None && c.dead_view() is None && c.events_spec().len() == 0,
            r matches Some(c) ==> c.issued_g_spec() == seq![rand@.subrange(0, 8)] && c.add_mark_spec() == 0
                && c.od_add_spec() == seq![first.dcid@],
            // N11: nothing routed yet, the log fresh so far.
            r matches Some(c) ==> c.routed_g@ == Set::<Seq<u8>>::empty() && c.dirty_g@ == 0,
            r matches Some(c) ==> c.rs is None,
            r matches Some(c) ==> !c.budgeted(),
            r matches Some(c) ==> forall|k: PacketKind| (#[trigger] c.sent(k)).next_pn_spec() == 0,
    {
        proof { reveal(parts::wf_pieces); reveal(parts::wf_streams); reveal(parts::wf_amp); reveal(parts::wf_pn); reveal(parts::wf_log_paths); reveal(parts::wf_dcids); reveal(parts::wf_parts); reveal(parts::wf_epoch); }
        if datagram_len < MIN_INITIAL_DATAGRAM || !is_local_tp_ok(local_tp) {
            return None;
        }
        let mut l0 = [0u8; 8];
        l0.copy_from_slice(slice_subrange(rand.as_slice(), 0, 8));
        assert(l0@ =~= rand@.subrange(0, 8));
        let mut token0 = [0u8; 16];
        token0.copy_from_slice(slice_subrange(rand.as_slice(), 8, 24));
        let ids = match from_first(first.kind, first.dcid.as_slice(), first.scid.as_slice(), l0) {
            Some(h) => h,
            None => return None,
        };
        // Never true (§8.1.3): the client stays unvalidated.
        let _ = token_validates(first.token.as_slice());
        let filled = ids.fill_local_tp(local_tp, token0);
        let mut paths = Paths::new(path);
        proof {
            assert(paths.ids()[0] == path);
        }
        paths.set_dcid(path, Some(first.scid.as_slice()));
        // Rule 7: reserved once at its proved bound (`wf_cidq`); `poll_cid_updates` empties it in place.
        let mut cid_updates = Vec::with_capacity(CID_UPDATES_CAP);
        cid_updates.push(CidUpdate::Add(slice_to_vec(ids.odcid())));
        cid_updates.push(CidUpdate::Add(slice_to_vec(l0.as_slice())));
        let ghost od0 = cid_updates@[0]->Add_0@;
        let ghost oa0 = seq![od0];
        let ghost ig0 = seq![l0@];
        proof {
            lemma_adds_push(Seq::<CidUpdate>::empty(), cid_updates@[0]);
            lemma_adds_push(seq![cid_updates@[0]], cid_updates@[1]);
            assert(seq![cid_updates@[0]].push(cid_updates@[1]) =~= cid_updates@);
            assert(Seq::<CidUpdate>::empty().push(cid_updates@[0]) =~= seq![cid_updates@[0]]);
        }
        let peer_cids = PeerCids::new(first.scid.as_slice());
        let c = Connection {
            now,
            hs_path: path,
            ids,
            local_tp: filled,
            peer_tp: None,
            paths,
            lc: Lifecycle::new(),
            idle: IdleTimer::new(now),
            recovery: Recovery::new(),
            recv_i: RecvPns::new(PacketKind::Initial),
            recv_h: RecvPns::new(PacketKind::Handshake),
            recv_1: RecvPns::new(PacketKind::OneRtt),
            sent_i: SentPackets::new(),
            sent_h: SentPackets::new(),
            sent_1: SentPackets::new(),
            live_i: true,
            live_h: true,
            complete: false,
            crx_i: CryptoStream::new(),
            crx_h: CryptoStream::new(),
            crx_1: CryptoStream::new(),
            ctx_i: SendStream::with_cap(VARINT_MAX, CRYPTO_SEND_CAP),
            ctx_h: SendStream::with_cap(VARINT_MAX, CRYPTO_SEND_CAP),
            streams: None,
            dead: None,
            // H34F-R15 (rule 7): reserved once at its proved bound; `poll_stream_events` empties it in place.
            events: Vec::with_capacity(EV_CAP),
            local_cids: LocalCids::new(l0, token0),
            peer_cids,
            cid_updates,
            tokens_registered: Vec::new(),
            issued_g: Ghost(ig0),
            add_mark: Ghost(0),
            od_add: Ghost(oa0),
            routed_g: Ghost(Set::empty()),
            dirty_g: Ghost(0),
            hs_done: HsDone::No,
            probe_i: false,
            probe_h: false,
            probe_1: false,
            spin: false,
            chal_used: 0,
            out_log: Ghost(Seq::empty()),
            polled: Ghost(Seq::empty()),
            rs: None,
            pend: Ghost(pend_empty()),
        };
        proof {
            lemma_pieces_init();
            lemma_padd(pend_empty(), pend_empty(), PacketKind::Initial, Multiset::empty());
            reveal(rs_pend_of);
            let ghost e = c.peer_cids.entries();
            assert(e[0].1@ == first.scid@);
            let ghost ids_seq = c.paths.ids();
            assert(ids_seq.len() == 1);
            c.paths.lemma_wf();
            assert forall|q: PathId| #[trigger] c.paths.has(q) implies q == path by {
                let i = choose|i: int| 0 <= i < ids_seq.len() && ids_seq[i] == q;
                assert(i == 0);
            }
            assert(c.paths.has(path)) by {
                assert(ids_seq[0] == path);
            }
            assert(ids_seq =~= seq![path]);
            assert(c.wf_parts()) by {
                reveal(crate::crx::crx_ok);
                lemma_ctx_both(c);
            }
            assert(c.wf_cidq()) by {
                reveal(parts::wf_cidq);
                assert(c.cid_updates@.len() == 2);
                assert(c.cid_updates@[0]->Add_0@ == c.ids@.odcid);
                assert(c.cid_updates@[1]->Add_0@.len() == 8);
                assert(adds_of(c.cid_updates@) =~= c.od_add@ + c.issued_g@.subrange(0, 1));
                super::cid_route::lemma_route_accept_conn(c.ids@.odcid, c.local_cids.active_spec()[0],
                    c.cid_updates@[0], c.cid_updates@[1]);
                assert(c.cid_updates@ =~= seq![c.cid_updates@[0], c.cid_updates@[1]]);
                assert(c.local_cids.active_spec() =~= seq![c.local_cids.active_spec()[0]]);
            }
            lemma_backlog3(c.crx_i, c.crx_h, c.crx_1);
            assert(c.wf_amp());
            assert(c.wf_dcids());
            assert(c.sent_i.inflight_spec() =~= Seq::<SentPacket>::empty());
            assert(c.sent_h.inflight_spec() =~= Seq::<SentPacket>::empty());
            assert(c.sent_1.inflight_spec() =~= Seq::<SentPacket>::empty());
            assert(c.wf_pieces());
            Connection::lemma_ev_empty(c);
        }
        Some(c)
    }
}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
impl Connection {
    /// `accept` on the budget. It ticks the two CRYPTO send contexts' `SendStream::with_cap`, one `ByteQueue::new(0)`
    /// each (`2·0 + 1`, R8); their queues' allocations are `write_b`'s, on the first write (ruling L-QC-3).
    pub fn accept_b(
        first: &PlainPacket,
        datagram_len: usize,
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        local_tp: &TransportParams,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (r: Option<Connection>)
        requires
            plain_wf(first@),
            old(bud).n() >= 2 + crate::api::cost::x_rec_new(),
        ensures
            Self::accept_ensures(first, datagram_len, path, now, rand, local_tp, r),
            r matches Some(c) ==> c.budgeted(),
            // N9 (conn/cid_log.rs): the one CID issued is the draw's first; none polled; the original DCID's `Add` waits.
            r matches Some(c) ==> conn_accept_cids(first@, rand@, c.view_spec()),
            old(bud).n() - final(bud).n() <= 2 + crate::api::cost::x_rec_new(),
            // N7 (COORD-R3): the first path only.
            conn_accept_paths(match r { Some(c) => Some(c.view_spec()), None => None }, path),
    {
        let r = Self::accept_body(first, datagram_len, path, now, rand, local_tp);
        match r {
            Some(c) => {
                tick(Tracked(bud), 2);
                // QC-6a1 (T24C-R1): the budgeted chain's recovery, fresh (RFC 9002 §6.1, A.4).
                let rs = RecSpaces::new_b(path, Tracked(bud));
                proof {
                    assert(rs.view().space_gen == seq![0u32, 0, 0]);
                }
                let r = Self::with_rs(c, rs, path);
                proof {
                    assert forall|q: PathId| #[trigger] r.paths.has(q) == (q == path) by {
                        assert(r.paths.ids() == seq![path]);
                        if q == path {
                            assert(r.paths.ids()[0] == q);
                        }
                    }
                }
                Some(r)
            },
            None => None,
        }
    }

    /// A connection built by `accept_b`: its recovery is the budgeted chain's (`rs`, ruling QC6A-R2).
    pub open(super) spec fn budgeted(&self) -> bool {
        self.rs is Some
    }

    /// `c` with a fresh recovery: every view `accept_ensures` reads is `c`'s.
    fn with_rs(c: Connection, rs: RecSpaces, first: PathId) -> (r: Connection)
        requires
            c.wf(),
            c.settled(),
            c.rs is None,
            rs.wf(),
            rs.clock() == 0,
            c.paths.ids() == seq![first],
            rs.view() == crate::api::recovery::rec_init(first),
            forall|k: PacketKind| (#[trigger] rs.store(k)).ents().len() == 0,
            forall|k: PacketKind| (#[trigger] rs.store(k)).next_pn_spec() == 0,
            forall|k: PacketKind| (#[trigger] c.sent(k)).next_pn_spec() == 0,
            rs.view().backlog.len() == 0,
            rs.view().teardown == 0,
            rs.view().space_gen[crate::api::recovery::sp(PacketKind::Initial)] == 0,
            rs.view().space_gen[crate::api::recovery::sp(PacketKind::Handshake)] == 0,
            forall|k: PacketKind| (#[trigger] rs.store(k)).largest_acked_spec() is None,
        ensures
            r == (Connection { rs: Some(rs), ..c }),
            r.wf(),
    {
        let r = Connection { rs: Some(rs), ..c };
        proof {
            reveal(parts::wf_pn);
            reveal(parts::wf_pieces);
            reveal(rs_pend_of);
            rs.lemma_pieces_fresh();
            assert(c.sent(PacketKind::Initial).next_pn_spec() == 0 && rs.store(PacketKind::Initial).next_pn_spec() == 0);
            assert(c.sent(PacketKind::Handshake).next_pn_spec() == 0 && rs.store(PacketKind::Handshake).next_pn_spec() == 0);
            assert(c.sent(PacketKind::OneRtt).next_pn_spec() == 0 && rs.store(PacketKind::OneRtt).next_pn_spec() == 0);
            lemma_padd(c.pend@, pend_empty(), PacketKind::Initial, Multiset::empty());
            assert(r.rs_pend() == pend_empty());
            assert(c.rs_pend() == pend_empty());
            assert(rs.view().cc.dom() =~= set![first]);
            assert forall|q: PathId| #[trigger] c.paths.ids().contains(q) <==> rs.view().cc.contains_key(q) by {
                assert(c.paths.ids()[0] == first);
                if c.paths.ids().contains(q) {
                    let i = choose|i: int| 0 <= i < c.paths.ids().len() && c.paths.ids()[i] == q;
                    assert(i == 0);
                }
            }
            assert(rs.view().cc.dom().len() == 1);
            // QC6CUT4-R5: fresh mirrors (no number taken, so no record and nothing acknowledged) tie to fresh stores.
            assert(c.wf_parts()) by { reveal(parts::wf_parts); }
            assert forall|k: PacketKind| #[trigger] c.sent(k).inflight_spec().len() == 0
                && c.sent(k).largest_acked_spec() is None by {
                reveal(parts::wf_parts);
                c.sent(k).lemma_wf();
                if c.sent(k).inflight_spec().len() > 0 {
                    assert(c.sent(k).inflight_spec()[0].pn < c.sent(k).next_pn_spec());
                }
            }
            assert(c.sent(PacketKind::Initial).inflight_spec().len() == 0);
            assert(c.sent(PacketKind::Handshake).inflight_spec().len() == 0);
            assert(c.sent(PacketKind::OneRtt).inflight_spec().len() == 0);
            assert(rs.store(PacketKind::Initial).largest_acked_spec() is None);
            assert(rs.store(PacketKind::Handshake).largest_acked_spec() is None);
            assert(rs.store(PacketKind::OneRtt).largest_acked_spec() is None);
            assert(super::timers::lt_ok(rs));
            // QC6CUT6-R7: the first path's slot starts in epoch 0.
            assert(c.wf_epoch() && r.wf_epoch()) by {
                reveal(parts::wf_epoch);
                assert forall|q: PathId| #[trigger] rs.view().cc.contains_key(q) implies rs.view().cc[q].epoch == 0 by {
                    assert(q == first);
                }
            }
        }
        r
    }
}

} // verus!
