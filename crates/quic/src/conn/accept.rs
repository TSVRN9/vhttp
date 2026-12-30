//! Accept.

use super::*;
use crate::stateless::TOKEN_WORK;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use crate::stateless::rfc_reset_token;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use crate::api_spec::p10a::hs_deadline;

verus! {

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed, crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

/// How long a client has to finish the handshake (`hs_timeout_us`).
const HS_TIMEOUT_US: u64 = 10_000_000;

/// The handshake deadline of a connection accepted at `now`.
fn hs_deadline_at(now: u64) -> (r: u64)
    ensures
        r == hs_deadline(now),
{
    crate::lifecycle::sat_add(now, HS_TIMEOUT_US)
}

/// The first 8 random bytes of `accept`: the CID of the handshake. The next 16 are the reset tokens' static key
/// (`LocalCids::new` reads them in place, so no copy is left on the stack).
fn first_draw(rand: &[u8; RAND_LEN]) -> (r: [u8; 8])
    ensures
        r@ == rand@.subrange(0, 8),
{
    let mut l0 = [0u8; 8];
    l0.copy_from_slice(slice_subrange(rand.as_slice(), 0, 8));
    assert(l0@ =~= rand@.subrange(0, 8));
    l0
}

/// `wf_cidq` of a connection just accepted: the log holds the original DCID's `Add`, then the first issued CID's.
proof fn lemma_cidq_first(u: Seq<CidUpdate>, lc: LocalCids, ids: HandshakeIds, l0: Seq<u8>)
    requires
        u.len() == 2,
        u[0] is Add && u[1] is Add,
        u[0]->Add_0@ == ids@.odcid,
        u[1]->Add_0@ == l0,
        ids@.odcid.len() <= MAX_CID_LEN,
        l0.len() == 8,
        lc.next_seq_spec() == 1,
    ensures
        parts::wf_cidq(u, true, lc, seq![l0], 0, seq![ids@.odcid], Set::empty(), 0, ids),
{
    reveal(parts::wf_cidq);
    let e = Seq::<CidUpdate>::empty();
    lemma_adds_push(e, u[0]);
    lemma_adds_push(seq![u[0]], u[1]);
    assert(seq![u[0]].push(u[1]) =~= u);
    assert(e.push(u[0]) =~= seq![u[0]]);
    assert(adds_of(u) =~= seq![ids@.odcid] + seq![l0].subrange(0, 1));
    super::cid_route::lemma_route_accept_conn(ids@.odcid, l0, u[0], u[1]);
    assert(u =~= seq![u[0], u[1]]);
}

impl Connection {

    #[verifier::spinoff_prover]
    pub(super) fn accept_body(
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
            old(bud).n() >= TOKEN_WORK + crate::api::cost::x_rec_new(),
        ensures
            final(bud).asked() <= old(bud).asked() + crate::conn::m_conn_new() + crate::api::recovery::rec_new_ask(),
            old(bud).n() - final(bud).n() <= TOKEN_WORK + crate::api::cost::x_rec_new(),
            r is None <==> (!(first.kind is Initial) || datagram_len < MIN_INITIAL_DATAGRAM
                || first.dcid@.len() < 8 || first.dcid@.len() > MAX_CID_LEN || first.scid@.len()
                > MAX_CID_LEN || !local_tp_ok(local_tp@)),
            r matches Some(c) ==> c.wf() && c.out_log() == Seq::<SpecOutDatagram>::empty(),
            r matches Some(c) ==> c.settled(),
            crate::api_spec::crypto_log::hs_fresh(match r { Some(c) => Some(c.view_spec()), None => None }),
            r matches Some(c) ==> c.tls_left_spec() == CRYPTO_SEND_CAP,
            r matches Some(c) ==> c.hs_dl_spec() == hs_deadline(now) && !c.live(PacketKind::OneRtt),
            r matches Some(c) ==> c.hs_done is No,
            r matches Some(c) ==> crate::api_spec::conn_held::none_marked(c.view_spec()),
            r matches Some(c) ==> conn_crypt(c.view_spec()),
            // RFC 9000 §8.2.3: the path of an accepted connection waits for no second validation.
            r matches Some(c) ==> crate::api_spec::conn_paths::act_probed(c.view_spec()),
            r matches Some(c) ==> c.phase_spec() is Open,
            r matches Some(c) ==> c.paths.ids() == seq![path] && c.paths.amp_trace(path).len() == 0 && c.paths.path(path).challenge is None && c.paths.retired_spec() == Map::<PathId, crate::path::SpecPath>::empty(),
            r matches Some(c) ==> forall|q: PathId| #[trigger] c.paths.chals(q) == Seq::<(int, Seq<u8>)>::empty(),
            r matches Some(c) ==> c.odcid_spec() == first.dcid@,
            conn_accept_tp(match r { Some(c) => Some(c.view_spec()), None => None }, first@.dcid, *local_tp),
            conn_accept_ld(match r { Some(c) => Some(c.view_spec()), None => None }, path, now),
            //= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
            //# a mismatch between values received from a peer in these transport
            //# parameters and the value sent in the corresponding Destination or
            //# Source Connection ID fields of Initial packets.
            // The value `on_peer_params` checks initial_source_connection_id against: the Source
            // Connection ID field of the client's first Initial.
            r matches Some(c) ==> c.client_scid_spec() == first.scid@,
            // No transport parameters yet: TLS delivers them later (`on_peer_params`).
            r matches Some(c) ==> !c.peer_tp_known_spec(),
            r matches Some(c) ==> c.crypto_base_spec(PacketKind::Initial) == 0 && c.crypto_base_spec(PacketKind::Handshake) == 0
                && c.crypto_base_spec(PacketKind::OneRtt) == 0,
            r matches Some(c) ==> c.crypto_backlog() == 0,
            // H34F-R8: no streams yet, none closed, no stream event.
            r matches Some(c) ==> c.streams_view() is None && c.dead_view() is None && c.events_spec().len() == 0,
            r matches Some(c) ==> c.issued_g_spec() == seq![rand@.subrange(0, 8)] && c.add_mark_spec() == 0
                && c.od_add_spec() == seq![first.dcid@],
            // Its reset tokens are made with the static key the caller gave, the transport parameter's too.
            r matches Some(c) ==> c.local_cids.reset_key_spec() == rand@.subrange(8, 24) && c.tls_out@.key == rand@.subrange(8, 24)
                && c.local_tp@.initial_source_connection_id == Some(rand@.subrange(0, 8))
                && c.local_tp@.stateless_reset_token == Some(rfc_reset_token(rand@.subrange(8, 24), rand@.subrange(0, 8))),
            // N11: nothing routed yet, the log fresh so far.
            r matches Some(c) ==> c.routed_g@ == Set::<Seq<u8>>::empty() && c.dirty_g@ == 0,
            // QC-6a1 (T24C-R1): the recovery, fresh (RFC 9002 §6.1, A.4).
            r matches Some(c) ==> c.rs_view() == Some(crate::api::recovery::rec_init(crate::api_spec::evict::path_slot(path))),
            r matches Some(c) ==> forall|k: PacketKind| (#[trigger] c.sent(k)).next_pn_spec() == 0,
            r matches Some(c) ==> forall|k: PacketKind| #[trigger] c.crypto_written_spec(k) == Seq::<u8>::empty(),
            r matches Some(c) ==> forall|k: PacketKind| #[trigger] c.crypto_frames(k) == Seq::<(nat, Seq<u8>)>::empty(),
            r matches Some(c) ==> c.phase_spec() is Open,
            r matches Some(c) ==> forall|k: PacketKind| (#[trigger] c.recv(k)).received_pns() == Set::<u64>::empty() && c.recv(k).largest_spec() is None && c.recv(k).top() is None
                && c.recv(k).first_unacked() is None && c.recv(k).min_kept() == 0 && c.recv(k).unreported() == Set::<u64>::empty(),
            conn_accept_rx(match r { Some(c) => Some(c.view_spec()), None => None }, path),
            // RFC 9000 §17.4: the spin bit is a draw (`conn_accept_cids`).
            r matches Some(c) ==> c.view_spec().paths.spin == (rand@[128] & 1 == 1),
            // Each side has given its handshake connection ID and no other (RFC 9000 §5.1.1).
            r matches Some(c) ==> crate::rfc_conn::conn_cids_fresh(c.view_spec()) && c.tokens_registered@.len() == 0,
            r matches Some(c) ==> crate::rfc_conn::levels_fresh(rxq_of(c.view_spec())),
    {
        proof { reveal(parts::wf_pieces); reveal(parts::wf_streams); reveal(parts::wf_amp); reveal(parts::wf_pn); reveal(parts::wf_log_paths); reveal(parts::wf_dcids); reveal(parts::wf_parts); reveal(parts::wf_epoch); }
        if datagram_len < MIN_INITIAL_DATAGRAM || !is_local_tp_ok(local_tp) {
            return None;
        }
        let l0 = first_draw(rand);
        proof { Budget::ask(bud, 2 * crate::ask::m_cid()); }
        let ids = match from_first(first.kind, first.dcid.as_slice(), first.scid.as_slice(), l0) {
            Some(h) => h,
            None => return None,
        };
        // Never true (§8.1.3): the client stays unvalidated.
        let _ = token_validates(first.token.as_slice());
        proof { Budget::ask(bud, m_local_cids()); }
        let (local_cids, token0, _w) = LocalCids::new(l0, slice_subrange(rand.as_slice(), 8, 24));
        tick(Tracked(bud), TOKEN_WORK as u64);
        proof { Budget::ask(bud, 3 * crate::ask::m_cid()); }
        let filled = ids.fill_local_tp(local_tp, token0);
        proof { Budget::ask(bud, m_paths()); }
        let mut paths = Paths::new(path);
        proof {
            assert(paths.ids()[0] == path);
        }
        proof { Budget::ask(bud, crate::ask::m_cid()); }
        paths.set_dcid(path, Some(first.scid.as_slice()), Ghost(true));
        // Rule 7: reserved once at its proved bound (`wf_cidq`); `poll_cid_updates` empties it in place.
        proof { Budget::ask(bud, m_updates()); }
        let mut cid_updates = Vec::with_capacity(CID_UPDATES_CAP);
        cid_updates.push(CidUpdate::Add(crate::mem::exact_copy_in(ids.odcid(), Tracked(byteq::budget::Budget::room(bud, crate::ask::m_cid())))));
        cid_updates.push(CidUpdate::Add(crate::mem::exact_copy_in(l0.as_slice(), Tracked(byteq::budget::Budget::room(bud, crate::ask::m_cid())))));
        let ghost od0 = ids@.odcid;
        let ghost oa0 = seq![od0];
        let ghost ig0 = seq![l0@];
        proof { Budget::ask(bud, m_peer_cids()); }
        let peer_cids = PeerCids::new(first.scid.as_slice());
        // QC-6a1 (T24C-R1): the recovery, fresh (RFC 9002 §6.1, A.4).
        let rs = RecSpaces::new_b(slot_of(path), Tracked(bud));
        proof {
            Budget::ask(bud, 3 * m_pns());
            Budget::ask(bud, m_events());
            Budget::ask(bud, 8 * super::mem::TOKEN_BYTES as nat);
        }
        let (recv_i, recv_h, recv_1) = (
            RecvPns::new(PacketKind::Initial),
            RecvPns::new(PacketKind::Handshake),
            RecvPns::new(PacketKind::OneRtt),
        );
        let events = Vec::with_capacity(EV_CAP);
        let tokens_registered = CapVec::new(PEER_CID_CAP as usize);
        let c = Connection {
            now,
            hs_path: path,
            ids,
            local_tp: filled,
            peer_tp: None,
            paths,
            lc: Lifecycle::new(),
            idle: IdleTimer::new(now),
            hs_dl: hs_deadline_at(now),
            recv_i,
            recv_h,
            recv_1,
            live_i: true,
            live_h: true,
            complete: false,
            crx_i: CryptoStream::new(),
            crx_h: CryptoStream::new(),
            crx_1: CryptoStream::new(),
            ctx_i: SendStream::with_cap(VARINT_MAX, CRYPTO_SEND_CAP),
            ctx_h: SendStream::with_cap(VARINT_MAX, CRYPTO_SEND_CAP),
            tls_left: Ghost(CRYPTO_SEND_CAP as nat),
            streams: None,
            dead: None,
            // H34F-R15 (rule 7): reserved once at its proved bound; `poll_stream_events` empties it in place.
            events,
            local_cids,
            peer_cids,
            cid_updates,
            tokens_registered,
            issued_g: Ghost(ig0),
            redraw_at: u64::MAX,
            add_mark: Ghost(0),
            od_add: Ghost(oa0),
            routed_g: Ghost(Set::empty()),
            dirty_g: Ghost(0),
            hs_done: HsDone::No,
            spin: rand[128] & 1 == 1,
            chal_used: 0,
            out_log: Ghost(Seq::empty()),
            rx_log: Ghost(Seq::empty()),
            polled: Ghost(Seq::empty()),
            tls_out: Ghost(SpecTlsOut::none(local_cids.reset_key_spec())),
            rs,
            pend: Ghost(pend_empty()),
        };
        proof {
            reveal(parts::wf_written);
            assert(crate::api_spec::crypto_log::log_done(Seq::empty(), false)) by {
                reveal(crate::api_spec::crypto_log::log_done);
            }
            lemma_pieces_init();
            lemma_crypt_none(c.ctx_i, c.ctx_h, c.rs.ld());
            lemma_padd(pend_empty(), pend_empty(), PacketKind::Initial, Multiset::empty());
            reveal(rs_pend_of);
            rs.lemma_pieces_fresh();
            assert(c.rs_pend() == pend_empty());
            assert(rs.view().space_gen == seq![0u32, 0, 0]);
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
                c.crx_i.lemma_reads_none();
                c.crx_h.lemma_reads_none();
                c.crx_1.lemma_reads_none();
                lemma_ctx_both(c);
                crate::api_spec::ids_held::lemma_allowed_new(c.local_cids, c.peer_tp);
            }
            lemma_cidq_first(c.cid_updates@, c.local_cids, c.ids, l0@);
            assert(c.wf_cidq());
            lemma_backlog3(c.crx_i, c.crx_h, c.crx_1);
            super::sizes::lemma_sizes_ok_new(rs);
            assert(c.wf_amp()) by {
                reveal(crate::api_spec::p6::resp_ok);
            }
            assert(c.wf_dcids());
            assert(c.wf_solo()) by { reveal(parts::wf_solo); }
            assert(c.wf_went()) by { crate::cid_went::lemma_unsent(); reveal(parts::wf_went); reveal(crate::conn::log_spun); }
            assert(c.wf_hist()) by {
                super::hist::lemma_hist_first(c.paths, e, c.peer_cids.received_cids(), path, first.scid@);
            }
            assert(c.wf_pieces());
            assert(rs.view().cc.dom() =~= set![path_slot(path)]);
            assert(slots(c.paths.ids()) =~= seq![path_slot(path)]);
            assert forall|q: PathId| #[trigger] slots(c.paths.ids()).contains(q) <==> rs.view().cc.contains_key(q) by {
                assert(seq![path_slot(path)][0] == path_slot(path));
            }
            assert(rs.view().cc.dom().len() == 1);
            assert(super::timers::lt_ok(rs));
            assert(c.wf_pn());
            // QC6CUT6-R7: the first path's slot starts in epoch 0.
            assert(c.wf_epoch()) by {
                assert(rs.view().cc[path_slot(path)].epoch == 0);
            }
            Connection::lemma_ev_empty(c);
            c.lemma_rx_ok();
            assert forall|s: u64| !#[trigger] crate::cid::id_ended(c.local_cids, s) by {
                assert(c.local_cids.active_spec()[0].0 == 0);
            }
        }
        proof { super::bridge::lemma_bridge_closes(); assert(c.closes() == 0) by { c.lc.lemma_close_owed(); } }
        Some(c)
    }
}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
impl Connection {
    /// `accept` on the budget. It ticks the two CRYPTO send contexts' `SendStream::with_cap`, one `ByteQueue::new(0)`
    /// each (`2·0 + 1`, R8), and the first CID's reset token; their queues' allocations are `write_b`'s, on the first write (ruling L-QC-3).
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
            old(bud).n() >= c_accept(),
        ensures
            final(bud).asked() <= old(bud).asked() + crate::conn::m_conn_new() + crate::api::recovery::rec_new_ask(),
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + crate::api_spec::mem_ask::m_c_accept(0),
            // No stream yet, so its first datagram pays for none left open before it.
            r matches Some(c) ==> c.open_ask() == 0,
            Self::accept_ensures(first, datagram_len, path, now, rand, local_tp, r),
            // N9 (conn/cid_log.rs): the one CID issued is the draw's first; none polled; the original DCID's `Add` waits.
            r matches Some(c) ==> conn_accept_cids(first@, rand@, c.view_spec()),
            // RFC 9002 §7.7: the first allowance is whole.
            r matches Some(c) ==> c.burst_live(),
            r matches Some(c) ==> c.view_spec().hs.hs_done is No,
            r matches Some(c) ==> crate::api_spec::conn_held::none_marked(c.view_spec()),
            r matches Some(c) ==> conn_crypt(c.view_spec()),
            // RFC 9000 §8.2.3: the path of an accepted connection waits for no second validation.
            r matches Some(c) ==> crate::api_spec::conn_paths::act_probed(c.view_spec()),
            old(bud).n() - final(bud).n() <= c_accept(),
            // N7 (COORD-R3): the first path only.
            conn_accept_paths(match r { Some(c) => Some(c.view_spec()), None => None }, path),
            conn_accept_chals(match r { Some(c) => Some(c.view_spec()), None => None }),
            crate::api_spec::crypto_log::hs_fresh(match r { Some(c) => Some(c.view_spec()), None => None }),
            // Open: its first datagram's packets are processed like any other's.
            r matches Some(c) ==> c.view_spec().v_phase_spec() is Open,
            // Nothing received or sent yet (rfc_conn.rs).
            r matches Some(c) ==> c.view_spec().rx_log.len() == 0 && crate::rfc_conn::conn_tied(c.view_spec())
                && crate::api_spec::numbered::numbered(c.view_spec()) && crate::api_spec::held::hs_logged(c.view_spec()),
            conn_accept_tp(match r { Some(c) => Some(c.view_spec()), None => None }, first@.dcid, *local_tp),
            conn_accept_ld(match r { Some(c) => Some(c.view_spec()), None => None }, path, now),
            conn_accept_rx(match r { Some(c) => Some(c.view_spec()), None => None }, path),
            conn_accept_recs(match r { Some(c) => Some(c.view_spec()), None => None }),
    {
        proof {
            Connection::lemma_accept_ask();
        }
        let r = Self::accept_body(first, datagram_len, path, now, rand, local_tp, Tracked(bud));
        match r {
            Some(r) => {
                tick(Tracked(bud), 2);
                proof {
                    super::bridge::lemma_bridge_phase_spec();
                    super::bridge::lemma_bridge_sent();
                    assert forall|k: PacketKind| #[trigger] r.view_spec().v_sent(k).next_pn_spec() == 0 by {
                        assert(r.sent(k).next_pn_spec() == 0);
                    }
                    super::bridge::lemma_bridge_recv();
                    assert forall|k: PacketKind| (#[trigger] r.view_spec().v_recv(k)).received_pns() == Set::<u64>::empty()
                        && r.view_spec().v_recv(k).min_kept() == 0 && r.view_spec().v_recv(k).unreported() == Set::<u64>::empty() by {
                        assert(r.view_spec().v_recv(k) == r.recv(k));
                    }
                    assert(r.view_spec().v_recv(PacketKind::OneRtt) == r.recv(PacketKind::OneRtt));
                    assert forall|k: PacketKind| (#[trigger] r.view_spec().v_recv(k)).first_unacked() is None by {
                        assert(r.view_spec().v_recv(k) == r.recv(k));
                    }
                    crate::rfc_conn::lemma_new_tied(r.view_spec());
                    crate::api_spec::numbered::lemma_numbered_new(r.view_spec());
                    assert(crate::api_spec::held::hs_logged(r.view_spec())) by { reveal(crate::api_spec::held::hs_logged); }
                    crate::api::recovery::lemma_burst_open(r.rs.view());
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

}

} // verus!
