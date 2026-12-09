//! Receive: per-frame-family handlers (ACK, CRYPTO, STREAM, CID).

use super::*;

verus! {

broadcast use crate::crx::lemma_crx_ok_closed;

/// QC6A2-R6 (RFC 9000 §19.3; RFC 9002 A.7): an ACK frame's recovery work on the budgeted chain fits one frame's
/// `c_unit()` (its `frame_load` is 1 whatever its ranges): the Largest Acknowledged check (one unit), the First ACK
/// Range and the next `MAX_ACK_RANGES_IN` (`RecSpaces::on_ack_range_b` each), the RTT sample (a `get_le` lookup and
/// `on_sample_b`), and the loss pass (`on_lost_b`, `loss_time_b`, a `loss_delay`). The acknowledged frames' own work is
/// the backlog's, drained by `backlog_step_b` (ruling L-QC-1).
pub proof fn lemma_ack_frame_room()
    ensures
        1 + (crate::sent::MAX_ACK_RANGES_IN + 1) * (crate::sent_store::c_st_range() + crate::api::cost::x_rec(0))
            + (byteq::avl::c_get() * (crate::sent_store::h_st() + 1) + crate::api::cost::x_rec(0))
            + (crate::sent_store::c_st_lost() + crate::api::cost::x_rec(0))
            + (crate::sent_store::c_st_first() + crate::api::cost::x_rec(0)) + crate::api::cost::x_rec(0) <= c_unit(),
{
    crate::sent_store::lemma_st_costs();
    crate::api::cost::lemma_rec_cost_values();
    assert(byteq::avl::c_get() * (crate::sent_store::h_st() + 1) <= 0x1000) by (compute);
    let r = crate::sent_store::c_st_range() + crate::api::cost::x_rec(0);
    assert(r == 2434);
    assert((crate::sent::MAX_ACK_RANGES_IN + 1) * r == 65 * 2434);
}

impl Connection {
    /// An ACK frame: drops the records it acknowledges and routes their frames (§13.3). Returns the cost of the
    /// stream removals the acknowledged frames make, charged per entry removed (9b2 Task 10d item 5); the records'
    /// walk (Q16 of docs/rca/2026-11-12-cost-sweep.md) and, per acknowledged frame, its SendStream or CRYPTO context's set
    /// update (O(log n) each, asserted in their wrappers; carryover cat-C15-9b4) are the ACK path's own, owner 9b4.
    #[verifier::spinoff_prover]
    pub(super) fn on_ack_frame(&mut self, k: PacketKind, a: &AckFrame, now: u64) -> (r: (Result<(), u64>, Ghost<nat>))
        requires
            old(self).wf(),
            rfc_ack_ranges_valid(a.largest, a.first_range, a.ranges@),
        ensures
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            r.0 matches Err(c) ==> c <= VARINT_MAX,
            final(self).n_live() <= old(self).n_live(),
            r.1@ <= (old(self).n_live() - final(self).n_live()) * c_gc(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self)),
            final(self).events == old(self).events,
    {
        proof { reveal(parts::wf_pieces); reveal(parts::wf_pn); reveal(parts::wf_parts); }
        let ghost mut work: nat = 0;
        let mut acked: Vec<SentPacket> = Vec::new();
        proof {
            lemma_unacked_len(a@, self.sent_i.inflight_spec());
            lemma_unacked_len(a@, self.sent_h.inflight_spec());
            lemma_unacked_len(a@, self.sent_1.inflight_spec());
        }
        let r = match k {
            PacketKind::Initial => self.sent_i.on_ack(a, &mut acked),
            PacketKind::Handshake => self.sent_h.on_ack(a, &mut acked),
            PacketKind::OneRtt => self.sent_1.on_ack(a, &mut acked),
        };
        if r.is_err() {
            proof { Connection::lemma_rx_cut(*old(self), *self); }
            return (r, Ghost(work));
        }
        // D10 (b): the acknowledged records' pieces join `pend`, to leave it frame by frame below.
        let ghost base = pend_of(old(self).pend@, k);
        let ghost np = pend_with(old(self).pend@, k, msum(base, rec_pieces(acked@)));
        proof {
            assert(acked@ =~= acked_of(a@, old(self).sent(k).inflight_spec()));
            lemma_rec_pieces_split(a@, old(self).sent(k).inflight_spec());
            Connection::lemma_take_conn(*old(self), *self, k, acked@, np);
        }
        self.pend = Ghost(np);
        self.recovery.on_ack_received(k, acked.len(), a.delay, now);
        let mut i: usize = 0;
        proof {
            Connection::lemma_rx_cut(*old(self), *self);
            assert(acked@.subrange(0, acked@.len() as int) =~= acked@);
        }
        while i < acked.len()
            invariant
                Connection::streams_rx(*old(self), *self),
                self.events == old(self).events,
                self.budgeted() == old(self).budgeted(),
                Connection::rs_kept(*old(self), *self),
                self.paths == old(self).paths,
                i <= acked@.len(),
                self.wf(),
                self.frames_kept_np(*old(self)),
                pend_of(self.pend@, k) == msum(base, rec_pieces(acked@.subrange(i as int, acked@.len() as int))),
                pend_kept_but(old(self).pend@, self.pend@, k),
                self.n_live() <= old(self).n_live(),
                work <= (old(self).n_live() - self.n_live()) * c_gc(),
            decreases acked@.len() - i,
        {
            proof { reveal(parts::wf_pieces); reveal(parts::wf_pn); reveal(parts::wf_parts); }
            proof {
                lemma_pend_rec_step(acked@, i as int, base);
            }
            let ghost n0 = self.n_live();
            let ghost q0 = *self;
            let Ghost(c) = self.on_acked_record(
                k,
                acked[i].frames.as_slice(),
                Ghost(msum(base, rec_pieces(acked@.subrange(i as int + 1, acked@.len() as int)))),
            );
            proof {
                Connection::lemma_rx_trans(*old(self), q0, *self);
                lemma_tele(work, c, old(self).n_live() as int, n0 as int, self.n_live() as int);
                work = work + c;
            }
            i += 1;
        }
        proof {
            lemma_pend_end(Seq::<SpecFrame>::empty(), acked@, base);
            lemma_pend_kept(old(self).pend@, self.pend@, k);
        }
        (Ok(()), Ghost(work))
    }

    /// The frames of one acknowledged record, one call each: a STREAM frame is one piece, found and moved in O(log n)
    /// (D10 (b), (e)); a coalesced run would be no piece.
    #[verifier::spinoff_prover]
    pub(super) fn on_acked_record(&mut self, k: PacketKind, frames: &[Frame], Ghost(rest): Ghost<Multiset<PieceKey>>) -> (r:
        Ghost<nat>)
        requires
            old(self).wf(),
            pend_of(old(self).pend@, k) == frame_pieces(frames_view(frames@)).add(rest),
        ensures
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, rest),
            final(self).n_live() <= old(self).n_live(),
            r@ <= (old(self).n_live() - final(self).n_live()) * c_gc(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self)),
            final(self).events == old(self).events,
    {
        let ghost fv = frames_view(frames@);
        let ghost mut work: nat = 0;
        let mut j: usize = 0;
        proof {
            Connection::lemma_rx_cut(*old(self), *self);
            assert(fv.subrange(0, fv.len() as int) =~= fv);
        }
        // D10 (b): `pend` is the pieces of the frames not yet reported, then `rest`.
        while j < frames.len()
            invariant
                Connection::streams_rx(*old(self), *self),
                self.events == old(self).events,
                self.budgeted() == old(self).budgeted(),
                Connection::rs_kept(*old(self), *self),
                self.paths == old(self).paths,
                j <= frames@.len(),
                fv == frames_view(frames@),
                self.wf(),
                self.frames_kept_np(*old(self)),
                pend_of(self.pend@, k) == msum(frame_pieces(fv.subrange(j as int, fv.len() as int)), rest),
                pend_kept_but(old(self).pend@, self.pend@, k),
                self.n_live() <= old(self).n_live(),
                work <= (old(self).n_live() - self.n_live()) * c_gc(),
            decreases frames@.len() - j,
        {
            proof {
                lemma_pend_step(fv, j as int, rest);
                assert(fv[j as int] == frames@[j as int]@);
            }
            let ghost n0 = self.n_live();
            let ghost q0 = *self;
            let Ghost(c) = self.on_acked_frame(k, &frames[j]);
            proof {
                Connection::lemma_rx_quiet(q0, *self);
                Connection::lemma_rx_trans(*old(self), q0, *self);
                lemma_tele(work, c, old(self).n_live() as int, n0 as int, self.n_live() as int);
                work = work + c;
            }
            j += 1;
        }
        proof {
            lemma_pend_end(fv, Seq::<SentPacket>::empty(), rest);
            lemma_pend_kept(old(self).pend@, self.pend@, k);
        }
        Ghost(work)
    }

    // Post-handshake CRYPTO is buffered here and read and fed to TLS by quictls; we send no NewSessionTicket.
    /// A CRYPTO frame. On `Err` the connection is already Closing with that code, as in
    /// `on_stream_frame`; `on_datagram`'s `close_internal` is then a no-op.
    //= https://www.rfc-editor.org/rfc/rfc9000#section-7.5
    //# If an endpoint does not expand its buffer, it MUST close
    //# the connection with a CRYPTO_BUFFER_EXCEEDED error code.
    #[verifier::spinoff_prover]
    pub(super) fn on_crypto_frame(&mut self, k: PacketKind, offset: u64, data: &[u8], now: u64) -> (r: (Result<(), u64>, Ghost<nat>))
        requires
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).live(k),
            offset + data@.len() <= VARINT_MAX,
        ensures
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept_g(*old(self), data@.len()),
            r.0 matches Err(c) ==> c <= VARINT_MAX,
            r.0 matches Err(c) ==> c == CRYPTO_BUFFER_EXCEEDED && crypto_allowed_err(
                old(self).crx_spec(k),
                offset,
                data@.len(),
                c,
            ),
            crypto_allowed_err(old(self).crx_spec(k), offset, data@.len(), CRYPTO_BUFFER_EXCEEDED) ==> r.0
                == Err::<(), u64>(CRYPTO_BUFFER_EXCEEDED),
            old(self).phase_spec() is Open && crypto_allowed_err(
                old(self).crx_spec(k),
                offset,
                data@.len(),
                CRYPTO_BUFFER_EXCEEDED,
            ) ==> final(self).phase_spec() is Closing && final(self).close_spec() == Some(
                (false, CRYPTO_BUFFER_EXCEEDED, Seq::<u8>::empty()),
            ),
            r.0 is Err ==> !(final(self).phase_spec() is Open),
            // The level's store: its walk and insert (`CryptoStream::on_crypto_c`, 9b2 Task 10d item 1).
            r.1@ <= c_crypto(data@.len()),
            final(self).budgeted() == old(self).budgeted(),
    {
        let pto = self.pto();
        let (r, Ghost(cc)) = self.store_crypto(k, offset, data);
        if let Err(c) = r {
            self.close_crypto_err(c, now, pto);
            return (Err(c), Ghost(cc));
        }
        (Ok(()), Ghost(cc))
    }

    /// `on_crypto_frame`'s store: level `k`'s `on_crypto_c`, nothing else changed; on `Err` nothing at all (split
    /// for the rlimit).
    pub(super) fn store_crypto(&mut self, k: PacketKind, offset: u64, data: &[u8]) -> (r: (Result<(), u64>, Ghost<nat>))
        requires
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).live(k),
            offset + data@.len() <= VARINT_MAX,
        ensures
            final(self).wf(),
            *final(self) == (Connection {
                crx_i: final(self).crx_i,
                crx_h: final(self).crx_h,
                crx_1: final(self).crx_1,
                ..*old(self)
            }),
            final(self).frames_kept_g(*old(self), data@.len()),
            r.0 is Err <==> crypto_allowed_err(old(self).crx_spec(k), offset, data@.len(), CRYPTO_BUFFER_EXCEEDED),
            r.0 is Err ==> r.0 == Err::<(), u64>(CRYPTO_BUFFER_EXCEEDED) && *final(self) == *old(self),
            r.1@ <= c_crypto(data@.len()),
    {
        proof { reveal(parts::wf_parts); }
        proof {
            reveal(crate::crx::crx_ok);
        }
        let ghost mut work: nat = 0;
        let (r, Ghost(cc)) = match k {
            PacketKind::Initial => self.crx_i.on_crypto_c(offset, data),
            PacketKind::Handshake => self.crx_h.on_crypto_c(offset, data),
            PacketKind::OneRtt => self.crx_1.on_crypto_c(offset, data),
        };
        proof {
            work = work + cc;
            lemma_backlog3(old(self).crx_i, old(self).crx_h, old(self).crx_1);
            lemma_backlog3(self.crx_i, self.crx_h, self.crx_1);
        }
        (r, Ghost(work))
    }

    /// `on_crypto_frame`'s close on CRYPTO_BUFFER_EXCEEDED: Closing with that code and no reason, the streams buried
    /// (split for the rlimit).
    //= https://www.rfc-editor.org/rfc/rfc9000#section-7.5
    //# If an endpoint does not expand its buffer, it MUST close
    //# the connection with a CRYPTO_BUFFER_EXCEEDED error code.
    #[verifier::spinoff_prover]
    pub(super) fn close_crypto_err(&mut self, c: u64, now: u64, pto: u64)
        requires
            old(self).wf(),
            old(self).phase_spec() is Open,
            c == CRYPTO_BUFFER_EXCEEDED,
            pto == old(self).pto_spec(),
        ensures
            final(self).wf(),
            *final(self) == (Connection { lc: final(self).lc, streams: None, dead: final(self).dead, ..*old(self) }),
            final(self).phase_spec() is Closing,
            final(self).close_spec() == Some((false, CRYPTO_BUFFER_EXCEEDED, Seq::<u8>::empty())),
            final(self).dead_measure() <= old(self).dead_measure() + old(self).streams_measure() + max_entries() + 1,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let none: Vec<u8> = Vec::new();
        proof {
            assert(none@.take(0) =~= Seq::<u8>::empty());
        }
        self.lc.enter_closing(now, pto, false, c, none.as_slice());
        let ghost cs = *self;
        self.bury_streams();
        proof {
            Connection::lemma_streams_conn(cs, *self);
        }
    }

    /// One of the nine stream-layer frames. On `Err` the connection is already Closing with
    /// `streams` None and that code: `Streams::on_frame`'s `Err` sets `failed()`, which `wf`
    /// excludes, so `wf` could not otherwise hold on return. `on_datagram`'s `close_internal` is
    /// then a no-op.
    #[verifier::spinoff_prover]
    pub(super) fn on_stream_frame(&mut self, f: &Frame, now: u64) -> (r: (Result<(), u64>, Ghost<nat>))
        requires
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).streams is Some,
            frame_wf(f@),
            is_stream_layer_frame(f@),
        ensures
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            r.0 matches Err(c) ==> c <= VARINT_MAX,
            r.0 is Err ==> !(final(self).phase_spec() is Open) && final(self).streams is None,
            // The frame's stream work (`Streams::on_frame`, 9b2 Task 10d items 4 and 5).
            r.1@ <= c_srx(f@),
            final(self).budgeted() == old(self).budgeted(),
    {
        // Before `Streams::on_frame`: after its `Err`, `wf` no longer holds.
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let pto = self.pto();
        let ghost s0 = self.streams->0;
        let ghost mut work: nat = 0;
        let (r, Ghost(c0)) = match &mut self.streams {
            Some(s) => s.on_frame(f, &mut self.events),
            None => (Ok(()), Ghost(work)),
        };
        proof {
            work = work + c0;
            // H34F-R15: the queue still matches the streams (`Streams::on_frame` is a `peer_step`, Err or not).
            Connection::lemma_ev_plain(*old(self), *self);
        }
        if let Err(c) = r {
            proof {
                lemma_frame_err(s0, f@, r);
            }
            let none: Vec<u8> = Vec::new();
            self.lc.enter_closing(now, pto, false, c, none.as_slice());
            self.bury_streams();
            proof {
                Connection::lemma_streams_conn(*old(self), *self);
            }
            return (Err(c), Ghost(work));
        }
        proof {
            // D10 (b): `post_rest`'s `tx_kept_but`: only reset streams' flights changed, new streams' are empty.
            Connection::lemma_streams_conn(*old(self), *self);
        }
        (Ok(()), Ghost(work))
    }

    /// NEW_CONNECTION_ID or RETIRE_CONNECTION_ID, in a packet with this DCID.
    #[verifier::spinoff_prover]
    pub(super) fn on_cid_frame(&mut self, dcid: &[u8], f: &Frame, rand: &[u8; RAND_LEN]) -> (r: Result<(), u64>)
        requires
            old(self).wf(),
            frame_wf(f@),
            f@ is NewConnectionId || f@ is RetireConnectionId,
            dcid@.len() <= MAX_CID_LEN,
        ensures
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            r matches Err(c) ==> c <= VARINT_MAX,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        match f {
            Frame::NewConnectionId { seq, retire_prior_to, cid, reset_token } => {
                let ghost s0 = *self;
                let limit = self.local_tp.active_connection_id_limit;
                let r = self.peer_cids.on_new_cid(
                    *seq,
                    *retire_prior_to,
                    cid.as_slice(),
                    *reset_token,
                    limit,
                );
                if let Err(c) = r {
                    return Err(c);
                }
                proof {
                    self.lemma_after_new_cid(s0);
                }
                self.rewrite_stale(rand);
                self.assign_owed(rand);
                Ok(())
            },
            Frame::RetireConnectionId(s) => match self.local_cids.on_retire(*s, dcid) {
                Err(c) => Err(c),
                Ok(None) => Ok(()),
                Ok(Some(c)) => {
                    self.cid_updates.push(CidUpdate::Remove(slice_to_vec(c.as_slice())));
                    proof {
                        reveal(parts::wf_cidq);
                        assert(cids_only(self.cid_updates@));
                        assert(self.cid_updates@.last()->Remove_0@.len() == 8);
                    }
                    // §5.1.1 SHOULD replace.
                    self.issue_cids(rand);
                    Ok(())
                },
            },
            _ => Ok(()),
        }
    }

    /// `self` is `o` with `on_new_cid` applied: only stale paths can break `wf_dcids`.
    pub(super) proof fn lemma_after_new_cid(&self, o: Connection)
        requires
            o.wf(),
            self.peer_cids.wf(),
            entries_survive(o.peer_cids.entries(), self.peer_cids.entries()),
            self.paths == o.paths,
            self.out_log@ == o.out_log@,
            self.wf_parts(),
            self.wf_streams(),
            self.wf_pn(),
            self.wf_pieces(),
            self.streams == o.streams && self.events == o.events && self.peer_tp == o.peer_tp,
            self.cid_updates == o.cid_updates && self.live_i == o.live_i && self.local_cids == o.local_cids,
        ensures
            self.wf_rest(),
            self.dcids_weak(),
    {
        reveal(parts::wf_dcids);
        reveal(parts::wf_ev);
        assert(o.wf_ev());
        let e0 = o.peer_cids.entries();
        let e1 = self.peer_cids.entries();
        assert forall|q: PathId, i: int|
            #[trigger] self.paths.has(q) && 0 <= i < e1.len() && !(#[trigger] e1[i]).3 implies self.paths.path(q).dcid
            != Some(e1[i].1@) by {
            if self.paths.path(q).dcid == Some(e1[i].1@) {
                assert(o.paths.has(q));
                let k = choose|k: int| 0 <= k < e0.len() && (#[trigger] e0[k]).1@ == e1[i].1@ && e0[k].3;
                assert(e0[k].1@ == e1[i].1@ ==> e0[k].0 == e1[i].0);
            }
        }
        assert forall|q1: PathId, q2: PathId| #[trigger] self.paths.has(q1) && #[trigger] self.paths.has(q2) implies self.pair_ok(q1, q2) by {
            if q1 != q2 {
                assert(o.paths.has(q1));
                assert(o.paths.has(q2));
            }
        }
        assert(o.paths.path(o.paths.active_spec()).dcid is Some);
    }
}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
impl Connection {
    #[verifier::spinoff_prover]
    pub(super) fn on_ack_frame_b(&mut self, k: PacketKind, a: &AckFrame, now: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), u64>)
        requires
            old(self).wf(),
            rfc_ack_ranges_valid(a.largest, a.first_range, a.ranges@),
            old(bud).n() >= (old(self).n_live() + 1) * c_gc() + c_ack_part() * rec_frames(acked_of(a@, old(self).sent(k).inflight_spec())),
        ensures
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            r matches Err(c) ==> c <= VARINT_MAX,
            final(self).n_live() <= old(self).n_live(),
            // The acknowledged frames' sending-part updates, one worker call each (L-QS-1; Q16, cat-C15-9b4).
            old(bud).n() - final(bud).n() <= (old(self).n_live() - final(self).n_live()) * c_gc() + c_ack_part() * rec_frames(acked_of(a@, old(self).sent(k).inflight_spec())),
    {
        proof { reveal(parts::wf_pieces); reveal(parts::wf_pn); reveal(parts::wf_parts); }
        let ghost b0 = bud.n();
        let mut acked: Vec<SentPacket> = Vec::new();
        proof {
            lemma_unacked_len(a@, self.sent_i.inflight_spec());
            lemma_unacked_len(a@, self.sent_h.inflight_spec());
            lemma_unacked_len(a@, self.sent_1.inflight_spec());
        }
        let r = match k {
            PacketKind::Initial => self.sent_i.on_ack(a, &mut acked),
            PacketKind::Handshake => self.sent_h.on_ack(a, &mut acked),
            PacketKind::OneRtt => self.sent_1.on_ack(a, &mut acked),
        };
        if r.is_err() {
            return r;
        }
        // D10 (b): the acknowledged records' pieces join `pend`, to leave it frame by frame below.
        let ghost base = pend_of(old(self).pend@, k);
        let ghost np = pend_with(old(self).pend@, k, msum(base, rec_pieces(acked@)));
        proof {
            assert(acked@ =~= acked_of(a@, old(self).sent(k).inflight_spec()));
            lemma_rec_pieces_split(a@, old(self).sent(k).inflight_spec());
            Connection::lemma_take_conn(*old(self), *self, k, acked@, np);
        }
        self.pend = Ghost(np);
        self.recovery.on_ack_received(k, acked.len(), a.delay, now);
        let mut i: usize = 0;
        proof {
            assert(acked@.subrange(0, acked@.len() as int) =~= acked@);
            assert(acked@.take(0) =~= Seq::<SentPacket>::empty());
        }
        while i < acked.len()
            invariant
                self.paths == old(self).paths,
                i <= acked@.len(),
                self.wf(),
                self.frames_kept_np(*old(self)),
                pend_of(self.pend@, k) == msum(base, rec_pieces(acked@.subrange(i as int, acked@.len() as int))),
                pend_kept_but(old(self).pend@, self.pend@, k),
                self.n_live() <= old(self).n_live(),
                acked@ == acked_of(a@, old(self).sent(k).inflight_spec()),
                b0 == old(bud).n(),
                b0 >= (old(self).n_live() + 1) * c_gc() + c_ack_part() * rec_frames(acked@),
                b0 - bud.n() <= (old(self).n_live() - self.n_live()) * c_gc() + c_ack_part() * rec_frames(acked@.take(i as int)),
            decreases acked@.len() - i,
        {
            proof {
                lemma_pend_rec_step(acked@, i as int, base);
            }
            let ghost n0 = self.n_live();
            let ghost u0 = bud.n();
            proof {
                lemma_rec_frames_take(acked@, i as int);
                lemma_rec_frames_le(acked@, i as int + 1);
                lemma_ack_room(b0, u0, old(self).n_live(), n0, c_gc(), c_ack_part(), rec_frames(acked@),
                    rec_frames(acked@.take(i as int)), acked@[i as int].frames@.len());
            }
            self.on_acked_record_b(
                k,
                acked[i].frames.as_slice(),
                Ghost(msum(base, rec_pieces(acked@.subrange(i as int + 1, acked@.len() as int)))),
                Tracked(bud),
            );
            proof {
                lemma_ack_step(b0, u0, bud.n(), old(self).n_live(), n0, self.n_live(), c_gc(), c_ack_part(),
                    rec_frames(acked@.take(i as int)), acked@[i as int].frames@.len());
            }
            i += 1;
        }
        proof {
            assert(acked@.take(acked@.len() as int) =~= acked@);
            lemma_pend_end(Seq::<SpecFrame>::empty(), acked@, base);
            lemma_pend_kept(old(self).pend@, self.pend@, k);
        }
        Ok(())
    }

    #[verifier::spinoff_prover]
    pub(super) fn on_acked_record_b(&mut self, k: PacketKind, frames: &[Frame], Ghost(rest): Ghost<Multiset<PieceKey>>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            pend_of(old(self).pend@, k) == frame_pieces(frames_view(frames@)).add(rest),
            old(bud).n() >= (old(self).n_live() + 1) * c_gc() + c_ack_part() * frames@.len(),
        ensures
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept_np(*old(self)),
            final(self).pend@ == pend_with(old(self).pend@, k, rest),
            final(self).n_live() <= old(self).n_live(),
            old(bud).n() - final(bud).n() <= (old(self).n_live() - final(self).n_live()) * c_gc() + c_ack_part() * frames@.len(),
    {
        let ghost b0 = bud.n();
        let ghost fv = frames_view(frames@);
        let mut j: usize = 0;
        proof {
            assert(fv.subrange(0, fv.len() as int) =~= fv);
        }
        // D10 (b): `pend` is the pieces of the frames not yet reported, then `rest`.
        while j < frames.len()
            invariant
                self.paths == old(self).paths,
                j <= frames@.len(),
                fv == frames_view(frames@),
                self.wf(),
                self.frames_kept_np(*old(self)),
                pend_of(self.pend@, k) == msum(frame_pieces(fv.subrange(j as int, fv.len() as int)), rest),
                pend_kept_but(old(self).pend@, self.pend@, k),
                self.n_live() <= old(self).n_live(),
                b0 == old(bud).n(),
                b0 >= (old(self).n_live() + 1) * c_gc() + c_ack_part() * frames@.len(),
                b0 - bud.n() <= (old(self).n_live() - self.n_live()) * c_gc() + c_ack_part() * j,
            decreases frames@.len() - j,
        {
            proof {
                lemma_pend_step(fv, j as int, rest);
                assert(fv[j as int] == frames@[j as int]@);
            }
            let ghost n0 = self.n_live();
            let ghost u0 = bud.n();
            proof {
                lemma_ack_room(b0, u0, old(self).n_live(), n0, c_gc(), c_ack_part(), frames@.len() as nat, j as nat, 1);
            }
            self.on_acked_frame_b(k, &frames[j], Tracked(bud));
            proof {
                lemma_ack_step(b0, u0, bud.n(), old(self).n_live(), n0, self.n_live(), c_gc(), c_ack_part(), j as nat, 1);
            }
            j += 1;
        }
        proof {
            lemma_pend_end(fv, Seq::<SentPacket>::empty(), rest);
            lemma_pend_kept(old(self).pend@, self.pend@, k);
        }
    }
}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
impl Connection {
    /// `on_crypto_frame` on the Budget API. On `Err` the connection is already Closing with that code.
    //= https://www.rfc-editor.org/rfc/rfc9000#section-7.5
    //# If an endpoint does not expand its buffer, it MUST close
    //# the connection with a CRYPTO_BUFFER_EXCEEDED error code.
    #[verifier::spinoff_prover]
    pub(super) fn on_crypto_frame_b(&mut self, k: PacketKind, offset: u64, data: &[u8], now: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), u64>)
        requires
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).live(k),
            offset + data@.len() <= VARINT_MAX,
            old(bud).n() >= c_crypto(data@.len()),
        ensures
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept_g(*old(self), data@.len()),
            r matches Err(c) ==> c <= VARINT_MAX,
            r matches Err(c) ==> c == CRYPTO_BUFFER_EXCEEDED && crypto_allowed_err(
                old(self).crx_spec(k),
                offset,
                data@.len(),
                c,
            ),
            crypto_allowed_err(old(self).crx_spec(k), offset, data@.len(), CRYPTO_BUFFER_EXCEEDED) ==> r
                == Err::<(), u64>(CRYPTO_BUFFER_EXCEEDED),
            old(self).phase_spec() is Open && crypto_allowed_err(
                old(self).crx_spec(k),
                offset,
                data@.len(),
                CRYPTO_BUFFER_EXCEEDED,
            ) ==> final(self).phase_spec() is Closing && final(self).close_spec() == Some(
                (false, CRYPTO_BUFFER_EXCEEDED, Seq::<u8>::empty()),
            ),
            r is Err ==> !(final(self).phase_spec() is Open),
            // The level's store: its walk and insert (`CryptoStream::on_crypto_c`, 9b2 Task 10d item 1).
            old(bud).n() - final(bud).n() <= c_crypto(data@.len()),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
    {
        let pto = self.pto();
        let r = self.store_crypto_b(k, offset, data, Tracked(bud));
        if let Err(c) = r {
            self.close_crypto_err(c, now, pto);
            return Err(c);
        }
        Ok(())
    }

    pub(super) fn store_crypto_b(&mut self, k: PacketKind, offset: u64, data: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), u64>)
        requires
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).live(k),
            offset + data@.len() <= VARINT_MAX,
            old(bud).n() >= c_crypto(data@.len()),
        ensures
            final(self).wf(),
            *final(self) == (Connection {
                crx_i: final(self).crx_i,
                crx_h: final(self).crx_h,
                crx_1: final(self).crx_1,
                ..*old(self)
            }),
            final(self).frames_kept_g(*old(self), data@.len()),
            r is Err <==> crypto_allowed_err(old(self).crx_spec(k), offset, data@.len(), CRYPTO_BUFFER_EXCEEDED),
            r is Err ==> r == Err::<(), u64>(CRYPTO_BUFFER_EXCEEDED) && *final(self) == *old(self),
            old(bud).n() - final(bud).n() <= c_crypto(data@.len()),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        proof {
            reveal(crate::crx::crx_ok);
        }
        let r = match k {
            PacketKind::Initial => self.crx_i.on_crypto_c_b(offset, data, Tracked(bud)),
            PacketKind::Handshake => self.crx_h.on_crypto_c_b(offset, data, Tracked(bud)),
            PacketKind::OneRtt => self.crx_1.on_crypto_c_b(offset, data, Tracked(bud)),
        };
        proof {
            lemma_backlog3(old(self).crx_i, old(self).crx_h, old(self).crx_1);
            lemma_backlog3(self.crx_i, self.crx_h, self.crx_1);
        }
        r
    }

    #[verifier::spinoff_prover]
    pub(super) fn on_stream_frame_b(&mut self, f: &Frame, now: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), u64>)
        requires
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).streams is Some,
            frame_wf(f@),
            is_stream_layer_frame(f@),
            old(bud).n() >= c_srx(f@),
        ensures
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            r matches Err(c) ==> c <= VARINT_MAX,
            r is Err ==> !(final(self).phase_spec() is Open) && final(self).streams is None,
            // The frame's stream work (`Streams::on_frame`, 9b2 Task 10d items 4 and 5).
            old(bud).n() - final(bud).n() <= c_srx(f@),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self)),
            // H34F-R14: the events appended weigh at most the frame's load.
            Connection::ev_load(*old(self), *final(self)) <= frame_load(f@),
    {
        // Before `Streams::on_frame`: after its `Err`, `wf` no longer holds.
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let pto = self.pto();
        let ghost s0 = self.streams->0;
        let r = match &mut self.streams {
            Some(s) => s.on_frame_b(f, &mut self.events, Tracked(bud)),
            None => Ok(()),
        };
        proof {
            // H34F-R15: the queue still matches the streams (`Streams::on_frame_b` is a `peer_step`, Err or not).
            Connection::lemma_ev_plain(*old(self), *self);
        }
        if let Err(c) = r {
            proof {
                lemma_frame_err(s0, f@, r);
            }
            let none: Vec<u8> = Vec::new();
            self.lc.enter_closing(now, pto, false, c, none.as_slice());
            self.bury_streams();
            proof {
                Connection::lemma_streams_conn(*old(self), *self);
                assert(Connection::no_revival(*old(self), *self));
            }
            return Err(c);
        }
        proof {
            // D10 (b): `post_rest`'s `tx_kept_but`: only reset streams' flights changed, new streams' are empty.
            Connection::lemma_streams_conn(*old(self), *self);
        }
        Ok(())
    }
}

} // verus!
