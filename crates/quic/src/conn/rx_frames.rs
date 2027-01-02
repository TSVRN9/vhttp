//! Receive: per-frame-family handlers (ACK, CRYPTO, STREAM, CID).

use super::*;

verus! {

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed, crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

/// What the refusal of a frame reads (`allowed_conn_frame_err`): what we sent and advertised, and what we received.
pub(super) ghost struct RxLimits {
    /// The packet number space's next packet number.
    pub next_pn: u64,
    /// The encryption level's CRYPTO stream.
    pub crx: CryptoStream,
    pub peer_cids: PeerCids,
    /// The active_connection_id_limit we advertised.
    pub cid_limit: u64,
    /// The largest sequence number of a CID we sent.
    pub max_seq_sent: u64,
    /// The CIDs we issued, not retired.
    pub local_active: Seq<LocalEntry>,
    pub streams: Streams,
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
//# After processing a NEW_CONNECTION_ID frame and
//# adding and retiring active connection IDs, if the number of active
//# connection IDs exceeds the value advertised in its
//# active_connection_id_limit transport parameter, an endpoint MUST
//# close the connection with an error of type CONNECTION_ID_LIMIT_ERROR.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.16
//# Receipt of a RETIRE_CONNECTION_ID frame containing a sequence number
//# greater than any previously sent to the peer MUST be treated as a
//# connection error of type PROTOCOL_VIOLATION.
/// Rule 5 on the dispatcher: the frame `f`, in a packet to `dcid`, closes a connection at `q` with `c`, one
/// rule per frame kind: an ACK of a packet not sent (RFC 9000 §13.1), CRYPTO past the buffer (§7.5), the stream table and
/// the flow-control and final-size rules (§4.1, §4.5, §4.6, §19.4-§19.13), and the CID rules (§5.1.1, §19.15, §19.16). No
/// other frame that parses closes with an error.
#[verifier::opaque]
pub(super) open(super) spec fn allowed_conn_frame_err(q: RxLimits, dcid: Seq<u8>, f: SpecFrame, c: u64) -> bool {
    match f {
        SpecFrame::Ack(a) => c == PROTOCOL_VIOLATION && crate::sent_store::allowed_ack_largest_err(
            a.largest,  // rfc-quantity: a.largest: the ACK frame's Largest Acknowledged field (RFC 9000 §19.3)
            q.next_pn,  // rfc-quantity: q.next_pn: the space's next packet number (RFC 9000 §12.3): every number below it was sent or skipped, none at or above it
        ),
        SpecFrame::Crypto { offset, data } => crypto_allowed_err(
            q.crx,  // rfc-quantity: q.crx: the CRYPTO stream of the packet's encryption level, whose frames received crypto_allowed_err reads (RFC 9000 §7.5)
            offset,
            data.len(),
            c,
        ),
        SpecFrame::NewConnectionId { seq, retire_prior_to, cid, reset_token } => allowed_new_cid_err(
            q.peer_cids,  // rfc-quantity: q.peer_cids: the CIDs the peer issued (RFC 9000 §5.1.1)
            seq,
            retire_prior_to,
            cid,
            reset_token,
            q.cid_limit,  // rfc-quantity: q.cid_limit: the active_connection_id_limit we advertised (RFC 9000 §18.2)
            c,
        ),
        SpecFrame::RetireConnectionId(seq) => allowed_retire_cid_err(
            q.max_seq_sent,  // rfc-quantity: q.max_seq_sent: the largest sequence number of a CID we sent the peer (RFC 9000 §19.16)
            q.local_active,  // rfc-quantity: q.local_active: the CIDs we issued that the peer has not retired (RFC 9000 §5.1.1)
            seq,
            dcid,
            c,
        ),
        _ => is_stream_layer_frame(f) && allowed_conn_stream_err(
            q.streams,  // rfc-quantity: q.streams: the streams, whose limits sent and frames received the stream rules read (RFC 9000 §4, §19)
            f,
            c,
        ),
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.6
//# Endpoints MUST NOT exceed the limit set by their peer.  An endpoint
//# that receives a frame with a stream ID exceeding the limit it has
//# sent MUST treat this as a connection error of type
//# STREAM_LIMIT_ERROR; see Section 11 for details on error handling.
/// Rule 5: a stream-layer frame's error, from the direction, creation and limit table or, for STREAM and RESET_STREAM, the
/// stream's flow control and final size.
pub(super) open(super) spec fn allowed_conn_stream_err(s: Streams, f: SpecFrame, c: u64) -> bool {
    let id = frame_stream_id(f)->0;
    ||| stream_check_allowed_err(
        s.ids_spec(),  // rfc-quantity: s.ids_spec(): the stream IDs we opened and the MAX_STREAMS limits we sent (RFC 9000 §4.6)
        f,
        c,
    )
    ||| frame_recv_in(f) is Some
        && !s.is_removed(id)  // rfc-quantity: s.is_removed(id): the stream is closed and its state dropped, where the errors are "not mandatory" (RFC 9000 §4.5)
        && recv_allowed_err(
        s.rx_window(id),  // rfc-quantity: s.rx_window(id): the initial_max_stream_data_* we advertised for this kind of stream (RFC 9000 §18.2)
        s.rx_trace(id),  // rfc-quantity: s.rx_trace(id): the STREAM and RESET_STREAM frames received on the stream, and the MAX_STREAM_DATA sent (RFC 9000 §4.1, §4.5)
        frame_end(f),
        0,
        frame_final(f),
        s.conn_room() as nat,  // rfc-quantity: s.conn_room(): the MAX_DATA we sent less the credit every stream consumed, lemma_conn_credit (RFC 9000 §4.1, §19.9)
        c,
    )
}

/// `on_frame_b`'s two clauses on its result `r`, both ways: the frame is refused iff its kind's rule says so, with that
/// rule's code. The lemmas below give it from what each kind's handler ensures (stated apart for the rlimit).
pub(super) open(super) spec fn verdict_ok(q: RxLimits, dcid: Seq<u8>, f: SpecFrame, r: Result<(), u64>) -> bool {
    &&& r matches Err(c) ==> allowed_conn_frame_err(q, dcid, f, c)
    &&& (exists|c: u64| #[trigger] allowed_conn_frame_err(q, dcid, f, c)) ==> r is Err
}

/// A frame with no rule is taken.
pub(super) proof fn lemma_verdict_none(q: RxLimits, dcid: Seq<u8>, f: SpecFrame)
    requires
        f is Padding || f is Ping || f is HandshakeDone || f is ConnectionClose || f is PathChallenge,
    ensures
        verdict_ok(q, dcid, f, Ok(())),
{
    reveal(allowed_conn_frame_err);
}

pub(super) proof fn lemma_verdict_rec(q: RxLimits, dcid: Seq<u8>, f: SpecFrame, r: Result<(), u64>)
    requires
        f is Ack || f is PathResponse,
        r is Err ==> r == Err::<(), u64>(PROTOCOL_VIOLATION),
        r is Err <==> f is Ack && crate::sent_store::allowed_ack_largest_err(f->Ack_0.largest, q.next_pn),
    ensures
        verdict_ok(q, dcid, f, r),
{
    reveal(allowed_conn_frame_err);
}

pub(super) proof fn lemma_verdict_crypto(q: RxLimits, dcid: Seq<u8>, f: SpecFrame, r: Result<(), u64>)
    requires
        f matches SpecFrame::Crypto { offset, data } && {
            &&& r matches Err(c) ==> c == CRYPTO_BUFFER_EXCEEDED && crypto_allowed_err(q.crx, offset, data.len(), c)
            &&& crypto_allowed_err(q.crx, offset, data.len(), CRYPTO_BUFFER_EXCEEDED) ==> r is Err
        },
    ensures
        verdict_ok(q, dcid, f, r),
{
    reveal(allowed_conn_frame_err);
}

pub(super) proof fn lemma_verdict_stream(q: RxLimits, dcid: Seq<u8>, f: SpecFrame, r: Result<(), u64>)
    requires
        is_stream_layer_frame(f),
        r matches Err(c) ==> allowed_conn_stream_err(q.streams, f, c),
        (exists|c: u64| #[trigger] allowed_conn_stream_err(q.streams, f, c)) ==> r is Err,
    ensures
        verdict_ok(q, dcid, f, r),
{
    reveal(allowed_conn_frame_err);
    if exists|c: u64| #[trigger] allowed_conn_frame_err(q, dcid, f, c) {
        let c = choose|c: u64| #[trigger] allowed_conn_frame_err(q, dcid, f, c);
        assert(allowed_conn_stream_err(q.streams, f, c));
    }
}

/// The CID rules read none of the limits that depend on the packet's space.
pub(super) proof fn lemma_verdict_cid(q: RxLimits, q1: RxLimits, dcid: Seq<u8>, f: SpecFrame, r: Result<(), u64>)
    requires
        f is NewConnectionId || f is RetireConnectionId,
        q == (RxLimits { next_pn: q.next_pn, crx: q.crx, ..q1 }),
        verdict_ok(q1, dcid, f, r),
    ensures
        verdict_ok(q, dcid, f, r),
{
    reveal(allowed_conn_frame_err);
    if exists|c: u64| #[trigger] allowed_conn_frame_err(q, dcid, f, c) {
        let c = choose|c: u64| #[trigger] allowed_conn_frame_err(q, dcid, f, c);
        assert(allowed_conn_frame_err(q1, dcid, f, c));
    }
}

/// `allowed_conn_frame_err` is not vacuous: PING is never refused.
proof fn lemma_allowed_conn_frame_err_rejects(q: RxLimits, dcid: Seq<u8>, c: u64)
    ensures
        !allowed_conn_frame_err(q, dcid, SpecFrame::Ping, c),
{
    reveal(allowed_conn_frame_err);
}

/// `allowed_conn_stream_err` is not vacuous: MAX_DATA names no stream and is never refused.
proof fn lemma_allowed_conn_stream_err_rejects(s: Streams, v: u64, c: u64)
    ensures
        !allowed_conn_stream_err(s, SpecFrame::MaxData(v), c),
{
}

impl Connection {

    /// The quantities a frame in a packet of kind `k` is judged by.
    pub(super) open(super) spec fn rx_limits(&self, k: PacketKind) -> RxLimits {
        RxLimits {
            next_pn: self.sent(k).next_pn_spec(),
            crx: self.crx_spec(k),
            peer_cids: self.peer_cids,
            cid_limit: self.local_tp.active_connection_id_limit,
            max_seq_sent: self.local_cids.max_sent_spec(),
            local_active: self.local_cids.active_spec(),
            streams: self.streams->0,
        }
    }

    /// `on_crypto_frame`'s close on CRYPTO_BUFFER_EXCEEDED: Closing with that code and no reason, the streams buried
    /// (split for the rlimit).
    //= https://www.rfc-editor.org/rfc/rfc9000#section-7.5
    //# If an endpoint does not expand its buffer, it MUST close
    //# the connection with a CRYPTO_BUFFER_EXCEEDED error code.
    pub(super) fn close_crypto_err(&mut self, c: u64, now: u64, pto: u64)
        requires
            old(self).wf(),
            old(self).phase_spec() is Open,
            c == CRYPTO_BUFFER_EXCEEDED,
            pto == old(self).pto_spec(),
            now == old(self).now,
        ensures
            Connection::shut_rx(*old(self), *final(self)),
            final(self).wf(),
            *final(self) == (Connection { lc: final(self).lc, streams: None, dead: final(self).dead, ..*old(self) }),
            final(self).phase_spec() is Closing,
            final(self).close_spec() == Some((false, CRYPTO_BUFFER_EXCEEDED, Seq::<u8>::empty())),
            final(self).dead_measure() <= old(self).dead_measure() + old(self).streams_measure() + max_entries() + 1,
            Connection::rs_left(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let none: Vec<u8> = Vec::new();
        proof {
            assert(none@.take(0) =~= Seq::<u8>::empty());
            self.lemma_pto_spec_pos();
        }
        self.lc.enter_closing(now, pto, false, c, none.as_slice());
        let ghost cs = *self;
        self.bury_streams();
        proof {
            Connection::lemma_streams_conn(cs, *self);
        }
    }

    /// After a NEW_CONNECTION_ID: the paths off the IDs it retired, then the IDs owed (split from `on_cid_frame` for the rlimit).
    /// With no ID left for the active path it only marks: a later frame of the packet may give one (`settle_stranding`).
    #[verifier::spinoff_prover]
    fn settle_ids(&mut self, rand: &[u8; RAND_LEN], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_rw_stale() + c_owed(),
            old(self).wf_rest(),
            old(self).dcids_weak(),
        ensures
            final(bud).asked() <= old(bud).asked() + 10 * crate::ask::m_cid() + 1280,
            old(bud).n() - final(bud).n() <= c_rw_stale() + c_owed(),
            final(self).lc == old(self).lc,
            old(self).not_stale(old(self).paths.active_spec()) ==> !final(self).pend@.stranding,
            // Marked, what `assign_owed` would have used is left for the packet's end.
            final(self).pend@.stranding ==> final(bud).asked() <= old(bud).asked() + 8 * crate::ask::m_cid() + 640
                && old(bud).n() - final(bud).n() <= c_rw_stale()
                && crate::api_spec::p10a::all_used(final(self).peer_cids.entries()) && final(self).two_paths(),
            final(self).pend@.stranding ==> old(self).id_stuck(),
            Connection::n9_from(*old(self), *final(self), rand@),
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_marked(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
            Connection::rx_quiet_any(*old(self), *final(self)),
            Connection::crx_kept(*old(self), *final(self)),
            Connection::n9_kept(Connection { spin: final(self).spin, ..*old(self) }, *final(self)),
            peer_ids_same(old(self).peer_cids, final(self).peer_cids),
            rets_kept(old(self).peer_cids, final(self).peer_cids),
            final(self).chal_used == old(self).chal_used,
    {
        let ghost n0 = *self;
        let marked = self.rewrite_stale(rand, Tracked(bud));
        let ghost s1 = *self;
        // The DCIDs owed are not shared out while the active path has none to send with: the packet's end decides.
        if !marked && !self.is_closed() {
            self.assign_owed(Tracked(bud));
        }
        proof {
            crate::api_spec::path_heard::lemma_tr_trans(n0.paths, s1.paths, self.paths);
        }
    }

    /// NEW_CONNECTION_ID or RETIRE_CONNECTION_ID, in a packet with this DCID.
    #[verifier::spinoff_prover]
    pub(super) fn on_cid_frame(&mut self, dcid: &[u8], f: &Frame, rand: &[u8; RAND_LEN], Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), u64>)
        requires
            !(old(self).phase_spec() is Closed),
            old(bud).n() >= c_frame(f@),
            old(self).wf(),
            frame_wf(f@),
            f@ is NewConnectionId || f@ is RetireConnectionId,
            dcid@.len() <= MAX_CID_LEN,
        ensures
            // Only a NEW_CONNECTION_ID moves the connection (RFC 9000 §5.1.2).
            f@ is RetireConnectionId ==> final(self).paths.active_spec() == old(self).paths.active_spec(),
            final(bud).asked() <= old(bud).asked() + 11 * crate::ask::m_cid() + 1280,
            old(bud).n() - final(bud).n() <= c_frame(f@),
            // No frame closes for want of an ID: the packet's end does (`settle_stranding`).
            final(self).lc == old(self).lc,
            // T4: the verdict, and what moved (frame_stop.rs).
            old(self).phase_spec() is Open ==> forall|k: PacketKind| #[trigger] Connection::frame_judged(*old(self), *final(self), k, dcid@, f@, r),
            // §9.3: the challenges of the datagram's end (`ask_moved`) keep their slices.
            final(self).chal_used == old(self).chal_used,
            old(self).chal_used <= 2 ==> final(self).chal_used <= 2,
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_marked(*old(self)),
            // Only a frame that has us retire leaves the mark, with what it did not use of its budgets (`take_frames_b`).
            final(self).pend@.stranding && !old(self).pend@.stranding ==> (f@ matches SpecFrame::NewConnectionId { retire_prior_to, .. } && retire_prior_to > 0) && r is Ok,
            final(self).pend@.stranding && !old(self).pend@.stranding ==> super::frame_stop::raises(old(self).peer_cids.largest_rpt_spec(), f@)
                && super::frame_stop::frame_repeats(old(self).peer_cids.received_cids(), f@),
            f@ is NewConnectionId && final(self).pend@.stranding ==> final(bud).asked() <= old(bud).asked() + 9 * crate::ask::m_cid() + 640
                && old(bud).n() - final(bud).n() + c_owed() + crate::cid::c_pc_walk() <= c_frame(f@),
            f@ is NewConnectionId ==> old(bud).n() - final(bud).n() + crate::cid::c_pc_walk() <= c_frame(f@),
            old(self).strand_ready() ==> final(self).strand_ready(),
            !(f@ is NewConnectionId) ==> final(self).pend@.stranding == old(self).pend@.stranding,
            r matches Err(c) ==> c <= VARINT_MAX,
            // Rule 5, both ways (RFC 9000 §5.1.1, §19.15, §19.16).
            r matches Err(c) ==> allowed_conn_frame_err(old(self).rx_limits(PacketKind::OneRtt), dcid@, f@, c),
            (exists|c: u64| #[trigger] allowed_conn_frame_err(old(self).rx_limits(PacketKind::OneRtt), dcid@, f@, c)) ==> r is Err,
            Connection::rs_left(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet_any(*old(self), *final(self)),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand@),
    {
        proof { reveal(Connection::strand_ready); }
        proof { reveal(allowed_conn_frame_err); }
        proof { reveal(parts::wf_parts); }
        match f {
            Frame::NewConnectionId { seq, retire_prior_to, cid, reset_token } => self.on_new_cid_frame(
                Ghost(dcid@),
                *seq,
                *retire_prior_to,
                cid.as_slice(),
                *reset_token,
                rand,
                Tracked(bud),
            ),
            Frame::RetireConnectionId(s) => self.on_retire_frame(dcid, *s, rand, Tracked(bud)),
            _ => Ok(()),
        }
    }

    /// A NEW_CONNECTION_ID that breaks no rule, and closes at most for want of an ID to send with.
    proof fn lemma_judged_new_cid(o: Connection, c: Connection, seq: u64, rpt: u64, cid: Seq<u8>, token: Seq<u8>)
        requires
            frame_wf(SpecFrame::NewConnectionId { seq, retire_prior_to: rpt, cid, reset_token: token }),
            new_cid_stop(o.peer_cids, o.rxq().cid_limit, seq, rpt, cid, token) is None,
            new_cid_moves(o.peer_cids, o.rxq().cid_limit, seq, rpt, cid, token, c.peer_cids),
            c.phase_spec() is Open ==> c.rxq() == (RxQ { peer_cids: c.peer_cids, ..o.rxq() }),
            !(c.phase_spec() is Open) ==> rpt > 0 && rpt > o.peer_cids.largest_rpt_spec() && !(c.phase_spec() is Draining) && c.close_spec() is None
                && super::frame_stop::frame_repeats(o.peer_cids.received_cids(), SpecFrame::NewConnectionId { seq, retire_prior_to: rpt, cid, reset_token: token }),
        ensures
            forall|k: PacketKind, d: Seq<u8>| #[trigger] Connection::frame_judged(o, c, k, d,
                SpecFrame::NewConnectionId { seq, retire_prior_to: rpt, cid, reset_token: token }, Ok(())),
    {
        super::frame_stop::lemma_given_new(o.peer_cids, o.rxq().cid_limit, seq, rpt, cid, token, c.peer_cids);
        reveal(Connection::frame_judged);
        reveal(frame_stop);
        reveal(frame_moves);
    }

    /// `on_cid_frame` for NEW_CONNECTION_ID, in a packet with the DCID `dcid`.
    #[verifier::spinoff_prover]
    fn on_new_cid_frame(&mut self, Ghost(dcid): Ghost<Seq<u8>>, seq: u64, retire_prior_to: u64, cid: &[u8], reset_token: [u8; 16], rand: &[u8; RAND_LEN],
        Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), u64>)
        requires
            !(old(self).phase_spec() is Closed),
            old(bud).n() >= c_frame(SpecFrame::NewConnectionId { seq, retire_prior_to, cid: cid@, reset_token: reset_token@ }),
            old(self).wf(),
            frame_wf(SpecFrame::NewConnectionId { seq, retire_prior_to, cid: cid@, reset_token: reset_token@ }),
            dcid.len() <= MAX_CID_LEN,
        ensures
            final(bud).asked() <= old(bud).asked() + 11 * crate::ask::m_cid() + 1280,
            old(bud).n() - final(bud).n() <= c_frame(SpecFrame::NewConnectionId { seq, retire_prior_to, cid: cid@, reset_token: reset_token@ }),
            // No frame closes for want of an ID: the packet's end does (`settle_stranding`).
            final(self).lc == old(self).lc,
            // T4: the verdict, and what moved (frame_stop.rs).
            old(self).phase_spec() is Open ==> forall|k: PacketKind| #[trigger] Connection::frame_judged(*old(self), *final(self), k, dcid, SpecFrame::NewConnectionId { seq, retire_prior_to, cid: cid@, reset_token: reset_token@ }, r),
            // §9.3: the challenges of the datagram's end (`ask_moved`) keep their slices.
            final(self).chal_used == old(self).chal_used,
            old(self).chal_used <= 2 ==> final(self).chal_used <= 2,
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_marked(*old(self)),
            // Only a frame that has us retire leaves the mark, with what it did not use of its budgets (`take_frames_b`).
            final(self).pend@.stranding && !old(self).pend@.stranding ==> retire_prior_to > 0 && r is Ok,
            // .. and only one that retires more than before and repeats a number or an ID the client had given can leave none to send with.
            final(self).pend@.stranding && !old(self).pend@.stranding ==> super::frame_stop::raises(old(self).peer_cids.largest_rpt_spec(), SpecFrame::NewConnectionId { seq, retire_prior_to, cid: cid@, reset_token: reset_token@ })
                && super::frame_stop::frame_repeats(old(self).peer_cids.received_cids(), SpecFrame::NewConnectionId { seq, retire_prior_to, cid: cid@, reset_token: reset_token@ }),
            final(self).pend@.stranding ==> final(bud).asked() <= old(bud).asked() + 9 * crate::ask::m_cid() + 640
                && old(bud).n() - final(bud).n() + c_owed() + crate::cid::c_pc_walk() <= c_frame(SpecFrame::NewConnectionId { seq, retire_prior_to, cid: cid@, reset_token: reset_token@ }),
            old(bud).n() - final(bud).n() + crate::cid::c_pc_walk() <= c_frame(SpecFrame::NewConnectionId { seq, retire_prior_to, cid: cid@, reset_token: reset_token@ }),
            old(self).strand_ready() ==> final(self).strand_ready(),
            r matches Err(c) ==> c <= VARINT_MAX,
            // Rule 5, both ways (RFC 9000 §5.1.1, §19.15, §19.16).
            r matches Err(c) ==> allowed_conn_frame_err(old(self).rx_limits(PacketKind::OneRtt), dcid, SpecFrame::NewConnectionId { seq, retire_prior_to, cid: cid@, reset_token: reset_token@ }, c),
            (exists|c: u64| #[trigger] allowed_conn_frame_err(old(self).rx_limits(PacketKind::OneRtt), dcid, SpecFrame::NewConnectionId { seq, retire_prior_to, cid: cid@, reset_token: reset_token@ }, c)) ==> r is Err,
            Connection::rs_left(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet_any(*old(self), *final(self)),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand@),
    {
        proof { reveal(Connection::strand_ready); }
        proof { reveal(allowed_conn_frame_err); }
        proof { reveal(parts::wf_parts); }
        let ghost s0 = *self;
        let limit = self.local_tp.active_connection_id_limit;
        let r = self.peer_cids.on_new_cid(
            seq,
            retire_prior_to,
            cid,
            reset_token,
            limit,
            Tracked(bud),
        );
        if let Err(c) = r {
            proof {
                assert forall|k: PacketKind| s0.phase_spec() is Open implies #[trigger] Connection::frame_judged(s0, *self, k, dcid, SpecFrame::NewConnectionId { seq, retire_prior_to, cid: cid@, reset_token: reset_token@ }, Err(c)) by {
                    reveal(Connection::frame_judged);
                    reveal(super::frame_stop::given_by);
                    reveal(frame_stop);
                }
            }
            return Err(c);
        }
        let ghost n0 = *self;
        // A retired ID that the active path holds may come again under a new number: it has been used.
        proof {
            assert(self.paths.wf()) by { reveal(parts::wf_parts); }
            self.paths.lemma_wf();
        }
        let a = self.paths.active();
        let ghost e0 = self.peer_cids.entries();
        if let Some(d) = self.paths.dcid(a) {
            self.peer_cids.use_this(d, Tracked(bud));
            proof {
                let e1 = self.peer_cids.entries();
                assert forall|i: int| 0 <= i < e0.len() implies (#[trigger] e1[i]).0 == e0[i].0 && e1[i].4 == e0[i].4 by {}
            }
        }
        proof {
            // The used mark moves no entry's number or send mark (`cid_went`).
            let e1 = self.peer_cids.entries();
            assert(e1.len() == e0.len());
            assert(forall|i: int| 0 <= i < e0.len() ==> (#[trigger] e1[i]).0 == e0[i].0 && e1[i].4 == e0[i].4);
            assert forall|s: u64| crate::cid_went::went(e0, s) implies #[trigger] crate::cid_went::went(e1, s) by {
                reveal(crate::cid_went::went);
                let i = choose|i: int| 0 <= i < e0.len() && (#[trigger] e0[i]).0 == s && e0[i].4 != 0;
                assert(e1[i].0 == s && e1[i].4 == e0[i].4);
            }
            assert forall|s: u64, p: u64| crate::cid_went::went_on(e0, s, p) implies crate::cid_went::went_on(e1, s, p) by {
                reveal(crate::cid_went::went_on);
                let i = choose|i: int| 0 <= i < e0.len() && (#[trigger] e0[i]).0 == s && crate::cid::sent_on(e0[i].4, p);
                assert(e1[i].0 == s && e1[i].4 == e0[i].4);
            }
            assert(crate::conn::stream_count::peer_ids_same(n0.peer_cids, self.peer_cids));
        }
        proof {
            self.lemma_after_new_cid(s0, n0.peer_cids);
            assert(s0.phase_spec() is Open ==> s0.close_spec() is None) by {
                reveal(parts::wf_parts);
                s0.lc.lemma_open_no_close();
            }
        }
        let ghost u0 = *self;
        proof {
            if retire_prior_to == 0 && !s0.pend@.stranding && !s0.closed_spec() {
                s0.lemma_weak_of_wf();
                s0.paths.lemma_wf();
                assert(s0.not_stale(s0.paths.active_spec()));
                assert(u0.not_stale(u0.paths.active_spec()));
            }
        }
        self.settle_ids(rand, Tracked(bud));
        proof {
            crate::api_spec::path_heard::lemma_tr_trans(s0.paths, u0.paths, self.paths);
            reveal(parts::wf_parts);
            assert(n0.peer_cids.retire_pending_spec() =~= s0.peer_cids.retire_pending_spec() + crate::cid::seq_range(
                s0.peer_cids.largest_rpt_spec(), retire_prior_to));
            super::frame_stop::lemma_new_cid_moves(s0.peer_cids, limit, seq, retire_prior_to, cid@, reset_token, n0.peer_cids, self.peer_cids);
            if self.pend@.stranding && !s0.pend@.stranding {
                if retire_prior_to <= s0.peer_cids.largest_rpt_spec() {
                    assert(s0.peer_cids.wf() && s0.paths.wf()) by { reveal(parts::wf_parts); }
                    s0.lemma_weak_of_wf();
                    s0.paths.lemma_wf();
                    assert(s0.not_stale(s0.paths.active_spec()));
                    assert(u0.not_stale(u0.paths.active_spec()));
                    assert(false);
                }
                Connection::lemma_mark_repeats(s0, n0, u0, seq, retire_prior_to, cid@, reset_token);
            }
            if s0.phase_spec() is Open {
                Connection::lemma_judged_new_cid(s0, *self, seq, retire_prior_to, cid@, reset_token@);
            }
        }
        Ok(())
    }

    /// `on_new_cid_frame`'s mark (apart for the rlimit): `o` before the frame, `n` after `on_new_cid`, `m` after the used mark.
    #[verifier::spinoff_prover]
    proof fn lemma_mark_repeats(o: Connection, n: Connection, m: Connection, seq: u64, rpt: u64, cid: Seq<u8>, token: [u8; 16])
        requires
            o.wf(),
            !o.closed_spec(),
            !o.pend@.stranding,
            n.peer_cids.wf(),
            m.peer_cids.wf(),
            m.paths == o.paths,
            entries_survive(o.peer_cids.entries(), n.peer_cids.entries()),
            m.peer_cids.received_cids() == n.peer_cids.received_cids(),
            m.peer_cids.current_spec() == n.peer_cids.current_spec(),
            m.peer_cids.entries().len() == n.peer_cids.entries().len(),
            forall|i: int| 0 <= i < n.peer_cids.entries().len() ==> #[trigger] m.peer_cids.entries()[i] == (n.peer_cids.entries()[i].0,
                n.peer_cids.entries()[i].1, n.peer_cids.entries()[i].2,
                n.peer_cids.entries()[i].3 || o.paths.path(o.paths.active_spec()).dcid == Some(n.peer_cids.entries()[i].1@), n.peer_cids.entries()[i].4),
            rpt > o.peer_cids.largest_rpt_spec(),
            seq >= rpt,
            n.peer_cids.received_cids() == if peer_has_seq(o.peer_cids.entries(), seq) || seq < o.peer_cids.largest_rpt_spec() || o.peer_cids.evicted(seq) {
                o.peer_cids.received_cids()
            } else {
                o.peer_cids.received_cids().insert(seq, (cid, Some(token)))
            },
            !peer_has_seq(o.peer_cids.entries(), seq) && !o.peer_cids.evicted(seq) ==> (n.peer_cids.current_spec() != seq ==> exists|i: int|
                0 <= i < n.peer_cids.entries().len() && !(#[trigger] n.peer_cids.entries()[i]).3),
            m.id_stuck(),
        ensures
            super::frame_stop::raises(o.peer_cids.largest_rpt_spec(), SpecFrame::NewConnectionId { seq, retire_prior_to: rpt, cid, reset_token: token@ }),
            super::frame_stop::frame_repeats(o.peer_cids.received_cids(), SpecFrame::NewConnectionId { seq, retire_prior_to: rpt, cid, reset_token: token@ }),
    {
        o.lemma_weak_of_wf();
        assert(o.peer_cids.wf() && o.paths.wf() && o.unused_unheld()) by { reveal(parts::wf_parts); }
        o.paths.lemma_wf();
        assert(o.paths.has(o.paths.active_spec()));
        assert forall|q: PathId| #[trigger] o.paths.has(q) implies (o.paths.path(q).dcid matches Some(c) ==> peer_has_cid(o.peer_cids.entries(), c)) by {
            assert(o.not_stale(q));
        }
        Connection::lemma_stuck_repeats(o, n, m, seq, rpt, cid, token);
    }

    /// We end a connection for want of an ID to send with only on a NEW_CONNECTION_ID that repeats a number or an ID the client had
    /// given: a new one of both is left unused, or becomes the one sent with, which no path holds (§5.1.2).
    proof fn lemma_stuck_repeats(o: Connection, n: Connection, m: Connection, seq: u64, rpt: u64, cid: Seq<u8>, token: [u8; 16])
        requires
            o.peer_cids.wf(),
            n.peer_cids.wf(),
            m.peer_cids.wf(),
            m.paths == o.paths,
            o.paths.has(o.paths.active_spec()),
            forall|k: int| 0 <= k < o.peer_cids.entries().len() && !(#[trigger] o.peer_cids.entries()[k]).3
                ==> o.paths.path(o.paths.active_spec()).dcid != Some(o.peer_cids.entries()[k].1@),
            entries_survive(o.peer_cids.entries(), n.peer_cids.entries()),
            // `m` is `n`, but that the entry holding the active path's ID is marked used.
            m.peer_cids.received_cids() == n.peer_cids.received_cids(),
            m.peer_cids.current_spec() == n.peer_cids.current_spec(),
            m.peer_cids.entries().len() == n.peer_cids.entries().len(),
            forall|i: int| 0 <= i < n.peer_cids.entries().len() ==> #[trigger] m.peer_cids.entries()[i] == (n.peer_cids.entries()[i].0,
                n.peer_cids.entries()[i].1, n.peer_cids.entries()[i].2,
                n.peer_cids.entries()[i].3 || o.paths.path(o.paths.active_spec()).dcid == Some(n.peer_cids.entries()[i].1@), n.peer_cids.entries()[i].4),
            forall|q: PathId| #[trigger] o.paths.has(q) ==> (o.paths.path(q).dcid matches Some(c) ==> peer_has_cid(o.peer_cids.entries(), c)),
            seq >= o.peer_cids.largest_rpt_spec(),
            n.peer_cids.received_cids() == if peer_has_seq(o.peer_cids.entries(), seq) || seq < o.peer_cids.largest_rpt_spec() || o.peer_cids.evicted(seq) {
                o.peer_cids.received_cids()
            } else {
                o.peer_cids.received_cids().insert(seq, (cid, Some(token)))
            },
            !peer_has_seq(o.peer_cids.entries(), seq) && !o.peer_cids.evicted(seq) ==> (n.peer_cids.current_spec() != seq ==> exists|i: int|
                0 <= i < n.peer_cids.entries().len() && !(#[trigger] n.peer_cids.entries()[i]).3),
            m.id_stuck(),
        ensures
            super::frame_stop::frame_repeats(o.peer_cids.received_cids(), SpecFrame::NewConnectionId { seq, retire_prior_to: rpt, cid, reset_token: token@ }),
    {
        o.peer_cids.lemma_wf();
        m.peer_cids.lemma_wf();
        let rc = o.peer_cids.received_cids();
        let e0 = o.peer_cids.entries();
        if peer_has_seq(e0, seq) {
            let i = choose|i: int| 0 <= i < e0.len() && (#[trigger] e0[i]).0 == seq;
            assert(rc.dom().contains(e0[i].0));
        } else if o.peer_cids.evicted(seq) {
            assert(rc.dom().contains(seq));
        } else {
            let e = m.peer_cids.entries();
            let (q, w) = choose|q: PathId, w: int| #![trigger m.paths.path(q), m.peer_cids.entries()[w]] m.paths.has(q)
                && 0 <= w < e.len() && e[w].0 == m.peer_cids.current_spec() && m.paths.path(q).dcid == Some(e[w].1@);
            n.peer_cids.lemma_wf();
            if m.peer_cids.current_spec() != seq {
                // The unused one is the entry the active path holds: the new one, with an ID had before.
                let i = choose|i: int| 0 <= i < n.peer_cids.entries().len() && !(#[trigger] n.peer_cids.entries()[i]).3;
                let ni = n.peer_cids.entries()[i];
                assert(m.peer_cids.entries()[i].3);
                let d = o.paths.path(o.paths.active_spec()).dcid.unwrap();
                assert(peer_has_cid(e0, d));
                let k = choose|k: int| 0 <= k < e0.len() && (#[trigger] e0[k]).1@ == d;
                assert(e0[k].1@ == ni.1@);
                assert(e0[k].0 == ni.0);
                assert(!e0[k].3);
                assert(false);
            }
            assert(m.peer_cids.current_spec() == seq);
            assert(m.peer_cids.received_cids()[e[w].0] == (e[w].1@, e[w].2));
            assert(e[w].1@ == cid);
            assert(o.paths.has(q));
            let j = choose|j: int| 0 <= j < e0.len() && (#[trigger] e0[j]).1@ == cid;
            assert(rc.dom().contains(e0[j].0) && rc[e0[j].0].0 == cid);
        }
    }

    /// `on_cid_frame` for RETIRE_CONNECTION_ID `s`.
    #[verifier::spinoff_prover]
    fn on_retire_frame(&mut self, dcid: &[u8], s: u64, rand: &[u8; RAND_LEN], Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), u64>)
        requires
            old(bud).n() >= c_frame(SpecFrame::RetireConnectionId(s)),
            old(self).wf(),
            dcid@.len() <= MAX_CID_LEN,
            crate::frame::frame_wf(SpecFrame::RetireConnectionId(s)),
        ensures
            final(bud).asked() <= old(bud).asked() + 32,
            old(bud).n() - final(bud).n() <= c_frame(SpecFrame::RetireConnectionId(s)),
            // T4: the verdict, and what moved (frame_stop.rs).
            old(self).phase_spec() is Open ==> forall|k: PacketKind| #[trigger] Connection::frame_judged(*old(self), *final(self), k, dcid@, SpecFrame::RetireConnectionId(s), r),
            final(self).phase_spec() is Closing ==> final(self).lc == old(self).lc,
            final(self).lc == old(self).lc,
            final(self).peer_cids == old(self).peer_cids,
            final(self).chal_used == old(self).chal_used,
            old(self).chal_used <= 2 ==> final(self).chal_used <= 2,
            final(self).amp_grew(*old(self)),
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            r matches Err(c) ==> c <= VARINT_MAX,
            r matches Err(c) ==> allowed_conn_frame_err(old(self).rx_limits(PacketKind::OneRtt), dcid@, SpecFrame::RetireConnectionId(s), c),
            (exists|c: u64| #[trigger] allowed_conn_frame_err(old(self).rx_limits(PacketKind::OneRtt), dcid@,
                SpecFrame::RetireConnectionId(s), c)) ==> r is Err,
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
            Connection::rx_quiet(*old(self), *final(self)),
            Connection::n9_from(*old(self), *final(self), rand@),
    {
        proof { reveal(allowed_conn_frame_err); }
        proof { reveal(parts::wf_parts); reveal(Connection::frame_judged); reveal(super::frame_stop::given_by); reveal(frame_stop); reveal(frame_moves); reveal(Connection::moved_cids); }
        match self.local_cids.on_retire(s, dcid, Tracked(bud)) {
        Err(c) => Err(c),
        Ok(None) => {
            proof {
                let l = old(self).local_cids;
                assert forall|e: LocalEntry| #[trigger] l.active_spec().contains(e) implies e.0 != s by {
                    let i = choose|i: int| 0 <= i < l.active_spec().len() && l.active_spec()[i] == e;
                    assert(l.active_spec()[i].0 == e.0);
                }
                l.lemma_wf();
                assert(crate::cid::id_ended(l, s));
                assert(local_retires(l, s, l));
            }
            Ok(())
        },
        Ok(Some(_)) => {
            // The CID stays routed: while the connection lives, a packet to it comes here and is dropped (`is_active`),
            // never answered with a Stateless Reset (RFC 9000 §11, §21.11).
            proof {
                reveal(parts::wf_cidq);
                crate::api_spec::ids_held::lemma_allowed_less(old(self).local_cids, self.local_cids, self.peer_tp);
            }
            // §5.1.1 SHOULD replace: the end of the datagram arms the redraw, due at once, and `on_timeout` draws.
            let ghost s1 = *self;
            proof {
                old(self).local_cids.lemma_wf();
                crate::cid::lemma_stay_same(self.local_cids, self.local_cids);
                assert(local_adds(s1.local_cids, self.local_cids));
                assert(self.issued_g@[0] == s1.issued_g@[0]);
                assert(s1.local_cids.issued() == old(self).local_cids.issued());
                assert(local_moves(old(self).local_cids, self.local_cids));
                let a = old(self).local_cids.active_spec();
                let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]).0 == s && s1.local_cids.active_spec() == a.remove(i);
                super::frame_stop::lemma_local_retires(old(self).local_cids, s, i, s1.local_cids, self.local_cids);
            }
            Ok(())
        },
        }
    }

    /// `self` is `o` with `on_new_cid` applied: only stale paths can break `wf_dcids`.
    pub(super) proof fn lemma_after_new_cid(&self, o: Connection, p: PeerCids)
        requires
            o.wf(),
            self.peer_cids.wf(),
            p.wf(),
            entries_survive(o.peer_cids.entries(), p.entries()),
            crate::cid::cids_step(o.peer_cids.entries(), o.peer_cids.received_cids(), p.entries(), p.received_cids()),
            crate::cid::marks_moved(o.peer_cids, p),
            // `p`, but that the entry holding the active path's DCID is marked used (`use_this`).
            self.peer_cids.received_cids() == p.received_cids(),
            self.peer_cids.current_spec() == p.current_spec(),
            self.peer_cids.entries().len() == p.entries().len(),
            forall|i: int| 0 <= i < p.entries().len() ==> #[trigger] self.peer_cids.entries()[i] == (p.entries()[i].0, p.entries()[i].1, p.entries()[i].2,
                p.entries()[i].3 || o.paths.path(o.paths.active_spec()).dcid == Some(p.entries()[i].1@), p.entries()[i].4),
            self.closed_spec() == o.closed_spec(),
            self.hs_path == o.hs_path,
            self.complete == o.complete,
            self.paths == o.paths,
            self.rs == o.rs,
            self.out_log@ == o.out_log@,
            self.wf_parts(),
            self.wf_streams(),
            self.wf_pn(),
            self.wf_written(),
            self.wf_pieces(),
            self.streams == o.streams && self.dead == o.dead && self.events == o.events && self.peer_tp == o.peer_tp,
            self.cid_updates == o.cid_updates && self.live_i == o.live_i && self.recv_h == o.recv_h && self.local_cids == o.local_cids,
            self.tokens_registered == o.tokens_registered,
            self.ids == o.ids,
            Connection::n9_marks(o, *self),
        ensures
            self.wf_rest(),
            self.dcids_weak(),
    {
        reveal(parts::wf_parts);
        reveal(parts::wf_dcids);
        self.peer_cids.lemma_wf();
        p.lemma_wf();
        o.paths.lemma_wf();
        let spare = o.paths.path(o.paths.active_spec()).dcid;
        let (e0, e1) = (o.peer_cids.entries(), self.peer_cids.entries());
        assert(entries_survive(e0, e1)) by {
            assert forall|i: int, j: int| 0 <= i < e0.len() && 0 <= j < e1.len() implies {
                &&& (#[trigger] e0[i]).0 == (#[trigger] e1[j]).0 ==> e1[j].1@ == e0[i].1@ && (e0[i].3 ==> e1[j].3)
                &&& e0[i].1@ == e1[j].1@ ==> e0[i].0 == e1[j].0
            } by {
                assert(e0[i].0 == p.entries()[j].0 ==> p.entries()[j].1@ == e0[i].1@ && (e0[i].3 ==> p.entries()[j].3));
            }
        }
        assert(crate::cid::cids_step(e0, o.peer_cids.received_cids(), e1, self.peer_cids.received_cids())) by {
            reveal(crate::cid::cids_step);
            let pe = p.entries();
            let rc0 = o.peer_cids.received_cids();
            assert forall|j: int| 0 <= j < e1.len() implies crate::cid::entry_from(e0, #[trigger] e1[j]) || !rc0.dom().contains(e1[j].0) && e1[j].4 == 0 by {
                if crate::cid::entry_from(e0, pe[j]) {
                    let i = choose|i: int| 0 <= i < e0.len() && (#[trigger] e0[i]).0 == pe[j].0 && e0[i].1@ == pe[j].1@ && (e0[i].3 ==> pe[j].3)
                        && pe[j].4 == e0[i].4;
                    assert(e0[i].0 == e1[j].0);
                }
            }
        }
        super::hist::lemma_hist_cids(o.paths, o.peer_cids.entries(), o.peer_cids.received_cids(), self.peer_cids.entries(),
            self.peer_cids.received_cids(), o.closed_spec(), o.hs_path, o.ids@.client_scid);
        assert forall|j: int| 0 <= j < e1.len() && (#[trigger] e1[j]).3 && e1[j].0 != self.peer_cids.current_spec() && spare != Some(e1[j].1@) implies exists|i: int|
            0 <= i < e0.len() && (#[trigger] e0[i]).1@ == e1[j].1@ && e0[i].3 && e0[i].0 != o.peer_cids.current_spec() by {
            assert(p.entries()[j].3);
        }
        super::hist::lemma_used_step(o.paths, o.peer_cids.entries(), o.peer_cids.current_spec(), self.peer_cids.entries(),
            self.peer_cids.current_spec(), o.closed_spec(), spare);
        assert(!o.closed_spec() ==> (spare matches Some(c) ==> crate::api_spec::p10a::given_once(o.paths, c))) by {
            reveal(parts::wf_hist);
            if !o.closed_spec() && spare is Some {
                assert(o.paths.has(o.paths.active_spec()));
                assert(crate::api_spec::cid_hist::cid_held(o.paths, o.paths.active_spec(), spare->0));
            }
        }
        super::hist::lemma_used_given(o.paths, self.peer_cids.entries(), self.peer_cids.current_spec(), o.closed_spec(), spare);
        super::hist::lemma_went_step(o.peer_cids.entries(), o.peer_cids.received_cids(), self.peer_cids.entries(),
            self.peer_cids.received_cids(), o.out_log@, o.spin);
        Connection::lemma_epoch_kept(o, *self);
        reveal(parts::wf_ev);
        assert(o.wf_ev());
        assert forall|q: PathId, i: int|
            #[trigger] self.paths.has(q) && 0 <= i < e1.len() && !(#[trigger] e1[i]).3 implies self.paths.path(q).dcid
            != Some(e1[i].1@) by {
            if self.paths.path(q).dcid == Some(e1[i].1@) {
                assert(o.paths.has(q));
                assert(q != o.paths.active_spec());
                let k = choose|k: int| 0 <= k < e0.len() && (#[trigger] e0[k]).1@ == e1[i].1@ && e0[k].3;
                assert(e0[k].1@ == e1[i].1@ ==> e0[k].0 == e1[i].0);
            }
        }
        assert(o.paths.path(o.paths.active_spec()).dcid is Some);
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
            now == old(self).now,
            old(self).live(k),
            offset + data@.len() <= VARINT_MAX,
            old(bud).n() >= c_crypto(data@.len()),
            // FLOOR-R3: the room `on_datagram_b` requires.
            old(self).crx_spec(k).held_spec() + data@.len() <= crate::crypto_stream::MAX_CRYPTO_HELD,
        ensures
            final(self).peer_cids == old(self).peer_cids,
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + crate::api_spec::mem_ask::m_frags(data@.len()),
            // C8: a close carries the error returned (docs/design/rfcq-verus.md).
            final(self).close_carried(r),
            // T4: the verdict, and what moved (frame_stop.rs).
            forall|d: Seq<u8>| #[trigger] Connection::frame_judged(*old(self), *final(self), k, d, SpecFrame::Crypto { offset, data: data@ }, r),
            Connection::n9_kept(*old(self), *final(self)),
            final(self).chal_used == old(self).chal_used,
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept_g(*old(self), data@.len()),
            final(self).crypto_took(*old(self), k, offset, data@, r is Ok),
            r matches Err(c) ==> c <= VARINT_MAX,
            // RFC 9000 §7.5's floor (FLOOR-R2): a refusal holds more than 4096 positions past the contiguous end.
            r is Err ==> crate::crypto_stream::crypto_floor_exceeded(old(self).crx_spec(k), offset, data@),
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
            !(final(self).phase_spec() is Closed),
            // The level's store: its walk and insert (`CryptoStream::on_crypto_c`, 9b2 Task 10d item 1).
            old(bud).n() - final(bud).n() <= c_crypto(data@.len()),
            Connection::rs_left(*old(self), *final(self)),
            Connection::streams_cut(*old(self), *final(self)),
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
    {
        proof {
            Connection::lemma_read_pre(*self, k, 0);
            crate::crypto_stream::lemma_crypto_floor_held(self.crx_spec(k), offset, data@);
        }
        let pto = self.pto();
        let r = self.store_crypto_b(k, offset, data, Tracked(bud));
        if let Err(c) = r {
            proof { bud.ask(0); }  // no reason phrase, so no byte
            self.close_crypto_err(c, now, pto);
            proof { Connection::lemma_judged_crypto(*old(self), *self, k, offset, data@, r); }
            return Err(c);
        }
        let rr: Result<(), u64> = Ok(());
        proof { Connection::lemma_judged_crypto(*old(self), *self, k, offset, data@, rr); }
        rr
    }

    /// `CryptoStream::on_crypto_c_b` on the stream of level `k` (split from `store_crypto_b` for the rlimit).
    fn crx_put_b(&mut self, k: PacketKind, offset: u64, data: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), u64>)
        requires
            old(self).crx_i.wf(),
            old(self).crx_h.wf(),
            old(self).crx_1.wf(),
            offset + data@.len() <= VARINT_MAX,
            old(bud).n() >= c_crypto(data@.len()),
        ensures
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + crate::api_spec::mem_ask::m_frags(data@.len()),
            *final(self) == (Connection {
                crx_i: final(self).crx_i,
                crx_h: final(self).crx_h,
                crx_1: final(self).crx_1,
                ..*old(self)
            }),
            !(k is Initial) ==> final(self).crx_i == old(self).crx_i,
            !(k is Handshake) ==> final(self).crx_h == old(self).crx_h,
            !(k is OneRtt) ==> final(self).crx_1 == old(self).crx_1,
            final(self).crx_spec(k).wf(),
            r is Err <==> crypto_allowed_err(old(self).crx_spec(k), offset, data@.len(), CRYPTO_BUFFER_EXCEEDED),
            r is Err ==> r == Err::<(), u64>(CRYPTO_BUFFER_EXCEEDED),
            (r is Err || offset + data@.len() <= old(self).crx_spec(k).base_spec() || data@.len() == 0) ==> *final(self) == *old(self),
            (r is Ok && offset + data@.len() > old(self).crx_spec(k).base_spec() && data@.len() > 0) ==> {
                &&& final(self).crx_spec(k).inserted_frames() == old(self).crx_spec(k).inserted_frames().push((offset as nat, data@))
                &&& final(self).crx_spec(k).history() == old(self).crx_spec(k).history().push((offset as nat, data@))
                &&& final(self).crx_spec(k).base_spec() == old(self).crx_spec(k).base_spec()
            },
            forall|p: nat| #[trigger] old(self).crx_spec(k).received(p) ==> final(self).crx_spec(k).received(p),
            arrived_kept(final(self).crx_spec(k), old(self).crx_spec(k)),
            final(self).crx_spec(k).end_spec() >= old(self).crx_spec(k).end_spec(),
            final(self).crx_spec(k).held_spec() <= old(self).crx_spec(k).held_spec() + data@.len(),
            final(self).crx_spec(k).td_nodes() == old(self).crx_spec(k).td_nodes(),
            final(self).crx_spec(k).load() <= old(self).crx_spec(k).load() + data@.len(),
            old(bud).n() - final(bud).n() <= c_crypto(data@.len()),
    {
        match k {
            PacketKind::Initial => self.crx_i.on_crypto_c_b(offset, data, Tracked(bud)),
            PacketKind::Handshake => self.crx_h.on_crypto_c_b(offset, data, Tracked(bud)),
            PacketKind::OneRtt => self.crx_1.on_crypto_c_b(offset, data, Tracked(bud)),
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn store_crypto_b(&mut self, k: PacketKind, offset: u64, data: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), u64>)
        requires
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).live(k),
            offset + data@.len() <= VARINT_MAX,
            old(bud).n() >= c_crypto(data@.len()),
        ensures
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + crate::api_spec::mem_ask::m_frags(data@.len()),
            r is Ok ==> crypto_moves(old(self).rxq().crx(k), offset, data@, final(self).rxq().crx(k)),
            forall|j: PacketKind| j != k ==> #[trigger] final(self).rxq().crx(j) == old(self).rxq().crx(j),
            final(self).wf(),
            *final(self) == (Connection {
                crx_i: final(self).crx_i,
                crx_h: final(self).crx_h,
                crx_1: final(self).crx_1,
                ..*old(self)
            }),
            final(self).frames_kept_g(*old(self), data@.len()),
            final(self).crypto_took(*old(self), k, offset, data@, r is Ok),
            r is Err <==> crypto_allowed_err(old(self).crx_spec(k), offset, data@.len(), CRYPTO_BUFFER_EXCEEDED),
            r is Err ==> r == Err::<(), u64>(CRYPTO_BUFFER_EXCEEDED) && *final(self) == *old(self),
            old(bud).n() - final(bud).n() <= c_crypto(data@.len()),
            Connection::rs_left(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_parts); }
        proof {
            reveal(crate::crx::crx_ok);
        }
        let r = self.crx_put_b(k, offset, data, Tracked(bud));
        proof {
            assert(old(self).crx_spec(k).reads_got());
            CryptoStream::lemma_reads_step(old(self).crx_spec(k), self.crx_spec(k), 0);
            lemma_backlog3(old(self).crx_i, old(self).crx_h, old(self).crx_1);
            lemma_backlog3(self.crx_i, self.crx_h, self.crx_1);
            assert(self.crypto_took(*old(self), k, offset, data@, r is Ok)) by {
                if r is Ok {
                    Connection::lemma_got_crypto(*old(self), *self, k, offset, data@);
                }
            }
        }
        r
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-11.1
    //# Errors that result in the connection being unusable, such as an
    //# obvious violation of protocol semantics or corruption of state that
    //# affects an entire connection, MUST be signaled using a
    //# CONNECTION_CLOSE frame (Section 19.19).
    //= https://www.rfc-editor.org/rfc/rfc9000#section-4.1
    //# A receiver MUST close the connection with an error of type
    //# FLOW_CONTROL_ERROR if the sender violates the advertised connection
    //# or stream data limits; see Section 11 for details on error handling.
    /// A stream-layer frame: its error closes the connection at once, with that code.
    #[verifier::spinoff_prover]
    pub(super) fn on_stream_frame_b(&mut self, f: &Frame, now: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(), u64>)
        requires
            old(self).wf(),
            old(self).phase_spec() is Open,
            now == old(self).now,
            old(self).streams is Some,
            frame_wf(f@),
            is_stream_layer_frame(f@),
            old(bud).n() >= c_srx(f@),
        ensures
            final(self).peer_cids == old(self).peer_cids,
            !(final(self).phase_spec() is Closed),
            final(bud).asked() + final(self).open_ask() <= old(bud).asked() + old(self).open_ask() + 6 * crate::avl::node_bytes::<()>() + crate::streams::feed_ask(f@),
            // C8: a close carries the error returned (docs/design/rfcq-verus.md).
            final(self).close_carried(r),
            // T4: the verdict, and what moved (frame_stop.rs).
            forall|k: PacketKind, d: Seq<u8>| #[trigger] Connection::frame_judged(*old(self), *final(self), k, d, f@, r),
            Connection::n9_kept(*old(self), *final(self)),
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            r matches Err(c) ==> c <= VARINT_MAX,
            r is Err ==> !(final(self).phase_spec() is Open) && final(self).streams is None,
            // RFC 9000 §4.1, §4.5: a STREAM or RESET_STREAM frame breaks the final size or a limit we sent iff the
            // connection fails with that error, and its close carries the code.
            old(self).streams->0.fc_judged(f@) ==> stream_fc_post(old(self).streams->0, f@, r),
            r matches Err(c) ==> final(self).phase_spec() is Closing && final(self).close_spec() == Some(
                (false, c, Seq::<u8>::empty()),
            ),
            // Rule 5: the direction, creation and limit table (RFC 9000 §4.6, §19.4-§19.13), or the frame's flow control
            // or final size (§4.1, §4.5), a RESET_STREAM judged as a FIN at its Final Size.
            r matches Err(c) ==> ({
                let s = old(self).streams->0;
                let id = frame_stream_id(f@)->0;
                stream_check_allowed_err(s.ids_spec(), f@, c) || recv_allowed_err(
                    s.rx_window(id),
                    s.rx_trace(id),
                    frame_end(f@),
                    0,
                    frame_final(f@),
                    s.conn_room() as nat,
                    c,
                )
            }),
            // Rule 5's converse: a frame with a reason in the table, or in its flow control or final size, fails.
            r matches Err(c) ==> allowed_conn_stream_err(old(self).streams->0, f@, c),
            (exists|c: u64| #[trigger] allowed_conn_stream_err(old(self).streams->0, f@, c)) ==> r is Err,
            // The frame's stream work (`Streams::on_frame`, 9b2 Task 10d items 4 and 5).
            old(bud).n() - final(bud).n() <= c_srx(f@),
            // The opens paid from the peer's stream credit.
            old(bud).n() + final(self).open_debt() <= final(bud).n() + c_frame(f@) + old(self).open_debt(),
            Connection::rs_left(*old(self), *final(self)),
            forall|src: ISet<SpecFrame>| src.contains(f@) ==> #[trigger] Connection::streams_rx(*old(self), *final(self), src),
            // Master clause A1: the frame's piece is the next one its stream holds.
            r is Ok ==> streams_took(old(self).streams, final(self).streams, seq![f@]),
            // H34F-R14: the events appended weigh at most the frame's load.
            Connection::ev_load(*old(self), *final(self)) <= frame_load(f@),
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
    {
        // Before `Streams::on_frame`: after its `Err`, `wf` no longer holds.
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let pto = self.pto();
        proof {
            self.lemma_pto_spec_pos();
        }
        let ghost s0 = self.streams->0;
        let r = match &mut self.streams {
            Some(s) => s.on_frame_b(f, &mut self.events, Tracked(bud)),
            None => Ok(()),
        };
        proof {
            if s0.fc_judged(f@) {
                s0.theorem_stream_fc(f@);
            }
            s0.lemma_rx_outcome_err(f@);
            assert forall|c: u64| #[trigger] allowed_conn_stream_err(s0, f@, c) implies r is Err by {
                if s0.fc_judged(f@) {
                    s0.lemma_recv_allowed_fails(f@, c);
                }
            }
        }
        proof {
            // H34F-R15: the queue still matches the streams (`Streams::on_frame_b` is a `peer_step`, Err or not).
            Connection::lemma_ev_plain(*old(self), *self);
        }
        let ghost sm = self.streams->0;
        proof {
            assert forall|src: ISet<SpecFrame>| src.contains(f@) implies #[trigger] hist_step(s0, sm, src, None) by {
                lemma_hist_more(s0, sm, iset![f@], src, None);
            }
        }
        if let Err(c) = r {
            proof {
                lemma_frame_err(s0, f@, r);
            }
            let none: Vec<u8> = Vec::new();
            proof {
                assert(none@.take(0) =~= Seq::<u8>::empty());
            }
            proof { bud.ask(0); }  // no reason phrase, so no byte
            // §19.5, §19.10: a frame for one of the few streams we open, of which nothing shows that it was not (`master::may_pass`)
            if c == crate::codes::STREAM_STATE_ERROR && match f {
                Frame::StopSending { stream_id, .. } | Frame::MaxStreamData { stream_id, .. } => *stream_id % 4 == 3 && *stream_id / 4
                    < crate::stream_id::OPEN_UNI,
                _ => false,
            } {
                self.lc.mark_may(false, c);
            }
            self.lc.enter_closing(now, pto, false, c, none.as_slice());
            self.bury_streams();
            proof {
                Connection::lemma_streams_conn(*old(self), *self);
                assert(Connection::no_revival(*old(self), *self));
                Connection::lemma_judged_stream(*old(self), *self, f@, event_views(old(self).events@), event_views(self.events@), r);
            }
            return Err(c);
        }
        proof {
            // D10 (b): `post_rest`'s `tx_kept_but`: only reset streams' flights changed, new streams' are empty.
            Connection::lemma_streams_conn(*old(self), *self);
            Connection::lemma_judged_stream(*old(self), *self, f@, event_views(old(self).events@), event_views(self.events@), r);
        }
        Ok(())
    }
}

} // verus!
