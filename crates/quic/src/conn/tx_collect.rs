//! Transmit: choosing and collecting the frames of a packet.

use super::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_held::Claim;
#[cfg(verus_keep_ghost)]
use crate::rec_frames::desc_spec;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::{ack_list, frame_push, lemma_sized, m_frames, measure, place, scratch, sized};

verus! {

/// What the 1-RTT frames `f0` have, `f1`, grown by connection ID frames, has too: no STREAM frame, `w`'s CRYPTO bytes,
/// the CIDs drawn as `g`, only the peer's CIDs of `q` retired; and the pieces are the same.
#[verifier::opaque]
spec fn cid_frames_on(f0: Seq<SpecFrame>, f1: Seq<SpecFrame>, w: SpecTlsOut, g: Seq<Seq<u8>>, q: PeerCids) -> bool {
    &&& extends(f0, f1)
    &&& no_stream(f0) ==> no_stream(f1)
    &&& crypto_of(f0, PacketKind::OneRtt, w) ==> crypto_of(f1, PacketKind::OneRtt, w)
    &&& frames_drawn(g, f0) ==> frames_drawn(g, f1)
    &&& frames_retire(f0, q) ==> frames_retire(f1, q)
    &&& plain_frames(f0) ==> plain_frames(f1)
    &&& frame_pieces(f1) == frame_pieces(f0)
    &&& no_crypto_from(f1, f0.len() as int)
    &&& f1.contains(SpecFrame::HandshakeDone) ==> f0.contains(SpecFrame::HandshakeDone)
}

/// `cid_frames_on` of no frame added.
proof fn lemma_cid_frames_start(f0: Seq<SpecFrame>, w: SpecTlsOut, g: Seq<Seq<u8>>, q: PeerCids)
    ensures
        cid_frames_on(f0, f0, w, g, q),
{
    reveal(cid_frames_on);
}

/// What `cid_frames_on` says.
proof fn lemma_cid_frames_out(f0: Seq<SpecFrame>, f1: Seq<SpecFrame>, w: SpecTlsOut, g: Seq<Seq<u8>>, q: PeerCids)
    requires
        cid_frames_on(f0, f1, w, g, q),
    ensures
        extends(f0, f1),
        no_stream(f0) ==> no_stream(f1),
        crypto_of(f0, PacketKind::OneRtt, w) ==> crypto_of(f1, PacketKind::OneRtt, w),
        frames_drawn(g, f0) ==> frames_drawn(g, f1),
        frames_retire(f0, q) ==> frames_retire(f1, q),
        plain_frames(f0) ==> plain_frames(f1),
        frame_pieces(f1) == frame_pieces(f0),
        no_crypto_from(f1, f0.len() as int),
        f1.contains(SpecFrame::HandshakeDone) ==> f0.contains(SpecFrame::HandshakeDone),
{
    reveal(cid_frames_on);
}

/// The frames since `f0` and the one RETIRE_CONNECTION_ID `g` just committed.
proof fn lemma_dues_retired(w0: Dues, f0: Seq<SpecFrame>, w1: Dues, f1: Seq<SpecFrame>, w2: Dues, g: SpecFrame)
    requires
        dues_out(w0, f0, w1, f1),
        w2.st == w1.st && w2.l == w1.l && w2.done == w1.done,
        w2.p.acked() == w1.p.acked() && w2.p.largest_rpt_spec() == w1.p.largest_rpt_spec(),
        g is RetireConnectionId,
        w2.rets() == w1.rets() || w1.rets().len() > 0 && w2.rets() == w1.rets().drop_first() && g == SpecFrame::RetireConnectionId(w1.rets()[0]),
        forall|s: u64| #[trigger] w2.p.retire_unacked_spec().contains(s) ==> w1.p.retire_unacked_spec().contains(s) || g
            == SpecFrame::RetireConnectionId(s),
    ensures
        dues_out(w0, f0, w2, f1.push(g)),
{
    lemma_dues_push(w1, f1, w2, g);
    lemma_dues_trans(w0, f0, w1, f1, w2, f1.push(g));
}

/// `cid_frames_on` one more such frame.
proof fn lemma_cid_frame_on(f0: Seq<SpecFrame>, f1: Seq<SpecFrame>, f2: Seq<SpecFrame>, w: SpecTlsOut, g: Seq<Seq<u8>>, q: PeerCids)
    requires
        cid_frames_on(f0, f1, w, g, q),
        extends(f1, f2),
        f2.len() == f1.len() + 1,
        frame_pieces(f2) == frame_pieces(f1),
        f2.last() is NewConnectionId || f2.last() is RetireConnectionId,
        frame_of(f2.last(), PacketKind::OneRtt, w),
        frame_drawn(g, f2.last()),
        f2.last() matches SpecFrame::RetireConnectionId(s) ==> q.may_retire(s),
    ensures
        cid_frames_on(f0, f2, w, g, q),
{
    reveal(cid_frames_on);
    assert(f2 =~= f1.push(f2.last()));
    assert(f2.contains(SpecFrame::HandshakeDone) ==> f1.contains(SpecFrame::HandshakeDone)) by {
        if f2.contains(SpecFrame::HandshakeDone) {
            let i = choose|i: int| 0 <= i < f2.len() && f2[i] == SpecFrame::HandshakeDone;
            assert(i < f1.len());
            assert(f1[i] == f2[i]);
        }
    }
    lemma_drawn_push(g, f1, f2, f2.last());
    lemma_retire_push(f1, f2.last(), q);
    lemma_crypto_push(f1, f2, PacketKind::OneRtt, w);
}

/// One more NEW_CONNECTION_ID `g` placed: the CIDs sent grow by its own.
proof fn lemma_new_cid_out(s0: Seq<(u64, Seq<u8>)>, f0: Seq<SpecFrame>, s1: Seq<(u64, Seq<u8>)>, f1: Seq<SpecFrame>, g: SpecFrame, f2: Seq<SpecFrame>)
    requires
        ids_out(s0, f0, s1, f1),
        g is NewConnectionId,
        extends(f1, f2),
        f2.len() == f1.len() + 1,
        f2.last() == g,
    ensures
        ids_out(s0, f0, s1.push((g->NewConnectionId_seq, g->NewConnectionId_cid)), f2),
{
    assert(f2 =~= f1.push(g));
    lemma_ids_out_push(s1, f1, g);
    lemma_ids_out_trans(s0, f0, s1, f1, s1.push((g->NewConnectionId_seq, g->NewConnectionId_cid)), f2);
}

/// A NEW_CONNECTION_ID or RETIRE_CONNECTION_ID is at most 58 bytes, well within `POLL_MIN`.
proof fn lemma_cid_frame_short(f: SpecFrame)
    requires
        frame_wf(f),
        f is NewConnectionId || f is RetireConnectionId,
    ensures
        spec_frame_bytes(f).len() <= 58,
{
}

/// Frames none of which elicits an ACK give out no connection ID.
proof fn lemma_quiet_ids(fs: Seq<Frame>, n: int)
    requires
        fs.len() <= n,
        forall|i: int| 0 <= i < n ==> !ack_eliciting(spec_frame_type(#[trigger] frames_view(fs)[i])),
    ensures
        ids_of(frames_view(fs)) == Seq::<(u64, Seq<u8>)>::empty(),
        forall|p0: Dues, p1: Dues| #[trigger] dues_out(p0, Seq::empty(), p1, frames_view(fs)) ==> dues_out(p0, Seq::empty(), p1, Seq::empty()),
{
    super::dues::lemma_dues_quiet(frames_view(fs));
    assert(no_new_id(frames_view(fs))) by {
        assert forall|i: int| 0 <= i < fs.len() implies !(#[trigger] frames_view(fs)[i] is NewConnectionId) by {
            assert(!ack_eliciting(spec_frame_type(frames_view(fs)[i])));
        }
    }
    lemma_ids_none(frames_view(fs));
    assert(ids_of(frames_view(fs)) =~= Seq::<(u64, Seq<u8>)>::empty());
}

/// No CRYPTO frame of `sf` from index `n` on.
pub(super) open spec fn no_crypto_from(sf: Seq<SpecFrame>, n: int) -> bool {
    forall|i: int| n <= i < sf.len() ==> !(#[trigger] sf[i] is Crypto)
}

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed, crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

/// Frames that held no STREAM frame, and those a poll added: every STREAM frame carries what was written.
proof fn lemma_polled_written(o: Option<Streams>, a: Seq<Frame>, b: Seq<Frame>)
    requires
        extends(frames_view(a), frames_view(b)),
        o is None ==> b.len() == a.len(),
        o matches Some(s) ==> forall|i: int| 0 <= i < b.len() - a.len() ==> polled_rule(s, #[trigger] b.skip(a.len() as int)[i]@),
    ensures
        no_stream(frames_view(a)) ==> frames_written(o, frames_view(b)),
        forall|g: Seq<Seq<u8>>| frames_drawn(g, frames_view(a)) ==> #[trigger] frames_drawn(g, frames_view(b)),
{
    let (v0, v1) = (frames_view(a), frames_view(b));
    if no_stream(v0) {
        assert forall|i: int| 0 <= i < v1.len() implies frame_written(o, #[trigger] v1[i]) by {
            if i < v0.len() {
                assert(v1[i] == v0[i]);
            } else {
                assert(b.skip(a.len() as int)[i - v0.len()] == b[i]);
            }
        }
    }
    assert forall|g: Seq<Seq<u8>>| frames_drawn(g, v0) implies #[trigger] frames_drawn(g, v1) by {
        assert forall|i: int| 0 <= i < v1.len() implies frame_drawn(g, #[trigger] v1[i]) by {
            if i < v0.len() {
                assert(v1[i] == v0[i]);
            } else {
                assert(b.skip(a.len() as int)[i - v0.len()] == b[i]);
            }
        }
    }
}

/// The frames polled from the streams join `q`, which held none of theirs.
proof fn lemma_polled_joined(q: Seq<SpecFrame>, a: Seq<Frame>, b: Seq<Frame>, st: Option<Streams>, p: Seq<SpecFrame>)
    requires
        no_stream(q),
        a.len() <= b.len(),
        p == q + frames_view(b).skip(a.len() as int),
        st is None ==> a.len() == b.len(),
        st matches Some(s) ==> s.wf(),
        st matches Some(s) ==> forall|i: int| 0 <= i < b.len() - a.len() ==> tx_ok(s, (#[trigger] b.skip(a.len() as int)[i])@),
    ensures
        p.subrange(0, q.len() as int) == q,
        p.skip(q.len() as int) == frames_view(b.skip(a.len() as int)),
        frames_held(st, p),
        forall|x: SpecFrame| q.contains(x) ==> p.contains(x),
{
    assert(p.subrange(0, q.len() as int) =~= q);
    assert(p.skip(q.len() as int) =~= frames_view(b.skip(a.len() as int)));
    assert forall|i: int| 0 <= i < p.len() implies frame_held(st, #[trigger] p[i]) by {
        if i < q.len() {
            assert(p[i] == q[i]);
        } else if let Some(s) = st {
            assert(tx_ok(s, (b.skip(a.len() as int)[i - q.len()])@));
            crate::streams::lemma_end_counted(s, p[i]);
        }
    }
    assert forall|x: SpecFrame| q.contains(x) implies p.contains(x) by {
        let i = choose|i: int| 0 <= i < q.len() && q[i] == x;
        assert(p[i] == x);
    }
}

impl Connection {
    /// The frames the latest `poll_transmit` took from `Streams::poll_frames`: each counts as sent,
    /// so each is in the datagram it returned (P8).
    pub open(super) spec fn polled(&self) -> Seq<SpecFrame> {
        self.polled@
    }

    pub(super) open(super) spec fn active_dcid_spec(&self) -> Seq<u8> {
        self.paths.path(self.paths.active_spec()).dcid->0
    }

    /// The Destination Connection ID of a packet of space `k`.
    pub(super) open(super) spec fn space_dcid(&self, k: PacketKind) -> Seq<u8> {
        match k {
            PacketKind::OneRtt => self.active_dcid_spec(),
            _ => self.ids@.client_scid,
        }
    }

    /// A packet's bytes before its packet number. A long header reserves a 2-byte Length.
    pub(super) open(super) spec fn header_bytes_spec(&self, k: PacketKind) -> nat {
        match k {
            PacketKind::OneRtt => (1 + self.active_dcid_spec().len()) as nat,
            PacketKind::Initial => (7 + self.ids@.client_scid.len() + LOCAL_CID_LEN + 1 + 2) as nat,
            PacketKind::Handshake => (7 + self.ids@.client_scid.len() + LOCAL_CID_LEN + 2) as nat,
        }
    }

    /// What collecting frames leaves alone: all of `wf` but the frame sources.
    pub(super) open(super) spec fn tx_kept(&self, o: Connection) -> bool {
        &&& self.events == o.events
        &&& self.idle == o.idle
        &&& self.hs_dl == o.hs_dl
        &&& self.tls_left == o.tls_left
        &&& self.hs_path == o.hs_path
        &&& self.ids == o.ids
        &&& self.spin == o.spin
        &&& self.local_tp == o.local_tp
        &&& self.peer_tp == o.peer_tp
        &&& self.paths == o.paths
        &&& self.lc == o.lc
        &&& self.recv_i == o.recv_i
        &&& self.recv_h == o.recv_h
        &&& self.recv_1 == o.recv_1
        &&& Connection::pns_kept(*self, o)
        &&& self.live_i == o.live_i
        &&& self.live_h == o.live_h
        &&& self.complete == o.complete
        &&& self.tx_open() == o.tx_open()
        &&& self.crx_i == o.crx_i
        &&& self.crx_h == o.crx_h
        &&& self.crx_1 == o.crx_1
        &&& self.written_same(o)
        &&& self.peer_cids.entries() == o.peer_cids.entries()
        &&& told_same(self.peer_cids, o.peer_cids)
        &&& self.cid_updates == o.cid_updates
        &&& self.issued_g == o.issued_g
        &&& self.redraw_at == o.redraw_at
        &&& self.chal_used == o.chal_used
        &&& self.out_log@ == o.out_log@
        &&& self.rx_log == o.rx_log
        &&& self.tls_out == o.tls_out
        &&& self.rs_view() == o.rs_view()
        // COORD-CT121: nothing recorded (`built_sizes` holds across it).
        &&& self.rs == o.rs
        &&& writes_kept(o.streams, self.streams)
    }

    /// A packet of space `k` that fits `room`, from `collect_frames` on state `self`.
    pub(super) open(super) spec fn packet_ok(&self, p: SpecOutPacket, k: PacketKind, room: nat) -> bool {
        &&& p.kind == k
        &&& p.pn == self.sent(k).next_pn_spec()
        &&& p.dcid == self.space_dcid(k)
        &&& k is OneRtt ==> p.spin == spin_for(self.spin, p.dcid)
        &&& out_packet_wf(p, self.sent(k).largest_acked_spec())
        &&& out_packet_len(p) <= room + self.header_bytes_spec(k) + p.pn_len + AEAD_TAG_LEN + 3
        &&& ack_ok(p.frames, self.recv(k))
        &&& data_frames(p.frames)
        // P9.
        &&& hd_ok(p.frames, self.complete)
        &&& crypto_of(p.frames, k, self.tls_out@)
        &&& frames_written(self.streams, p.frames)
        &&& packet_drawn(self.issued_g@, p)
        &&& frames_retire(p.frames, self.peer_cids)
        &&& frames_timed(p.frames, self.recv(k).heard(), self.now, self.local_tp@.ack_delay_exponent)
    }

    /// Space `k`'s next packet number (RFC 9000 §12.3), `rs`'s store's.
    pub(super) fn sent_next_pn(&self, k: PacketKind) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == self.sent(k).next_pn_spec(),
            r <= PN_MAX,
            r <= pn_end(k),
    {
        proof {
            reveal(parts::wf_pn);
            assert(self.wf_pn());
            self.rs.lemma_wf();
            self.rs.store(k).lemma_wf();
            reveal(Connection::sent);
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
        self.rs.next_pn_core(k)
    }

    /// Space `k`'s largest acknowledged packet number (RFC 9000 §13.2.1), `rs`'s store's.
    pub(super) fn sent_largest_acked(&self, k: PacketKind) -> (r: Option<u64>)
        requires
            self.wf(),
        ensures
            r == self.sent(k).largest_acked_spec(),
            r matches Some(a) ==> a < self.sent(k).next_pn_spec(),
    {
        proof {
            reveal(parts::wf_pn);
            assert(self.wf_pn());
            self.rs.lemma_wf();
            self.rs.store(k).lemma_wf();
            reveal(Connection::sent);
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
        self.rs.largest_acked_core(k)
    }

    pub(super) fn recv_ref(&self, k: PacketKind) -> (r: &RecvPns)
        ensures
            *r == self.recv(k),
    {
        match k {
            PacketKind::Initial => &self.recv_i,
            PacketKind::Handshake => &self.recv_h,
            PacketKind::OneRtt => &self.recv_1,
        }
    }

    pub(super) proof fn lemma_header_bytes(&self, k: PacketKind)
        requires
            self.wf(),
        ensures
            self.header_bytes_spec(k) <= 40,
    {
        reveal(parts::wf_dcids); reveal(parts::wf_parts);
        self.paths.lemma_wf();
        assert(path_ok(self.paths.path(self.paths.active_spec())));
    }

    /// `header_bytes_spec`.
    pub(super) fn header_bytes(&self, k: PacketKind) -> (n: usize)
        requires
            self.wf(),
        ensures
            n == self.header_bytes_spec(k),
            n <= 40,
    {
        proof { reveal(parts::wf_dcids); reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
            assert(path_ok(self.paths.path(self.paths.active_spec())));
        }
        match k {
            PacketKind::OneRtt => match self.paths.dcid(self.paths.active()) {
                Some(d) => 1 + d.len(),
                None => {
                    proof {
                        assert(false);
                    }
                    0
                },
            },
            PacketKind::Initial => 7 + self.ids.client_scid().len() + LOCAL_CID_LEN + 1 + 2,
            PacketKind::Handshake => 7 + self.ids.client_scid().len() + LOCAL_CID_LEN + 2,
        }
    }

    /// The frame room a packet of space `k` has in `left` bytes of datagram; None on underflow. The
    /// packet number takes 4 bytes whatever it is (`collect_frames` closes on one they cannot encode).
    pub(super) fn room_for(&self, k: PacketKind, left: usize) -> (r: Option<usize>)
        requires
            self.wf(),
            left <= MAX_DATAGRAM,
        ensures
            r matches Some(room) ==> room <= MAX_DATAGRAM && forall|n: nat|
                #[trigger] min_pn_len(self.sent(k).next_pn_spec(), self.sent(k).largest_acked_spec(), n) ==> room
                    + self.header_bytes_spec(k) + n + AEAD_TAG_LEN + 3 <= left,
            match r {
                Some(x) => self.room_spec(k, left as nat) == Some(x as nat),
                None => self.room_spec(k, left as nat) is None,
            },
    {
        proof { reveal(parts::wf_parts); }
        proof {
        }
        let need = self.header_bytes(k) + 4 + AEAD_TAG_LEN + 3;
        if left < need {
            return None;
        }
        Some(left - need)
    }

    /// The ACK for space `k`, if one goes in this packet: only with room for every remembered range
    /// (3d Task 2 binding), so it reports every ack-eliciting packet number not yet reported.
    #[verifier::spinoff_prover]
    pub(super) fn start_frames(&self, k: PacketKind, room: usize, now: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (Vec<Frame>, usize))
        requires
            self.wf(),
        ensures
            final(bud).asked() <= old(bud).asked() + ack_list() + scratch(FULL_ACK_LEN as nat) + frame_push(),
            final(bud).n() == old(bud).n(),
            tx_frames(frames_view(r.0@), k, r.0@.len() as int, r.1 as nat, room as nat),
            r.0@.len() <= 1,
            ack_ok(frames_view(r.0@), self.recv(k)),
            frames_timed(frames_view(r.0@), self.recv(k).heard(), now, self.local_tp@.ack_delay_exponent),
            r.0@.len() == 1 ==> frames_view(r.0@)[0] is Ack,
            self.recv(k).has_new_spec() && self.recv(k).full_ack_fits(now, self.local_tp.ack_delay_exponent, room as int)
                ==> r.0@.len() == 1,
            // ruling POLLC-R1: the ACK takes at most `FULL_ACK_LEN` bytes.
            r.1 + FULL_ACK_LEN >= room,
            no_stream(frames_view(r.0@)),
            frames_drawn(self.issued_g@, frames_view(r.0@)),
            forall|i: int|
                0 <= i < r.0@.len() ==> !ack_eliciting(
                    spec_frame_type(#[trigger] frames_view(r.0@)[i]),
                ),
    {
        proof { reveal(parts::wf_parts); }
        let mut fs: Vec<Frame> = Vec::new();
        proof {
            assert(frames_view(fs@) =~= Seq::<SpecFrame>::empty());
            reveal(frames_timed);
        }
        if !self.recv_ref(k).has_new() {
            return (fs, room);
        }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.6
        //# ACK frames MUST only be carried in a packet that has the same packet
        //# number space as the packet being acknowledged; see Section 12.1.
        //
        //= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.6
        //# For
        //# instance, packets that are protected with 1-RTT keys MUST be
        //# acknowledged in packets that are also protected with 1-RTT keys.
        //
        //= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.3
        //# An acknowledgment for a 1-RTT
        //# packet MUST be carried in a 1-RTT packet.
        //
        //= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.6
        //= type=exception
        //= reason=We never accept 0-RTT.
        //# Packets that a client sends with 0-RTT packet protection MUST be
        //# acknowledged by the server in packets protected by 1-RTT keys.
        //
        //= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.3
        //= type=exception
        //= reason=client-only
        //# A client MUST NOT send 0-RTT packets once it starts processing 1-RTT
        //# packets from the server.
        proof { Budget::ask(bud, ack_list()); }
        match self.recv_ref(k).build_ack(now, self.local_tp.ack_delay_exponent, room) {
            None => (fs, room),
            // Every range or none, so an ACK reports every packet number not yet reported.
            Some(a) => if a.ranges.len() + 1 != self.recv_ref(k).range_len() {
                (fs, room)
            } else {
                let ghost g = a@;
                let ghost rc = self.recv(k);
                let f = Frame::Ack(a);
                let n = frame_len(&f, Tracked(bud));
                let ghost sf = f@;
                proof { Budget::ask(bud, frame_push()); }
                fs.push(f);
                proof {
                    let d = if rc.kind_spec() is OneRtt { ack_delay_field(now, rc.largest_time_spec(), self.local_tp@.ack_delay_exponent) } else { 0 };
                    rc.lemma_wf();
                    rc.lemma_ack_timed(g, now, self.local_tp@.ack_delay_exponent);
                    assert(g == rc.ack_candidate(g.ranges.len() as nat, d));
                    assert(ack_full(g, rc));
                    rc.lemma_candidate_len(g.ranges.len() as nat, d);
                    assert(spec_frame_bytes(sf) == spec_ack_bytes(g));
                    assert(frames_view(fs@) =~= seq![sf]);
                    reveal(frames_timed);
                    lemma_frames_bytes_push(Seq::<SpecFrame>::empty(), sf);
                    assert(seq![sf] =~= Seq::<SpecFrame>::empty().push(sf));
                }
                (fs, room - n)
            },
        }
    }

    /// `tx_kept` composes (split from `control_frames` for the rlimit).
    pub(super) proof fn lemma_tx_kept_trans(a: Connection, b: Connection, c: Connection)
        requires
            b.tx_kept(a),
            c.tx_kept(b),
        ensures
            c.tx_kept(a),
    {
    }

    /// HANDSHAKE_DONE, then the CIDs we owe the peer and the retirements we owe it. Sent is set here,
    /// with the frame: an ACK-only packet can go out while the frame waits for congestion window.
    #[verifier::spinoff_prover]
    pub(super) fn control_frames(
        &mut self,
        left: &mut usize,
        fs: &mut Vec<Frame>,
        Ghost(base): Ghost<int>,
        Ghost(room): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(bud).n() >= c_tx_new_cid() + c_tx_retire_cid(),
            old(self).wf(),
            tx_frames(frames_view(old(fs)@), PacketKind::OneRtt, base, *old(left) as nat, room),
            plain_frames(frames_view(old(fs)@)),
        ensures
            sized() ==> final(bud).asked() <= old(bud).asked() + 1568 + 612 * (final(fs)@.len() - old(fs)@.len()),
            old(self).hs_done is Pending && old(fs)@.len() < crate::sent::MAX_REC_FRAMES && *old(left) >= 1 ==> final(self).hs_done is Sent,
            old(bud).n() - final(bud).n() <= c_tx_new_cid() + c_tx_retire_cid(),
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).tx_kept(*old(self)),
            final(self).now == old(self).now,
            final(self).streams == old(self).streams,
            final(self).ctxs_same(*old(self)),
            final(self).polled@ == old(self).polled@ || final(self).polled@ == old(self).polled@.push(SpecFrame::HandshakeDone)
                && old(fs)@.len() < final(fs)@.len() && frames_view(final(fs)@)[old(fs)@.len() as int] is HandshakeDone,
            tx_frames(frames_view(final(fs)@), PacketKind::OneRtt, base, *final(left) as nat, room),
            extends(frames_view(old(fs)@), frames_view(final(fs)@)),
            no_stream(frames_view(old(fs)@)) ==> no_stream(frames_view(final(fs)@)),
            crypto_of(frames_view(old(fs)@), PacketKind::OneRtt, old(self).tls_out@) ==> crypto_of(frames_view(final(fs)@),
                PacketKind::OneRtt, old(self).tls_out@),
            frames_drawn(old(self).issued_g@, frames_view(old(fs)@)) ==> frames_drawn(old(self).issued_g@, frames_view(final(fs)@)),
            frames_retire(frames_view(old(fs)@), old(self).peer_cids) ==> frames_retire(frames_view(final(fs)@), old(self).peer_cids),
            plain_frames(frames_view(old(fs)@)) ==> plain_frames(frames_view(final(fs)@)),
            frame_pieces(frames_view(final(fs)@)) == frame_pieces(frames_view(old(fs)@)),
            no_crypto_from(frames_view(final(fs)@), old(fs)@.len() as int),
            final(self).pend == old(self).pend,
            old(self).hs_done is Pending && final(self).hs_done is Sent ==> final(fs)@.len() > old(fs)@.len(),
            ids_out(old(self).local_cids.sent_spec(), frames_view(old(fs)@), final(self).local_cids.sent_spec(), frames_view(final(fs)@)),
            dues_out(old(self).dues(), frames_view(old(fs)@), final(self).dues(), frames_view(final(fs)@)),
            final(self).hs_done == old(self).hs_done || (old(self).hs_done is Pending && final(self).hs_done is Sent),
            old(self).hs_done is Pending && final(self).hs_done is Sent ==> frames_view(
                final(fs)@,
            )[old(fs)@.len() as int] is HandshakeDone,
            // HANDSHAKE_DONE counts as Sent only with its frame; a CID leaves its queue only with one.
            final(self).local_cids.pending_spec().len() + final(self).peer_cids.retires_owed()
                + final(fs)@.len() == old(self).local_cids.pending_spec().len()
                + old(self).peer_cids.retires_owed() + old(fs)@.len() + (if old(self).hs_done is Pending
                && final(self).hs_done is Sent {
                1int
            } else {
                0int
            }),
            // ruling POLLC-R1: no frame placed, no room taken.
            final(fs)@.len() == old(fs)@.len() ==> *final(left) == *old(left),
            // An owed HANDSHAKE_DONE with a slot and its one byte goes in.
            old(fs)@.len() < crate::sent::MAX_REC_FRAMES && *old(left) >= 1 && final(fs)@.len() == old(fs)@.len()
                ==> !(final(self).hs_done is Pending),
            // Nothing placed with a slot and `POLL_MIN` bytes of room: no connection ID frame is owed.
            old(fs)@.len() < crate::sent::MAX_REC_FRAMES && *old(left) >= crate::streams::POLL_MIN && final(fs)@.len() == old(fs)@.len()
                ==> crate::cid::cids_clear(final(self).local_cids, final(self).peer_cids),
    {
        // The steps' relations are composed unopened (rlimit).
        hide(tx_frames);
        hide(crypto_of);
        hide(Connection::tx_kept);
        proof {
            if sized() {
                lemma_sized();
            }
        }
        let ghost n0 = fs@.len();
        let ghost s0 = *self;
        let ghost v0 = frames_view(fs@);
        self.handshake_done_frame(left, fs, Ghost(base), Ghost(room), Tracked(bud));
        proof {
            if fs@.len() == n0 + 1 {
                assert(frames_view(fs@)[n0 as int] == fs@.last()@);
            }
        }
        let ghost s1 = *self;
        let ghost v1 = frames_view(fs@);
        let ghost n1 = fs@.len();
        self.new_cid_frames(left, fs, Ghost(base), Ghost(room), Tracked(bud));
        let ghost s2 = *self;
        let ghost v2 = frames_view(fs@);
        let ghost n2 = fs@.len();
        self.retire_cid_frames(left, fs, Ghost(base), Ghost(room), Tracked(bud));
        proof {
            assert(dues_out(s0.dues(), v0, self.dues(), frames_view(fs@))) by {
                assert(no_tx_from(v2, v0.len() as int)) by {
                    assert(plain_frames(v2));
                }
                assert(no_tx_from(v1, v0.len() as int)) by {
                    assert forall|i: int| v0.len() <= i < v1.len() implies !((#[trigger] v1[i]) is Stream) && !(v1[i] is ResetStream) by {
                        assert(v2[i] == v1[i]);
                    }
                }
                if v1.len() == v0.len() {
                    assert(v1 =~= v0);
                    lemma_dues_more(s0.dues(), v0, s1.dues(), v1);
                } else {
                    let g = SpecFrame::HandshakeDone;
                    assert(v1 =~= v0.push(g));
                    lemma_dues_push(s0.dues(), v0, s1.dues(), g);
                }
                lemma_dues_trans(s0.dues(), v0, s1.dues(), v1, s2.dues(), v2);
                lemma_dues_trans(s0.dues(), v0, s2.dues(), v2, self.dues(), frames_view(fs@));
            }
            assert(n0 < crate::sent::MAX_REC_FRAMES && *old(left) >= crate::streams::POLL_MIN && fs@.len() == n0 ==> crate::cid::cids_clear(
                self.local_cids, self.peer_cids)) by {
                reveal(crate::cid::cids_clear);
            }
            // The three steps composed one fact at a time (split for the rlimit).
            assert(ids_out(s0.local_cids.sent_spec(), v0, self.local_cids.sent_spec(), frames_view(fs@))) by {
                reveal(ids_out);
            }
            assert(extends(v0, v1) && extends(v1, v2) && extends(v2, frames_view(fs@)));
            assert(frame_pieces(frames_view(fs@)) == frame_pieces(v0));
            assert(no_crypto_from(frames_view(fs@), v0.len() as int)) by {
                let v = frames_view(fs@);
                assert forall|i: int| v0.len() <= i < v.len() implies !(#[trigger] v[i] is Crypto) by {
                    if i < v2.len() {
                        assert(v[i] == v2[i]);
                        if i < v1.len() {
                            assert(v2[i] == v1[i]);
                        }
                    }
                }
            }
            assert(s1.peer_cids == s0.peer_cids && s1.local_cids == s0.local_cids);
            assert(s2.peer_cids == s1.peer_cids && s2.hs_done == s1.hs_done);
            assert(self.local_cids == s2.local_cids && self.hs_done == s2.hs_done);
            Connection::lemma_tx_kept_trans(s0, s1, s2);
            Connection::lemma_tx_kept_trans(s0, s2, *self);
            assert(s1.lc == s0.lc && s2.lc == s1.lc) by { reveal(Connection::tx_kept); }
            Connection::lemma_tx_levels(s0, s1);
            Connection::lemma_tx_levels(s1, s2);
            Connection::lemma_tx_frame_trans(s0, s1, s2);
            Connection::lemma_tx_frame_trans(s0, s2, *self);
            Connection::lemma_tx_levels(s0, s1);
            Connection::lemma_tx_levels(s0, s2);
        }
    }

    /// HANDSHAKE_DONE if it is owed and fits: it counts as Sent exactly when it is placed.
    #[verifier::spinoff_prover]
    pub(super) fn handshake_done_frame(
        &mut self,
        left: &mut usize,
        fs: &mut Vec<Frame>,
        Ghost(base): Ghost<int>,
        Ghost(room): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            tx_frames(frames_view(old(fs)@), PacketKind::OneRtt, base, *old(left) as nat, room),
        ensures
            final(bud).asked() <= old(bud).asked() + scratch(1) + frame_push(),
            final(bud).n() == old(bud).n(),
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).tx_kept(*old(self)),
            final(self).now == old(self).now,
            final(self).streams == old(self).streams,
            final(self).ctxs_same(*old(self)),
            final(self).polled@ == if final(fs)@.len() == old(fs)@.len() { old(self).polled@ } else { old(self).polled@.push(SpecFrame::HandshakeDone) },
            tx_frames(frames_view(final(fs)@), PacketKind::OneRtt, base, *final(left) as nat, room),
            extends(frames_view(old(fs)@), frames_view(final(fs)@)),
            no_stream(frames_view(old(fs)@)) ==> no_stream(frames_view(final(fs)@)),
            crypto_of(frames_view(old(fs)@), PacketKind::OneRtt, old(self).tls_out@) ==> crypto_of(frames_view(final(fs)@),
                PacketKind::OneRtt, old(self).tls_out@),
            frames_drawn(old(self).issued_g@, frames_view(old(fs)@)) ==> frames_drawn(old(self).issued_g@, frames_view(final(fs)@)),
            frames_retire(frames_view(old(fs)@), old(self).peer_cids) ==> frames_retire(frames_view(final(fs)@), old(self).peer_cids),
            plain_frames(frames_view(old(fs)@)) ==> plain_frames(frames_view(final(fs)@)),
            frame_pieces(frames_view(final(fs)@)) == frame_pieces(frames_view(old(fs)@)),
            no_crypto_from(frames_view(final(fs)@), old(fs)@.len() as int),
            final(self).pend == old(self).pend,
            (final(fs)@.len() == old(fs)@.len() + 1) <==> (old(self).hs_done is Pending
                && final(self).hs_done is Sent),
            final(fs)@.len() == old(fs)@.len() ==> final(self).hs_done == old(self).hs_done,
            final(fs)@.len() == old(fs)@.len() + 1 ==> final(fs)@.last()@ is HandshakeDone,
            final(fs)@.len() <= old(fs)@.len() + 1,
            final(self).local_cids == old(self).local_cids,
            ids_of(frames_view(final(fs)@)) == ids_of(frames_view(old(fs)@)),
            final(self).peer_cids == old(self).peer_cids,
            // ruling POLLC-R1: no frame placed, no room taken.
            final(fs)@.len() == old(fs)@.len() ==> *final(left) == *old(left),
            old(fs)@.len() < crate::sent::MAX_REC_FRAMES && *old(left) >= 1 ==> !(final(self).hs_done is Pending),
    {
        proof { reveal(Connection::tx_frame); }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-19.20
        //# Servers MUST
        //# NOT send a HANDSHAKE_DONE frame before completing the handshake.
        // P9: `collect_others_b` calls this only once the handshake is complete (`hd_ok`).
        if matches!(self.hs_done, HsDone::Pending) {
            let f = Frame::HandshakeDone;
            let ghost sf1 = frames_view(fs@);
            proof {
                wire::varint::lemma_serialize_bytes::<true>(crate::codes::FRAME_HANDSHAKE_DONE);
                assert(spec_frame_bytes(SpecFrame::HandshakeDone).len() == 1);
            }
            if try_place(f, left, fs, Ghost(PacketKind::OneRtt), Ghost(base), Ghost(room), Tracked(bud)) {
                self.hs_done = HsDone::Sent;
                proof { lemma_crypto_push(frames_view(old(fs)@), frames_view(fs@), PacketKind::OneRtt, self.tls_out@); }
                let ghost p = self.polled@.push(SpecFrame::HandshakeDone);
                proof {
                    assert(frames_view(fs@) =~= sf1.push(SpecFrame::HandshakeDone));
                    assert(sf1.push(SpecFrame::HandshakeDone).drop_last() =~= sf1);
                    assert(p[p.len() - 1] == SpecFrame::HandshakeDone);
                    assert forall|x: SpecFrame| self.polled@.contains(x) implies p.contains(x) by {
                        let i = choose|i: int| 0 <= i < self.polled@.len() && self.polled@[i] == x;
                        assert(p[i] == x);
                    }
                }
                self.polled = Ghost(p);
            }
            proof {
                lemma_retire_push(sf1, SpecFrame::HandshakeDone, self.peer_cids);
            }
        }
    }

    /// The ID of the NEW_CONNECTION_ID `g` just placed, committed: what `new_cid_frames` keeps of the IDs holds again (split
    /// from it for the rlimit). `c` is the connection before the commit, `me` after it.
    #[verifier::spinoff_prover]
    proof fn lemma_cid_committed(s0: Connection, c: Connection, me: Connection, sf0: Seq<SpecFrame>, sf1: Seq<SpecFrame>,
        v: Seq<SpecFrame>, g: SpecFrame)
        requires
            c.wf(),
            c.local_cids.wf(),
            me == (Connection { local_cids: me.local_cids, ..c }),
            c.local_cids.pending_spec().len() > 0,
            me.local_cids.pending_spec() == c.local_cids.pending_spec().drop_first(),
            me.local_cids.active_spec() == c.local_cids.active_spec(),
            me.local_cids.ever_spec() == c.local_cids.ever_spec(),
            me.local_cids.next_seq_spec() == c.local_cids.next_seq_spec(),
            me.local_cids.reset_key_spec() == c.local_cids.reset_key_spec(),
            me.local_cids.wf(),
            me.local_cids.sent_spec() == c.local_cids.sent_spec().push(
                (c.local_cids.pending_spec()[0], c.local_cids.issued()[c.local_cids.pending_spec()[0] as int])),
            g is NewConnectionId,
            crate::cid::local_has_seq(c.local_cids.active_spec(), g->NewConnectionId_seq),
            g->NewConnectionId_seq == c.local_cids.pending_spec()[0],
            g->NewConnectionId_cid == c.local_cids.issued()[c.local_cids.pending_spec()[0] as int],
            extends(sf1, v),
            v.len() == sf1.len() + 1,
            v.last() == g,
            sf0.len() <= sf1.len(),
            no_tx_from(sf1, sf0.len() as int),
            ids_out(s0.local_cids.sent_spec(), sf0, c.local_cids.sent_spec(), sf1),
            forall|s: u64| #[trigger] crate::api_spec::conn_marks::id_out(c.local_cids, s) ==> crate::api_spec::conn_marks::id_out(s0.local_cids, s)
                || framed(sf1, Claim::Is(RecFrame::NewConnectionId { seq: s })),
        ensures
            me.wf_cidq(),
            ids_out(s0.local_cids.sent_spec(), sf0, me.local_cids.sent_spec(), v),
            no_tx_from(v, sf0.len() as int),
            forall|s: u64| #[trigger] crate::api_spec::conn_marks::id_out(me.local_cids, s) ==> crate::api_spec::conn_marks::id_out(s0.local_cids, s)
                || framed(v, Claim::Is(RecFrame::NewConnectionId { seq: s })),
    {
        reveal(parts::wf_parts);
        reveal(parts::wf_cidq);
        assert(c.wf_cidq());
        let p0 = c.local_cids.pending_spec();
        let s1 = g->NewConnectionId_seq;
        assert(v[v.len() - 1] == g);
        assert(framed(v, Claim::Is(RecFrame::NewConnectionId { seq: s1 }))) by {
            let d = desc_spec(g)->0;
            assert(seq![d].len() == 1 && seq![d][0] == d);
            assert(says(v[v.len() - 1], Claim::Is(RecFrame::NewConnectionId { seq: s1 })));
        }
        assert forall|q: Claim| #[trigger] framed(sf1, q) implies framed(v, q) by {
            let i = choose|i: int| 0 <= i < sf1.len() && says(#[trigger] sf1[i], q);
            assert(v[i] == sf1[i]);
        }
        assert forall|s: u64| #[trigger] crate::api_spec::conn_marks::id_out(me.local_cids, s) implies
            crate::api_spec::conn_marks::id_out(s0.local_cids, s) || framed(v, Claim::Is(RecFrame::NewConnectionId { seq: s })) by {
            if s != s1 {
                if p0.contains(s) {
                    let j = choose|j: int| 0 <= j < p0.len() && p0[j] == s;
                    assert(me.local_cids.pending_spec()[j - 1] == s);
                }
                assert(crate::api_spec::conn_marks::id_out(c.local_cids, s));
            }
        }
        crate::cid::lemma_stale_push(c.local_cids.sent_spec(), c.local_cids.active_spec(), (g->NewConnectionId_seq, g->NewConnectionId_cid));
        assert(me.local_cids.sent_spec() =~= c.local_cids.sent_spec().push((g->NewConnectionId_seq, g->NewConnectionId_cid)));
        crate::api_spec::ids_held::lemma_allowed_less(c.local_cids, me.local_cids, me.peer_tp);
        lemma_new_cid_out(s0.local_cids.sent_spec(), sf0, c.local_cids.sent_spec(), sf1, g, v);
        assert(no_tx_from(v, sf0.len() as int)) by {
            assert forall|i: int| sf0.len() <= i < v.len() implies !((#[trigger] v[i]) is Stream) && !(v[i] is ResetStream) by {
                if i < sf1.len() {
                    assert(v[i] == sf1[i]);
                }
            }
        }
        assert(me.wf_cidq());
    }

    /// Each NEW_CONNECTION_ID that fits, stopping at the first that does not.
    #[verifier::spinoff_prover]
    pub(super) fn new_cid_frames(
        &mut self,
        left: &mut usize,
        fs: &mut Vec<Frame>,
        Ghost(base): Ghost<int>,
        Ghost(room): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(bud).n() >= c_tx_new_cid(),
            old(self).wf(),
            tx_frames(frames_view(old(fs)@), PacketKind::OneRtt, base, *old(left) as nat, room),
        ensures
            sized() ==> final(bud).asked() <= old(bud).asked() + 612 + 612 * (final(fs)@.len() - old(fs)@.len()),
            old(bud).n() - final(bud).n() <= c_tx_new_cid(),
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).tx_kept(*old(self)),
            final(self).now == old(self).now,
            final(self).streams == old(self).streams,
            final(self).ctxs_same(*old(self)),
            final(self).polled == old(self).polled,
            tx_frames(frames_view(final(fs)@), PacketKind::OneRtt, base, *final(left) as nat, room),
            extends(frames_view(old(fs)@), frames_view(final(fs)@)),
            no_stream(frames_view(old(fs)@)) ==> no_stream(frames_view(final(fs)@)),
            crypto_of(frames_view(old(fs)@), PacketKind::OneRtt, old(self).tls_out@) ==> crypto_of(frames_view(final(fs)@),
                PacketKind::OneRtt, old(self).tls_out@),
            frames_drawn(old(self).issued_g@, frames_view(old(fs)@)) ==> frames_drawn(old(self).issued_g@, frames_view(final(fs)@)),
            frames_retire(frames_view(old(fs)@), old(self).peer_cids) ==> frames_retire(frames_view(final(fs)@), old(self).peer_cids),
            plain_frames(frames_view(old(fs)@)) ==> plain_frames(frames_view(final(fs)@)),
            frame_pieces(frames_view(final(fs)@)) == frame_pieces(frames_view(old(fs)@)),
            no_crypto_from(frames_view(final(fs)@), old(fs)@.len() as int),
            final(self).pend == old(self).pend,
            final(self).hs_done == old(self).hs_done,
            final(self).local_cids.pending_spec().len() + final(fs)@.len() == old(self).local_cids.pending_spec().len()
                + old(fs)@.len(),
            final(self).peer_cids == old(self).peer_cids,
            ids_out(old(self).local_cids.sent_spec(), frames_view(old(fs)@), final(self).local_cids.sent_spec(), frames_view(final(fs)@)),
            // §13.3: an ID of ours begins to count as sent only in a frame built here.
            dues_out(old(self).dues(), frames_view(old(fs)@), final(self).dues(), frames_view(final(fs)@)),
            // ruling POLLC-R1: no frame placed, no room taken.
            final(fs)@.len() == old(fs)@.len() ==> *final(left) == *old(left),
            // One fits a slot and `POLL_MIN` bytes of room.
            old(fs)@.len() < crate::sent::MAX_REC_FRAMES && *old(left) >= crate::streams::POLL_MIN && final(fs)@.len() == old(fs)@.len()
                ==> final(self).local_cids.pending_spec().len() == 0,
    {
        proof {
            if sized() {
                lemma_sized();
            }
        }
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_parts); }
        let ghost s0 = *self;
        let ghost sf0 = frames_view(fs@);
        let ghost total = self.local_cids.pending_spec().len() + fs@.len();
        proof {
            assert(sf0.skip(sf0.len() as int) =~= Seq::<SpecFrame>::empty());
            lemma_ids_out_none(s0.local_cids.sent_spec(), sf0, sf0);
        }
        proof { self.local_cids.lemma_wf(); }
        proof { lemma_cid_frames_start(sf0, s0.tls_out@, s0.issued_g@, s0.peer_cids); }
        loop
            invariant_except_break
                old(bud).n() - bud.n() <= (fs@.len() - old(fs)@.len()) * (crate::cid::c_lc_find() + 2),
                sized() ==> bud.asked() <= old(bud).asked() + 612 * (fs@.len() - old(fs)@.len()),
            invariant
                Connection::tx_frame(*old(self), *self),
                self.wf(),
                self.tx_kept(s0),
                self.streams == s0.streams,
                self.ctxs_same(s0),
                self.polled == s0.polled,
                self.hs_done == s0.hs_done,
                tx_frames(frames_view(fs@), PacketKind::OneRtt, base, *left as nat, room),
                self.tls_out == s0.tls_out,
                cid_frames_on(sf0, frames_view(fs@), s0.tls_out@, s0.issued_g@, s0.peer_cids),
                self.pend == s0.pend,
                self.local_cids.pending_spec().len() + fs@.len() == total,
                self.peer_cids == s0.peer_cids,
                ids_out(s0.local_cids.sent_spec(), sf0, self.local_cids.sent_spec(), frames_view(fs@)),
                forall|s: u64| #[trigger] crate::api_spec::conn_marks::id_out(self.local_cids, s) ==> crate::api_spec::conn_marks::id_out(s0.local_cids, s)
                    || framed(frames_view(fs@), Claim::Is(RecFrame::NewConnectionId { seq: s })),
                extends(sf0, frames_view(fs@)),
                no_tx_from(frames_view(fs@), sf0.len() as int),
                sf0 == frames_view(old(fs)@),
                fs@.len() >= old(fs)@.len(),
                fs@.len() == old(fs)@.len() ==> *left == *old(left),
                total - old(fs)@.len() < (ISSUE_CAP_LIFETIME as nat + 1),
                old(bud).n() >= c_tx_new_cid(),
            ensures
                sized() ==> bud.asked() <= old(bud).asked() + 612 + 612 * (fs@.len() - old(fs)@.len()),
                old(bud).n() - bud.n() <= c_tx_new_cid(),
                old(fs)@.len() < crate::sent::MAX_REC_FRAMES && *old(left) >= crate::streams::POLL_MIN && fs@.len() == old(fs)@.len()
                    ==> self.local_cids.pending_spec().len() == 0,
            decreases self.local_cids.pending_spec().len(),
        {
            proof { lemma_walk_step((fs@.len() - old(fs)@.len()) as nat, (ISSUE_CAP_LIFETIME as nat + 1), (crate::cid::c_lc_find() + 2)); }
            tick(Tracked(bud), 2);
            proof { reveal(parts::wf_parts); reveal(Connection::tx_frame); }
            let f = match self.local_cids.pending_frame(Tracked(bud)) {
                Some(f) => f,
                None => break,
            };
            let ghost (g, sf1) = (f@, frames_view(fs@));
            proof {
                assert(f@ is NewConnectionId);
                self.local_cids.lemma_wf();
                assert(frame_of(f@, PacketKind::OneRtt, self.tls_out@)) by {
                    reveal(parts::wf_written);
                    assert(self.wf_written());
                }
                self.local_cids.lemma_active_drawn();
            }
            proof { lemma_cid_frame_short(g); }
            proof {
                if sized() {
                    lemma_sized();
                }
            }
            if !try_place(f, left, fs, Ghost(PacketKind::OneRtt), Ghost(base), Ghost(room), Tracked(bud)) {
                break;
            }
            proof {
                lemma_cid_frame_on(sf0, sf1, frames_view(fs@), s0.tls_out@, s0.issued_g@, s0.peer_cids);
            }
            let ghost c = *self;
            proof {
                let i = choose|i: int| 0 <= i < c.local_cids.active_spec().len() && (#[trigger] c.local_cids.active_spec()[i]).0
                    == c.local_cids.pending_spec()[0];
                assert(crate::cid::local_has_seq(c.local_cids.active_spec(), g->NewConnectionId_seq));
            }
            self.local_cids.commit_pending();
            proof {
                Connection::lemma_cid_committed(s0, c, *self, sf0, sf1, frames_view(fs@), g);
                crate::api_spec::ids_held::lemma_allowed_less(c.local_cids, self.local_cids, self.peer_tp);
                crate::cid::lemma_stale_push(c.local_cids.sent_spec(), c.local_cids.active_spec(), (g->NewConnectionId_seq, g->NewConnectionId_cid));
                assert(self.local_cids.sent_spec() =~= c.local_cids.sent_spec().push((g->NewConnectionId_seq, g->NewConnectionId_cid)));
            }
        }
        proof {
            lemma_cid_frames_out(sf0, frames_view(fs@), s0.tls_out@, s0.issued_g@, s0.peer_cids);
            lemma_dues_ids(s0.dues(), sf0, self.dues(), frames_view(fs@));
        }
    }

    /// Each RETIRE_CONNECTION_ID that fits, stopping at the first that does not.
    #[verifier::spinoff_prover]
    pub(super) fn retire_cid_frames(
        &mut self,
        left: &mut usize,
        fs: &mut Vec<Frame>,
        Ghost(base): Ghost<int>,
        Ghost(room): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(bud).n() >= c_tx_retire_cid(),
            old(self).wf(),
            tx_frames(frames_view(old(fs)@), PacketKind::OneRtt, base, *old(left) as nat, room),
        ensures
            sized() ==> final(bud).asked() <= old(bud).asked() + 592 + 592 * (final(fs)@.len() - old(fs)@.len()),
            old(bud).n() - final(bud).n() <= c_tx_retire_cid(),
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).tx_kept(*old(self)),
            final(self).now == old(self).now,
            final(self).streams == old(self).streams,
            final(self).ctxs_same(*old(self)),
            final(self).polled == old(self).polled,
            tx_frames(frames_view(final(fs)@), PacketKind::OneRtt, base, *final(left) as nat, room),
            extends(frames_view(old(fs)@), frames_view(final(fs)@)),
            no_stream(frames_view(old(fs)@)) ==> no_stream(frames_view(final(fs)@)),
            crypto_of(frames_view(old(fs)@), PacketKind::OneRtt, old(self).tls_out@) ==> crypto_of(frames_view(final(fs)@),
                PacketKind::OneRtt, old(self).tls_out@),
            frames_drawn(old(self).issued_g@, frames_view(old(fs)@)) ==> frames_drawn(old(self).issued_g@, frames_view(final(fs)@)),
            frames_retire(frames_view(old(fs)@), old(self).peer_cids) ==> frames_retire(frames_view(final(fs)@), old(self).peer_cids),
            plain_frames(frames_view(old(fs)@)) ==> plain_frames(frames_view(final(fs)@)),
            frame_pieces(frames_view(final(fs)@)) == frame_pieces(frames_view(old(fs)@)),
            no_crypto_from(frames_view(final(fs)@), old(fs)@.len() as int),
            final(self).pend == old(self).pend,
            final(self).hs_done == old(self).hs_done,
            final(self).peer_cids.retires_owed() + final(fs)@.len() == old(
                self,
            ).peer_cids.retires_owed() + old(fs)@.len(),
            final(self).local_cids == old(self).local_cids,
            ids_of(frames_view(final(fs)@)) == ids_of(frames_view(old(fs)@)),
            dues_out(old(self).dues(), frames_view(old(fs)@), final(self).dues(), frames_view(final(fs)@)),
            // ruling POLLC-R1: no frame placed, no room taken.
            final(fs)@.len() == old(fs)@.len() ==> *final(left) == *old(left),
            // One fits a slot and `POLL_MIN` bytes of room.
            old(fs)@.len() < crate::sent::MAX_REC_FRAMES && *old(left) >= crate::streams::POLL_MIN && final(fs)@.len() == old(fs)@.len()
                ==> final(self).peer_cids.retires_clear(),
    {
        proof {
            if sized() {
                lemma_sized();
            }
        }
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_dcids); reveal(parts::wf_parts); }
        let ghost s0 = *self;
        let ghost sf0 = frames_view(fs@);
        let ghost total = self.peer_cids.retires_owed() + fs@.len();
        let ghost slack = self.peer_cids.retire_slack() + fs@.len();
        proof { self.peer_cids.lemma_wf(); }
        proof { lemma_dues_more(s0.dues(), sf0, s0.dues(), sf0); }
        proof { lemma_cid_frames_start(sf0, s0.tls_out@, s0.issued_g@, s0.peer_cids); }
        loop
            invariant_except_break
                old(bud).n() - bud.n() <= (fs@.len() - old(fs)@.len()) * 2,
                sized() ==> bud.asked() <= old(bud).asked() + 592 * (fs@.len() - old(fs)@.len()),
            invariant
                Connection::tx_frame(*old(self), *self),
                self.wf(),
                self.tx_kept(s0),
                self.streams == s0.streams,
                self.ctxs_same(s0),
                self.polled == s0.polled,
                self.hs_done == s0.hs_done,
                tx_frames(frames_view(fs@), PacketKind::OneRtt, base, *left as nat, room),
                self.tls_out == s0.tls_out,
                cid_frames_on(sf0, frames_view(fs@), s0.tls_out@, s0.issued_g@, s0.peer_cids),
                self.pend == s0.pend,
                self.peer_cids.retires_owed() + fs@.len() == total,
                self.local_cids == s0.local_cids,
                ids_of(frames_view(fs@)) == ids_of(sf0),
                dues_out(s0.dues(), sf0, self.dues(), frames_view(fs@)),
                fs@.len() >= old(fs)@.len(),
                fs@.len() == old(fs)@.len() ==> *left == *old(left),
                self.peer_cids.retire_slack() + fs@.len() == slack,
                slack - old(fs)@.len() < (2 * PEER_CID_CAP as nat + crate::cid_evict::EVICT_RETIRE_CAP as nat + 1),
                old(bud).n() >= c_tx_retire_cid(),
            ensures
                sized() ==> bud.asked() <= old(bud).asked() + 592 + 592 * (fs@.len() - old(fs)@.len()),
                old(bud).n() - bud.n() <= c_tx_retire_cid(),
                old(fs)@.len() < crate::sent::MAX_REC_FRAMES && *old(left) >= crate::streams::POLL_MIN && fs@.len() == old(fs)@.len()
                    ==> self.peer_cids.retires_clear(),
            decreases self.peer_cids.retire_slack(),
        {
            proof { lemma_walk_step((fs@.len() - old(fs)@.len()) as nat, (2 * PEER_CID_CAP as nat + crate::cid_evict::EVICT_RETIRE_CAP as nat + 1), 2); }
            tick(Tracked(bud), 2);
            proof { reveal(parts::wf_dcids); reveal(parts::wf_parts); reveal(Connection::tx_frame); }
            proof { self.peer_cids.lemma_wf(); }
            let f = match self.peer_cids.pending_retire() {
                Some(f) => f,
                None => break,
            };
            let ghost (g, sf1) = (f@, frames_view(fs@));
            proof { lemma_cid_frame_short(g); }
            proof {
                if sized() {
                    lemma_sized();
                }
            }
            if !try_place(f, left, fs, Ghost(PacketKind::OneRtt), Ghost(base), Ghost(room), Tracked(bud)) {
                break;
            }
            proof { lemma_cid_frame_on(sf0, sf1, frames_view(fs@), s0.tls_out@, s0.issued_g@, s0.peer_cids); }
            let ghost p1 = self.dues();
            self.peer_cids.commit_retire();
            proof {
                assert(frames_view(fs@) =~= sf1.push(g));
                lemma_dues_retired(s0.dues(), sf0, p1, sf1, self.dues(), g);
                assert(sf1.push(g).drop_last() =~= sf1);
            }
        }
        proof { lemma_cid_frames_out(sf0, frames_view(fs@), s0.tls_out@, s0.issued_g@, s0.peer_cids); }
    }

    /// QC6-CUT5: a probe of space `k` is owed (RFC 9002 A.9 `OnLossDetectionTimeout`): `rs`'s count.
    pub(super) fn probe_owed(&self, k: PacketKind) -> (r: bool)
        requires
            self.wf(),
        ensures
            self.rs_view() matches Some(v) ==> r == (v.probes_owed[crate::api::recovery::sp(k)] > 0),
    {
        proof {
            reveal(parts::wf_pn);
            reveal(parts::wf_parts);
        }
        self.rs.probe_state_core(k, 0, false).0
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.1
    //# An endpoint MUST acknowledge all ack-eliciting Initial and Handshake
    //# packets immediately and all ack-eliciting 0-RTT and 1-RTT packets
    //# within its advertised max_ack_delay, with the following exception.
    /// An ACK-only packet may go, and its ACK is due: a packet that elicits no ACK gets none alone.
    pub(super) fn ack_due(&self, k: PacketKind, now: u64) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == ack_is_due(self.recv(k), spec_ms_to_us(self.local_tp.max_ack_delay), now),
            r ==> self.recv(k).ack_only_allowed_spec(),
    {
        proof { reveal(parts::wf_parts); }
        if !self.recv_ref(k).ack_only_allowed() {
            return false;
        }
        match self.recv_ref(k).ack_deadline(ms_to_us(self.local_tp.max_ack_delay)) {
            Some(d) => d <= now,
            None => false,
        }
    }

    /// The packet with these frames and packet number length, before the commit.
    #[verifier::spinoff_prover]
    pub(super) fn make_packet(
        &self,
        k: PacketKind,
        fs: Vec<Frame>,
        pn_len: u8,
        Ghost(base): Ghost<int>,
        Ghost(room): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (p: OutPacket)
        requires
            self.wf(),
            fs@.len() >= 1,
            room <= MAX_DATAGRAM,
            tx_sized(frames_view(fs@), k, base, 0, room),
            min_pn_len(self.sent(k).next_pn_spec(), self.sent(k).largest_acked_spec(), pn_len as nat),
        ensures
            final(bud).asked() <= old(bud).asked() + 2 * crate::ask::m_cid() + measure(),
            final(bud).n() == old(bud).n(),
            p@.kind == k,
            p@.pn == self.sent(k).next_pn_spec(),
            p@.dcid == self.space_dcid(k),
            p@.frames == frames_view(fs@),
            p@.kind is OneRtt || p@.scid == self.issued_g@[0],
            k is OneRtt ==> p@.spin == spin_for(self.spin, p@.dcid),
            out_packet_wf(p@, self.sent(k).largest_acked_spec()),
            out_packet_len(p@) <= room + self.header_bytes_spec(k) + p@.pn_len + AEAD_TAG_LEN + 3,
            // An ACK alone spans the sample (RFC 9001 §5.4.2) unpadded, so it stays out of flight (RFC 9002 §2).
            fs@.len() == 1 && frames_view(fs@)[0] is Ack ==> p@.padding == 0,
            pn_len + frames_len(p@) >= MIN_PN_AND_PAYLOAD ==> p@.padding == 0,
    {
        proof { reveal(parts::wf_dcids); reveal(parts::wf_parts); }
        proof {
            self.paths.lemma_wf();
            assert(path_ok(self.paths.path(self.paths.active_spec())));
        }
        let ghost frames = frames_view(fs@);
        let (dcid, scid, spin) = match k {
            PacketKind::OneRtt => {
                let d = match self.paths.dcid(self.paths.active()) {
                    Some(d) => byteq::room::copy_in(d, Tracked(byteq::budget::Budget::room(bud, crate::ask::m_cid()))),
                    None => {
                        proof {
                            assert(false);
                        }
                        Vec::new()
                    },
                };
                let spin = spin_of(self.spin, d.as_slice());
                (d, Vec::new(), spin)
            },
            _ => {
                let l = self.ids.local_scid();
                let dcid = byteq::room::copy_in(self.ids.client_scid(), Tracked(byteq::budget::Budget::room(bud, crate::ask::m_cid())));
                (dcid, byteq::room::copy_in(l.as_slice(), Tracked(byteq::budget::Budget::room(bud, crate::ask::m_cid()))), false)
            },
        };
        let mut p = OutPacket {
            kind: k,
            dcid,
            scid,
            pn: self.sent_next_pn(k),
            pn_len,
            frames: fs,
            padding: 0,
            spin,
        };
        proof {
            assert(p@.frames == frames);
        }
        proof { Budget::ask(bud, measure()); }
        add_sample_padding(&mut p);
        proof {
            if fs@.len() == 1 && frames[0] is Ack {
                lemma_ack_spans(frames[0]);
                assert(frames =~= seq![frames[0]]);
            }
            lemma_room(p@, room, self.header_bytes_spec(k));
        }
        p
    }

}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
impl Connection {
    #[verifier::spinoff_prover]
    pub(super) fn crypto_frame_b(
        &mut self,
        k: PacketKind,
        left: &mut usize,
        fs: &mut Vec<Frame>,
        Ghost(base): Ghost<int>,
        Ghost(room): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            !(k is OneRtt),
            room <= MAX_DATAGRAM,
            tx_frames(frames_view(old(fs)@), k, base, *old(left) as nat, room),
            old(bud).n() >= c_tx_crypto(),
        ensures
            final(self).peer_cids == old(self).peer_cids,
            sized() ==> final(bud).asked() <= old(bud).asked() + 432 + MAX_DATAGRAM,
            final(self).hs_done == old(self).hs_done,
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).tx_kept(*old(self)),
            final(self).now == old(self).now,
            final(self).streams == old(self).streams,
            final(self).polled == old(self).polled,
            final(self).local_cids == old(self).local_cids,
            ids_of(frames_view(final(fs)@)) == ids_of(frames_view(old(fs)@)),
            tx_frames(frames_view(final(fs)@), k, base, *final(left) as nat, room),
            extends(frames_view(old(fs)@), frames_view(final(fs)@)),
            no_stream(frames_view(old(fs)@)) ==> no_stream(frames_view(final(fs)@)),
            frames_drawn(old(self).issued_g@, frames_view(old(fs)@)) ==> frames_drawn(old(self).issued_g@, frames_view(final(fs)@)),
            frames_retire(frames_view(old(fs)@), old(self).peer_cids) ==> frames_retire(frames_view(final(fs)@), old(self).peer_cids),
            plain_frames(frames_view(old(fs)@)) ==> plain_frames(frames_view(final(fs)@)),
            pend_kept_but(old(self).pend@, final(self).pend@, k),
            tracks(frames_view(old(fs)@), frames_view(final(fs)@), pend_of(old(self).pend@, k), pend_of(final(self).pend@, k)),
            old(bud).n() - final(bud).n() <= c_tx_crypto(),
            // No frame: the contexts stand, and with a record slot and `POLL_MIN` bytes nothing is due (`crypto_out`).
            final(fs)@.len() == old(fs)@.len() ==> final(self).ctxs_same(*old(self)),
            final(fs)@.len() == old(fs)@.len() && old(fs)@.len() < crate::sent::MAX_REC_FRAMES && *old(left)
                >= crate::streams::POLL_MIN ==> !final(self).crypto_due(k),
            crypto_of(frames_view(old(fs)@), k, old(self).tls_out@) ==> crypto_of(frames_view(final(fs)@), k, old(self).tls_out@),
    {
        proof {
            if sized() {
                lemma_sized();
            }
        }
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_parts); }
        proof {
            self.ctx_i.lemma_wf();
            self.ctx_h.lemma_wf();
            lemma_ctx_room(self.ctx_i);
            lemma_ctx_room(self.ctx_h);
            self.ctx_i.lemma_due_next();
            self.ctx_h.lemma_due_next();
        }
        let next = match k {
            PacketKind::Initial => self.ctx_i.next_off_b(Tracked(bud)),
            _ => self.ctx_h.next_off_b(Tracked(bud)),
        };
        let off = match next {
            Some(o) => o,
            None => return,
        };
        let head = 1 + varint_len(off) + 2;
        // D19: the packet's frame cap (`tx_frames`).
        if *left <= head || fs.len() >= crate::sent::MAX_REC_FRAMES {
            return;
        }
        let max_len = *left - head;
        let chunk = self.crypto_poll_b(k, max_len, Tracked(bud));
        if let Some(c) = chunk {
            let ghost (g, sf1) = (SpecFrame::Crypto { offset: c.off, data: c.data@ }, frames_view(fs@));
            proof {
                assert(sf1.push(g).drop_last() =~= sf1);
                lemma_retire_push(sf1, g, self.peer_cids);
            }
            proof { Budget::ask(bud, frame_push()); }
            self.crypto_push(k, c, head, left, fs, Ghost(base), Ghost(room), Ghost(*old(self)));
        }
    }

    /// `crypto_frame_b`'s poll of space `k`'s CRYPTO context for at most `max_len` bytes (split for the rlimit): only
    /// that context changes, and a chunk's piece is new to its flight. A discarded space's context is terminal, so
    /// it polls nothing.
    #[verifier::spinoff_prover]
    pub(super) fn crypto_poll_b(&mut self, k: PacketKind, max_len: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<Chunk>)
        requires
            old(self).wf(),
            !(k is OneRtt),
            old(bud).n() >= c_ack_part() + max_len,
        ensures
            final(bud).asked() <= old(bud).asked() + crate::send_stream::chunk_ask(r),
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf_core(),
            *final(self) == (Connection { ctx_i: final(self).ctx_i, ctx_h: final(self).ctx_h, ..*old(self) }),
            k is Initial ==> final(self).ctx_h == old(self).ctx_h,
            k is Handshake ==> final(self).ctx_i == old(self).ctx_i,
            r is None ==> *final(self) == *old(self),
            max_len >= 2 * crate::ranges::FLOOR && old(self).crypto_due(k) ==> r is Some,
            r matches Some(c) ==> ({
                let w = old(self).tls_out@.at(k);
                c.off + c.data@.len() <= w.len() && c.data@ == w.subrange(c.off as int, c.off + c.data@.len())
            }),
            r matches Some(c) ==> (if k is Initial { old(self).ctx_i } else { old(self).ctx_h }).next_off_spec() == Some(
                c.off,
            ),
            final(self).written_same(*old(self)),
            r matches Some(c) ==> c.off + c.data@.len() <= VARINT_MAX && c.data@.len() <= max_len && ({
                let f0 = if k is Initial { old(self).ctx_i.flight_spec() } else { old(self).ctx_h.flight_spec() };
                let f1 = if k is Initial { final(self).ctx_i.flight_spec() } else { final(self).ctx_h.flight_spec() };
                &&& c.data@.len() == 0 ==> f1 == f0
                &&& c.data@.len() > 0 ==> f1 == f0.insert((c.off, (c.off + c.data@.len()) as u64)) && !f0.contains(
                    (c.off, (c.off + c.data@.len()) as u64),
                )
            }),
            old(bud).n() - final(bud).n() <= c_ack_part() + chunk_len(r),
    {
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_parts); }
        proof { reveal(parts::wf_written); assert(self.wf_written()); }
        proof {
            self.ctx_i.lemma_wf();
            self.ctx_h.lemma_wf();
            lemma_ctx_room(self.ctx_i);
            lemma_ctx_room(self.ctx_h);
            lemma_ctx_both(*self);
            self.ctx_i.lemma_due_next();
            self.ctx_h.lemma_due_next();
            if self.live_i && k is Initial && self.crypto_due(k) {
                if self.ctx_i.next_off_spec() is Some && self.ctx_i.flight_spec() == Set::<(u64, u64)>::empty() {
                    self.ctx_i.lemma_idle_due();
                }
            }
            if self.live_h && k is Handshake && self.crypto_due(k) {
                if self.ctx_h.next_off_spec() is Some && self.ctx_h.flight_spec() == Set::<(u64, u64)>::empty() {
                    self.ctx_h.lemma_idle_due();
                }
            }
        }
        let chunk = match k {
            PacketKind::Initial => self.ctx_i.poll_data_b(max_len as u64, VARINT_MAX, Tracked(bud)),
            _ => self.ctx_h.poll_data_b(max_len as u64, VARINT_MAX, Tracked(bud)),
        };
        proof {
            lemma_ctx_both(*self);
            lemma_grew_refl(self.rs.ld());
            lemma_crypt_step(old(self).ctx_i, old(self).ctx_h, self.rs.ld(), self.ctx_i, self.ctx_h, self.rs.ld());
        }
        chunk
    }

    /// `crypto_frame_b`'s polled chunk `c` as a CRYPTO frame (split for the rlimit): pushed, and its piece joins `pend`
    /// (D10 (b); fresh: `poll_data`). `c0` is the state before the poll.
    pub(super) fn crypto_push(
        &mut self,
        k: PacketKind,
        c: Chunk,
        head: usize,
        left: &mut usize,
        fs: &mut Vec<Frame>,
        Ghost(base): Ghost<int>,
        Ghost(room): Ghost<nat>,
        Ghost(c0): Ghost<Connection>,
    )
        requires
            c0.wf(),
            old(self).wf_core(),
            !(k is OneRtt),
            room <= MAX_DATAGRAM,
            tx_frames(frames_view(old(fs)@), k, base, *old(left) as nat, room),
            c.off + c.data@.len() <= VARINT_MAX,
            head == 1 + rfc_varint_min_len(c.off) + 2,
            old(fs)@.len() < crate::sent::MAX_REC_FRAMES,
            head < *old(left),
            c.data@.len() <= *old(left) - head,
            old(self).streams == c0.streams,
            old(self).peer_tp == c0.peer_tp,
            k is Initial ==> old(self).ctx_h == c0.ctx_h,
            k is Handshake ==> old(self).ctx_i == c0.ctx_i,
            ({
                let f0 = if k is Initial { c0.ctx_i.flight_spec() } else { c0.ctx_h.flight_spec() };
                let f1 = if k is Initial { old(self).ctx_i.flight_spec() } else { old(self).ctx_h.flight_spec() };
                &&& c.data@.len() == 0 ==> f1 == f0
                &&& c.data@.len() > 0 ==> f1 == f0.insert((c.off, (c.off + c.data@.len()) as u64)) && !f0.contains(
                    (c.off, (c.off + c.data@.len()) as u64),
                )
            }),
            old(self).pend@ == c0.pend@,
            old(self).rs == c0.rs,
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            *final(self) == (Connection { pend: final(self).pend, ..*old(self) }),
            final(self).pend@ == pend_with(c0.pend@, k, msum(pend_of(c0.pend@, k), ms_of(piece_of(
                SpecFrame::Crypto { offset: c.off, data: c.data@ },
            )))),
            frames_view(final(fs)@) == frames_view(old(fs)@).push(SpecFrame::Crypto { offset: c.off, data: c.data@ }),
            tx_frames(frames_view(final(fs)@), k, base, *final(left) as nat, room),
            extends(frames_view(old(fs)@), frames_view(final(fs)@)),
            tracks(frames_view(old(fs)@), frames_view(final(fs)@), pend_of(c0.pend@, k), pend_of(final(self).pend@, k)),
    {
        proof { reveal(Connection::tx_frame); }
        let ghost sf0 = frames_view(fs@);
        let ghost g = SpecFrame::Crypto { offset: c.off, data: c.data@ };
        push_crypto(c.off, c.data, head, left, fs, Ghost(k), Ghost(base), Ghost(room));
        proof {
            lemma_tracks_push(sf0, g, pend_of(c0.pend@, k));
        }
        let ghost np = pend_with(c0.pend@, k, msum(pend_of(c0.pend@, k), ms_of(piece_of(g))));
        proof {
            Connection::lemma_crypto_poll(c0, *self, k, g, np);
        }
        self.set_pend(Ghost(np));
    }

    #[verifier::spinoff_prover]
    pub(super) fn stream_frames_b(
        &mut self,
        left: usize,
        fs: &mut Vec<Frame>,
        Ghost(base): Ghost<int>,
        Ghost(room): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            no_stream(old(self).polled@),
            tx_frames(frames_view(old(fs)@), PacketKind::OneRtt, base, left as nat, room),
            old(bud).n() >= c_tx_poll(left as nat),
        ensures
            sized() ==> final(bud).asked() <= old(bud).asked() + 1824 + left + 736 * (final(fs)@.len() - old(fs)@.len()),
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).tx_kept(*old(self)),
            final(self).now == old(self).now,
            tx_frames(frames_view(final(fs)@), PacketKind::OneRtt, base, 0, room),
            extends(frames_view(old(fs)@), frames_view(final(fs)@)),
            // P9: the streams give no HANDSHAKE_DONE.
            hd_ok(frames_view(old(fs)@), false) ==> hd_ok(frames_view(final(fs)@), false),
            frames_view(final(fs)@).contains(SpecFrame::HandshakeDone) ==> frames_view(old(fs)@).contains(SpecFrame::HandshakeDone),
            crypto_of(frames_view(old(fs)@), PacketKind::OneRtt, old(self).tls_out@) ==> crypto_of(frames_view(final(fs)@),
                PacketKind::OneRtt, old(self).tls_out@),
            final(self).polled@ == old(self).polled@ + frames_view(final(fs)@).skip(old(fs)@.len() as int),
            no_stream(frames_view(old(fs)@)) ==> frames_written(old(self).streams, frames_view(final(fs)@)),
            frames_drawn(old(self).issued_g@, frames_view(old(fs)@)) ==> frames_drawn(old(self).issued_g@, frames_view(final(fs)@)),
            frames_retire(frames_view(old(fs)@), old(self).peer_cids) ==> frames_retire(frames_view(final(fs)@), old(self).peer_cids),
            final(fs)@.len() == old(fs)@.len() ==> final(fs)@ == old(fs)@,
            pend_kept_but(old(self).pend@, final(self).pend@, PacketKind::OneRtt),
            final(self).local_cids == old(self).local_cids,
            final(self).peer_cids == old(self).peer_cids,
            ids_of(frames_view(final(fs)@)) == ids_of(frames_view(old(fs)@)),
            tracks(frames_view(old(fs)@), frames_view(final(fs)@), old(self).pend@.o, final(self).pend@.o),
            old(bud).n() - final(bud).n() <= c_tx_poll(left as nat),
            Connection::streams_tx(*old(self), *final(self)),
            super::streams_said(old(self).streams, final(self).streams, frames_view(final(fs)@).skip(old(fs)@.len() as int)),
            final(self).hs_done == old(self).hs_done,
            // ruling POLLC-R1: nothing polled with a record slot and `POLL_MIN` bytes of room: nothing owed.
            final(fs)@.len() == old(fs)@.len() && old(fs)@.len() < crate::sent::MAX_REC_FRAMES && left
                >= crate::streams::POLL_MIN ==> (final(self).streams matches Some(s) ==> s.tx_clear()),
            final(self).hs_done == old(self).hs_done,
            final(self).ctxs_same(*old(self)),
    {
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost s0 = self.streams->0;
        let ghost out0 = fs@;
        match &mut self.streams {
            Some(s) => {
                s.poll_frames_b(left, fs, Tracked(bud));
                proof {
                    lemma_polled(s0, out0, fs@, base, left as nat, room);
                    lemma_polled_no_hd(s0, out0, fs@);
                    lemma_polled_frames(s0, out0, fs@, old(self).tls_out@);
                }
            },
            None => {
                proof {
                    assert(frames_view(fs@).skip(out0.len() as int) =~= Seq::<SpecFrame>::empty());
                }
            },
        }
        proof {
            assert(frames_view(fs@.skip(out0.len() as int)) =~= frames_view(fs@).skip(out0.len() as int));
            assert(super::streams_said(old(self).streams, self.streams, frames_view(fs@).skip(out0.len() as int)));
        }
        // D10 (b): the polled pieces join `pend`, each stream's flight gained exactly them.
        let ghost np = if old(self).streams is Some {
            pend_with(old(self).pend@, PacketKind::OneRtt, msum(old(self).pend@.o, frame_pieces(frames_view(fs@.skip(out0.len() as int)))))
        } else {
            old(self).pend@
        };
        proof {
            if old(self).streams is Some {
                Connection::lemma_stream_poll(*old(self), *self, out0, fs@, np);
            }
            lemma_polled_written(old(self).streams, out0, fs@);
        }
        self.pend = Ghost(np);
        let ghost p = self.polled@ + frames_view(fs@).skip(out0.len() as int);
        proof {
            lemma_polled_joined(self.polled@, out0, fs@, self.streams, p);
        }
        self.polled = Ghost(p);
        proof {
            if old(self).streams is Some {
                lemma_polled_made(self.streams->0, frames_view(fs@.skip(out0.len() as int)));
                lemma_polled_from(s0, self.streams->0, old(self).polled@, self.polled@, frames_view(fs@.skip(out0.len() as int)));
            }
            Connection::lemma_ev_tx(*old(self), *self);
            Connection::lemma_stx_writes(*old(self), *self);
            if old(self).streams is Some {
                lemma_polled_no_id(s0, out0, fs@);
                lemma_polled_ids(frames_view(out0), frames_view(fs@));
                lemma_polled_retire(s0, out0, fs@, self.peer_cids);
            }
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.2
    //# The server MUST send a
    //# HANDSHAKE_DONE frame as soon as the handshake is complete.
    /// The next packet of space `k` takes an owed HANDSHAKE_DONE.
    pub(super) open(super) spec fn done_due(&self, k: PacketKind) -> bool {
        k is OneRtt && self.complete && self.hs_done is Pending
    }

    /// QC6-CUT5: an ack-eliciting packet of space `k` may be recorded on `rs`: a record slot (RFC 9002 A.5; D9's
    /// probe reserve keeps one for a probe) and, unless a probe of `k` is owed (§6.2.4: probes ignore the congestion
    /// window), the active path's room for a full datagram (§7; quinn's check). A 1-RTT packet before the handshake
    /// completes needs room for two and is no probe: no timer covers it, so it never spends the last of the burst
    /// allowance (`rec_timed`). While any space owes a probe only one that owes one sends more than an ACK: a PTO lets two datagrams
    /// past the window (§6.2.4), and a packet of another space sent first would take one of them from a probe still owed.
    /// One that carries HANDSHAKE_DONE (`done`) is held to congestion control alone (`cc_room_spec`), so it may take of
    /// the probe reserve.
    pub(super) open(super) spec fn rec_room_for(&self, k: PacketKind, done: bool) -> bool {
        match self.rs_view() {
            Some(v) => {
                &&& v.records_total < crate::api::recovery::MAX_RECORDS
                // N8: a discarded space records nothing (the 1-RTT one at Closed).
                &&& v.space_gen[crate::api::recovery::sp(k)] == 0
                &&& if k is OneRtt && !self.complete {
                    !crate::api_spec::ld_run::probe_owed(v) && crate::api::recovery::send_room_spec(v, crate::api_spec::evict::path_slot(self.paths.active_spec())) >= 2 * MAX_DATAGRAM
                } else {
                    v.probes_owed[crate::api::recovery::sp(k)] > 0 || !crate::api_spec::ld_run::probe_owed(v) && (if done {
                        crate::api::recovery::cc_room_spec(v, crate::api_spec::evict::path_slot(self.paths.active_spec()))
                    } else {
                        crate::api::recovery::send_room_spec(v, crate::api_spec::evict::path_slot(self.paths.active_spec()))
                    }) >= MAX_DATAGRAM
                }
            },
            None => false,
        }
    }

    /// `rec_room_for` of the packet built next.
    pub(super) open(super) spec fn rec_room_ok(&self, k: PacketKind) -> bool {
        self.rec_room_for(k, self.done_due(k))
    }

    /// COORD-CT121: `rec_room_for(k, done)` with a record slot left once the `n` ack-eliciting packets already
    /// in the datagram are recorded, which waits until it is padded (`record_built_b`). Their bytes need no share: the
    /// room is a whole datagram's, and `k`'s packet goes in the same one. A 1-RTT packet before the handshake completes is
    /// its datagram's first.
    pub(super) open(super) spec fn room_after_for(&self, k: PacketKind, n: nat, done: bool) -> bool {
        &&& self.rec_room_for(k, done)
        &&& k is OneRtt ==> self.complete || n == 0
        &&& self.rs_view()->0.records_total + n < if self.probe_owed_spec(k) || done {
            crate::api::recovery::MAX_RECORDS
        } else {
            crate::api::recovery::N_DATA
        }
    }

    /// `room_after_for` of the packet built next.
    pub(super) open(super) spec fn room_after(&self, k: PacketKind, n: nat) -> bool {
        self.room_after_for(k, n, self.done_due(k))
    }

    /// The room a packet was let in by is the room of what it carries: HANDSHAKE_DONE when one is due, else a probe.
    pub(super) proof fn lemma_room_built(&self, k: PacketKind, n: nat, done: bool)
        requires
            self.room_after(k, n),
            done || !self.done_due(k) || self.probe_owed_spec(k),
        ensures
            self.room_after_for(k, n, done),
    {
    }

    /// `room_after(k, n)`, on `x_rec(0)`.
    pub(super) fn rec_room(&self, k: PacketKind, n: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            n <= 3,
            old(bud).n() >= crate::api::cost::x_rec(0),
        ensures
            final(bud).asked() <= old(bud).asked(),
            r == self.room_after(k, n as nat),
            old(bud).n() - final(bud).n() <= crate::api::cost::x_rec(0),
    {
        proof {
            reveal(parts::wf_parts);
            reveal(parts::wf_pn);
            self.paths.lemma_wf();
        }
        let q = self.paths.active();
        let r = &self.rs;
        proof {
            r.lemma_wf();
            assert(self.paths.ids().contains(q));
            crate::api_spec::evict::lemma_slots(self.paths.ids());
            assert(r.view().cc.contains_key(path_slot(q)));
        }
        let done = matches!(k, PacketKind::OneRtt) && self.complete && matches!(self.hs_done, HsDone::Pending);
        let (owed, slot) = r.probe_state_core(k, n, done);
        if !slot || !r.space_live(k) {
            return false;
        }
        let some = r.room_state_core().0;
        if matches!(k, PacketKind::OneRtt) && !self.complete {
            return n == 0 && !some && r.rec().window_room(slot_of(q), Tracked(bud)) >= 2 * MAX_DATAGRAM as u64;
        }
        if owed {
            return true;
        }
        if some {
            return false;
        }
        let room = if done {
            r.rec().cc_room(slot_of(q), Tracked(bud))
        } else {
            r.rec().window_room(slot_of(q), Tracked(bud))
        };
        room >= MAX_DATAGRAM as u64
    }

    /// What `collect_others_b` adds to a packet of space `k` whose frames were `f0`, with `left` bytes of its `room` to
    /// fill: its two arms are fns of their own for the rlimit.
    pub(super) open(super) spec fn others_added(o: Connection, c: Connection, k: PacketKind, left: usize, f0: Seq<Frame>, f1: Seq<Frame>, room: nat) -> bool {
        &&& Connection::tx_frame(o, c)
        &&& c.wf()
        &&& c.tx_kept(o)
        &&& c.now == o.now
        &&& tx_frames(frames_view(f1), k, f0.len() as int, 0, room)
        &&& extends(frames_view(f0), frames_view(f1))
        &&& (no_stream(frames_view(f0)) ==> frames_written(o.streams, frames_view(f1)))
        &&& (frames_drawn(o.issued_g@, frames_view(f0)) ==> frames_drawn(o.issued_g@, frames_view(f1)))
        &&& (frames_retire(frames_view(f0), o.peer_cids) ==> frames_retire(frames_view(f1), o.peer_cids))
        &&& (hd_ok(frames_view(f0), false) ==> hd_ok(frames_view(f1), o.complete))
        &&& in_tail(c.polled@, frames_view(f1), f0.len() as int)
        &&& (!(k is OneRtt) ==> c.polled == o.polled)
        &&& ids_out(o.local_cids.sent_spec(), frames_view(f0), c.local_cids.sent_spec(), frames_view(f1))
        &&& dues_out(o.dues(), frames_view(f0), c.dues(), frames_view(f1))
        &&& (!(k is OneRtt) ==> c.local_cids.sent_spec() == o.local_cids.sent_spec())
        &&& pend_kept_but(o.pend@, c.pend@, k)
        &&& tracks(frames_view(f0), frames_view(f1), pend_of(o.pend@, k), pend_of(c.pend@, k))
        &&& Connection::streams_tx(o, c)
        &&& (crypto_of(frames_view(f0), k, o.tls_out@) ==> crypto_of(frames_view(f1), k, o.tls_out@))
        // ruling POLLC-R1: a 1-RTT packet that gained nothing had a stream poll that found nothing owed.
        &&& (k is OneRtt && f1.len() == f0.len() && f0.len() < crate::sent::MAX_REC_FRAMES && left >= crate::streams::POLL_MIN ==> c.owed_clear())
        // RFC 9001 §4.1.2: an owed HANDSHAKE_DONE with a slot and a byte of room goes in.
        &&& (k is OneRtt && o.done_due(k) && f0.len() < crate::sent::MAX_REC_FRAMES && left >= 1 ==> frames_view(f1).contains(SpecFrame::HandshakeDone))
        // The same of an Initial or a Handshake packet's CRYPTO poll (`crypto_out`).
        &&& (k is OneRtt || f1.len() == f0.len() ==> c.ctxs_same(o))
        &&& (!(k is OneRtt) && f1.len() == f0.len() && f0.len() < crate::sent::MAX_REC_FRAMES && left >= crate::streams::POLL_MIN ==> !c.crypto_due(k))
    }

    /// `collect_others_b`'s 1-RTT arm: control frames, then stream data.
    #[verifier::spinoff_prover]
    fn others_app_b(
        &mut self,
        left: usize,
        fs: &mut Vec<Frame>,
        Ghost(room): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).polled@.len() == 0,
            no_stream(frames_view(old(fs)@)),
            plain_frames(frames_view(old(fs)@)),
            room <= MAX_DATAGRAM,
            tx_frames(frames_view(old(fs)@), PacketKind::OneRtt, old(fs)@.len() as int, left as nat, room),
            old(bud).n() >= c_tx_fr(PacketKind::OneRtt),
        ensures
            sized() ==> final(bud).asked() <= old(bud).asked() + 3392 + MAX_DATAGRAM + 736 * (final(fs)@.len() - old(fs)@.len()),
            Connection::others_added(*old(self), *final(self), PacketKind::OneRtt, left, old(fs)@, final(fs)@, room),
            old(bud).n() - final(bud).n() <= c_tx_fr(PacketKind::OneRtt),
    {
        proof { reveal(Connection::tx_frame); }
        let n = fs.len();
        let ghost base = n as int;
        let ghost f0 = frames_view(fs@);
        let ghost old_left = left;
        let mut left = left;
        // HANDSHAKE_DONE (P9), NEW_CONNECTION_ID and RETIRE_CONNECTION_ID wait for the handshake.
        if self.complete {
            self.control_frames(&mut left, fs, Ghost(base), Ghost(room), Tracked(bud));
        } else {
            proof {
                lemma_ids_out_same(self.local_cids.sent_spec(), f0);
                lemma_dues_more(self.dues(), f0, self.dues(), f0);
            }
        }
        let ghost mid = fs@;
        let ghost c1 = *self;
        proof {
            lemma_tx_stream_le(left as nat);
            assert(old(self).polled@ =~= Seq::<SpecFrame>::empty());
            Connection::lemma_others_control(*old(self), c1, f0, frames_view(mid), base);
        }
        self.stream_frames_b(left, fs, Ghost(base), Ghost(room), Tracked(bud));
        proof {
            Connection::lemma_stx_trans(*old(self), c1, *self);
            Connection::lemma_others_stream(*old(self), c1, *self, f0, frames_view(mid), frames_view(fs@), base);
            assert(fs@.len() == n ==> fs@ == mid);
            lemma_retire_same(frames_view(mid), c1.peer_cids, old(self).peer_cids);
            lemma_retire_same(frames_view(fs@), c1.peer_cids, old(self).peer_cids);
            if old(self).done_due(PacketKind::OneRtt) && n < crate::sent::MAX_REC_FRAMES && old_left >= 1 {
                assert(frames_view(mid)[base] is HandshakeDone);
                assert(frames_view(fs@)[base] == frames_view(mid)[base]);
            }
        }
    }

    /// `others_app_b`'s control frames, as its stream frames find them.
    proof fn lemma_others_control(o: Connection, c1: Connection, f0: Seq<SpecFrame>, mid: Seq<SpecFrame>, base: int)
        requires
            o.wf(),
            c1.wf(),
            Connection::tx_frame(o, c1),
            c1.tx_kept(o),
            c1.streams == o.streams,
            o.phase_spec() is Open,
            o.polled@.len() == 0,
            c1.polled@ == o.polled@ || c1.polled@ == o.polled@.push(SpecFrame::HandshakeDone),
        ensures
            c1.phase_spec() is Open,
            no_stream(c1.polled@),
            Connection::streams_tx(o, c1),
    {
        reveal(Connection::tx_frame);
        Connection::lemma_stx_cut(o, c1);
    }

    /// The polled frames and the connection IDs sent, over `others_app_b`'s two steps.
    proof fn lemma_others_stream(o: Connection, c1: Connection, c: Connection, f0: Seq<SpecFrame>, mid: Seq<SpecFrame>, f1: Seq<SpecFrame>, base: int)
        requires
            f0.len() == base,
            extends(f0, mid),
            extends(mid, f1),
            plain_frames(mid),
            o.polled@.len() == 0,
            c1.polled@ == o.polled@ || c1.polled@ == o.polled@.push(SpecFrame::HandshakeDone) && base < mid.len() && mid[base] is HandshakeDone,
            c.polled@ == c1.polled@ + f1.skip(mid.len() as int),
            c1.pend == o.pend,
            frame_pieces(mid) == frame_pieces(f0),
            no_crypto_from(mid, base),
            tracks(mid, f1, c1.pend@.o, c.pend@.o),
            ids_out(o.local_cids.sent_spec(), f0, c1.local_cids.sent_spec(), mid),
            c.local_cids == c1.local_cids,
            dues_out(o.dues(), f0, c1.dues(), mid),
            c.peer_cids == c1.peer_cids,
            super::streams_said(c1.streams, c.streams, f1.skip(mid.len() as int)),
            ids_of(f1) == ids_of(mid),
            f1.contains(SpecFrame::HandshakeDone) ==> mid.contains(SpecFrame::HandshakeDone),
            c.hs_done == c1.hs_done,
        ensures
            in_tail(c.polled@, f1, base),
            tracks(f0, f1, o.pend@.o, c.pend@.o),
            ids_out(o.local_cids.sent_spec(), f0, c.local_cids.sent_spec(), f1),
            dues_out(o.dues(), f0, c.dues(), f1),
    {
        lemma_dues_said(c1.dues(), mid, c.dues(), f1);
        lemma_dues_trans(o.dues(), f0, c1.dues(), mid, c.dues(), f1);
        assert(o.polled@ =~= Seq::<SpecFrame>::empty());
        lemma_in_tail(c1.polled@, mid, f1, base);
        lemma_tracks_trans(f0, mid, f1, o.pend@.o, o.pend@.o, c.pend@.o);
        reveal(ids_out);
    }

    /// Its arm for the Initial and Handshake spaces: CRYPTO.
    #[verifier::spinoff_prover]
    fn others_crypto_b(
        &mut self,
        k: PacketKind,
        left: usize,
        fs: &mut Vec<Frame>,
        Ghost(room): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).polled@.len() == 0,
            no_stream(frames_view(old(fs)@)),
            plain_frames(frames_view(old(fs)@)),
            room <= MAX_DATAGRAM,
            tx_frames(frames_view(old(fs)@), k, old(fs)@.len() as int, left as nat, room),
            old(bud).n() >= c_tx_fr(k),
            !(k is OneRtt),
        ensures
            sized() ==> final(bud).asked() <= old(bud).asked() + 432 + MAX_DATAGRAM,
            Connection::others_added(*old(self), *final(self), k, left, old(fs)@, final(fs)@, room),
            old(bud).n() - final(bud).n() <= c_tx_fr(k),
    {
        proof { reveal(Connection::tx_frame); }
        let n = fs.len();
        let ghost base = n as int;
        let ghost f0 = frames_view(fs@);
        let mut left = left;
        self.crypto_frame_b(k, &mut left, fs, Ghost(base), Ghost(room), Tracked(bud));
        proof {
            let b = frames_view(fs@);
            lemma_ids_out_same(self.local_cids.sent_spec(), f0);
            assert(ids_out(old(self).local_cids.sent_spec(), f0, self.local_cids.sent_spec(), b)) by { reveal(ids_out); }
            lemma_dues_more(old(self).dues(), f0, self.dues(), b);
            assert forall|i: int| 0 <= i < b.len() implies !(#[trigger] b[i] is HandshakeDone) by {
                assert(frame_permitted(spec_frame_type(b[i]), k));
            }
            Connection::lemma_stx_cut(*old(self), *self);
            assert(self.polled@ =~= Seq::<SpecFrame>::empty());
            lemma_in_tail_none(self.polled@, frames_view(fs@), base);
        }
    }

    pub(super) fn collect_others_b(
        &mut self,
        k: PacketKind,
        left: usize,
        fs: &mut Vec<Frame>,
        Ghost(room): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).polled@.len() == 0,
            no_stream(frames_view(old(fs)@)),
            plain_frames(frames_view(old(fs)@)),
            room <= MAX_DATAGRAM,
            tx_frames(frames_view(old(fs)@), k, old(fs)@.len() as int, left as nat, room),
            old(bud).n() >= c_tx_fr(k),
        ensures
            sized() ==> final(bud).asked() <= old(bud).asked() + (if k is OneRtt { 3392 + MAX_DATAGRAM + 736 * (final(fs)@.len() - old(fs)@.len()) } else { 432 + MAX_DATAGRAM as int }),
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).tx_kept(*old(self)),
            final(self).now == old(self).now,
            tx_frames(frames_view(final(fs)@), k, old(fs)@.len() as int, 0, room),
            extends(frames_view(old(fs)@), frames_view(final(fs)@)),
            no_stream(frames_view(old(fs)@)) ==> frames_written(old(self).streams, frames_view(final(fs)@)),
            frames_drawn(old(self).issued_g@, frames_view(old(fs)@)) ==> frames_drawn(old(self).issued_g@, frames_view(final(fs)@)),
            hd_ok(frames_view(old(fs)@), false) ==> hd_ok(frames_view(final(fs)@), old(self).complete),
            in_tail(final(self).polled@, frames_view(final(fs)@), old(fs)@.len() as int),
            !(k is OneRtt) ==> final(self).polled == old(self).polled,
            frames_retire(frames_view(old(fs)@), old(self).peer_cids) ==> frames_retire(frames_view(final(fs)@), old(self).peer_cids),
            ids_out(old(self).local_cids.sent_spec(), frames_view(old(fs)@), final(self).local_cids.sent_spec(), frames_view(final(fs)@)),
            dues_out(old(self).dues(), frames_view(old(fs)@), final(self).dues(), frames_view(final(fs)@)),
            !(k is OneRtt) ==> final(self).local_cids.sent_spec() == old(self).local_cids.sent_spec(),
            pend_kept_but(old(self).pend@, final(self).pend@, k),
            tracks(frames_view(old(fs)@), frames_view(final(fs)@), pend_of(old(self).pend@, k), pend_of(final(self).pend@, k)),
            old(bud).n() - final(bud).n() <= c_tx_fr(k),
            Connection::streams_tx(*old(self), *final(self)),
            crypto_of(frames_view(old(fs)@), k, old(self).tls_out@) ==> crypto_of(frames_view(final(fs)@), k, old(self).tls_out@),
            // ruling POLLC-R1: a 1-RTT packet that gained nothing had a stream poll that found nothing owed.
            k is OneRtt && final(fs)@.len() == old(fs)@.len() && old(fs)@.len() < crate::sent::MAX_REC_FRAMES && left
                >= crate::streams::POLL_MIN ==> final(self).owed_clear(),
            // The same of an Initial or a Handshake packet's CRYPTO poll (`crypto_out`).
            k is OneRtt || final(fs)@.len() == old(fs)@.len() ==> final(self).ctxs_same(*old(self)),
            !(k is OneRtt) && final(fs)@.len() == old(fs)@.len() && old(fs)@.len() < crate::sent::MAX_REC_FRAMES && left
                >= crate::streams::POLL_MIN ==> !final(self).crypto_due(k),
            // With no byte left nothing goes in; with one a HANDSHAKE_DONE that is due does.
            left == 0 ==> final(fs)@ == old(fs)@,
            old(self).done_due(k) && old(fs)@.len() < crate::sent::MAX_REC_FRAMES && left >= 1 ==> frames_view(final(fs)@).contains(
                SpecFrame::HandshakeDone),
    {
        if left == 0 {
            proof {
                Connection::lemma_tx_frame_refl(*self);
                Connection::lemma_stx_cut(*self, *self);
                lemma_ids_out_refl(self.local_cids.sent_spec(), frames_view(fs@));
                lemma_dues_more(self.dues(), frames_view(fs@), self.dues(), frames_view(fs@));
                lemma_in_tail_none(self.polled@, frames_view(fs@), fs@.len() as int);
            }
            return;
        }
        match k {
            PacketKind::OneRtt => self.others_app_b(left, fs, Ghost(room), Tracked(bud)),
            _ => self.others_crypto_b(k, left, fs, Ghost(room), Tracked(bud)),
        }
    }

    /// `collect_frames_b`'s silent close (split from it for the rlimit): four bytes no longer tell space `k`'s next packet
    /// number from those the peer has not acknowledged (RFC 9000 §17.1).
    fn close_spent(&mut self, k: PacketKind)
        requires
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).tx_live(k),
            old(self).pn_spent(k),
            old(self).polled@.len() == 0,
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).phase_spec() is Closed,
            final(self).out_log() == old(self).out_log(),
            final(self).rs == old(self).rs,
            final(self).paths == old(self).paths,
            final(self).crypto_same(*old(self)),
            final(self).now == old(self).now,
            final(self).polled == old(self).polled,
            final(self).pend == old(self).pend,
            final(self).local_cids == old(self).local_cids,
            final(self).rx_log == old(self).rx_log,
            old(self).no_pn(k),
            Connection::streams_tx(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_dcids); }
        proof {
            Connection::lemma_parts_facts(*old(self));
            Connection::lemma_streams_facts(*old(self));
        }
        // an open connection has sent no close
        proof { self.lc.lemma_close_owed(); }
        self.lc.close_silently();
        let ghost cs = *self;
        self.bury_streams();
        proof {
            reveal(Connection::tx_frame);
            Connection::lemma_streams_conn(cs, *self);
            Connection::close_preserves_wf_parts(*old(self), *self);
            Connection::close_preserves_wf_streams(*old(self), *self);
            assert(self.tx_live(k) && self.sent(k) == old(self).sent(k));
            self.lemma_spent_ground(k);
            Connection::lemma_stx_cut(*old(self), *self);
            reveal(Connection::no_pn);
        }
    }

    /// The packet `p` that `c`, `self` with the frames of `p` collected, made of them (split from `collect_frames_b` for the rlimit).
    proof fn lemma_packet_made(&self, c: Connection, p: SpecOutPacket, k: PacketKind, base: int, room: nat, eliciting: bool)
        requires
            self.now == c.now,
            c.tx_kept(*self),
            p.kind == k,
            p.pn == c.sent(k).next_pn_spec(),
            p.dcid == c.space_dcid(k),
            p.kind is OneRtt || p.scid == c.issued_g@[0],
            k is OneRtt ==> p.spin == spin_for(c.spin, p.dcid),
            out_packet_wf(p, c.sent(k).largest_acked_spec()),
            out_packet_len(p) <= room + c.header_bytes_spec(k) + p.pn_len + AEAD_TAG_LEN + 3,
            tx_frames(p.frames, k, base, 0, room),
            hd_ok(p.frames, self.complete),
            ack_ok(p.frames, self.recv(k)),
            frames_timed(p.frames, self.recv(k).heard(), self.now, self.local_tp@.ack_delay_exponent),
            frames_written(self.streams, p.frames),
            frames_drawn(self.issued_g@, p.frames),
            crypto_of(p.frames, k, self.tls_out@),
            frames_retire(p.frames, self.peer_cids),
            base == 1 ==> p.frames.len() > 0 && p.frames[0] is Ack,
            p.frames.len() == 1 && p.frames[0] is Ack ==> p.padding == 0,
            eliciting || base == 1 && p.frames.len() == base,
            eliciting == exists|i: int| 0 <= i < p.frames.len() && ack_eliciting(spec_frame_type(#[trigger] p.frames[i])),
        ensures
            self.packet_ok(p, k, room),
            eliciting == exists|i: int| 0 <= i < p.frames.len() && ack_eliciting(spec_frame_type(#[trigger] p.frames[i])),
            !eliciting ==> lone_ack(p) && p.frames[0] is Ack,
            p.frames.len() <= crate::sent::MAX_REC_FRAMES,
    {
        c.lemma_tx_kept(*self);
    }

    /// `collect_frames_b` with nothing to send: the frames taken are at most an ACK, which leaves no trace (split for the rlimit).
    proof fn lemma_none_collected(o: Connection, c: Connection, fs: Seq<Frame>, head: int, k: PacketKind)
        requires
            o.polled@.len() == 0,
            fs.len() <= head,
            forall|i: int| 0 <= i < head ==> !ack_eliciting(spec_frame_type(#[trigger] frames_view(fs)[i])),
            in_tail(c.polled@, frames_view(fs), head),
            c.local_cids.sent_spec() == o.local_cids.sent_spec() + ids_of(frames_view(fs)),
            dues_out(o.dues(), Seq::empty(), c.dues(), frames_view(fs)),
            pend_kept_but(o.pend@, c.pend@, k),
            pend_of(o.pend@, k) == Multiset::<PieceKey>::empty(),
            pend_of(c.pend@, k) == Multiset::<PieceKey>::empty(),
        ensures
            c.polled@.len() == 0,
            c.local_cids.sent_spec() == o.local_cids.sent_spec() + Seq::<(u64, Seq<u8>)>::empty(),
            dues_out(o.dues(), Seq::empty(), c.dues(), Seq::empty()),
            c.pend@ == o.pend@,
    {
        lemma_quiet_ids(fs, head);
        lemma_polled_empty(c.polled@, frames_view(fs), head);
        lemma_pend_kept(o.pend@, c.pend@, k);
    }

    /// What `collect_frames_b` ensures of the packet `r` it took from `o`, `c` being left, but its cost.
    pub(super) open(super) spec fn collected(
        o: Connection,
        c: Connection,
        k: PacketKind,
        room: usize,
        can_pad: bool,
        n: u64,
        now: u64,
        r: Option<(OutPacket, bool, bool)>,
    ) -> bool {
        &&& Connection::tx_frame(o, c)
        &&& c.wf()
        &&& c.out_log() == o.out_log()
        &&& c.rs == o.rs
        &&& c.paths == o.paths
        &&& c.phase_spec() is Open ==> c.tx_kept(o)
        &&& c.crypto_same(o)
        &&& r is None ==> c.now == o.now
        &&& c.phase_spec() is Open || c.phase_spec() is Closed
        &&& !(c.phase_spec() is Open) ==> c.phase_spec() is Closed && r is None && o.no_pn(k)
        &&& r is None ==> c.polled@.len() == 0
        &&& !(k is OneRtt) ==> c.polled == o.polled
        &&& !(k is OneRtt) ==> c.local_cids.sent_spec() == o.local_cids.sent_spec()
        &&& c.local_cids.sent_spec() == o.local_cids.sent_spec() + match r {
            Some((p, _, _)) => ids_of(p@.frames),
            None => Seq::empty(),
        }
        &&& c.phase_spec() is Open ==> dues_out(o.dues(), Seq::empty(), c.dues(), match r {
            Some((p, _, _)) => p@.frames,
            None => Seq::empty(),
        })
        // §13.2.1: a due ACK that fits goes out.
        &&& c.phase_spec() is Open && o.recv(k).has_new_spec() && o.recv(k).full_ack_fits(
            now,
            o.local_tp.ack_delay_exponent,
            room as int,
        ) && ack_is_due(
            o.recv(k),
            spec_ms_to_us(o.local_tp.max_ack_delay),
            now,
        ) ==> r is Some
        // QC6CUT5-R1: an owed probe of a live space with a record slot and a byte of room goes out.
        &&& c.phase_spec() is Open && o.live(k) && o.probe_owed_spec(k) && o.rs_view()->0.records_total + n
            < crate::api::recovery::MAX_RECORDS && room >= 1 && (k is Initial ==> can_pad) ==> r is Some
        // ruling POLLC-R1: a 1-RTT packet that may elicit, with room for the ACK, a PING and `POLL_MIN` bytes, is
        // built unless the streams owe nothing.
        &&& c.phase_spec() is Open && k is OneRtt && o.room_after(k, n as nat) && room >= FULL_ACK_LEN + 1
            + crate::streams::POLL_MIN && r is None ==> c.owed_clear()
        // The same of CRYPTO bytes, below 1-RTT (`crypto_out`).
        &&& c.phase_spec() is Open && r is None ==> c.ctxs_same(o)
        &&& c.phase_spec() is Open && !(k is OneRtt) && o.room_after(k, n as nat) && (k is Initial ==> can_pad)
            && room >= FULL_ACK_LEN + 1 + crate::streams::POLL_MIN && r is None ==> !c.crypto_due(k)
        &&& r matches Some((p, eliciting, ack_only)) ==> {
            &&& c.phase_spec() is Open
            &&& o.packet_ok(p@, k, room as nat)
            &&& eliciting == exists|i: int|
                0 <= i < p@.frames.len() && ack_eliciting(spec_frame_type(#[trigger] p@.frames[i]))
            &&& ack_only == !eliciting
            &&& !eliciting ==> lone_ack(p@)
            &&& ack_only ==> o.recv(k).ack_only_allowed_spec() && p@.frames[0] is Ack
            // QC6-CUT5: an ack-eliciting packet has a record slot, and the congestion window's room or an owed probe
            // (RFC 9002 §7: a full datagram's room, as quinn; §6.2.4: a probe ignores the window).
            &&& eliciting ==> o.room_after_for(k, n as nat, p@.frames.contains(SpecFrame::HandshakeDone))
            &&& p@.frames.len() <= crate::sent::MAX_REC_FRAMES
            &&& polled_in_packet(c.polled@, p@)
            &&& k is Initial && eliciting ==> can_pad
        }
        // D10 (b): `pend` gains exactly the pieces of the packet's frames, in its space.
        &&& r is None ==> c.pend@ == o.pend@
        &&& r matches Some((p, _, _)) ==> pend_of(c.pend@, k) == frame_pieces(p@.frames)
            && pend_kept_but(o.pend@, c.pend@, k)
        &&& Connection::streams_tx(o, c)
    }

    /// `collect_frames_b` with a packet number left (split for the rlimit).
    #[verifier::spinoff_prover]
    fn gather_b(
        &mut self,
        k: PacketKind,
        room: usize,
        can_pad: bool,
        n: u64,
        now: u64,
        pn_len: u8,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (r: Option<(OutPacket, bool, bool)>)
        requires
            now == old(self).now,
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).tx_live(k),
            old(self).polled@.len() == 0,
            room <= MAX_DATAGRAM,
            // The datagram's earlier packets keep their spaces' pieces pending, and `n` of them will be recorded.
            pend_of(old(self).pend@, k) == Multiset::<PieceKey>::empty(),
            n <= 3,
            old(bud).n() >= c_tx_col(k),
            min_pn_len(old(self).sent(k).next_pn_spec(), old(self).sent(k).largest_acked_spec(), pn_len as nat),
        ensures
            sized() ==> final(bud).asked() <= old(bud).asked() + m_frames(k) + 0x1500,
            old(bud).n() - final(bud).n() <= c_tx_col(k),
            final(self).phase_spec() is Open,
            Connection::collected(*old(self), *final(self), k, room, can_pad, n, now, r),
    {
        let (fs, head) = self.frames_b(k, room, can_pad, n, now, Tracked(bud));
        let eliciting = is_ack_eliciting(fs.as_slice());
        proof {
            lemma_eliciting(fs@, head as int);
        }
        if !eliciting && !(head == 1 && self.ack_due(k, now)) {
            proof {
                Connection::lemma_none_collected(*old(self), *self, fs@, head as int, k);
            }
            return None;
        }
        let p = self.make_packet(k, fs, pn_len, Ghost(head as int), Ghost(room as nat), Tracked(bud));
        proof {
            old(self).lemma_packet_made(*self, p@, k, head as int, room as nat, eliciting);
        }
        Some((p, eliciting, !eliciting))
    }

    pub(super) fn collect_frames_b(
        &mut self,
        k: PacketKind,
        room: usize,
        can_pad: bool,
        n: u64,
        now: u64,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (r: Option<(OutPacket, bool, bool)>)
        requires
            now == old(self).now,
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).tx_live(k),
            old(self).polled@.len() == 0,
            room <= MAX_DATAGRAM,
            // The datagram's earlier packets keep their spaces' pieces pending, and `n` of them will be recorded.
            pend_of(old(self).pend@, k) == Multiset::<PieceKey>::empty(),
            n <= 3,
            old(bud).n() >= c_tx_col(k),
        ensures
            sized() ==> final(bud).asked() <= old(bud).asked() + m_frames(k) + 0x1500,
            Connection::collected(*old(self), *final(self), k, room, can_pad, n, now, r),
            old(bud).n() - final(bud).n() <= c_tx_col(k),
    {
        let pn_len = match pn_encode_len(self.sent_next_pn(k), self.sent_largest_acked(k)) {
            Some(n) => n,
            None => {
                self.close_spent(k);
                return None;
            },
        };
        self.gather_b(k, room, can_pad, n, now, pn_len, Tracked(bud))
    }
}

} // verus!
