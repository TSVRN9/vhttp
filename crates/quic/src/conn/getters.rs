//! Getters and test-support reads of `Connection` (spec views and plain accessors).

use super::*;
use crate::taken_mark::TakenMark;
#[cfg(verus_keep_ghost)]
use crate::taken_mark::taken_mark_of;

verus! {

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed, crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

impl Connection {
    /// The largest packet number received in space `k` (3e's `decode_pn` input).
    pub fn largest_pn(&self, k: PacketKind) -> (r: Option<u64>)
        ensures
            r == self.recv(k).largest_spec(),
    {
        match k {
            PacketKind::Initial => self.recv_i.largest(),
            PacketKind::Handshake => self.recv_h.largest(),
            PacketKind::OneRtt => self.recv_1.largest(),
        }
    }

    pub fn phase(&self) -> (r: Phase)
        ensures
            r == self.phase_spec(),
    {
        self.lc.phase()
    }

    /// Whether `tail` is the token of a CID sent with on `path`: what `on_reset_candidate` drains an open connection for (RFC 9000 §10.3.1).
    pub fn reset_matches_on_path(&self, tail: &[u8; 16], path: PathId) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.view_spec().v_reset_matches_on(tail@, path),
    {
        proof {
            super::bridge::lemma_bridge_reset_matches_on();
            reveal(super::parts::wf_parts);
            assert(self.peer_cids.wf());
        }
        self.peer_cids.matches_reset(tail, path)
    }

    /// Whether stream events wait for HTTP/3.
    pub fn events_wait(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self.view_spec().v_events_spec().len() > 0),
    {
        proof {
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec(self.view_spec());
        }
        !self.events.is_empty()
    }

    /// The counts and the phase that the server compares before and after a datagram (`taken_mark`).
    pub fn taken_mark(&self) -> (r: TakenMark)
        ensures
            r == taken_mark_of(self.view_spec()),
    {
        proof {
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(self.view_spec(), PacketKind::Initial);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(self.view_spec(), PacketKind::Handshake);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(self.view_spec(), PacketKind::OneRtt);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(self.view_spec());
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_close_spec(self.view_spec());
        }
        let ph = self.lc.phase();
        TakenMark {
            initial: self.recv_i.taken(),
            handshake: self.recv_h.taken(),
            one_rtt: self.recv_1.taken(),
            open: matches!(ph, Phase::Open),
            draining: matches!(ph, Phase::Draining),
            aead: self.lc.closed_for_aead(),
            update: matches!(ph, Phase::Closing) && self.lc.closed_for_update(),
        }
    }

    /// `conn_droppable`'s parts on the connection (UNITS-C N3): Closed, retired, no teardown, nothing queued.
    pub fn droppable(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self.phase_spec() is Closed && self.closed_retired() && !self.td_pending()
                && self.events_spec().len() == 0 && self.updates_spec().len() == 0 && self.registered().len() == 0
                && self.recv(PacketKind::OneRtt).range_count() == 0 && !self.rec_backlog_spec()),
    {
        proof {
            reveal(parts::wf_parts);
            reveal(Connection::closed_retired);
            reveal(Connection::td_pending);
            reveal(Connection::crypto_td_total);
            reveal(Connection::crypto_held);
            reveal(Connection::crx_spec);
            reveal(Connection::phase_spec);
            reveal(Connection::events_spec);
            reveal(Connection::updates_spec);
            reveal(Connection::registered);
            reveal(Connection::sent);
            reveal(Connection::recv);
            assert forall|k: PacketKind| #[trigger] self.crypto_held(k) == (match k {
                PacketKind::Initial => self.crx_i.held_spec(),
                PacketKind::Handshake => self.crx_h.held_spec(),
                PacketKind::OneRtt => self.crx_1.held_spec(),
            }) by {}
        }
        if !matches!(self.lc.phase(), Phase::Closed) {
            return false;
        }
        proof {
            self.ctx_i.lemma_weight_max();
            self.ctx_h.lemma_weight_max();
        }
        let (a1, l1, f1) = self.ctx_i.range_counts();
        let (a2, l2, f2) = self.ctx_h.range_counts();
        let cr = self.streams.is_none() && self.crx_i.held() == 0 && self.crx_h.held() == 0
            && self.crx_1.held() == 0 && !self.live_i && !self.live_h && a1 + l1 + f1 == 0 && a2 + l2 + f2 == 0
            && self.recv_1.range_len() == 0 && self.events.len() == 0;
        let td = !self.dead.is_none() || self.crx_i.has_td() || self.crx_h.has_td() || self.crx_1.has_td()
            || self.ctx_i.has_td() || self.ctx_h.has_td();
        proof {
            let i = self.crypto_held(PacketKind::Initial);
            let h = self.crypto_held(PacketKind::Handshake);
            let o = self.crypto_held(PacketKind::OneRtt);
            assert(i == self.crx_i.held_spec() && h == self.crx_h.held_spec() && o == self.crx_1.held_spec());
            assert(cr == self.closed_retired());
            assert(td == self.td_pending());
        }
        cr && !td && self.events.len() == 0 && self.cid_updates.len() == 0
            && self.tokens_registered.len() == 0 && self.recv_1.range_len() == 0
            && !self.has_rec_backlog()
    }

    pub fn is_closed(&self) -> (r: bool)
        ensures
            r == (self.phase_spec() is Closed),
    {
        matches!(self.lc.phase(), Phase::Closed)
    }

    pub fn handshake_complete(&self) -> (r: bool)
        ensures
            r == self.live(PacketKind::OneRtt),
    {
        self.complete
    }

    /// The end of the received CRYPTO data at level `k` (RFC 9001 §4.1.3).
    pub fn crypto_end(&self, k: PacketKind) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == self.crypto_end_spec(k),
            self.crypto_base_spec(k) <= r,
            r > 0 ==> self.crypto_received(k, (r - 1) as nat),
            self.crypto_base_spec(k) <= self.crypto_contiguous_spec(k) <= r,
            // No byte at or past the end was received: `r` is the end of the data received.
            forall|p: nat| #[trigger] self.crypto_received(k, p) ==> p < r,
    {
        proof { reveal(parts::wf_parts); }
        proof {
            reveal(crate::crx::crx_ok);
            match k {
                PacketKind::Initial => {
                    self.crx_i.lemma_wf();
                },
                PacketKind::Handshake => {
                    self.crx_h.lemma_wf();
                },
                PacketKind::OneRtt => {
                    self.crx_1.lemma_wf();
                },
            }
        }
        match k {
            PacketKind::Initial => self.crx_i.end(),
            PacketKind::Handshake => self.crx_h.end(),
            PacketKind::OneRtt => self.crx_1.end(),
        }
    }

    /// How far level `k`'s CRYPTO data has been read: with `crypto_end`, what is buffered out of
    /// order (RFC 9001 §4.1.3).
    pub fn crypto_base(&self, k: PacketKind) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == self.crypto_base_spec(k),
    {
        match k {
            PacketKind::Initial => self.crx_i.start(),
            PacketKind::Handshake => self.crx_h.start(),
            PacketKind::OneRtt => self.crx_1.start(),
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-17.2
    //# Endpoints that receive a version 1 long header
    //# with a value larger than 20 MUST drop the packet.
    /// The length of the client's first Initial SCID, at most 20 (`HandshakeIds::wf`).
    pub fn client_scid_len(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == self.client_scid_spec().len(),
            r <= MAX_CID_LEN,
    {
        proof { reveal(parts::wf_parts); }
        self.ids.client_scid().len()
    }

    /// The first connection ID this connection drew, the one its long headers carry.
    pub fn first_cid(&self) -> (r: [u8; 8])
        requires
            self.wf(),
        ensures
            r@ == self.view_spec().cids.issued_g[0],
    {
        proof { reveal(parts::wf_parts); }
        self.ids.local_scid()
    }

    /// Our transport parameters, filled in.
    pub fn local_params(&self) -> (r: &TransportParams)
        requires
            self.wf(),
        ensures
            *r == self.view_spec().hs.local_tp,
            server_tp_wf(r@),
            local_tp_ok(r@),
    {
        proof { reveal(parts::wf_parts); }
        &self.local_tp
    }

    /// The peer's limit on our unidirectional streams, once `Streams` exists.
    pub fn peer_uni_limit(&self) -> (r: Option<u64>)
        requires
            self.wf(),
        ensures
            r == match self.view_spec().streams.streams {
                Some(s) => Some(s.ids_spec().local_uni_limit_spec()),
                None => None,
            },
            self.wf() && self.live(PacketKind::OneRtt) && self.phase_spec() is Open ==> r is Some,
    {
        proof { reveal(parts::wf_parts); }
        match &self.streams {
            Some(s) => Some(s.local_uni_limit()),
            None => None,
        }
    }

    /// Our sending part of stream `id` is there and was reset.
    pub fn stream_was_reset_b(&self, id: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(bud).n() >= c_find() + c_swap(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            r == (self.view_spec().streams.streams matches Some(s) && s.part_reset(id)),
            old(bud).n() - final(bud).n() <= c_find() + c_swap(),
    {
        proof { reveal(parts::wf_streams); }
        match &self.streams {
            Some(s) => s.part_reset_b(id, Tracked(bud)),
            None => false,
        }
    }

    /// Stream `id` has a receiving part of which no byte was handed over.
    pub fn stream_unread_b(&self, id: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(bud).n() >= c_find() + c_swap(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            r == (self.view_spec().streams.streams matches Some(s) && s.part_unread(id)),
            old(bud).n() - final(bud).n() <= c_find() + c_swap(),
    {
        proof { reveal(parts::wf_streams); }
        match &self.streams {
            Some(s) => s.part_unread_b(id, Tracked(bud)),
            None => false,
        }
    }

    pub fn now(&self) -> (r: u64)
        ensures
            r == self.now_spec(),
    {
        self.now
    }

    pub fn active_path(&self) -> (r: PathId) {
        self.paths.active()
    }

    pub fn streams_live(&self) -> (r: bool) {
        self.streams.is_some()
    }

    /// The close we are sending: application or transport, code, reason.
    pub fn close_info(&self) -> (r: &Option<(bool, u64, Vec<u8>)>)
        requires
            self.wf(),
    {
        proof { reveal(parts::wf_parts); }
        self.lc.close_info()
    }

    /// None when `q` is absent.
    pub fn path_state(&self, q: PathId) -> (r: Option<PathState>)
        requires
            self.wf(),
        ensures
            r == if self.has_path(q) {
                Some(self.view_spec().paths.paths.state_spec(q))
            } else {
                None
            },
    {
        proof { reveal(parts::wf_parts); }
        match self.paths.index(q) {
            Some(_) => Some(self.paths.state(q)),
            None => None,
        }
    }

    /// The peer CID we send with on `q`; None when `q` is absent or has none.
    pub fn path_dcid(&self, q: PathId) -> (r: Option<Vec<u8>>)
        requires
            self.wf(),
    {
        proof { reveal(parts::wf_parts); }
        match self.paths.index(q) {
            Some(_) => match self.paths.dcid(q) {
                Some(d) => Some(slice_to_vec(d)),
                None => None,
            },
            None => None,
        }
    }

    /// A PATH_RESPONSE is owed on `q`; false when `q` is absent.
    pub fn response_owed(&self, q: PathId) -> (r: bool)
        requires
            self.wf(),
    {
        proof { reveal(parts::wf_parts); }
        match self.paths.index(q) {
            Some(_) => self.paths.has_response(q),
            None => false,
        }
    }

    /// A PATH_CHALLENGE is owed on `q`; false when `q` is absent.
    pub fn challenge_owed(&self, q: PathId) -> (r: bool)
        requires
            self.wf(),
    {
        proof { reveal(parts::wf_parts); }
        match self.paths.index(q) {
            Some(_) => self.paths.challenge_owed(q),
            None => false,
        }
    }
    /// The nodes in level `k`'s CRYPTO send context's teardown slot; none at 1-RTT.
    pub open(super) spec fn crypto_send_td_spec(&self, k: PacketKind) -> nat {
        match k {
            PacketKind::Initial => self.ctx_i.td_nodes(),
            PacketKind::Handshake => self.ctx_h.td_nodes(),
            PacketKind::OneRtt => 0,
        }
    }

    /// The ranges and pieces level `k`'s CRYPTO send context holds outside its slot; none at 1-RTT.
    pub open(super) spec fn crypto_send_ranges_spec(&self, k: PacketKind) -> nat {
        match k {
            PacketKind::Initial => self.ctx_i.ranges_held(),
            PacketKind::Handshake => self.ctx_h.ranges_held(),
            PacketKind::OneRtt => 0,
        }
    }

    /// The closed connection's streams left to free, if it has any.
    pub open(super) spec fn dead_len_spec(&self) -> Option<nat> {
        match self.dead {
            Some(d) => Some(d.len_spec()),
            None => None,
        }
    }

    /// Test support: the nodes in level `k`'s CRYPTO send context's teardown slot (D10 (e)); none at 1-RTT.
    #[doc(hidden)]
    pub fn crypto_send_td(&self, k: PacketKind) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == self.crypto_send_td_spec(k),
    {
        proof { reveal(parts::wf_parts); }
        match k {
            PacketKind::Initial => self.ctx_i.td_len(),
            PacketKind::Handshake => self.ctx_h.td_len(),
            PacketKind::OneRtt => 0,
        }
    }

    /// Test support: the acked, lost and in-flight ranges level `k`'s CRYPTO send context holds outside its slot.
    #[doc(hidden)]
    pub fn crypto_send_ranges(&self, k: PacketKind) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == self.crypto_send_ranges_spec(k),
    {
        proof { reveal(parts::wf_parts); }
        proof {
            self.ctx_i.lemma_weight_max();
            self.ctx_h.lemma_weight_max();
        }
        let (a, l, f) = match k {
            PacketKind::Initial => self.ctx_i.range_counts(),
            PacketKind::Handshake => self.ctx_h.range_counts(),
            PacketKind::OneRtt => (0, 0, 0),
        };
        a + l + f
    }

    /// Test support: a closed connection's streams left to free (D13), if any.
    #[doc(hidden)]
    pub fn dead_entries(&self) -> (r: Option<usize>)
        ensures
            match self.dead_len_spec() {
                Some(n) => r matches Some(m) && m == n,
                None => r is None,
            },
    {
        match &self.dead {
            Some(d) => Some(d.entries_left()),
            None => None,
        }
    }
}

} // verus!
