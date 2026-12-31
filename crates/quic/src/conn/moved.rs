//! Struct frames (G2, ConnApi's per-op frames) of steps called from many places: each names the fields a step may
//! write, opaque so a caller that never reads it keeps a small context (rlimit); a caller composing frames reveals it.

use super::*;

verus! {

broadcast use {crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

impl Connection {
    /// `discard_b`: a non-1-RTT space's own state and the recoveries.
    #[verifier::opaque]
    pub(super) open(super) spec fn moved_discard(o: Connection, c: Connection) -> bool {
        c == (Connection {
            live_i: c.live_i,
            live_h: c.live_h,
            crx_i: c.crx_i,
            crx_h: c.crx_h,
            ctx_i: c.ctx_i,
            ctx_h: c.ctx_h,
            recv_i: c.recv_i,
            recv_h: c.recv_h,
            rs: c.rs,
            ..o
        })
    }

    /// `issue_cids`: the local CID table and its update queue.
    #[verifier::opaque]
    pub(super) open(super) spec fn moved_cids(o: Connection, c: Connection) -> bool {
        c == (Connection { local_cids: c.local_cids, cid_updates: c.cid_updates, issued_g: c.issued_g, redraw_at: c.redraw_at, ..o })
    }

    /// `hold_dcid`, `fresh_dcid`: the paths and the peer's CIDs.
    #[verifier::opaque]
    pub(super) open(super) spec fn moved_dcid(o: Connection, c: Connection) -> bool {
        c == (Connection { paths: c.paths, peer_cids: c.peer_cids, ..o })
    }

    /// `fail_paths`, `fall_back`, `fall_back_to`: `moved_dcid`'s fields and a silent close.
    #[verifier::opaque]
    pub(super) open(super) spec fn moved_paths(o: Connection, c: Connection) -> bool {
        c == (Connection { paths: c.paths, peer_cids: c.peer_cids, lc: c.lc, streams: c.streams, dead: c.dead, ..o })
    }

    /// `timeout_phase`: the lifecycle and a burial.
    #[verifier::opaque]
    pub(super) open(super) spec fn moved_phase(o: Connection, c: Connection) -> bool {
        c == (Connection { lc: c.lc, streams: c.streams, dead: c.dead, ..o })
    }

    /// The stamp: only `now`.
    #[verifier::opaque]
    pub(super) open(super) spec fn moved_stamp(o: Connection, c: Connection) -> bool {
        c == (Connection { now: c.now, ..o })
    }

    /// `timeout_open_b`: the timers on `rs` and `issue_cids`.
    #[verifier::opaque]
    pub(super) open(super) spec fn moved_open(o: Connection, c: Connection) -> bool {
        c == (Connection { rs: c.rs, local_cids: c.local_cids, cid_updates: c.cid_updates, issued_g: c.issued_g, redraw_at: c.redraw_at, ..o })
    }

    /// `on_timeout_body_b`: every step's fields, and the stamp.
    #[verifier::opaque]
    pub(super) open(super) spec fn moved_timeout(o: Connection, c: Connection) -> bool {
        c == (Connection {
            now: c.now,
            lc: c.lc,
            streams: c.streams,
            dead: c.dead,
            paths: c.paths,
            peer_cids: c.peer_cids,
            rs: c.rs,
            local_cids: c.local_cids,
            cid_updates: c.cid_updates,
            issued_g: c.issued_g,
            redraw_at: c.redraw_at,
            ..o
        })
    }
}

impl Connection {
    /// `poll_transmit_b`'s frame (G2): the fields a send never writes (ConnApi's `frame_poll_transmit`).
    #[verifier::opaque]
    pub(super) open(super) spec fn tx_frame(o: Connection, c: Connection) -> bool {
        &&& c.now == o.now
        &&& c.hs_path == o.hs_path
        &&& c.ids == o.ids
        &&& c.local_tp == o.local_tp
        &&& c.peer_tp == o.peer_tp
        &&& c.hs_dl == o.hs_dl
        &&& c.chal_used == o.chal_used
        &&& c.spin == o.spin
        &&& c.live_i == o.live_i
        &&& c.live_h == o.live_h
        &&& c.complete == o.complete
        &&& c.tx_open() == o.tx_open()
        &&& c.crx_i == o.crx_i
        &&& c.crx_h == o.crx_h
        &&& c.crx_1 == o.crx_1
        &&& c.tls_left == o.tls_left
        &&& c.written_same(o)
        &&& c.events == o.events
        &&& c.cid_updates == o.cid_updates
        &&& c.redraw_at == o.redraw_at
        &&& c.tokens_registered == o.tokens_registered
        // N7 (COORD-R3): a send moves no path in or out.
        &&& c.paths.ids() == o.paths.ids()
        // ... and none is taken up: that is an arriving packet's doing.
        &&& c.paths.active_spec() == o.paths.active_spec()
        &&& c.rx_log == o.rx_log
        &&& Connection::n9_tx(o, c)
        // Nor does it retire one of the client's connection IDs or take one into use.
        &&& c.peer_cids.entries() == o.peer_cids.entries()
        &&& c.paths.retired_spec() == o.paths.retired_spec()
        // A send owes nothing new (conn/poll_term.rs).
        &&& Connection::left_kept(o, c)
        &&& Connection::done_tx(o, c)
        &&& c.tls_out == o.tls_out
        // RFC 9002: loss recovery's history only goes on.
        &&& crate::api_spec::ld_run::ld_dry(o.rs.ld(), c.rs.ld())
        // A send processes no packet; of the Handshake space, `initial_done` reads it (RFC 9001 §4.9.1).
        &&& c.recv_i.received_pns() == o.recv_i.received_pns()
        &&& c.recv_h.received_pns() == o.recv_h.received_pns()
        &&& c.recv_1.received_pns() == o.recv_1.received_pns()
        &&& o.paths.state_spec(o.hs_path) is Validated ==> c.paths.state_spec(o.hs_path) is Validated
        // Nor does it bring back a connection that ended.
        &&& c.lc.phase_spec() is Open || c.lc.phase_spec() is Closing ==> o.lc.phase_spec() is Open || o.lc.phase_spec() is Closing
    }

    /// What `tx_frame` keeps of the levels: TLS's bytes, the CIDs issued, and what `live` and `tx_live` read.
    pub(super) proof fn lemma_tx_levels(o: Connection, c: Connection)
        requires
            Connection::tx_frame(o, c),
            c.lc.phase_spec() is Open ==> o.lc.phase_spec() is Open,
        ensures
            c.now == o.now,
            c.local_tp == o.local_tp,
            c.tls_out == o.tls_out,
            c.issued_g == o.issued_g,
            o.initial_done() ==> c.initial_done(),
            c.live_i == o.live_i,
            c.live_h == o.live_h,
            c.complete == o.complete,
            c.tx_open() == o.tx_open(),
            c.written_same(o),
    {
        reveal(Connection::tx_frame);
    }

    /// Within a send: an owed HANDSHAKE_DONE counts as sent only with its frame in `polled`, which the datagram carries
    /// (`polled_placed`), and nothing else moves the state; `polled` keeps one it has.
    pub open(super) spec fn done_tx(o: Connection, c: Connection) -> bool {
        &&& c.hs_done == o.hs_done || (o.hs_done is Pending && c.hs_done is Sent && c.polled@.contains(SpecFrame::HandshakeDone))
        &&& o.polled@.contains(SpecFrame::HandshakeDone) ==> c.polled@.contains(SpecFrame::HandshakeDone)
    }

    pub(super) proof fn lemma_tx_frame_refl(a: Connection)
        ensures
            Connection::tx_frame(a, a),
    {
        reveal(Connection::tx_frame);
    }

    pub(super) proof fn lemma_tx_frame_trans(a: Connection, b: Connection, c: Connection)
        requires
            Connection::tx_frame(a, b),
            Connection::tx_frame(b, c),
        ensures
            Connection::tx_frame(a, c),
    {
        reveal(Connection::tx_frame);
    }
}

impl Connection {
    /// `on_datagram_b`'s frame (G2): the fields a datagram never writes (ConnApi's `frame_on_datagram`).
    #[verifier::opaque]
    pub(super) open(super) spec fn dgram_frame(o: Connection, c: Connection) -> bool {
        &&& Connection::dgram_out(o, c)
        // RFC 9000 §9.3: the packets draw at most two of the turn's four challenges; `ask_moved` has the others.
        &&& o.chal_used <= 2 ==> c.chal_used <= 2
        // §8.2.1: a path is left without its second validation only for want of a draw.
        &&& o.chal_used <= c.chal_used
        &&& Connection::probes_kept(o, c)
        &&& Connection::idle_rx(o, c)
        &&& Connection::shut_rx(o, c)
    }

    pub(super) open(super) spec fn probes_kept(o: Connection, c: Connection) -> bool {
        forall|q: PathId| #[trigger] crate::api_spec::conn_paths::path_unprobed(c.paths, q)
            && !crate::api_spec::conn_paths::path_unprobed(o.paths, q) ==> c.chal_used >= 2
    }

    /// Events that are no answer keep `probes_kept`.
    pub(super) proof fn lemma_probes_step(o: Connection, c: Connection, w: crate::api_spec::path_heard::PathWhy, now: u64, rand: Seq<u8>)
        requires
            o.paths.wf() && c.paths.wf(),
            !(w is Response),
            crate::api_spec::path_heard::paths_step(o.paths, c.paths, w, now, rand),
        ensures
            Connection::probes_kept(o, c),
    {
        reveal(crate::api_spec::path_heard::paths_step);
        assert forall|q: PathId, n: int| crate::api_spec::path_heard::tr(o.paths, q).len() <= n < crate::api_spec::path_heard::tr(c.paths, q).len() implies
            !(#[trigger] crate::api_spec::path_heard::tr(c.paths, q)[n] is Answered) by {
            assert(crate::api_spec::path_heard::why_ok(w, crate::api_spec::path_heard::tr(c.paths, q)[n], now, rand));
        }
        crate::api_spec::path_heard::lemma_unanswered_lacks(o.paths, c.paths);
    }

    /// ... and so does a step with no event.
    pub(super) proof fn lemma_probes_same(o: Connection, c: Connection)
        requires
            o.paths.wf() && c.paths.wf(),
            crate::api_spec::path_heard::tr_same(o.paths, c.paths),
        ensures
            Connection::probes_kept(o, c),
    {
        crate::api_spec::path_heard::lemma_step_same(o.paths, c.paths, crate::api_spec::path_heard::PathWhy::Packet, 0, Seq::empty());
        Connection::lemma_probes_step(o, c, crate::api_spec::path_heard::PathWhy::Packet, 0, Seq::empty());
    }

    /// The closing or draining period, once it begins, has a fixed end (`shut_went`).
    pub(super) open(super) spec fn shut_on(o: Connection, c: Connection) -> bool {
        shut_went(o.phase_spec(), o.lc.deadline_spec(), o.now, o.pto_spec(), o.closes(), o.lc.choice_spec(), c.phase_spec(), c.lc.deadline_spec(),
            c.now, c.pto_spec(), c.closes(), c.lc.choice_spec())
    }

    /// `shut_on` of an op that sends nothing: it sends no close either.
    pub(super) open(super) spec fn shut_rx(o: Connection, c: Connection) -> bool {
        &&& Connection::shut_on(o, c)
        &&& c.phase_spec() is Open || c.phase_spec() is Closing ==> c.closes() == o.closes()
    }

    pub(super) proof fn lemma_dgram_shut(o: Connection, c: Connection)
        requires
            Connection::dgram_frame(o, c),
        ensures
            Connection::shut_rx(o, c),
    {
        reveal(Connection::dgram_frame);
    }

    /// ... and that end is after the call that began it (`conn_shut_now`), or the one it had.
    pub(super) open(super) spec fn shut_after(o: Connection, c: Connection) -> bool {
        shut_now(o.phase_spec(), o.lc.deadline_spec(), c.phase_spec(), c.lc.deadline_spec(), c.now, c.pto_spec())
    }

    /// RFC 9000 §8.1: what the datagram that reached `o` leaves of the handshake's path in `c`. A connection it closed that has no
    /// Initial space left has that path validated or a Handshake packet recorded: the one that closed it, which is not recorded,
    /// validates it too. And no datagram takes a validation back (`api_spec::held`).
    pub(super) open(super) spec fn shut_proved(o: Connection, c: Connection) -> bool {
        &&& o.phase_spec() is Open && c.phase_spec() is Closing && !c.live(PacketKind::Initial) && !c.complete
            ==> c.paths.state_spec(c.hs_path) is Validated || c.recv_h.received_pns() != Set::<u64>::empty()
        &&& !(o.phase_spec() is Open) && o.paths.state_spec(o.hs_path) is Validated ==> c.paths.state_spec(c.hs_path) is Validated
    }

    pub(super) proof fn lemma_shut_proved_view(o: Connection, c: Connection)
        requires
            Connection::shut_proved(o, c),
        ensures
            crate::api_spec::held::shut_proved(o.view_spec(), c.view_spec()),
    {
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_live();
    }

    pub(super) proof fn lemma_shut_view(o: Connection, c: Connection)
        ensures
            Connection::shut_after(o, c) <==> conn_shut_now(o.view_spec(), c.view_spec()),
    {
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_pto_spec();
    }

    /// No packet number was recorded.
    pub(super) open(super) spec fn none_recorded(o: Connection, c: Connection) -> bool {
        &&& c.recv_i.received_pns() == o.recv_i.received_pns()
        &&& c.recv_h.received_pns() == o.recv_h.received_pns()
        &&& c.recv_1.received_pns() == o.recv_1.received_pns()
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.1
    //# An endpoint restarts its idle timer when a packet from its peer is
    //# received and processed successfully.
    /// The idle timer restarts with each packet recorded, and moves with nothing else a datagram does.
    pub(super) open(super) spec fn idle_rx(o: Connection, c: Connection) -> bool {
        &&& c.now == o.now
        &&& o.recv_i.received_pns().subset_of(c.recv_i.received_pns())
        &&& o.recv_h.received_pns().subset_of(c.recv_h.received_pns())
        &&& o.recv_1.received_pns().subset_of(c.recv_1.received_pns())
        &&& c.idle == if Connection::none_recorded(o, c) {
            o.idle
        } else {
            IdleTimer { last: c.now, eliciting_since_rx: false }
        }
    }

    pub(super) proof fn lemma_idle_rx_trans(a: Connection, b: Connection, c: Connection)
        requires
            Connection::idle_rx(a, b),
            Connection::idle_rx(b, c),
        ensures
            Connection::idle_rx(a, c),
    {
        if Connection::none_recorded(a, c) {
            assert(b.recv_i.received_pns() =~= a.recv_i.received_pns());
            assert(b.recv_h.received_pns() =~= a.recv_h.received_pns());
            assert(b.recv_1.received_pns() =~= a.recv_1.received_pns());
        }
    }

    /// `dgram_frame` of the whole datagram, `ask_moved` included.
    pub(super) open(super) spec fn dgram_out(o: Connection, c: Connection) -> bool {
        &&& c.hs_path == o.hs_path
        &&& c.ids == o.ids
        &&& c.local_tp == o.local_tp
        &&& c.peer_tp == o.peer_tp
        &&& c.live_h == o.live_h
        &&& c.complete == o.complete
        &&& c.hs_dl == o.hs_dl
        &&& c.hs_done == o.hs_done
        &&& c.tls_left == o.tls_left
        &&& c.written_same(o)
        &&& c.tokens_registered == o.tokens_registered
        &&& c.out_log == o.out_log
        &&& c.polled == o.polled
        &&& c.tls_out == o.tls_out
        // N9: a datagram polls nothing.
        &&& c.add_mark == o.add_mark
        &&& c.od_add == o.od_add
    }

    /// N7 (COORD-R3): from `o`, the paths held grow by at most `p` (a datagram's own path, `ensure_path`), and none goes.
    pub(super) open(super) spec fn paths_within(o: Connection, c: Connection, p: PathId) -> bool {
        &&& forall|q: PathId| #[trigger] c.paths.has(q) ==> o.paths.has(q) || q == p
        &&& forall|q: PathId| #[trigger] o.paths.has(q) ==> c.paths.has(q)
        // under an id the connection never had
        &&& forall|q: PathId| #[trigger] c.paths.has(q) ==> o.paths.has(q) || !o.paths.ever(q)
    }

    /// `paths_within` past a step that kept the path ids.
    pub(super) proof fn lemma_paths_within_ids(a: Connection, b: Connection, c: Connection, p: PathId)
        requires
            Connection::paths_within(a, b, p),
            c.paths.ids() == b.paths.ids(),
        ensures
            Connection::paths_within(a, c, p),
    {
        assert forall|q: PathId| #[trigger] c.paths.has(q) implies a.paths.has(q) || q == p by {
            assert(b.paths.has(q));
        }
        assert forall|q: PathId| #[trigger] a.paths.has(q) implies c.paths.has(q) by {
            assert(b.paths.has(q));
        }
        assert forall|q: PathId| #[trigger] c.paths.has(q) implies a.paths.has(q) || !a.paths.ever(q) by {
            assert(b.paths.has(q));
        }
    }

    /// The idle timer where no packet was recorded.
    pub(super) proof fn lemma_idle_none(a: Connection, b: Connection)
        requires
            Connection::dgram_frame(a, b),
            forall|k: PacketKind| #[trigger] b.recv(k).received_pns() == a.recv(k).received_pns(),
        ensures
            b.idle == a.idle,
    {
        reveal(Connection::dgram_frame);
        assert(b.recv(PacketKind::Initial).received_pns() == a.recv(PacketKind::Initial).received_pns());
        assert(b.recv(PacketKind::Handshake).received_pns() == a.recv(PacketKind::Handshake).received_pns());
        assert(b.recv(PacketKind::OneRtt).received_pns() == a.recv(PacketKind::OneRtt).received_pns());
    }

    /// ... and where packet `pn` of space `k` was.
    pub(super) proof fn lemma_idle_one(a: Connection, b: Connection, k: PacketKind, pn: u64)
        requires
            Connection::dgram_frame(a, b),
            b.recv(k).received_pns().contains(pn),
            !a.recv(k).received_pns().contains(pn),
        ensures
            b.idle == idle_after(a.idle, true, b.now),
    {
        reveal(Connection::dgram_frame);
        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
    }

    pub(super) proof fn lemma_dgram_frame_refl(a: Connection)
        ensures
            Connection::dgram_frame(a, a),
    {
        reveal(Connection::dgram_frame);
    }

    /// The fields of the frame the recovery events read: the peer's max_ack_delay and the handshake path.
    pub(super) proof fn lemma_dgram_frame_keys(a: Connection, b: Connection)
        requires
            Connection::dgram_frame(a, b),
        ensures
            b.peer_tp == a.peer_tp,
            b.hs_path == a.hs_path,
    {
        reveal(Connection::dgram_frame);
    }

    pub(super) proof fn lemma_dgram_frame_trans(a: Connection, b: Connection, c: Connection)
        requires
            Connection::dgram_frame(a, b),
            Connection::dgram_frame(b, c),
        ensures
            Connection::dgram_frame(a, c),
    {
        reveal(Connection::dgram_frame);
        Connection::lemma_idle_rx_trans(a, b, c);
    }
}

} // verus!
