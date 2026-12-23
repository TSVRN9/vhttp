//! Transmit: committing a built packet or datagram to the connection state.

use super::*;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use super::tx_record::elic;

#[cfg(verus_keep_ghost)]
use crate::api_spec::sent_log::{all_at, dgram_acks, dgram_delays, frames_delay, lemma_acks_more, lemma_delays_more, lemma_retires_more, pkt_acks};

verus! {

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed};

impl Connection {
    /// The next packet of space `k` is sent: the one after takes a larger number.
    #[verifier::spinoff_prover]
    pub(super) fn commit_pn(&mut self, k: PacketKind)
        requires
            old(self).wf(),
            old(self).sent(k).next_pn_spec() < pn_end(k),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).sent_kept(*old(self), k),
            final(self).seen_kept(*old(self)),
            final(self).recv(k) == old(self).recv(k),
            forall|j: PacketKind| #[trigger] final(self).recv(j) == old(self).recv(j),
            final(self).sent(k).next_pn_spec() == old(self).sent(k).next_pn_spec() + 1,
            final(self).tx_fixed(*old(self)),
            final(self).pend == old(self).pend,
            final(self).now == old(self).now,
            final(self).local_cids == old(self).local_cids,
            rs_pend_of(final(self).rs) == rs_pend_of(old(self).rs),
            // QC6-CUT5: `rs` took the same number; its records are all below it.
            final(self).rs_view() == old(self).rs_view(),
            ({
                let r = final(self).rs;
                r.wf() && r.clock() == old(self).rs.clock() && r.others_same(old(self).rs, k)
                && r.store(k).largest_acked_spec() == old(self).rs.store(k).largest_acked_spec()
                && r.store(k).ents() == old(self).rs.store(k).ents()
                && (forall|i: int| 0 <= i < r.store(k).ents().len() ==> (#[trigger] r.store(k).ents()[i]).0
                < old(self).sent(k).next_pn_spec())
                && (forall|j: PacketKind| #[trigger] r.pieces(j) == old(self).rs.pieces(j))
            }),
    {
        proof { reveal(Connection::tx_frame); }
        //= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.3
        //# New packet numbers MUST be used for any new packets that are sent; as
        //# described in Section 17.2.5.3, reusing packet numbers could
        //# compromise packet protection.
        proof {
            reveal(parts::wf_pn);
            reveal(Connection::sent);
            assert(old(self).wf_pn());
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
        let n = self.sent_next_pn(k);
        // QC6A-R2, QC6A1-R1: the one allocator's number, also the budgeted chain's store's last taken (RFC 9000
        // §12.3), so an ACK's Largest Acknowledged is checked against every number sent (`skip_rs` to `n + 1`).
        self.skip_rs(k, n + 1);
        proof {
            reveal(rs_pend_of);
            Connection::lemma_skip_conn(*old(self), *self, k, (n + 1) as u64);
            reveal(Connection::sent);
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
    }

    /// An ACK frame went in a packet of space `k`.
    #[verifier::spinoff_prover]
    pub(super) fn commit_ack(&mut self, k: PacketKind, ack_only: bool)
        requires
            old(self).wf(),
            ack_only ==> old(self).recv(k).ack_only_allowed_spec(),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).sends_kept(*old(self)),
            final(self).seen_kept(*old(self)),
            final(self).recv(k).unreported() == Set::<u64>::empty(),
            !final(self).recv(k).ack_only_allowed_spec(),
            forall|j: PacketKind| j != k ==> #[trigger] final(self).recv(j) == old(self).recv(j),
            final(self).tx_fixed(*old(self)),
            final(self).pend == old(self).pend,
            final(self).rs == old(self).rs,
            final(self).idle == old(self).idle,
            final(self).now == old(self).now,
            ack_only ==> final(self).acks_due() < old(self).acks_due(),
    {
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_parts); }
        match k {
            PacketKind::Initial => self.recv_i.on_ack_sent(ack_only),
            PacketKind::Handshake => self.recv_h.on_ack_sent(ack_only),
            PacketKind::OneRtt => self.recv_1.on_ack_sent(ack_only),
        }
        proof { Connection::lemma_acks_sent(*old(self), *self, k); }
    }

    /// Every other space's records and packet numbers, every `largest_acked`, and what
    /// `poll_transmit` may not move.
    pub(super) open(super) spec fn sent_kept(&self, o: Connection, k: PacketKind) -> bool {
        &&& self.sends_kept_but(o)
        &&& !(k is Initial) ==> self.rs.store(PacketKind::Initial).next_pn_spec() == o.rs.store(PacketKind::Initial).next_pn_spec()
        &&& !(k is Handshake) ==> self.rs.store(PacketKind::Handshake).next_pn_spec() == o.rs.store(PacketKind::Handshake).next_pn_spec()
        &&& !(k is OneRtt) ==> self.rs.store(PacketKind::OneRtt).next_pn_spec() == o.rs.store(PacketKind::OneRtt).next_pn_spec()
        &&& self.rs.store(PacketKind::Initial).largest_acked_spec() == o.rs.store(PacketKind::Initial).largest_acked_spec()
        &&& self.rs.store(PacketKind::Handshake).largest_acked_spec() == o.rs.store(PacketKind::Handshake).largest_acked_spec()
        &&& self.rs.store(PacketKind::OneRtt).largest_acked_spec() == o.rs.store(PacketKind::OneRtt).largest_acked_spec()
    }

    /// `sent_kept` as `sent(j)`.
    pub(super) proof fn lemma_sent_kept(&self, o: Connection, k: PacketKind)
        requires
            self.sent_kept(o, k),
        ensures
            forall|j: PacketKind| j != k ==> #[trigger] self.sent(j).next_pn_spec() == o.sent(j).next_pn_spec(),
            forall|j: PacketKind| #[trigger] self.sent(j).largest_acked_spec() == o.sent(j).largest_acked_spec(),
    {
        assert forall|j: PacketKind| j != k implies #[trigger] self.sent(j).next_pn_spec() == o.sent(j).next_pn_spec() by {
            match j {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        assert forall|j: PacketKind| #[trigger] self.sent(j).largest_acked_spec() == o.sent(j).largest_acked_spec() by {
            match j {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    /// Every space has seen the same packet numbers.
    pub(super) open(super) spec fn seen_kept(&self, o: Connection) -> bool {
        &&& self.recv_i.seen() == o.recv_i.seen()
        &&& self.recv_h.seen() == o.recv_h.seen()
        &&& self.recv_1.seen() == o.recv_1.seen()
        &&& self.recv_1.got_at() == o.recv_1.got_at()
    }

    pub(super) proof fn lemma_seen_kept(&self, o: Connection)
        requires
            self.seen_kept(o),
        ensures
            forall|j: PacketKind| #[trigger] self.recv(j).seen() == o.recv(j).seen(),
    {
        assert forall|j: PacketKind| #[trigger] self.recv(j).seen() == o.recv(j).seen() by {
            match j {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    pub(super) open(super) spec fn sends_kept_but(&self, o: Connection) -> bool {
        &&& self.events == o.events
        &&& self.now == o.now
        &&& self.out_log@ == o.out_log@
        &&& self.paths == o.paths
        &&& self.ids == o.ids
        &&& self.spin == o.spin
        &&& self.lc == o.lc
        &&& self.complete == o.complete
        &&& self.live_i == o.live_i
        &&& self.live_h == o.live_h
        &&& self.streams == o.streams
        &&& self.polled == o.polled && self.done_g == o.done_g
        &&& self.owe == o.owe
        &&& self.local_cids == o.local_cids
    }

    /// `sends_kept_but`, and every `sent`.
    pub(super) open(super) spec fn sends_kept(&self, o: Connection) -> bool {
        &&& self.sends_kept_but(o)
        &&& Connection::pns_kept(*self, o)
    }

    /// The datagram's ACKs are for packets received, and its RETIRE_CONNECTION_IDs for IDs told or given.
    pub(super) open(super) spec fn acks_ok(&self, d: SpecOutDatagram) -> bool {
        dgram_acks(d, self.recv_i.received_pns(), self.recv_h.received_pns(), self.recv_1.received_pns()) && dgram_retires(d, self.peer_cids)
            && dgram_delays(d, self.recv_1.got_at(), self.local_tp.ack_delay_exponent)
    }

    /// `wf_acks` once more is received, or a datagram sent whose ACKs are for packets received.
    pub(super) proof fn lemma_acks_grew(&self, o: Connection)
        requires
            o.wf_acks(),
            retires_more(o.peer_cids, self.peer_cids),
            o.recv_i.received_pns().subset_of(self.recv_i.received_pns()),
            o.recv_h.received_pns().subset_of(self.recv_h.received_pns()),
            o.recv_1.received_pns().subset_of(self.recv_1.received_pns()),
            o.recv_1.got_at().submap_of(self.recv_1.got_at()),
            self.local_tp.ack_delay_exponent == o.local_tp.ack_delay_exponent,
            self.rx_open@ || !o.rx_open@ && self.rx_log@ == o.rx_log@ && self.recv_i.received_pns() == o.recv_i.received_pns()
                && self.recv_h.received_pns() == o.recv_h.received_pns() && self.recv_1.received_pns() == o.recv_1.received_pns()
                && self.recv_1.got_at() == o.recv_1.got_at(),
            self.out_log@ == o.out_log@ || self.out_log@.len() > 0 && self.out_log@ == o.out_log@.push(self.out_log@.last())
                && self.acks_ok(self.out_log@.last()),
        ensures
            self.wf_acks(),
    {
        reveal(parts::wf_acks);
        if self.out_log@ != o.out_log@ {
            assert(self.out_log@.drop_last() =~= o.out_log@);
        }
        lemma_retires_more(o.out_log@, self.out_log@, o.peer_cids, self.peer_cids);
        lemma_delays_more(o.out_log@, self.out_log@, o.recv_1.got_at(), self.recv_1.got_at(), self.local_tp.ack_delay_exponent);
        lemma_acks_more(o.out_log@, self.out_log@, (o.recv_i.received_pns(), o.recv_h.received_pns(), o.recv_1.received_pns()),
            (self.recv_i.received_pns(), self.recv_h.received_pns(), self.recv_1.received_pns()));
    }

    /// `wf_acks` once only the client's IDs moved, and what we may retire of them grew.
    pub(super) proof fn lemma_cids_acks(o: Connection, n: Connection)
        requires
            o.wf_acks(),
            retires_more(o.peer_cids, n.peer_cids),
            n.out_log == o.out_log && n.rx_log == o.rx_log && n.rx_open == o.rx_open,
            n.recv_i == o.recv_i && n.recv_h == o.recv_h && n.recv_1 == o.recv_1 && n.local_tp == o.local_tp,
        ensures
            n.wf_acks(),
    {
        n.lemma_acks_grew(o);
    }

    /// What was built from `o` acknowledges packets `o` had received.
    pub(super) proof fn lemma_built_acks(&self, o: Connection, d: SpecOutDatagram)
        requires
            self.wf(),
            self.built_ok(o, d.packets),
        ensures
            self.acks_ok(d),
    {
        reveal(parts::wf_parts);
        self.recv_i.lemma_seen_received();
        self.recv_h.lemma_seen_received();
        self.recv_1.lemma_seen_received();
        let (i, h, r) = (self.recv_i.received_pns(), self.recv_h.received_pns(), self.recv_1.received_pns());
        assert forall|n: int| 0 <= n < d.packets.len() implies pkt_acks(#[trigger] d.packets[n], match d.packets[n].kind {
            PacketKind::Initial => i,
            PacketKind::Handshake => h,
            PacketKind::OneRtt => r,
        }) by {
            let p = d.packets[n];
            assert(o.packet_built(p));
            assert(self.recv(p.kind).seen() == o.recv(p.kind).seen());
        }
        assert forall|n: int| 0 <= n < d.packets.len() implies frames_delay((#[trigger] d.packets[n]).frames, d.packets[n].kind, d.packets[n].at,
            self.recv_1.got_at(), self.local_tp.ack_delay_exponent) by {
            assert(o.packet_built(d.packets[n]));
        }
        assert forall|n: int| 0 <= n < d.packets.len() implies frames_retire((#[trigger] d.packets[n]).frames, self.peer_cids) by {
            assert(o.packet_built(d.packets[n]));
            reveal(frames_retire);
        }
    }

    /// `commit_datagram` moves no timer earlier (split from it for the rlimit): only path `q`'s budget and trace, and the log, move.
    #[verifier::spinoff_prover]
    proof fn lemma_commit_timers(&self, s0: Connection, q: PathId, d: SpecOutDatagram)
        requires
            s0.wf(),
            s0.paths.has(q),
            *self == (Connection { paths: self.paths, out_log: self.out_log, owe: self.owe, ..s0 }),
            crate::path::kept(s0.paths, self.paths, q),
            self.paths.path(q) == (SpecPath {
                amp_trace: self.paths.path(q).amp_trace,
                budget: self.paths.path(q).budget,
                ..s0.paths.path(q)
            }),
            self.paths.path(q).budget <= s0.paths.path(q).budget,
        ensures
            forall|t: u64| #[trigger] self.tx_timers(s0, t),
    {
        self.lemma_blocked_less(s0);
        reveal(Connection::tx_timers);
        assert forall|t: u64| #[trigger] self.tx_timers(s0, t) by {
            assert forall|r: PathId|
                #[trigger] self.paths.has(r) && timed(self.paths.path(r)) implies s0.paths.has(r) && (self.paths.path(r).challenge
                    == s0.paths.path(r).challenge && timed(s0.paths.path(r)) || t <= self.paths.path(r).challenge.unwrap().1) by {
                assert(s0.paths.path(r).owed == self.paths.path(r).owed);
            }
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
    //# Prior to validating the client address, servers MUST NOT send more
    //# than three times as many bytes as the number of bytes they have
    //# received.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
    //= type=exception
    //= reason=client-only
    //# Clients MUST ensure that UDP datagrams containing Initial packets
    //# have UDP payloads of at least 1200 bytes, adding PADDING frames as
    //# necessary.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
    //= type=exception
    //= reason=client-only
    //# To
    //# prevent this deadlock, clients MUST send a packet on a Probe Timeout
    //# (PTO); see Section 6.2 of [QUIC-RECOVERY].
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
    //= type=exception
    //= reason=client-only
    //# Specifically, the client
    //# MUST send an Initial packet in a UDP datagram that contains at least
    //# 1200 bytes if it does not have Handshake keys, and otherwise send a
    //# Handshake packet.
    /// `d` went out on `q`: the only `Paths::on_sent` and the only log push, so the budget's `Sent`
    /// entries are exactly the log (P1). The caller snapshots `next_pn` before committing `d`'s
    /// packets, which puts their numbers above every logged one.
    #[verifier::spinoff_prover]
    pub(super) fn commit_datagram(&mut self, q: PathId, d: &OutDatagram)
        requires
            old(self).wf(),
            old(self).paths.has(q),
            d@.path == q,
            // §4.1: the stream data in it is counted by the streams.
            within_limits(old(self).streams, d@.packets),
            // It carries every stream frame polled and not yet logged.
            old(self).owe@.len() == 0 || old(self).placed(d@),
            out_datagram_sized(d@),
            out_datagram_len(d@) <= old(self).paths.budget_spec(q),
            out_datagram_len(d@) <= MAX_DATAGRAM,
            forall|k: PacketKind|
                #[trigger] pns_fresh(
                    log_pns(old(self).out_log@, k),
                    packets_pns(d@.packets, k),
                    old(self).sent(k).next_pn_spec(),
                ),
            // a datagram of PATH_RESPONSEs answers a datagram received, and leaves none owed.
            crate::api_spec::p6::has_response(d@) ==> old(self).paths.path(q).responses.len() == 0 && old(self).slack(q),
            // COORD-CT121: every record of `d`'s packets has that packet's length.
            super::sizes::built_sizes(old(self).rs, d@.packets),
            // §9.5: under a CID its path was given.
            super::hist::dgram_held(old(self).paths, d@),
            // RFC 9001 §4.9.
            dgram_crypto(d@, old(self).tls_out@),
            // §13.1: its ACKs are for packets received.
            old(self).acks_ok(d@),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).pend == old(self).pend,
            final(self).rs == old(self).rs,
            final(self).out_log() == old(self).out_log().push(d@),
            final(self).sends_only_logged(*old(self)),
            final(self).lc == old(self).lc,
            final(self).paths_charged(*old(self), q),
            forall|t: u64| #[trigger] final(self).tx_timers(*old(self), t),
            final(self).expiries_kept(*old(self)),
            Connection::streams_cut(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).owe@.len() == 0,
    {
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_pn); reveal(parts::wf_parts); }
        let ghost s0 = *self;
        let n = datagram_len(d);
        self.paths.on_sent(q, n as u64);
        self.out_log = Ghost(self.out_log@.push(d@));
        self.owe = Ghost(Seq::empty());
        proof {
            self.lemma_committed(s0, q, d@);
            self.lemma_acks_grew(s0);
            Connection::lemma_ends_sent(s0, *self, d@);
            reveal(parts::wf_written);
            lemma_log_push(s0.out_log@, s0.tls_out@, d@);
            // QC6CUT6-R7: a send pushes `Sent` on `q`'s trace; `rs` is not touched.
            assert(self.paths.amp_trace(q).drop_last() =~= s0.paths.amp_trace(q));
            Connection::lemma_validated_grew(s0.paths, self.paths, q);
            Connection::lemma_epoch_kept(s0, *self);
            lemma_pn_step(s0.out_log@, d@, PacketKind::Initial, s0.sent(PacketKind::Initial).next_pn_spec());
            lemma_pn_step(s0.out_log@, d@, PacketKind::Handshake, s0.sent(PacketKind::Handshake).next_pn_spec());
            lemma_pn_step(s0.out_log@, d@, PacketKind::OneRtt, s0.sent(PacketKind::OneRtt).next_pn_spec());
            super::sizes::lemma_sizes_ok_log(s0.out_log@, d@, s0.rs);
            self.lemma_commit_timers(s0, q, d@);
        }
    }

    /// `self`'s paths are `o`'s with `q` charged for a datagram: its budget and trace, nothing else.
    /// N7 (COORD-R3): a datagram logged by a send that kept the paths goes out on one held before it.
    pub(super) proof fn lemma_sent_held(o: Connection, n: Connection, d: SpecOutDatagram)
        requires
            o.wf(),
            n.wf(),
            n.out_log() == o.out_log().push(d),
            n.paths.ids() == o.paths.ids(),
            n.paths.retired_spec() == o.paths.retired_spec(),
        ensures
            o.paths.has(d.path),
    {
        reveal(parts::wf_log_paths);
        reveal(parts::wf_amp);
        assert(n.wf_log_paths());
        assert(o.wf_amp() && n.wf_amp());
        let q = d.path;
        let i = n.out_log@.len() - 1;
        assert(n.out_log@[i] == d);
        assert(n.paths.ever(n.out_log@[i].path));
        assert(n.paths.has(q) == o.paths.has(q));
        if !o.paths.has(q) {
            // An evicted path's trace is as it was, and the datagram would have grown it.
            assert(o.paths.ever(q));
            Paths::lemma_path_evicted(o.paths, n.paths, q);
            assert(o.paths.amp_trace(q) == n.paths.amp_trace(q));
            assert(n.out_log@.drop_last() =~= o.out_log@);
            assert(log_sends(n.out_log@, q).len() == log_sends(o.out_log@, q).len() + 1);
        }
    }

    pub(super) open(super) spec fn paths_charged(&self, o: Connection, q: PathId) -> bool {
        &&& kept(o.paths, self.paths, q)
        &&& self.paths.path(q).dcid == o.paths.path(q).dcid
        &&& self.paths.path(q).peer_used == o.paths.path(q).peer_used
        &&& self.paths.path(q).dcids == o.paths.path(q).dcids
        &&& self.paths.path(q).peer_dcids == o.paths.path(q).peer_dcids
        &&& self.paths.path(q).responses == o.paths.path(q).responses
        &&& self.paths.path(q).responses_taken == o.paths.path(q).responses_taken
        &&& self.paths.path(q).challenge == o.paths.path(q).challenge
    }

    /// Only the path's budget and the log differ.
    pub(super) open(super) spec fn sends_only_logged(&self, o: Connection) -> bool {
        &&& Connection::pns_kept(*self, o)
        &&& self.recv_i == o.recv_i
        &&& self.recv_h == o.recv_h
        &&& self.recv_1 == o.recv_1
        &&& self.polled == o.polled && self.done_g == o.done_g
        &&& self.local_cids == o.local_cids
        &&& self.complete == o.complete
        &&& self.ids == o.ids
        &&& self.spin == o.spin
        &&& self.now == o.now
    }

    pub(super) proof fn lemma_only_logged(&self, o: Connection)
        requires
            self.sends_only_logged(o),
        ensures
            forall|j: PacketKind| #[trigger] self.sent(j) == o.sent(j),
            forall|j: PacketKind| #[trigger] self.recv(j) == o.recv(j),
    {
        Connection::lemma_pns_sent(*self, o);
        assert forall|j: PacketKind| #[trigger] self.sent(j) == o.sent(j) by {
            match j {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        assert forall|j: PacketKind| #[trigger] self.recv(j) == o.recv(j) by {
            match j {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    /// `self` is `o` with one datagram logged and counted on its path.
    pub(super) proof fn lemma_committed(&self, o: Connection, q: PathId, d: SpecOutDatagram)
        requires
            o.wf(),
            o.paths.has(q),
            d.path == q,
            self.paths.wf(),
            kept(o.paths, self.paths, q),
            self.paths.amp_trace(q) == o.paths.amp_trace(q).push(AmpEv::Sent(out_datagram_len(d))),
            amp_ok(self.paths.amp_trace(q)),
            self.paths.path(q).dcid == o.paths.path(q).dcid,
            self.paths.path(q).peer_used == o.paths.path(q).peer_used,
            self.paths.path(q).dcids == o.paths.path(q).dcids,
            self.paths.path(q).peer_dcids == o.paths.path(q).peer_dcids,
            super::hist::dgram_held(o.paths, d),
            self.closed_spec() == o.closed_spec(),
            self.hs_path == o.hs_path,
            self.ids == o.ids,
            self.out_log@ == o.out_log@.push(d),
            self.peer_cids == o.peer_cids,
            self.paths.path(q).responses == o.paths.path(q).responses,
            crate::api_spec::p6::has_response(d) ==> o.paths.path(q).responses.len() == 0 && o.slack(q),
        ensures
            self.wf_amp(),
            self.wf_log_paths(),
            self.wf_dcids(),
            self.wf_hist(),
    {
        reveal(parts::wf_amp); reveal(parts::wf_log_paths);
        let log = o.out_log@;
        let t = o.paths.amp_trace(q);
        assert(t.push(AmpEv::Sent(out_datagram_len(d))).drop_last() =~= t);
        assert(self.out_log@.drop_last() =~= log);
        self.paths.lemma_wf();
        assert(o.paths.has(q));
        assert(self.wf_amp()) by {
            assert forall|r: PathId| #[trigger] self.paths.ever(r) implies amp_ok(
                self.paths.amp_trace(r),
            ) && sent_entries(self.paths.amp_trace(r)) == log_sends(self.out_log@, r)
                && crate::api_spec::p6::resp_ok(self.out_log@, self.paths.path(r), r) by {
                assert(path_ok(self.paths.path(r)));
                assert(o.paths.ever(r));
                if r == q {
                    crate::api_spec::p6::lemma_resp_sent(log, d, o.paths.path(q), self.paths.path(q), out_datagram_len(d));
                } else {
                    crate::api_spec::p6::lemma_resp_sent_other(log, d, o.paths.path(r), r);
                }
            }
        }
        assert(self.wf_log_paths()) by {
            assert forall|i: int| 0 <= i < self.out_log@.len() implies #[trigger] self.paths.ever(
                self.out_log@[i].path,
            ) by {
                if i < log.len() {
                    assert(self.out_log@[i] == log[i]);
                    assert(o.paths.ever(log[i].path));
                } else {
                    assert(self.out_log@[i] == d);
                    assert(self.paths.has(q));
                }
            }
            assert forall|i: int| 0 <= i < self.out_log@.len() implies super::hist::dgram_held(self.paths, #[trigger] self.out_log@[i]) by {
                if i < log.len() {
                    assert(self.out_log@[i] == log[i]);
                }
                super::hist::lemma_dgram_kept(o.paths, self.paths, q, self.out_log@[i]);
            }
        }
        self.lemma_dcids_same(o, q);
    }

    /// The Destination Connection ID of every packet: the long-header spaces end at `complete`.
    pub(super) open(super) spec fn tx_dcid(&self) -> Seq<u8> {
        if self.complete {
            self.active_dcid_spec()
        } else {
            self.ids@.client_scid
        }
    }

    /// `p` is a packet `transmit_ok` accepts, by what `self` was before the datagram was built.
    pub(super) open(super) spec fn packet_built(&self, p: SpecOutPacket) -> bool {
        &&& out_packet_wf(p, self.sent(p.kind).largest_acked_spec())
        &&& self.sent(p.kind).next_pn_spec() <= p.pn
        &&& p.dcid == self.tx_dcid()
        &&& !(p.kind is OneRtt) ==> p.dcid == self.ids@.client_scid && p.scid == self.ids@.local_scid
        &&& p.kind is OneRtt ==> p.spin == self.spin
        &&& p.kind is OneRtt ==> self.complete
        &&& no_path_frames(p.frames)
        &&& forall|j: int|
            0 <= j < p.frames.len() ==> (#[trigger] p.frames[j] matches SpecFrame::Ack(a) ==> forall|pn: u64|
                #[trigger] ack_contains(a, pn) ==> self.recv(p.kind).seen().contains(pn))
        &&& forall|j: int| 0 <= j < p.frames.len() && #[trigger] p.frames[j] is HandshakeDone ==> self.complete
        &&& self.live(p.kind)
        &&& crypto_of(p.frames, p.kind, self.tls_out@)
        &&& frames_retire(p.frames, self.peer_cids)
        &&& frames_delay(p.frames, p.kind, p.at, self.recv_1.got_at(), self.local_tp.ack_delay_exponent)
        &&& frames_written(self.streams, p.frames)
        &&& packet_drawn(self.issued_g@, p)
    }

    /// `self` is `o` with the packets `s` built, not yet sent.
    pub(super) open(super) spec fn built_ok(&self, o: Connection, s: Seq<SpecOutPacket>) -> bool {
        &&& self.paths == o.paths
        &&& self.ids == o.ids
        &&& self.spin == o.spin
        &&& self.lc == o.lc
        &&& self.complete == o.complete
        &&& self.live_i == o.live_i
        &&& self.live_h == o.live_h
        &&& self.tls_out == o.tls_out
        &&& told_same(self.peer_cids, o.peer_cids)
        &&& self.out_log@ == o.out_log@
        &&& self.recv_1.got_at() == o.recv_1.got_at() && self.local_tp == o.local_tp
        &&& all_at(s, self.now)
        &&& self.issued_g == o.issued_g
        &&& writes_kept(o.streams, self.streams)
        &&& forall|j: PacketKind| #[trigger] self.sent(j).largest_acked_spec() == o.sent(j).largest_acked_spec()
        &&& forall|j: PacketKind| #[trigger] self.recv(j).seen() == o.recv(j).seen()
        &&& forall|j: PacketKind| o.sent(j).next_pn_spec() <= #[trigger] self.sent(j).next_pn_spec()
        &&& forall|i: int| 0 <= i < s.len() ==> o.packet_built(#[trigger] s[i])
        &&& forall|k: PacketKind|
            pns_built(#[trigger] packets_pns(s, k), o.sent(k).next_pn_spec(), self.sent(k).next_pn_spec())
        &&& forall|k: PacketKind| #[trigger] acks_told(o.recv(k), self.recv(k), k, s)
        &&& within_limits(self.streams, s)
    }

    /// `tx_kept` as `sent(j)`, `recv(j)` and `live(j)`.
    pub(super) proof fn lemma_tx_kept(&self, o: Connection)
        requires
            self.tx_kept(o),
        ensures
            forall|j: PacketKind| #[trigger] self.sent(j) == o.sent(j),
            forall|j: PacketKind| #[trigger] self.recv(j) == o.recv(j),
            forall|j: PacketKind| #[trigger] self.live(j) == o.live(j),
    {
        Connection::lemma_pns_sent(*self, o);
        assert forall|j: PacketKind| #[trigger] self.sent(j) == o.sent(j) by {
            match j {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        assert forall|j: PacketKind| #[trigger] self.recv(j) == o.recv(j) by {
            match j {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        assert forall|j: PacketKind| #[trigger] self.live(j) == o.live(j) by {
            match j {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    pub(super) proof fn lemma_built_empty(&self, o: Connection)
        requires
            self.tx_kept(o),
        ensures
            self.built_ok(o, Seq::empty()),
    {
        self.lemma_tx_kept(o);
        reveal(all_at);
        assert forall|k: PacketKind|
            pns_built(#[trigger] packets_pns(Seq::empty(), k), o.sent(k).next_pn_spec(), self.sent(k).next_pn_spec()) by {
            assert(packets_pns(Seq::empty(), k) =~= Seq::<u64>::empty());
        }
        assert forall|k: PacketKind| #[trigger] acks_told(o.recv(k), self.recv(k), k, Seq::empty()) by {
            assert(self.recv(k) == o.recv(k));
            lemma_told_same(o.recv(k), k, Seq::empty());
        }
        lemma_long_within(self.streams, Seq::empty());
    }

    /// Space `k` of `self`, which has built the packets `s` since `o` but none of `k`, is as short of numbers as `o`'s.
    pub(super) proof fn lemma_no_pn_kept(&self, c: Connection, o: Connection, s: Seq<SpecOutPacket>, s0: Seq<SpecOutPacket>, k: PacketKind)
        requires
            self.built_ok(o, s),
            c.built_ok(o, s0),
            self.sent(k).next_pn_spec() == c.sent(k).next_pn_spec(),
            self.no_pn(k),
        ensures
            c.no_pn(k),
    {
        reveal(Connection::no_pn);
        assert(self.sent(k).largest_acked_spec() == o.sent(k).largest_acked_spec());
        assert(c.sent(k).largest_acked_spec() == o.sent(k).largest_acked_spec());
    }

    /// As many packet numbers are left as in `o`, from which `self` differs by nothing sent.
    pub(super) proof fn lemma_pn_out_kept(&self, o: Connection)
        requires
            self.tx_kept(o),
            self.pn_out(),
        ensures
            o.pn_out(),
    {
        reveal(Connection::no_pn);
        self.lemma_tx_kept(o);
        let k = choose|k: PacketKind| #[trigger] self.live(k) && self.no_pn(k);
        assert(o.live(k) && o.no_pn(k));
    }

    /// The spaces took no number for no packet.
    pub(super) proof fn lemma_built_none_pns(&self, o: Connection)
        requires
            self.built_ok(o, Seq::empty()),
        ensures
            self.pns_same(o),
    {
        assert forall|k: PacketKind| #[trigger] self.sent(k).next_pn_spec() == o.sent(k).next_pn_spec() by {
            assert(packets_pns(Seq::empty(), k).len() == 0);
        }
    }

    /// A space that sent nothing changed nothing `built_ok` reads.
    pub(super) proof fn lemma_built_kept(&self, c: Connection, o: Connection, s: Seq<SpecOutPacket>)
        requires
            c.built_ok(o, s),
            self.tx_kept(c),
            self.now == c.now,
            // The streams' poll may have moved their state without a frame.
            within_limits(self.streams, s),
        ensures
            self.built_ok(o, s),
    {
        self.lemma_tx_kept(c);
        assert forall|k: PacketKind|
            pns_built(#[trigger] packets_pns(s, k), o.sent(k).next_pn_spec(), self.sent(k).next_pn_spec()) by {
            assert(self.sent(k) == c.sent(k));
            assert(pns_built(packets_pns(s, k), o.sent(k).next_pn_spec(), c.sent(k).next_pn_spec()));
        }
        assert forall|j: PacketKind| o.sent(j).next_pn_spec() <= #[trigger] self.sent(j).next_pn_spec() by {
            assert(self.sent(j) == c.sent(j));
            assert(o.sent(j).next_pn_spec() <= c.sent(j).next_pn_spec());
        }
        assert forall|k: PacketKind| #[trigger] acks_told(o.recv(k), self.recv(k), k, s) by {
            assert(self.recv(k) == c.recv(k));
            assert(acks_told(o.recv(k), c.recv(k), k, s));
        }
    }

    /// `p`, numbered from `c`'s space `p.kind`, joins `s` once `self` has taken its number.
    pub(super) proof fn lemma_built_push(&self, c: Connection, o: Connection, s: Seq<SpecOutPacket>, p: SpecOutPacket)
        requires
            c.wf(),
            c.built_ok(o, s),
            c.live(p.kind),
            p.pn == c.sent(p.kind).next_pn_spec(),
            p.dcid == c.space_dcid(p.kind),
            !(p.kind is OneRtt) ==> p.scid == c.ids@.local_scid,
            p.kind is OneRtt ==> p.spin == c.spin,
            out_packet_wf(p, c.sent(p.kind).largest_acked_spec()),
            ack_ok(p.frames, c.recv(p.kind), c.ack_t()),
            p.at == c.now && self.now == c.now,
            self.local_tp == c.local_tp,
            self.recv_1.got_at() == c.recv_1.got_at(),
            no_path_frames(p.frames),
            crypto_of(p.frames, p.kind, c.tls_out@),
            frames_retire(p.frames, c.peer_cids),
            told_same(self.peer_cids, c.peer_cids),
            self.tls_out == c.tls_out,
            frames_written(c.streams, p.frames),
            packet_drawn(c.issued_g@, p),
            self.issued_g == c.issued_g,
            writes_kept(c.streams, self.streams),
            self.paths == c.paths,
            self.ids == c.ids,
            self.spin == c.spin,
            self.lc == c.lc,
            self.complete == c.complete,
            self.live_i == c.live_i,
            self.live_h == c.live_h,
            self.out_log@ == c.out_log@,
            self.sent(p.kind).next_pn_spec() == p.pn + 1,
            forall|j: PacketKind| j != p.kind ==> #[trigger] self.sent(j).next_pn_spec() == c.sent(j).next_pn_spec(),
            forall|j: PacketKind| #[trigger] self.sent(j).largest_acked_spec() == c.sent(j).largest_acked_spec(),
            forall|j: PacketKind| #[trigger] self.recv(j).seen() == c.recv(j).seen(),
            forall|j: PacketKind| #[trigger] acks_told(c.recv(j), self.recv(j), j, seq![p]),
            within_limits(self.streams, s),
            frames_within(self.streams, p.frames),
        ensures
            self.built_ok(o, s.push(p)),
    {
        reveal(parts::wf_parts);
        let k = p.kind;
        let s2 = s.push(p);
        assert forall|j: PacketKind| #[trigger] acks_told(o.recv(j), self.recv(j), j, s2) by {
            assert(acks_told(o.recv(j), c.recv(j), j, s));
            assert(acks_told(c.recv(j), self.recv(j), j, seq![p]));
            lemma_told_push(o.recv(j), c.recv(j), self.recv(j), j, s, p);
        }
        lemma_within_push(self.streams, s, p);
        assert(c.wf_parts());
        assert(o.sent(k).largest_acked_spec() == c.sent(k).largest_acked_spec());
        assert(c.recv(k).seen() == o.recv(k).seen());
        assert(o.sent(k).next_pn_spec() <= c.sent(k).next_pn_spec());
        assert(p.dcid == o.tx_dcid()) by {
            match k {
                PacketKind::OneRtt => {},
                _ => {},
            }
        }
        assert forall|j: int| 0 <= j < p.frames.len() implies (#[trigger] p.frames[j] matches SpecFrame::Ack(a)
            ==> forall|pn: u64| #[trigger] ack_contains(a, pn) ==> o.recv(k).seen().contains(pn)) by {
            if let SpecFrame::Ack(a) = p.frames[j] {
                assert(ack_full(a, c.recv(k), c.ack_t()));
            }
        }
        assert forall|j: int| 0 <= j < p.frames.len() && #[trigger] p.frames[j] is HandshakeDone implies o.complete by {
            assert(frame_permitted(spec_frame_type(p.frames[j]), k));
            match k {
                PacketKind::OneRtt => {},
                _ => {},
            }
        }
        assert(frames_retire(p.frames, o.peer_cids)) by { reveal(frames_retire); }
        lemma_delay_built(p.frames, c.recv(k), k, c.ack_t());
        assert(frames_delay(p.frames, k, p.at, o.recv_1.got_at(), o.local_tp.ack_delay_exponent)) by {
            if !(k is OneRtt) { reveal(frames_delay); }
        }
        assert(all_at(s2, self.now)) by { reveal(all_at); }
        lemma_written_kept(o.streams, c.streams, p.frames);
        assert(o.packet_built(p));
        assert forall|i: int| 0 <= i < s2.len() implies o.packet_built(#[trigger] s2[i]) by {
            if i < s.len() {
                assert(s2[i] == s[i]);
            }
        }
        assert(s2.drop_last() =~= s);
        assert(s2.last() == p);
        assert forall|j: PacketKind| o.sent(j).next_pn_spec() <= #[trigger] self.sent(j).next_pn_spec() by {
            assert(o.sent(j).next_pn_spec() <= c.sent(j).next_pn_spec());
        }
        assert forall|m: PacketKind|
            pns_built(#[trigger] packets_pns(s2, m), o.sent(m).next_pn_spec(), self.sent(m).next_pn_spec()) by {
            let a = packets_pns(s, m);
            assert(pns_built(a, o.sent(m).next_pn_spec(), c.sent(m).next_pn_spec()));
            if m == k {
                let b = packets_pns(s2, m);
                assert(b == a.push(p.pn));
                assert forall|x: int, y: int| 0 <= x < y < b.len() implies #[trigger] b[x] < #[trigger] b[y] by {
                    if y < a.len() {
                        assert(b[x] == a[x] && b[y] == a[y]);
                    } else {
                        assert(b[x] == a[x] && b[y] == p.pn);
                    }
                }
                assert forall|x: int| 0 <= x < b.len() implies #[trigger] b[x] < self.sent(m).next_pn_spec()
                    && o.sent(m).next_pn_spec() <= b[x] by {
                    if x < a.len() {
                        assert(b[x] == a[x]);
                    } else {
                        assert(b[x] == p.pn);
                    }
                }
            } else {
                assert(packets_pns(s2, m) == a);
                assert(self.sent(m).next_pn_spec() == c.sent(m).next_pn_spec());
            }
        }
    }

    /// `pad_datagram`'s `s2` is `s`, as far as `built_ok` reads.
    pub(super) proof fn lemma_built_padded(&self, o: Connection, s: Seq<SpecOutPacket>, s2: Seq<SpecOutPacket>, i: int, x: nat)
        requires
            self.built_ok(o, s),
            0 <= i < s.len(),
            s2 == s.update(i, padded(s[i], x)),
            forall|m: int, la: Option<u64>|
                #![trigger out_packet_wf(s2[m], la)]
                0 <= m < s.len() && out_packet_wf(s[m], la) ==> out_packet_wf(s2[m], la),
        ensures
            self.built_ok(o, s2),
            has_eliciting_initial(s2) == has_eliciting_initial(s),
    {
        assert forall|k: PacketKind| #[trigger] acks_told(o.recv(k), self.recv(k), k, s2) by {
            assert(acks_told(o.recv(k), self.recv(k), k, s));
            lemma_told_padded(o.recv(k), self.recv(k), k, s, s2);
        }
        lemma_within_same(self.streams, self.streams, s, s2);
        assert(all_at(s2, self.now)) by { reveal(all_at); }
        assert forall|m: int| 0 <= m < s2.len() implies o.packet_built(#[trigger] s2[m]) by {
            assert(o.packet_built(s[m]));
            assert(s2[m].kind == s[m].kind);
            assert(s2[m].frames == s[m].frames);
            assert(out_packet_wf(s[m], o.sent(s[m].kind).largest_acked_spec()));
            assert(out_packet_wf(s2[m], o.sent(s[m].kind).largest_acked_spec()));
        }
        assert forall|k: PacketKind|
            pns_built(#[trigger] packets_pns(s2, k), o.sent(k).next_pn_spec(), self.sent(k).next_pn_spec()) by {
            lemma_pns_padded(s, i, x, k);
            assert(pns_built(packets_pns(s, k), o.sent(k).next_pn_spec(), self.sent(k).next_pn_spec()));
        }
        if has_eliciting_initial(s) {
            let (a, b) = choose|a: int, b: int|
                0 <= a < s.len() && s[a].kind is Initial && 0 <= b < s[a].frames.len() && ack_eliciting(
                    spec_frame_type(#[trigger] s[a].frames[b]),
                );
            assert(s2[a].frames[b] == s[a].frames[b]);
        }
        if has_eliciting_initial(s2) {
            let (a, b) = choose|a: int, b: int|
                0 <= a < s2.len() && s2[a].kind is Initial && 0 <= b < s2[a].frames.len() && ack_eliciting(
                    spec_frame_type(#[trigger] s2[a].frames[b]),
                );
            assert(s[a].frames[b] == s2[a].frames[b]);
        }
    }

    /// What `commit_datagram` asks of the packets' numbers.
    pub(super) proof fn lemma_built_fresh(&self, o: Connection, s: Seq<SpecOutPacket>)
        requires
            o.wf(),
            self.built_ok(o, s),
        ensures
            forall|k: PacketKind|
                #[trigger] pns_fresh(log_pns(self.out_log@, k), packets_pns(s, k), self.sent(k).next_pn_spec()),
    {
        reveal(parts::wf_pn);
        assert(o.wf_pn());
        assert forall|k: PacketKind|
            #[trigger] pns_fresh(log_pns(self.out_log@, k), packets_pns(s, k), self.sent(k).next_pn_spec()) by {
            let l = log_pns(self.out_log@, k);
            let b = packets_pns(s, k);
            assert(pns_built(b, o.sent(k).next_pn_spec(), self.sent(k).next_pn_spec()));
            assert(pns_ok(l, o.sent(k).next_pn_spec())) by {
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
            assert forall|i: int, j: int| 0 <= i < l.len() && 0 <= j < b.len() implies #[trigger] l[i] < #[trigger] b[j] by {
                assert(l[i] < o.sent(k).next_pn_spec());
                assert(o.sent(k).next_pn_spec() <= b[j]);
            }
        }
    }

    /// `transmit_ok` and P6, for the packets of `d`, once `self` has committed it after `c`.
    /// A built datagram (`built_ok`: data or a close) carries no PATH_RESPONSE.
    pub(super) proof fn lemma_built_no_response(&self, o: Connection, d: SpecOutDatagram)
        requires
            self.built_ok(o, d.packets),
        ensures
            !crate::api_spec::p6::has_response(d),
    {
        assert forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() implies !(#[trigger] d.packets[i].frames[j]
            is PathResponse) by {
            assert(o.packet_built(d.packets[i]));
        }
    }

    /// A built datagram's CRYPTO frames are its levels' bytes.
    pub(super) proof fn lemma_built_crypto(&self, o: Connection, d: SpecOutDatagram)
        requires
            self.built_ok(o, d.packets),
        ensures
            dgram_crypto(d, self.tls_out@),
    {
        assert forall|i: int| 0 <= i < d.packets.len() implies crypto_of((#[trigger] d.packets[i]).frames, d.packets[i].kind, self.tls_out@) by {
            assert(o.packet_built(d.packets[i]));
        }
    }

    pub(super) proof fn lemma_built_sent(&self, c: Connection, o: Connection, d: SpecOutDatagram)
        requires
            c.built_ok(o, d.packets),
            out_datagram_len(d) <= MAX_DATAGRAM,
            forall|j: PacketKind| #[trigger] self.sent(j) == c.sent(j),
            forall|j: PacketKind| #[trigger] self.recv(j) == c.recv(j),
            Connection::streams_cut(c, *self),
            self.streams == c.streams,
            self.complete == c.complete,
            self.tls_out == c.tls_out,
            o.wf(),
            self.wf(),
            d.path == o.paths.active_spec(),
            self.paths_charged(c, d.path),
            self.ids == c.ids,
            self.spin == c.spin,
            self.now == c.now,
        ensures
            transmit_ok(o, *self, d),
            same_dcid(d),
            self.path_rules(o, d),
    {
        self.lemma_built_rules(c, o, d);
        assert forall|k: PacketKind| #[trigger] acks_told(o.recv(k), self.recv(k), k, d.packets) by {
            assert(self.recv(k) == c.recv(k));
            assert(acks_told(o.recv(k), c.recv(k), k, d.packets));
        }
        lemma_within_same(c.streams, self.streams, d.packets, d.packets);
        c.lemma_built_crypto(o, d);
        assert forall|i: int| 0 <= i < d.packets.len() implies o.live((#[trigger] d.packets[i]).kind) by {
            assert(o.packet_built(d.packets[i]));
        }
        assert forall|i: int| 0 <= i < d.packets.len() implies out_packet_wf(
            #[trigger] d.packets[i],
            self.sent(d.packets[i].kind).largest_acked_spec(),
        ) by {
            let k = d.packets[i].kind;
            assert(o.packet_built(d.packets[i]));
            assert(self.sent(k) == c.sent(k));
            assert(c.sent(k).largest_acked_spec() == o.sent(k).largest_acked_spec());
        }
        assert forall|i: int| 0 <= i < d.packets.len() implies o.sent((#[trigger] d.packets[i]).kind).next_pn_spec()
            <= d.packets[i].pn by {
            assert(o.packet_built(d.packets[i]));
        }
        assert forall|k: PacketKind| #[trigger] pns_ok(packets_pns(d.packets, k), self.sent(k).next_pn_spec()) by {
            assert(self.sent(k) == c.sent(k));
            assert(pns_built(packets_pns(d.packets, k), o.sent(k).next_pn_spec(), c.sent(k).next_pn_spec()));
        }
        assert forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() implies (
        #[trigger] d.packets[i].frames[j] matches SpecFrame::Ack(a) ==> forall|pn: u64|
            #[trigger] ack_contains(a, pn) ==> self.recv(d.packets[i].kind).seen().contains(pn)) by {
            let k = d.packets[i].kind;
            assert(o.packet_built(d.packets[i]));
            assert(self.recv(k) == c.recv(k));
            assert(c.recv(k).seen() == o.recv(k).seen());
        }
        assert forall|i: int, j: int|
            0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() && #[trigger] d.packets[i].frames[j]
                is HandshakeDone implies self.live(PacketKind::OneRtt) by {
            assert(o.packet_built(d.packets[i]));
        }
        assert forall|i: int| 0 <= i < d.packets.len() implies packet_drawn(o.issued_g@, #[trigger] d.packets[i]) by {
            assert(o.packet_built(d.packets[i]));
        }
        assert forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() implies frame_written(
            o.streams,
            #[trigger] d.packets[i].frames[j],
        ) by {
            assert(o.packet_built(d.packets[i]));
        }
        assert forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets.len() implies #[trigger] d.packets[i].dcid
            == #[trigger] d.packets[j].dcid by {
            assert(o.packet_built(d.packets[i]));
            assert(o.packet_built(d.packets[j]));
        }
    }

    /// P12-P14 of a datagram from the data or close builders: on the active path, no PATH frame.
    pub(super) proof fn lemma_built_rules(&self, c: Connection, o: Connection, d: SpecOutDatagram)
        requires
            c.built_ok(o, d.packets),
            o.wf(),
            self.wf(),
            d.path == o.paths.active_spec(),
            self.paths_charged(c, d.path),
            self.ids == c.ids,
            self.spin == c.spin,
        ensures
            self.path_rules(o, d),
    {
        reveal(parts::wf_dcids); reveal(parts::wf_parts);
        reveal(Connection::path_rules);
        o.paths.lemma_wf();
        assert(self.paths.has(d.path)) by {
            assert(o.paths.has(d.path));
        }
        assert forall|i: int, j: int|
            0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() implies !(#[trigger] d.packets[i].frames[j]
            is PathChallenge) && !(d.packets[i].frames[j] is PathResponse) by {
            assert(o.packet_built(d.packets[i]));
        }
        assert(self.dcid_unshared(d)) by {
            assert(o.paths.path(d.path).dcid is Some);
            assert forall|i: int| 0 <= i < d.packets.len() && #[trigger] d.packets[i].kind is OneRtt implies self.dcid_held(
                d.path,
                d.packets[i].dcid,
            ) && d.packets[i].spin == self.spin by {
                assert(o.packet_built(d.packets[i]));
                assert(self.paths.path(d.path).dcid == o.paths.path(d.path).dcid);
                self.lemma_held(d.path, d.packets[i].dcid);
            }
            assert forall|i: int| 0 <= i < d.packets.len() && !(#[trigger] d.packets[i].kind is OneRtt) implies
                d.packets[i].dcid == self.ids@.client_scid && d.packets[i].scid == self.ids@.local_scid by {
                assert(o.packet_built(d.packets[i]));
            }
        }
    }

    /// §9.5 for a path holding `c`: the pair conjunct of `wf_dcids`.
    pub(super) proof fn lemma_held(&self, q: PathId, c: Seq<u8>)
        requires
            self.wf(),
            self.paths.has(q),
            self.paths.path(q).dcid == Some(c),
        ensures
            self.dcid_held(q, c),
    {
        reveal(parts::wf_dcids);
    }

    /// Whether `paths.mtu_failed` holds for `q`.
    pub open(super) spec fn mtu_failed_at(&self, q: PathId) -> bool {
        self.paths.mtu_failed_spec(q)
    }

    /// Path `q` is in the path table.
    pub open(super) spec fn has_path(&self, q: PathId) -> bool {
        self.paths.has(q)
    }

    /// The path table is `o`'s.
    pub open(super) spec fn paths_kept(&self, o: Connection) -> bool {
        self.paths == o.paths
    }

    /// Path `q`'s amplification trace: its receives, sends and validation, in order (§8.1).
    pub open(super) spec fn amp_trace(&self, q: PathId) -> Seq<AmpEv> {
        self.paths.amp_trace(q)
    }

    /// Path `q` may come to owe a PATH_RESPONSE datagram (`resp_slack`).
    pub(super) open(super) spec fn slack(&self, q: PathId) -> bool {
        crate::api_spec::p6::resp_slack(self.out_log@, self.paths.path(q), q)
    }

    /// The slack stays while nothing is sent.
    pub(super) proof fn lemma_slack_kept(&self, o: Connection, q: PathId)
        requires
            o.slack(q),
            o.paths.has(q),
            self.amp_grew(o),
            self.out_log@ == o.out_log@,
        ensures
            self.slack(q),
    {
        reveal(crate::api_spec::p6::resp_slack);
        crate::api_spec::p6::lemma_recv_count_grew(o.paths.amp_trace(q), self.paths.amp_trace(q));
    }

    /// A path that owes a response has the slack for its datagram.
    pub(super) proof fn lemma_due_slack(&self, q: PathId)
        requires
            self.wf(),
            self.paths.has(q),
            self.paths.path(q).responses.len() > 0,
        ensures
            self.slack(q),
    {
        reveal(parts::wf_amp);
        assert(self.wf_amp());
        assert(self.paths.ever(q));
        reveal(crate::api_spec::p6::resp_slack);
        reveal(crate::api_spec::p6::resp_ok);
    }

    /// `resp_ratio_ok` and `sends_bounded` of the view.
    pub(super) proof fn lemma_resp_ratio(&self)
        requires
            self.wf(),
        ensures
            crate::api_spec::p6::resp_ratio_ok(self.view_spec()),
            crate::api_spec::p6::sends_bounded(self.view_spec()),
    {
        reveal(crate::api_spec::p6::sends_bounded);
        reveal(parts::wf_amp);
        reveal(crate::api_spec::p6::resp_ratio_ok);
        reveal(crate::api_spec::p6::resp_ok);
        assert(self.wf_amp());
    }

    /// How many bytes path `q` may be sent.
    pub open(super) spec fn budget_at(&self, q: PathId) -> u64 {
        self.paths.budget_spec(q)
    }

    /// P12 (§8.2.2): the PATH_RESPONSEs in `d` are the responses `o` owed on `d`'s path, all of them, each once, now
    /// moved to the taken ones. `wf` keeps the taken ones and the owed ones, in order, a subsequence
    /// of the challenges received on the path, so each echoes one challenge, once.
    pub open(super) spec fn responses_echoed(&self, o: Connection, d: SpecOutDatagram) -> bool {
        responses_from(o.paths.path(d.path), self.paths.path(d.path), d)
    }

    /// §8.2.1 at the send: every PATH_CHALLENGE in `d` carries the data `self` owed on `d`'s path,
    /// which `next_challenge` drew.
    pub open(super) spec fn challenges_recorded(&self, d: SpecOutDatagram) -> bool {
        forall|i: int, j: int|
            0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> (#[trigger] d.packets[i].frames[j] matches SpecFrame::PathChallenge(
                y,
            ) ==> {
                let a = self.paths.path(d.path);
                &&& a.owed
                &&& a.challenge is Some
                &&& y == a.challenge.unwrap().0@
            })
    }

    /// Path `q` holds DCID `c`, and any other path holding `c` has the `peer_used` `q` has.
    pub(super) open(super) spec fn dcid_held(&self, q: PathId, c: Seq<u8>) -> bool {
        &&& self.paths.path(q).dcid == Some(c)
        &&& forall|r: PathId|
            #[trigger] self.paths.has(r) && r != q && self.paths.path(r).dcid == Some(c)
                ==> self.paths.path(r).peer_used == self.paths.path(q).peer_used
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-7.2
    //# A server MUST set the Destination Connection ID it
    //# uses for sending packets based on the first received Initial packet.
    /// P14 (§9.5), per state, at this send: a 1-RTT packet of `d` goes under the DCID `d`'s path
    /// holds, shared only as the NAT-rebinding MAY allows. An Initial or Handshake packet goes to the Source Connection
    /// ID of the client's first Initial, from the connection ID we issued with it (§7.2). A 1-RTT packet's spin bit is
    /// the connection's (`conn_spin_by`, §17.4).
    pub open(super) spec fn dcid_unshared(&self, d: SpecOutDatagram) -> bool {
        &&& forall|i: int|
            0 <= i < d.packets.len() && #[trigger] d.packets[i].kind is OneRtt ==> self.dcid_held(
                d.path,
                d.packets[i].dcid,
            ) && d.packets[i].spin == self.spin
        &&& forall|i: int|
            0 <= i < d.packets.len() && !(#[trigger] d.packets[i].kind is OneRtt) ==> d.packets[i].dcid
                == self.ids@.client_scid && d.packets[i].scid == self.ids@.local_scid
    }

    /// P12-P14 together, `o` the connection before the datagram and `self` after. Opaque so their
    /// quantifiers stay out of `data_datagram`, which only passes this on.
    #[verifier::opaque]
    pub(super) open(super) spec fn path_rules(&self, o: Connection, d: SpecOutDatagram) -> bool {
        &&& self.responses_echoed(o, d)
        &&& o.challenges_recorded(d)
        &&& path_expanded(d, o.budget_at(d.path))
        &&& self.dcid_unshared(d)
    }

    /// `self` is `o` after a close of `n` bytes, sent as `o`'s closing state allowed: the first
    /// without a closing budget (the path's holds it), any later one charged to it.
    pub open(super) spec fn close_sent(&self, o: Connection, n: nat) -> bool {
        &&& n <= u64::MAX
        &&& o.lc.may_send_spec(n as u64)
        &&& self.lc.first_sent_spec()
        &&& !self.lc.owed_spec()
        &&& o.lc.first_sent_spec() ==> self.lc.budget_trace() == o.lc.budget_trace().push(AmpEv::Sent(n))
    }
}

/// `commit_record_b`'s work on `rs` alone (split for the rlimit): packet `p` of space `k` recorded as sent on `q` at
/// `max(now, clock)`, which it returns, with its descriptors (D19); an owed probe of `k` is consumed (A.9), unless `p` is a
/// path datagram's (`pd`), which is never a probe: the window's room holds it (§7).
fn rs_record_b(rs: &mut RecSpaces, k: PacketKind, p: &OutPacket, now: u64, q: PathId, pd: bool, Tracked(bud): Tracked<&mut Budget>) -> (t: u64)
    requires
        old(rs).wf(),
        old(rs).view().cc.contains_key(q),
        elic(p@),
        out_packet_sized(p@),
        out_packet_len(p@) <= MAX_DATAGRAM,
        p@.frames.len() <= MAX_REC_FRAMES,
        p@.pn + 1 == old(rs).store(k).next_pn_spec(),
        forall|i: int| 0 <= i < old(rs).store(k).ents().len() ==> (#[trigger] old(rs).store(k).ents()[i]).0 < p@.pn,
        old(rs).view().records_total < crate::api::recovery::MAX_RECORDS,
        old(rs).view().space_gen[crate::api::recovery::sp(k)] == 0,
        !pd && old(rs).view().probes_owed[crate::api::recovery::sp(k)] > 0 || out_packet_len(p@)
            <= crate::api::recovery::send_room_spec(old(rs).view(), q),
        old(bud).n() >= c_tx_com(),
    ensures
        final(rs).wf(),
        crate::recovery::spaces::epochs_kept(old(rs).view(), final(rs).view()),
        t == if now > old(rs).clock() { now } else { old(rs).clock() },
        crate::api::recovery::rec_step_sent(old(rs).view(), final(rs).view(), k, p@.pn, t, q, out_packet_len(p@) as u64, true,
            !pd && old(rs).view().probes_owed[crate::api::recovery::sp(k)] > 0),
        final(rs).store(k).ents().len() > 0,
        // COORD-CT121: the record pushed carries `p`'s number and length, and that it is ack-eliciting (RFC 9002 §5.1).
        final(rs).store(k).ents() == old(rs).store(k).ents().push(final(rs).store(k).ents().last()),
        final(rs).store(k).ents().last().0 == p@.pn,
        super::sizes::rec_of(final(rs).store(k).ents().last().1, p@),
        final(rs).store(k).ents().last().1.path == q,
        final(rs).store(k).ents().last().1.path_datagram == pd,
        final(rs).view().cc.dom() == old(rs).view().cc.dom(),
        final(rs).view().space_gen == old(rs).view().space_gen,
        final(rs).view().loss_time == old(rs).view().loss_time,
        forall|j: PacketKind| #[trigger] final(rs).store(j).next_pn_spec() == old(rs).store(j).next_pn_spec(),
        forall|j: PacketKind| #[trigger] final(rs).store(j).largest_acked_spec() == old(rs).store(j).largest_acked_spec(),
        forall|j: PacketKind| crate::api::recovery::sp(j) != crate::api::recovery::sp(k) ==> #[trigger] final(rs).store(j)
            == old(rs).store(j),
        final(rs).pieces(k) == old(rs).pieces(k).add(frame_pieces(p@.frames)),
        forall|j: PacketKind| crate::api::recovery::sp(j) != crate::api::recovery::sp(k) ==> #[trigger] final(rs).pieces(j)
            == old(rs).pieces(j),
        old(bud).n() - final(bud).n() <= c_tx_com(),
{
    proof {
        crate::rec_frames::lemma_frames_fit(p@.frames);
        crate::rec_frames::lemma_descs_len(p@.frames);
        crate::api::cost::lemma_rec_cost_values();
        crate::sent_store::lemma_st_costs();
        rs.lemma_wf();
        assert(p.frames@.map_values(|f: Frame| f@) =~= p@.frames);
        assert forall|i: int| 0 <= i < p.frames@.len() implies crate::rec_frames::frame_fits(#[trigger] p.frames@[i]@) by {
            assert(p@.frames[i] == p.frames@[i]@);
        }
    }
    let size = packet_len(p);
    let c = rs.clock_val();
    let t = if now > c { now } else { c };
    let epoch = rs.epoch_core(q);
    let (owed, _) = rs.probe_state_core(k, 0);
    let frames = crate::rec_frames::record_frames_b(p.frames.as_slice(), Tracked(bud));
    let rec = SentRecord {
        pn: p.pn,
        time: t,
        size: size as u64,
        path: q,
        epoch,
        ack_eliciting: true,
        path_datagram: pd,
        acked_before: false,
        frames,
    };
    let ghost r0 = *rs;
    proof {
        crate::recovery::spaces::lemma_descs_pieces(p@.frames);
    }
    rs.on_sent_b(k, rec, !pd && owed, Tracked(bud));
    proof {
        assert(rs.store(k).ents().len() > 0);
        assert(rs.view().cc.dom() =~= r0.view().cc.dom());
        assert forall|j: PacketKind| #[trigger] rs.store(j).next_pn_spec() == r0.store(j).next_pn_spec()
            && rs.store(j).largest_acked_spec() == r0.store(j).largest_acked_spec() by {
            if crate::api::recovery::sp(j) != crate::api::recovery::sp(k) {
                assert(rs.store(j) == r0.store(j));
            } else {
                assert(j == k) by {
                    match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                    match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                }
            }
        }
    }
    t
}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
impl Connection {
    /// What `commit_record_b` leaves alone: it moves only `rs`, `pend` and `idle` (split from it for the rlimit).
    #[verifier::spinoff_prover]
    proof fn lemma_commit_kept(c0: Connection, c1: Connection)
        requires
            c1 == (Connection { rs: c1.rs, pend: c1.pend, idle: c1.idle, ..c0 }),
            forall|j: PacketKind| #[trigger] c1.rs.store(j).next_pn_spec() == c0.rs.store(j).next_pn_spec(),
            forall|j: PacketKind| #[trigger] c1.rs.store(j).largest_acked_spec() == c0.rs.store(j).largest_acked_spec(),
            rec_left(c1.rs.view()) <= rec_left(c0.rs.view()),
        ensures
            Connection::tx_frame(c0, c1),
            c1.sends_kept(c0),
            c1.seen_kept(c0),
            forall|j: PacketKind| #[trigger] c1.recv(j) == c0.recv(j),
            Connection::streams_cut(c0, c1),
            Connection::pns_kept(c1, c0),
    {
        reveal(Connection::tx_frame);
    }

    /// QC6-CUT5: records ack-eliciting packet `p`, final (`record_built_b`), on `rs` (RFC 9002 A.5 `OnPacketSent`): its
    /// descriptors (D19), sent on path `q` at `max(now, clock)` (QC6A2-R4); an owed probe of its space is
    /// consumed (A.9), else `q`'s window pays for its length (§7), as always for a path datagram (`pd`). The mirrors keep
    /// no record (QC6CUT4-R5).
    #[verifier::spinoff_prover]
    pub(super) fn commit_record_b(
        &mut self,
        p: &OutPacket,
        q: PathId,
        pd: bool,
        now: u64,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            old(self).unrec_fits(p@, q, pd),
            old(bud).n() >= c_tx_com(),
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            // COORD-CT121: the record carries `p`'s length.
            rec_pushed(old(self).rs, final(self).rs, p@.kind, p@),
            final(self).rs.store(p@.kind).ents().last().1.path == path_slot(q),
            final(self).rs.store(p@.kind).ents().last().1.path_datagram == pd,
            final(self).pend@ == pend_with(old(self).pend@, p@.kind, Multiset::empty()),
            final(self).sends_kept(*old(self)),
            final(self).peer_cids == old(self).peer_cids,
            final(self).seen_kept(*old(self)),
            forall|j: PacketKind| #[trigger] final(self).recv(j) == old(self).recv(j),
            final(self).tx_timers(*old(self), now),
            Connection::streams_cut(*old(self), *final(self)),
            ({
                let (v0, v1) = (old(self).rs_view()->0, final(self).rs_view()->0);
                let k = p@.kind;
                let t = if now > old(self).rs.clock() { now } else { old(self).rs.clock() };
                crate::api::recovery::rec_step_sent(v0, v1, k, p@.pn, t, path_slot(q), out_packet_len(p@) as u64, true,
                    !pd && v0.probes_owed[crate::api::recovery::sp(k)] > 0)
            }),
            Connection::pns_kept(*final(self), *old(self)),
            rec_left(final(self).rs.view()) < rec_left(old(self).rs.view()),
            old(bud).n() - final(bud).n() <= c_tx_com(),
    {
        proof {
            reveal(parts::wf_pn);
            reveal(parts::wf_parts);
            self.paths.lemma_wf();
        }
        let ghost c0 = *self;
        let k = p.kind;
        let ghost r0 = self.rs;
        proof {
            self.rs.lemma_wf();
            assert(self.paths.ids().contains(q));
            crate::api_spec::evict::lemma_slots(self.paths.ids());
            assert(self.rs.view().cc.contains_key(path_slot(q)));
            assert(self.rs.store(k).next_pn_spec() == c0.sent(k).next_pn_spec()) by {
                reveal(Connection::sent);
                match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            }
        }
        let t = rs_record_b(&mut self.rs, k, p, now, slot_of(q), pd, Tracked(bud));
        proof {
            lemma_min_packet(p@);
            lemma_rec_left_sent(r0.view(), self.rs.view(), k, p@.pn, t, path_slot(q), out_packet_len(p@) as u64,
                !pd && r0.view().probes_owed[crate::api::recovery::sp(k)] > 0);
        }
        self.pend = Ghost(pend_with(self.pend@, k, Multiset::empty()));
        self.idle.on_eliciting_sent(now);
        proof {
            Connection::lemma_commit_kept(c0, *self);
            super::sizes::lemma_sizes_ok_rec(c0.out_log@, r0, self.rs, k, p@.pn);
            Connection::lemma_sent_conn(c0, *self, k);
            self.lemma_sent_timers(c0, k, now, p@.pn, t, path_slot(q), out_packet_len(p@) as u64, !pd && r0.view().probes_owed[crate::api::recovery::sp(k)] > 0);
        }
    }

    /// QC6-CUT5: commits `p` on the budgeted chain: its packet number and its ACK. Its record waits until the datagram is
    /// padded (`record_built_b`).
    #[verifier::spinoff_prover]
    pub(super) fn commit_space_packet_b(
        &mut self,
        k: PacketKind,
        p: &OutPacket,
        ack_only: bool,
        Ghost(now): Ghost<u64>,
    )
        requires
            old(self).wf(),
            p@.kind == k,
            p@.pn == old(self).sent(k).next_pn_spec(),
            p@.pn < pn_end(k),
            p@.frames.len() >= 1,
            ack_ok(p@.frames, old(self).recv(k), old(self).ack_t()),
            ack_only ==> old(self).recv(k).ack_only_allowed_spec() && p@.frames[0] is Ack,
            only_acks(p@) ==> ack_only,
        ensures
            forall|j: PacketKind| #[trigger] acks_told(old(self).recv(j), final(self).recv(j), j, seq![p@]),
            Connection::tx_frame(*old(self), *final(self)),
            final(self).pend == old(self).pend,
            rs_pn(old(self).rs, final(self).rs, k),
            final(self).wf(),
            final(self).sent_kept(*old(self), k),
            final(self).sent(k).next_pn_spec() == p@.pn + 1,
            final(self).seen_kept(*old(self)),
            p@.frames[0] matches SpecFrame::Ack(a) ==> forall|u: u64|
                #[trigger] old(self).recv(k).unreported().contains(u) ==> ack_contains(a, u),
            p@.frames[0] is Ack ==> final(self).recv(k).unreported() == Set::<u64>::empty(),
            ack_only ==> final(self).acks_due() < old(self).acks_due(),
            final(self).tx_timers(*old(self), now),
            Connection::streams_cut(*old(self), *final(self)),
    {
        // `tx_frame` stays closed: each step's is chained (rlimit).
        proof { reveal(parts::wf_parts); }
        let ghost s0 = *self;
        self.commit_pn(k);
        let ghost s1 = *self;
        proof {
            self.lemma_tx_same(s0, now);
            assert(self.rs.store(k).next_pn_spec() == p@.pn + 1) by {
                reveal(Connection::sent);
                match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            }
        }
        if matches!(p.frames[0], Frame::Ack(_)) {
            proof {
                lemma_ack_reports(p@.frames[0]->Ack_0, s0.recv(k), s0.ack_t());
                assert(self.recv(k) == s0.recv(k));
            }
            self.commit_ack(k, ack_only);
            proof {
                self.lemma_tx_same(s1, now);
                self.lemma_tx_trans(s1, s0, now);
                Connection::lemma_left_kept(s0, s1);
                Connection::lemma_tx_frame_trans(s0, s1, *self);
            }
        }
        proof {
            assert forall|j: PacketKind| #[trigger] acks_told(s0.recv(j), self.recv(j), j, seq![p@]) by {
                let one = seq![p@];
                assert(one[0] == p@);
                if j == k && p@.frames[0] is Ack {
                    reveal(acks_told);
                    assert(ack_tells(one[0], k, s0.recv(k)));
                } else {
                    assert(self.recv(j) == s0.recv(j));
                    lemma_told_same(s0.recv(j), j, one);
                }
            }
        }
    }

    /// `build_space_packet_b` built packet `p` of space `k` from `o`, leaving `c`: the packet's facts and what stayed.
    /// Opaque: `add_built_b` hands it whole to `lemma_added` (rlimit).
    #[verifier::opaque]
    pub(super) open(super) spec fn packet_added(
        o: Connection,
        c: Connection,
        k: PacketKind,
        room: nat,
        can_pad: bool,
        n: nat,
        p: SpecOutPacket,
        eliciting: bool,
    ) -> bool {
        &&& o.packet_ok(p, k, room)
        // The packet waits for its record: a slot, or a lone ACK that needs none.
        &&& pend_kept_but(o.pend@, c.pend@, k)
        &&& pend_of(c.pend@, k) == frame_pieces(p.frames)
        &&& rs_pn(o.rs, c.rs, k)
        &&& p.frames.len() <= MAX_REC_FRAMES
        &&& if eliciting { o.room_after(k, n) } else { lone_ack(p) }
        &&& !eliciting ==> c.acks_due() < o.acks_due()
        &&& c.in_out(p.frames, 0)
        &&& k is Initial && eliciting ==> can_pad
        &&& k is Initial && eliciting ==> length_field(p) >= 64
        &&& eliciting == exists|i: int|
            0 <= i < p.frames.len() && ack_eliciting(spec_frame_type(#[trigger] p.frames[i]))
        &&& c.sent(k).next_pn_spec() == p.pn + 1
        &&& c.now == o.now
        &&& c.recv_1.got_at() == o.recv_1.got_at()
        &&& c.paths == o.paths
        &&& c.ids == o.ids
        &&& c.issued_g == o.issued_g
        &&& c.lc == o.lc
        &&& c.complete == o.complete
        &&& c.live_i == o.live_i
        &&& c.live_h == o.live_h
        &&& c.tls_out == o.tls_out
        &&& told_same(c.peer_cids, o.peer_cids)
        &&& forall|j: PacketKind| j != k ==> #[trigger] c.sent(j).next_pn_spec()
            == o.sent(j).next_pn_spec()
        &&& forall|j: PacketKind| #[trigger] c.sent(j).largest_acked_spec()
            == o.sent(j).largest_acked_spec()
        &&& forall|j: PacketKind| #[trigger] c.recv(j).seen() == o.recv(j).seen()
        &&& forall|j: PacketKind| #[trigger] acks_told(o.recv(j), c.recv(j), j, seq![p])
        &&& frames_within(c.streams, p.frames)
    }

    /// `build_space_packet_b`'s facts from its two steps (split from it for the rlimit): `s1` once the frames are
    /// collected, `c` once the packet number and the ACK are taken.
    #[verifier::spinoff_prover]
    proof fn lemma_space_built(s0: Connection, s1: Connection, c: Connection, k: PacketKind, room: nat, can_pad: bool, n: nat, p: SpecOutPacket, eliciting: bool, now: u64)
        requires
            s0.wf(),
            s1.wf(),
            c.wf(),
            Connection::tx_frame(s0, s1),
            s1.tx_kept(s0),
            s1.now == s0.now && c.now == s1.now,
            s1.rs == s0.rs,
            s1.paths == s0.paths,
            s1.out_log() == s0.out_log(),
            s0.packet_ok(p, k, room),
            eliciting == exists|i: int| 0 <= i < p.frames.len() && ack_eliciting(spec_frame_type(#[trigger] p.frames[i])),
            if eliciting { s0.room_after(k, n) } else { lone_ack(p) },
            p.frames.len() <= MAX_REC_FRAMES,
            s1.in_out(p.frames, 0),
            frames_within(s1.streams, p.frames),
            k is Initial && eliciting ==> can_pad && length_field(p) >= 64,
            pend_of(s1.pend@, k) == frame_pieces(p.frames),
            pend_kept_but(s0.pend@, s1.pend@, k),
            Connection::streams_tx(s0, s1),
            s1.tx_timers(s0, now),
            // `commit_space_packet_b`'s.
            forall|j: PacketKind| #[trigger] acks_told(s1.recv(j), c.recv(j), j, seq![p]),
            Connection::tx_frame(s1, c),
            c.pend == s1.pend,
            rs_pn(s1.rs, c.rs, k),
            c.sent_kept(s1, k),
            c.sent(k).next_pn_spec() == p.pn + 1,
            c.seen_kept(s1),
            !eliciting ==> c.acks_due() < s1.acks_due(),
            c.tx_timers(s1, now),
            Connection::streams_cut(s1, c),
            s1.phase_spec() is Open && s0.phase_spec() is Open,
        ensures
            Connection::tx_frame(s0, c),
            c.out_log() == s0.out_log(),
            c.paths == s0.paths,
            c.tx_timers(s0, now),
            c.polled == s1.polled && c.done_g == s1.done_g,
            c.local_cids == s1.local_cids,
            Connection::packet_added(s0, c, k, room, can_pad, n, p, eliciting),
            Connection::streams_tx(s0, c),
    {
        reveal(Connection::tx_frame);
        s1.lemma_tx_kept(s0);
        assert forall|j: PacketKind| #[trigger] acks_told(s0.recv(j), c.recv(j), j, seq![p]) by {
            assert(s1.recv(j) == s0.recv(j));
            assert(acks_told(s1.recv(j), c.recv(j), j, seq![p]));
        }
        Connection::lemma_stx_cut(s1, c);
        Connection::lemma_stx_trans(s0, s1, c);
        assert(frames_within(c.streams, p.frames)) by { reveal(frames_within); }
        c.lemma_tx_trans(s1, s0, now);
        c.lemma_sent_kept(s1, k);
        assert(c.seen_kept(s0));
        c.lemma_seen_kept(s0);
        Connection::lemma_pns_sent(s1, s0);
        assert forall|j: PacketKind| #[trigger] s1.sent(j) == s0.sent(j) by {
            match j {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        reveal(Connection::packet_added);
    }

    /// `build_space_packet_b`'s padding (split from it for the rlimit): an ack-eliciting Initial packet gets a 2-byte
    /// Length (ruling P6F3-R1), so `pad_first` can fill any gap to 1200 exactly.
    #[verifier::spinoff_prover]
    fn pad_len(p: &mut OutPacket, k: PacketKind, eliciting: bool, Ghost(o): Ghost<Connection>, Ghost(room): Ghost<nat>)
        requires
            o.packet_ok(old(p)@, k, room),
            eliciting == exists|i: int|
                0 <= i < old(p)@.frames.len() && ack_eliciting(spec_frame_type(#[trigger] old(p)@.frames[i])),
            forall|n: nat|
                #[trigger] min_pn_len(o.sent(k).next_pn_spec(), o.sent(k).largest_acked_spec(), n) ==> room
                    + o.header_bytes_spec(k) + n + AEAD_TAG_LEN + 3 <= MAX_DATAGRAM,
            k is Initial && eliciting ==> room + o.header_bytes_spec(k) + 1 + AEAD_TAG_LEN + 3 >= 114,
        ensures
            o.packet_ok(final(p)@, k, room),
            final(p)@.frames == old(p)@.frames && final(p)@.pn == old(p)@.pn && final(p)@.kind == old(p)@.kind,
            !(k is Initial && eliciting) ==> final(p)@ == old(p)@,
            k is Initial && eliciting ==> length_field(final(p)@) >= 64,
            eliciting ==> !only_acks(final(p)@),
    {
        let ghost p0 = p@;
        proof { assert(min_pn_len(o.sent(k).next_pn_spec(), o.sent(k).largest_acked_spec(), p@.pn_len as nat)); }
        if matches!(k, PacketKind::Initial) && eliciting {
            add_len_padding(p);
        }
        proof {
            if eliciting {
                let i = choose|i: int| 0 <= i < p@.frames.len() && ack_eliciting(spec_frame_type(#[trigger] p@.frames[i]));
                assert(!(p@.frames[i] is Ack) && !(p@.frames[i] is Padding));
            }
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn build_space_packet_b(
        &mut self,
        k: PacketKind,
        room: usize,
        can_pad: bool,
        n: u64,
        now: u64,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (r: Option<(OutPacket, bool, bool)>)
        requires
            // The datagram so far holds nothing of space `k` and `n` ack-eliciting packets, not recorded yet.
            pend_of(old(self).pend@, k) == Multiset::<PieceKey>::empty(),
            n <= 3,
            old(self).wf(),
            now == old(self).now,
            old(self).phase_spec() is Open,
            old(self).live(k),
            old(self).clean(),
            old(self).sent(k).next_pn_spec() < pn_end(k),
            room <= MAX_DATAGRAM,
            // `room_for`'s reservation within a datagram: the packet fits `MAX_DATAGRAM` (its record's size, §14).
            forall|n: nat|
                #[trigger] min_pn_len(old(self).sent(k).next_pn_spec(), old(self).sent(k).largest_acked_spec(), n) ==> room
                    + old(self).header_bytes_spec(k) + n + AEAD_TAG_LEN + 3 <= MAX_DATAGRAM,
            old(bud).n() >= c_tx_col(k),
            // Ruling P6F3-R1: room for an eliciting Initial's Length padding (at most 114 bytes).
            k is Initial && can_pad ==> room + old(self).header_bytes_spec(k) + 1 + AEAD_TAG_LEN + 3 >= 114,
        ensures
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).out_log() == old(self).out_log(),
            final(self).paths == old(self).paths,
            r is None ==> final(self).pend@ == old(self).pend@ && final(self).rs == old(self).rs,
            r is None ==> final(self).clean(),
            r is None && final(self).phase_spec() is Open ==> final(self).tx_kept(*old(self)),
            !(final(self).phase_spec() is Open) ==> final(self).phase_spec() is Closed && r is None && old(self).no_pn(k),
            final(self).now == old(self).now,
            final(self).tx_timers(*old(self), now),
            !(k is OneRtt) ==> final(self).polled == old(self).polled && final(self).done_g == old(self).done_g,
            ids_added(k, old(self).local_cids.sent_spec(), match r { Some((p, _, _)) => Some(p@), None => None }, final(self).local_cids.sent_spec()),
            r is None && final(self).phase_spec() is Open && old(self).recv(k).has_new_spec() && old(self).recv(k).full_ack_fits(
                now,
                old(self).local_tp.ack_delay_exponent,
                room as int,
            ) ==> !ack_is_due(
                old(self).recv(k),
                spec_ms_to_us(old(self).local_tp.max_ack_delay),
                now,
            ),
            // QC6CUT5-R1: an owed probe with a record slot and a byte of room goes out.
            final(self).phase_spec() is Open && old(self).probe_owed_spec(k) && old(self).rs_view()->0.records_total + n
                < crate::api::recovery::MAX_RECORDS && room >= 1 && (k is Initial ==> can_pad) ==> r is Some,
            // ruling POLLC-R1: a 1-RTT packet with room for the ACK, a PING and `POLL_MIN` bytes is built unless the
            // streams owe nothing.
            final(self).phase_spec() is Open && k is OneRtt && old(self).room_after(k, n as nat) && room >= FULL_ACK_LEN + 1
                + crate::streams::POLL_MIN && r is None ==> final(self).owed_clear(),
            r matches Some((p, eliciting, _)) ==> Connection::packet_added(*old(self), *final(self), k, room as nat, can_pad, n as nat, p@, eliciting),
            old(bud).n() - final(bud).n() <= c_tx_col(k),
            Connection::streams_tx(*old(self), *final(self)),
    {
        // The packet's frames are passed on unopened (rlimit).
        hide(frames_sendable);
        hide(crypto_of);
        hide(no_path_frames);
        hide(in_tail);
        hide(ack_ok);
        hide(Connection::tx_kept);
        proof { reveal(ids_added); }
        let ghost s0 = *self;
        let (mut p, eliciting, ack_only) = match self.collect_frames_b(k, room, can_pad, n, now, Tracked(bud)) {
            Some(x) => x,
            None => {
                proof {
                    if self.phase_spec() is Open {
                        self.lemma_tx_kept_timers(s0, now);
                    } else {
                        self.lemma_tx_closed(s0, now);
                    }
                }
                return None;
            },
        };
        Connection::pad_len(&mut p, k, eliciting, Ghost(s0), Ghost(room as nat));
        proof {
            self.lemma_tx_kept(s0);
            self.lemma_tx_kept_timers(s0, now);
            assert(self.recv(k) == s0.recv(k));
            Connection::lemma_pns_sent(*self, s0);
            assert(self.sent(k) == s0.sent(k));
        }
        let ghost s1 = *self;
        assert(s1.ack_t() == s0.ack_t()) by { reveal(Connection::tx_kept); }
        self.commit_space_packet_b(k, &p, ack_only, Ghost(now));
        proof { Connection::lemma_space_built(s0, s1, *self, k, room as nat, can_pad, n as nat, p@, eliciting, now); }
        Some((p, eliciting, ack_only))
    }
}

} // verus!
