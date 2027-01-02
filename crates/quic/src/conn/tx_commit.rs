//! Transmit: committing a built packet or datagram to the connection state.

use super::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::{lemma_sized, m_frames, m_record, measure, sized};
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use super::tx_record::elic;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_run::{clamped, numbered, sents, LdAct};

verus! {

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed, crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

impl Connection {
    /// The next packet of space `k` is sent: the one after takes a larger number.
    #[verifier::spinoff_prover]
    pub(super) fn commit_pn(&mut self, k: PacketKind)
        requires
            old(self).wf(),
            old(self).sent(k).next_pn_spec() < pn_end(k),
            old(self).tx_live(k),
        ensures
            final(self).hs_done == old(self).hs_done,
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).sent_kept(*old(self), k),
            final(self).seen_kept(*old(self)),
            forall|j: PacketKind| #[trigger] final(self).recv(j) == old(self).recv(j),
            final(self).sent(k).next_pn_spec() == old(self).sent(k).next_pn_spec() + 1,
            final(self).tx_fixed(*old(self)),
            final(self).pend == old(self).pend,
            final(self).local_cids == old(self).local_cids,
            final(self).peer_cids == old(self).peer_cids,
            final(self).dues() == old(self).dues(),
            rs_pend_of(final(self).rs) == rs_pend_of(old(self).rs),
            crate::api_spec::ld_run::ld_dry(old(self).rs.ld(), final(self).rs.ld()),
            forall|j: PacketKind| #[trigger] numbered(final(self).rs.ld().steps, j) == (numbered(old(self).rs.ld().steps, j) || sp(j) == sp(k)),
            // QC6-CUT5: `rs` took the same number; its records are all below it.
            final(self).rs_view() == old(self).rs_view(),
            sents(final(self).rs.ld().steps) == sents(old(self).rs.ld().steps),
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
            assert forall|j: PacketKind| #[trigger] self.recv(j) == old(self).recv(j) by {
                match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            }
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
            final(self).peer_cids == old(self).peer_cids,
            final(self).dues() == old(self).dues(),
            final(self).hs_done == old(self).hs_done,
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
        &&& self.recv_i.heard() == o.recv_i.heard()
        &&& self.recv_h.heard() == o.recv_h.heard()
        &&& self.recv_1.heard() == o.recv_1.heard()
    }

    pub(super) proof fn lemma_seen_kept(&self, o: Connection)
        requires
            self.seen_kept(o),
        ensures
            forall|j: PacketKind| #[trigger] self.recv(j).heard() == o.recv(j).heard(),
    {
        assert forall|j: PacketKind| #[trigger] self.recv(j).heard() == o.recv(j).heard() by {
            match j {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    pub(super) open(super) spec fn sends_kept_but(&self, o: Connection) -> bool {
        &&& self.events == o.events
        &&& self.out_log@ == o.out_log@
        &&& self.paths == o.paths
        &&& self.ids == o.ids
        &&& self.lc == o.lc
        &&& self.complete == o.complete
        &&& self.live_i == o.live_i
        &&& self.live_h == o.live_h
        &&& self.streams == o.streams
        &&& self.polled == o.polled
        &&& self.local_cids == o.local_cids
    }

    /// `sends_kept_but`, and every `sent`.
    pub(super) open(super) spec fn sends_kept(&self, o: Connection) -> bool {
        &&& self.sends_kept_but(o)
        &&& Connection::pns_kept(*self, o)
    }

    /// `commit_datagram` moves no timer earlier (split from it for the rlimit): only path `q`'s budget and trace, and the log, move.
    #[verifier::spinoff_prover]
    proof fn lemma_commit_timers(&self, s0: Connection, q: PathId, d: SpecOutDatagram)
        requires
            s0.wf(),
            s0.paths.has(q),
            *self == (Connection { paths: self.paths, out_log: self.out_log, ..s0 }),
            crate::path::kept(s0.paths, self.paths, q),
            self.paths.path(q) == (SpecPath {
                amp_trace: self.paths.path(q).amp_trace,
                budget: self.paths.path(q).budget,
                lone: self.paths.path(q).lone,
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
    pub(super) fn commit_datagram(&mut self, q: PathId, d: &OutDatagram, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).paths.has(q),
            d@.path == q,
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
            // §17.4: the spin bit of its destination ID.
            forall|j: int|
                0 <= j < d@.packets.len() && (#[trigger] d@.packets[j]).kind is OneRtt ==> d@.packets[j].spin == spin_for(old(self).spin, d@.packets[j].dcid),
            // RFC 9001 §4.9.
            dgram_crypto(d@, old(self).tls_out@),
            // RFC 9001 §4.1.2.
            crate::api_spec::crypto_log::dgram_done(d@, old(self).complete),
            // RFC 9000 §19.6.
            crate::api_spec::crypto_log::dgram_below(d@, old(self).ctx_h.sent_end_spec() as nat),
        ensures
            Connection::shut_on(*old(self), *final(self)),
            final(self).peer_cids == old(self).peer_cids,
            final(self).dues() == old(self).dues(),
            final(bud).asked() == old(bud).asked() + measure(),
            final(bud).n() == old(bud).n(),
            final(self).hs_done == old(self).hs_done,
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).pend == old(self).pend,
            final(self).idle == old(self).idle,
            final(self).rs == old(self).rs,
            final(self).out_log() == old(self).out_log().push(d@),
            final(self).sends_only_logged(*old(self)),
            final(self).lc == old(self).lc,
            final(self).paths_charged(*old(self), q, out_datagram_len(d@)),
            forall|t: u64| #[trigger] final(self).tx_timers(*old(self), t),
            final(self).expiries_kept(*old(self)),
            Connection::streams_cut(*old(self), *final(self)),
    {
        proof { reveal(Connection::tx_frame); }
        proof { reveal(parts::wf_pn); reveal(parts::wf_parts); }
        let ghost s0 = *self;
        proof { Budget::ask(bud, measure()); }
        let n = datagram_len(d);
        self.paths.on_sent(q, n as u64);
        self.out_log = Ghost(self.out_log@.push(d@));
        proof {
            self.lemma_committed(s0, q, d@);
            reveal(parts::wf_written);
            lemma_log_push(s0.out_log@, s0.tls_out@, d@);
            super::hist::lemma_went_push(s0.peer_cids.entries(), s0.out_log@, d@, s0.spin);
            crate::api_spec::crypto_log::lemma_done_push(s0.out_log@, s0.complete, d@);
            crate::api_spec::crypto_log::lemma_below_push(s0.out_log@, s0.ctx_h.sent_end_spec() as nat, d@, self.ctx_h.sent_end_spec() as nat);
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

    pub(super) open(super) spec fn paths_charged(&self, o: Connection, q: PathId, n: nat) -> bool {
        &&& kept(o.paths, self.paths, q)
        &&& self.paths.amp_trace(q) == o.paths.amp_trace(q).push(AmpEv::Sent(n))
        &&& self.paths.path(q).dcid == o.paths.path(q).dcid
        &&& self.paths.path(q).peer_used == o.paths.path(q).peer_used
        &&& self.paths.path(q).dcids == o.paths.path(q).dcids
        &&& self.paths.path(q).peer_dcids == o.paths.path(q).peer_dcids
        &&& self.paths.path(q).chals == o.paths.path(q).chals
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
        &&& self.polled == o.polled
        &&& self.local_cids == o.local_cids
        &&& self.complete == o.complete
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
            self.dues() == o.dues(),
            self.paths.path(q).responses == o.paths.path(q).responses,
            crate::api_spec::p6::has_response(d) ==> o.paths.path(q).responses.len() == 0 && o.slack(q),
            !self.paths.path(q).lone,
            self.pend@.stranding == o.pend@.stranding,
        ensures
            self.wf_amp(),
            self.wf_log_paths(),
            self.wf_dcids(),
            self.wf_hist(),
            self.complete == o.complete ==> self.wf_solo(),
    {
        if self.complete == o.complete {
            self.lemma_solo_kept(o);
        }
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
            assert forall|i: int| 0 <= i < self.out_log@.len() implies super::hist::dgram_spent(self.paths, #[trigger] self.out_log@[i]) by {
                if i < log.len() {
                    assert(self.out_log@[i] == log[i]);
                    super::hist::lemma_spent_kept(o.paths, self.paths, q, log[i]);
                }
            }
        }
        assert(o.paths.wf() && o.paths.has(o.hs_path)) by { reveal(parts::wf_parts); }
        super::hist::lemma_proof_event(o.paths, self.paths, q, AmpEv::Sent(out_datagram_len(d)), o.hs_path);
        self.lemma_dcids_same(o, q);
    }

    /// `p` is a packet `transmit_ok` accepts, by what `self` was before the datagram was built.
    pub(super) open(super) spec fn packet_built(&self, p: SpecOutPacket) -> bool {
        &&& out_packet_wf(p, self.sent(p.kind).largest_acked_spec())
        &&& self.sent(p.kind).next_pn_spec() <= p.pn
        &&& p.dcid == self.space_dcid(p.kind)
        &&& p.kind is OneRtt ==> p.spin == spin_for(self.spin, p.dcid)
        &&& self.complete ==> p.kind is OneRtt
        &&& phase_frames(self.phase_spec() is Open, p.frames)
        &&& forall|j: int|
            0 <= j < p.frames.len() ==> (#[trigger] p.frames[j] matches SpecFrame::Ack(a) ==> forall|pn: u64|
                #[trigger] ack_contains(a, pn) ==> self.recv(p.kind).seen().contains(pn))
        &&& forall|j: int| 0 <= j < p.frames.len() && #[trigger] p.frames[j] is HandshakeDone ==> self.complete
        &&& self.tx_live(p.kind)
        &&& self.tx_keyed(p.kind)
        &&& crypto_of(p.frames, p.kind, self.tls_out@)
        &&& frames_written(self.streams, p.frames)
        &&& packet_drawn(self.issued_g@, p)
        &&& frames_retire(p.frames, self.peer_cids)
        &&& retires_other(p, self.peer_cids)
    }

    /// `p`'s ACK has the delay as of now (RFC 9000 §13.2.5).
    pub(super) open(super) spec fn packet_timed(&self, p: SpecOutPacket) -> bool {
        frames_timed(p.frames, self.recv(p.kind).heard(), self.now, self.local_tp@.ack_delay_exponent)
    }

    /// `self` is `o` with the packets `s` built, not yet sent.
    pub(super) open(super) spec fn built_ok(&self, o: Connection, s: Seq<SpecOutPacket>) -> bool {
        &&& self.paths == o.paths
        &&& self.ids == o.ids
        &&& self.spin == o.spin
        &&& self.lc == o.lc
        &&& self.complete == o.complete
        &&& self.tx_open() == o.tx_open()
        &&& self.live_i == o.live_i
        &&& self.live_h == o.live_h
        &&& self.tls_out == o.tls_out
        &&& self.issued_g == o.issued_g
        &&& told_same(self.peer_cids, o.peer_cids)
        &&& self.out_log@ == o.out_log@
        &&& writes_kept(o.streams, self.streams)
        &&& forall|j: PacketKind| #[trigger] self.sent(j).largest_acked_spec() == o.sent(j).largest_acked_spec()
        &&& forall|j: PacketKind| #[trigger] self.recv(j).heard() == o.recv(j).heard()
        &&& forall|j: PacketKind| o.sent(j).next_pn_spec() <= #[trigger] self.sent(j).next_pn_spec()
        &&& forall|i: int| 0 <= i < s.len() ==> o.packet_built(#[trigger] s[i])
        &&& forall|i: int| 0 <= i < s.len() ==> self.packet_timed(#[trigger] s[i])
        &&& lone_early(o.complete, s)
        &&& one_rtt_last(s)
        &&& one_a_level(s)
        &&& forall|k: PacketKind| #[trigger] acks_told(o.recv(k), self.recv(k), k, s)
        &&& forall|k: PacketKind|
            pns_built(#[trigger] packets_pns(s, k), o.sent(k).next_pn_spec(), self.sent(k).next_pn_spec())
    }

    /// `tx_kept` as `sent(j)`, `recv(j)` and `live(j)`.
    pub(super) proof fn lemma_tx_kept(&self, o: Connection)
        requires
            self.tx_kept(o),
        ensures
            forall|j: PacketKind| #[trigger] self.sent(j) == o.sent(j),
            forall|j: PacketKind| #[trigger] self.recv(j) == o.recv(j),
            forall|j: PacketKind| #[trigger] self.live(j) == o.live(j),
            forall|j: PacketKind| #[trigger] self.tx_live(j) == o.tx_live(j),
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
        assert(one_a_level(Seq::empty())) by { reveal(one_a_level); }
        assert forall|k: PacketKind|
            pns_built(#[trigger] packets_pns(Seq::empty(), k), o.sent(k).next_pn_spec(), self.sent(k).next_pn_spec()) by {
            assert(packets_pns(Seq::empty(), k) =~= Seq::<u64>::empty());
        }
        assert forall|k: PacketKind| #[trigger] acks_told(o.recv(k), self.recv(k), k, Seq::empty()) by {
            assert(self.recv(k) == o.recv(k));
            lemma_told_same(o.recv(k), k, Seq::empty());
        }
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
    pub(super) proof fn lemma_no_pn_left_kept(&self, o: Connection)
        requires
            self.tx_kept(o),
            self.no_pn_left(),
        ensures
            o.no_pn_left(),
    {
        reveal(Connection::no_pn);
        self.lemma_tx_kept(o);
        let k = choose|k: PacketKind| #[trigger] self.tx_live(k) && self.no_pn(k);
        assert(o.tx_live(k) && o.no_pn(k));
    }

    /// The spaces took no number for no packet.
    pub(super) proof fn lemma_built_none_pns(&self, o: Connection)
        requires
            self.built_ok(o, Seq::empty()),
        ensures
            self.tx_pns_same(o),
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

    /// A 1-RTT packet on the active path goes to an active connection ID of the client's (RFC 9000 §19.16: none it retires).
    proof fn lemma_goes_active(&self, p: SpecOutPacket, q: PeerCids)
        requires
            !self.closed_spec(),
            self.wf(),
            p.dcid == self.space_dcid(p.kind),
            q.entries() == self.peer_cids.entries(),
            !self.pend@.stranding,
        ensures
            retires_other(p, q),
    {
        reveal(retires_other);
        reveal(parts::wf_parts);
        reveal(parts::wf_dcids);
        self.paths.lemma_wf();
        assert(self.paths.has(self.paths.active_spec()));
    }

    /// `p`, numbered from `c`'s space `p.kind`, joins `s` once `self` has taken its number.
    pub(super) proof fn lemma_built_push(&self, c: Connection, o: Connection, s: Seq<SpecOutPacket>, p: SpecOutPacket)
        requires
            !c.closed_spec(),
            c.wf(),
            !c.pend@.stranding,
            c.built_ok(o, s),
            // §12.2: it can only be the last.
            forall|i: int| 0 <= i < s.len() ==> !(#[trigger] s[i].kind is OneRtt),
            forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).kind != p.kind,
            c.tx_live(p.kind),
            c.tx_keyed(p.kind),
            // Before the handshake completes a 1-RTT packet goes alone.
            p.kind is OneRtt ==> c.complete || s.len() == 0,
            hd_ok(p.frames, c.complete),
            self.written_same(c),
            self.tx_open() == c.tx_open(),
            p.pn == c.sent(p.kind).next_pn_spec(),
            p.dcid == c.space_dcid(p.kind),
            p.kind is OneRtt ==> p.spin == spin_for(c.spin, p.dcid),
            out_packet_wf(p, c.sent(p.kind).largest_acked_spec()),
            ack_ok(p.frames, c.recv(p.kind)),
            phase_frames(c.phase_spec() is Open, p.frames),
            crypto_of(p.frames, p.kind, c.tls_out@),
            frames_retire(p.frames, c.peer_cids),
            told_same(self.peer_cids, c.peer_cids),
            c.packet_timed(p),
            self.now == c.now,
            self.local_tp == c.local_tp,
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
            forall|j: PacketKind| #[trigger] self.recv(j).heard() == c.recv(j).heard(),
            forall|j: PacketKind| #[trigger] acks_told(c.recv(j), self.recv(j), j, seq![p]),
        ensures
            self.built_ok(o, s.push(p)),
    {
        reveal(parts::wf_parts);
        let k = p.kind;
        let s2 = s.push(p);
        assert(one_a_level(s2)) by { reveal(one_a_level); }
        assert forall|j: PacketKind| #[trigger] acks_told(o.recv(j), self.recv(j), j, s2) by {
            assert(acks_told(o.recv(j), c.recv(j), j, s));
            assert(acks_told(c.recv(j), self.recv(j), j, seq![p]));
            lemma_told_push(o.recv(j), c.recv(j), self.recv(j), j, s, p);
        }
        assert(c.wf_parts());
        assert(o.sent(k).largest_acked_spec() == c.sent(k).largest_acked_spec());
        assert(c.recv(k).heard() == o.recv(k).heard());
        assert(o.sent(k).next_pn_spec() <= c.sent(k).next_pn_spec());
        assert(o.complete ==> k is OneRtt) by {
            match k {
                PacketKind::OneRtt => {},
                _ => {},
            }
        }
        assert(lone_early(o.complete, s2)) by {
            assert forall|i: int| 0 <= i < s2.len() implies (#[trigger] s2[i].kind is OneRtt ==> o.complete || s2.len() == 1) by {
                if i < s.len() {
                    assert(s2[i] == s[i]);
                }
            }
        }
        assert forall|i: int| 0 <= i < s2.len() - 1 implies !((#[trigger] s2[i]).kind is OneRtt) by {
            assert(s2[i] == s[i]);
        }
        assert forall|j: int| 0 <= j < p.frames.len() implies (#[trigger] p.frames[j] matches SpecFrame::Ack(a)
            ==> forall|pn: u64| #[trigger] ack_contains(a, pn) ==> o.recv(k).seen().contains(pn)) by {
            if let SpecFrame::Ack(a) = p.frames[j] {
                assert(ack_full(a, c.recv(k)));
            }
        }
        assert forall|j: int| 0 <= j < p.frames.len() && #[trigger] p.frames[j] is HandshakeDone implies o.complete by {
            assert(p.frames[j] is HandshakeDone ==> c.complete);
        }
        lemma_written_kept(o.streams, c.streams, p.frames);
        assert(frames_retire(p.frames, o.peer_cids)) by { reveal(frames_retire); }
        assert(retires_other(p, o.peer_cids)) by { c.lemma_goes_active(p, o.peer_cids); }
        assert(o.tx_keyed(k)) by { reveal(Connection::tx_keyed); reveal(Connection::hs_keyed); }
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
        assert(one_a_level(s2)) by {
            reveal(one_a_level);
            assert forall|a: int| 0 <= a < s2.len() implies (#[trigger] s2[a]).kind == s[a].kind by {
            }
        }
        assert forall|m: int| 0 <= m < s2.len() implies o.packet_built(#[trigger] s2[m]) by {
            assert(o.packet_built(s[m]));
            assert(s2[m].kind == s[m].kind);
            assert(s2[m].frames == s[m].frames);
            assert(retires_other(s2[m], o.peer_cids)) by {
                reveal(retires_other);
            }
            assert(out_packet_wf(s[m], o.sent(s[m].kind).largest_acked_spec()));
            assert(out_packet_wf(s2[m], o.sent(s[m].kind).largest_acked_spec()));
        }
        assert forall|m: int| 0 <= m < s2.len() implies (#[trigger] s2[m].kind is OneRtt ==> o.complete || s2.len() == 1) by {
            assert(s2[m].kind == s[m].kind);
        }
        assert forall|m: int| 0 <= m < s2.len() - 1 implies !((#[trigger] s2[m]).kind is OneRtt) by {
            assert(s2[m].kind == s[m].kind);
        }
        assert forall|k: PacketKind|
            pns_built(#[trigger] packets_pns(s2, k), o.sent(k).next_pn_spec(), self.sent(k).next_pn_spec()) by {
            lemma_pns_padded(s, i, x, k);
            assert(pns_built(packets_pns(s, k), o.sent(k).next_pn_spec(), self.sent(k).next_pn_spec()));
        }
        assert forall|k: PacketKind| #[trigger] acks_told(o.recv(k), self.recv(k), k, s2) by {
            assert(acks_told(o.recv(k), self.recv(k), k, s));
            lemma_told_padded(o.recv(k), self.recv(k), k, s, s2);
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

    /// A built datagram's CRYPTO frames are its levels' bytes, and it has no early HANDSHAKE_DONE.
    pub(super) proof fn lemma_built_crypto(&self, o: Connection, d: SpecOutDatagram)
        requires
            self.built_ok(o, d.packets),
        ensures
            dgram_crypto(d, self.tls_out@),
            crate::api_spec::crypto_log::dgram_done(d, self.complete),
    {
        reveal(crate::api_spec::crypto_log::dgram_done);
        assert forall|a: int, j: int| 0 <= a < d.packets.len() && 0 <= j < d.packets[a].frames.len() && #[trigger] d.packets[a].frames[j]
            is HandshakeDone implies self.complete by {
            assert(o.packet_built(d.packets[a]));
        }
        assert forall|i: int| 0 <= i < d.packets.len() implies crypto_of((#[trigger] d.packets[i]).frames, d.packets[i].kind, self.tls_out@) by {
            assert(o.packet_built(d.packets[i]));
        }
    }

    /// Nor does a datagram built by an open connection carry a CONNECTION_CLOSE.
    pub(super) proof fn lemma_built_no_close(&self, o: Connection, d: SpecOutDatagram)
        requires
            self.built_ok(o, d.packets),
            o.phase_spec() is Open,
        ensures
            no_close(d),
    {
        assert forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() implies !(#[trigger] d.packets[i].frames[j]
            is ConnectionClose) by {
            assert(o.packet_built(d.packets[i]));
        }
    }

    pub(super) proof fn lemma_built_sent(&self, c: Connection, o: Connection, d: SpecOutDatagram)
        requires
            c.built_ok(o, d.packets),
            out_datagram_len(d) <= MAX_DATAGRAM,
            1 <= d.packets.len() <= 3,
            forall|j: PacketKind| #[trigger] self.sent(j) == c.sent(j),
            forall|j: PacketKind| #[trigger] self.recv(j) == c.recv(j),
            self.complete == c.complete,
            self.tls_out == c.tls_out,
            self.now == c.now,
            self.local_tp == c.local_tp,
            o.wf(),
            self.wf(),
            d.path == o.paths.active_spec(),
            self.paths_charged(c, d.path, out_datagram_len(d)),
            self.ids == c.ids,
            self.spin == c.spin,
            !self.closed_spec(),
        ensures
            transmit_ok(o, *self, d),
            same_dcid(d),
            self.path_rules(o, d),
    {
        self.lemma_built_rules(c, o, d);
        c.lemma_built_crypto(o, d);
        if o.phase_spec() is Open {
            c.lemma_built_no_close(o, d);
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
            assert(c.recv(k).heard() == o.recv(k).heard());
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
        assert forall|i: int| 0 <= i < d.packets.len() implies o.tx_keyed((#[trigger] d.packets[i]).kind) by {
            assert(o.packet_built(d.packets[i]));
        }
        assert forall|k: PacketKind| #[trigger] acks_told(o.recv(k), self.recv(k), k, d.packets) by {
            assert(self.recv(k) == c.recv(k));
            assert(acks_told(o.recv(k), c.recv(k), k, d.packets));
        }
        c.lemma_built_dcid(o, d);
    }

    /// P6: a built datagram's packets go to one Destination Connection ID. An early 1-RTT packet is alone.
    #[verifier::spinoff_prover]
    proof fn lemma_built_dcid(&self, o: Connection, d: SpecOutDatagram)
        requires
            self.built_ok(o, d.packets),
        ensures
            same_dcid(d),
    {
        assert forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets.len() implies #[trigger] d.packets[i].dcid
            == #[trigger] d.packets[j].dcid by {
            assert(o.packet_built(d.packets[i]));
            assert(o.packet_built(d.packets[j]));
            assert(d.packets[i].kind is OneRtt ==> o.complete || d.packets.len() == 1);
            assert(d.packets[j].kind is OneRtt ==> o.complete || d.packets.len() == 1);
        }
    }

    /// A datagram from the data or close builders holds no PATH frame.
    pub(super) proof fn lemma_built_plain(&self, o: Connection, s: Seq<SpecOutPacket>)
        requires
            self.built_ok(o, s),
        ensures
            forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s[i].frames.len() ==> !crate::api_spec::path_heard::path_frame(#[trigger] s[i].frames[j]),
    {
        assert forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s[i].frames.len() implies !crate::api_spec::path_heard::path_frame(#[trigger] s[i].frames[j]) by {
            assert(o.packet_built(s[i]));
        }
    }

    /// P12-P14 of a datagram from the data or close builders: on the active path, no PATH frame.
    pub(super) proof fn lemma_built_rules(&self, c: Connection, o: Connection, d: SpecOutDatagram)
        requires
            c.built_ok(o, d.packets),
            o.wf(),
            self.wf(),
            d.path == o.paths.active_spec(),
            self.paths_charged(c, d.path, out_datagram_len(d)),
            self.ids == c.ids,
            self.spin == c.spin,
            !self.closed_spec(),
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
            ) && d.packets[i].spin == spin_for(self.spin, d.packets[i].dcid) by {
                assert(o.packet_built(d.packets[i]));
                assert(self.paths.path(d.path).dcid == o.paths.path(d.path).dcid);
                self.lemma_held(d.path, d.packets[i].dcid);
            }
            assert forall|i: int| 0 <= i < d.packets.len() && !(#[trigger] d.packets[i].kind is OneRtt) implies d.packets[i].dcid
                == self.ids@.client_scid by {
                assert(o.packet_built(d.packets[i]));
            }
        }
    }

    /// §9.5 for a path holding `c`: the holders of a tied CID are joined (`wf_hist`), while anything may still be sent.
    pub(super) proof fn lemma_held(&self, q: PathId, c: Seq<u8>)
        requires
            self.wf(),
            !self.closed_spec(),
            self.paths.has(q),
            self.paths.path(q).dcid == Some(c),
        ensures
            self.dcid_held(q, c),
    {
        if crate::api_spec::cid_hist::cid_tied(self.peer_cids.received_cids(), c) {
            reveal(parts::wf_hist);
            assert(self.wf_hist());
            assert(crate::api_spec::cid_hist::cid_joined(self.paths, c));
            assert(crate::api_spec::cid_hist::cid_held(self.paths, q, c));
            assert forall|r: PathId| #[trigger] self.paths.has(r) && r != q && self.paths.path(r).dcid == Some(c) implies crate::api_spec::cid_hist::cid_same(
                self.paths,
                q,
                r,
            ) by {
                assert(crate::api_spec::cid_hist::cid_held(self.paths, r, c));
                crate::api_spec::cid_hist::lemma_joined_same(self.paths, c, q, r);
            }
        }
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

    /// While the connection is open, a path it has is in slack: its bytes were counted by this datagram, and nothing sent since.
    pub(super) open(super) spec fn fit(&self, q: PathId) -> bool {
        self.phase_spec() is Open && self.paths.has(q) ==> self.slack(q)
    }

    /// Between two passes over a datagram that came on `q` at `now` (`conn_step::mid_dgram`).
    pub open(super) spec fn mid(&self, q: PathId, now: u64) -> bool {
        &&& self.phase_spec() is Open
        &&& self.chal_used <= 2
        &&& now <= self.now
        &&& self.paths.has(q) ==> self.slack(q)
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

    /// `resp_ratio_ok` of the view.
    pub(super) proof fn lemma_resp_ratio(&self)
        requires
            self.wf(),
        ensures
            crate::api_spec::p6::resp_ratio_ok(self.view_spec()),
            crate::api_spec::conn_fed::trs_lawful(self.view_spec()),
    {
        self.lemma_trs_lawful();
        reveal(parts::wf_amp);
        reveal(crate::api_spec::p6::resp_ratio_ok);
        reveal(crate::api_spec::p6::resp_ok);
        assert(self.wf_amp());
    }

    /// `trs_lawful` of the view.
    pub(super) proof fn lemma_trs_lawful(&self)
        requires
            self.wf(),
        ensures
            crate::api_spec::conn_fed::trs_lawful(self.view_spec()),
    {
        reveal(crate::api_spec::conn_fed::trs_lawful);
        reveal(crate::api_spec::path_run::path_ran);
        assert(self.wf_amp());
        assert(self.paths.wf()) by {
            reveal(parts::wf_parts);
        }
        assert(self.view_spec().rs is Some) by {
            super::rec_view::lemma_conn_ld_ok(*self);
            reveal(crate::conn::conn_ld_ok);
        }
        self.paths.lemma_wf();
        crate::api_spec::conn_fed::lemma_lawful_none();
        assert forall|q: PathId| amp_ok(#[trigger] crate::api_spec::path_heard::tr(self.paths, q)) && crate::api_spec::path_run::run_may(
            crate::api_spec::path_heard::tr(self.paths, q),
        ) by {
            reveal(parts::wf_amp);
            if self.paths.ever(q) {
                assert(path_ok(self.paths.path(q)));
            }
        }
    }

    /// How many bytes path `q` may be sent.
    pub open(super) spec fn budget_at(&self, q: PathId) -> u64 {
        self.paths.budget_spec(q)
    }

    /// How many bytes were sent on path `q`.
    pub open(super) spec fn sent_at(&self, q: PathId) -> nat {
        crate::amp::sent_sum(self.paths.amp_trace(q))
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

    /// `challenges_recorded` over the log of challenges started.
    pub(super) proof fn lemma_chals_sent(&self, d: SpecOutDatagram)
        requires
            self.wf(),
            self.paths.has(d.path),
            self.challenges_recorded(d),
        ensures
            conn_chals_sent(self.view_spec(), Some(d)),
    {
        assert(self.paths.wf()) by { reveal(parts::wf_parts); }
        self.paths.lemma_wf();
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
    //# Due to network changes outside
    //# the control of its peer, an endpoint might receive packets from a new
    //# source address with the same Destination Connection ID field value, in
    //# which case it MAY continue to use the current connection ID with the
    //# new remote address while still sending from the same local address.
    /// Path `q` holds DCID `c`, and any other path holding `c` is one the peer's own reuse of our CIDs joins to `q` (`cid_same`), of a `c`
    /// the peer issued once and not the zero-length one (`cid_tied`), which goes to every address of the peer that chose it (§5.1.1).
    pub(super) open(super) spec fn dcid_held(&self, q: PathId, c: Seq<u8>) -> bool {
        &&& self.paths.has(q) && self.paths.path(q).dcid == Some(c)
        &&& crate::api_spec::cid_hist::cid_tied(self.peer_cids.received_cids(), c) ==> forall|r: PathId|
            #[trigger] self.paths.has(r) && r != q && self.paths.path(r).dcid == Some(c)
                ==> crate::api_spec::cid_hist::cid_same(self.paths, q, r)
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-7.2
    //# A server MUST set the Destination Connection ID it
    //# uses for sending packets based on the first received Initial packet.
    /// P14 (§9.5), per state, at this send: a 1-RTT packet of `d` goes under the DCID `d`'s path
    /// holds, shared only as the NAT-rebinding MAY allows, and its spin bit is the ID's on this connection (`spin_for`, §17.4).
    /// An Initial or Handshake packet goes to the Source Connection ID of the client's first Initial (§7.2).
    pub open(super) spec fn dcid_unshared(&self, d: SpecOutDatagram) -> bool {
        &&& forall|i: int|
            0 <= i < d.packets.len() && #[trigger] d.packets[i].kind is OneRtt ==> self.dcid_held(
                d.path,
                d.packets[i].dcid,
            ) && d.packets[i].spin == spin_for(self.spin, d.packets[i].dcid)
        &&& forall|i: int|
            0 <= i < d.packets.len() && !(#[trigger] d.packets[i].kind is OneRtt) ==> d.packets[i].dcid == self.ids@.client_scid
    }

    /// P12-P14 together, `o` the connection before the datagram and `self` after. Opaque so their
    /// quantifiers stay out of `data_datagram`, which only passes this on.
    #[verifier::opaque]
    pub(super) open(super) spec fn path_rules(&self, o: Connection, d: SpecOutDatagram) -> bool {
        &&& self.responses_echoed(o, d)
        &&& o.challenges_recorded(d)
        &&& path_expanded(d, o.budget_at(d.path), o.sent_at(d.path))
        &&& self.dcid_unshared(d)
    }

    /// `self` is `o` after a close of `n` bytes, sent as `o`'s closing state allowed: the first
    /// without a closing budget (the path's holds it), any later one charged to it.
    pub open(super) spec fn close_sent(&self, o: Connection, n: nat) -> bool {
        &&& n <= u64::MAX
        &&& o.lc.may_send_spec(n as u64)
        &&& self.lc.phase_spec() == o.lc.phase_spec()
        &&& self.closes() == o.closes() + 1
        &&& !self.lc.owed_spec()
        &&& o.lc.first_sent_spec() ==> self.lc.budget_trace() == o.lc.budget_trace().push(AmpEv::Sent(n))
    }
}

/// `r1` is `r0` with packet `n` of space `k` recorded, whose frames hold the pieces `m`: what `lemma_commit_ends` reads of
/// `rs_record_b`, closed to its caller (rlimit).
#[verifier::opaque]
spec fn rec_after(r0: RecSpaces, r1: RecSpaces, k: PacketKind, n: u64, m: Multiset<PieceKey>) -> bool {
    &&& r1.wf()
    &&& crate::api_spec::ld_run::ld_dry(r0.ld(), r1.ld())
    &&& forall|j: PacketKind| #[trigger] r1.store(j).next_pn_spec() == r0.store(j).next_pn_spec()
    &&& forall|j: PacketKind| #[trigger] r1.store(j).largest_acked_spec() == r0.store(j).largest_acked_spec()
    &&& forall|j: PacketKind| sp(j) != sp(k) ==> #[trigger] r1.store(j) == r0.store(j)
    &&& r1.store(k).ents() == r0.store(k).ents().push(r1.store(k).ents().last())
    &&& n <= r1.store(k).ents().last().0
    &&& r1.view().space_gen == r0.view().space_gen
    &&& r1.view().cc.dom() == r0.view().cc.dom()
    &&& r1.view().loss_time == r0.view().loss_time
    &&& r1.pieces(k) == msum(r0.pieces(k), m)
    &&& forall|j: PacketKind| sp(j) != sp(k) ==> #[trigger] r1.pieces(j) == r0.pieces(j)
    &&& crate::recovery::spaces::epochs_kept(r0.view(), r1.view())
}

/// `sp` numbers the spaces apart.
proof fn lemma_same_sp()
    ensures
        forall|j: PacketKind, k: PacketKind| #[trigger] sp(j) == #[trigger] sp(k) ==> j == k,
{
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
        numbered(old(rs).ld().steps, k),
        forall|i: int| 0 <= i < old(rs).store(k).ents().len() ==> (#[trigger] old(rs).store(k).ents()[i]).0 < p@.pn,
        old(rs).view().records_total < crate::api::recovery::MAX_RECORDS,
        old(rs).view().space_gen[crate::api::recovery::sp(k)] == 0,
        !pd && old(rs).view().probes_owed[crate::api::recovery::sp(k)] > 0 || out_packet_len(p@)
            <= crate::api::recovery::gate_room(old(rs).view(), q, pd || p@.frames.contains(SpecFrame::HandshakeDone)),
        pd || old(rs).view().probes_owed[crate::api::recovery::sp(k)] > 0 || !crate::api_spec::ld_run::probe_owed(old(rs).view()),
        old(bud).n() >= c_tx_com(),
    ensures
        sized() ==> final(bud).asked() <= old(bud).asked() + m_record(),
        final(rs).wf(),
        crate::api_spec::ld_run::ld_dry(old(rs).ld(), final(rs).ld()),
        forall|j: PacketKind| sp(j) != sp(k) ==> #[trigger] numbered(final(rs).ld().steps, j) == numbered(old(rs).ld().steps, j),
        crate::recovery::spaces::epochs_kept(old(rs).view(), final(rs).view()),
        t == clamped(now, old(rs).clock()),
        final(rs).clock() == t,
        final(rs).store(k).ents().last().1.time == t,
        crate::api::recovery::rec_step_sent(old(rs).view(), final(rs).view(), k, p@.pn, t, q, out_packet_len(p@) as u64, true,
            !pd && old(rs).view().probes_owed[crate::api::recovery::sp(k)] > 0),
        final(rs).store(k).ents().len() > 0,
        // COORD-CT121: the record pushed carries `p`'s number and length, and that it is ack-eliciting (RFC 9002 §5.1).
        final(rs).store(k).ents() == old(rs).store(k).ents().push(final(rs).store(k).ents().last()),
        final(rs).store(k).ents().last().0 == p@.pn,
        super::sizes::rec_of(final(rs).store(k).ents().last().1, p@),
        final(rs).store(k).ents().last().1.frames@ == crate::rec_frames::descs(p@.frames),
        final(rs).store(k).ents().last().1.pn == p@.pn,
        sents(final(rs).ld().steps) == sents(old(rs).ld().steps).push((k, crate::sent_store::rec_view(final(rs).store(k).ents().last().1))),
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
        rec_after(*old(rs), *final(rs), k, p@.pn, frame_pieces(p@.frames)),
        old(bud).n() - final(bud).n() <= c_tx_com(),
{
    proof {
        if sized() {
            lemma_sized();
        }
    }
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
    proof { Budget::ask(bud, measure()); }
    let size = packet_len(p);
    let c = rs.clock_val();
    let t = if now > c { now } else { c };
    let epoch = rs.epoch_core(q);
    let (owed, _) = rs.probe_state_core(k, 0, false);
    let frames = crate::rec_frames::record_frames_b(p.frames.as_slice(), Tracked(bud));
    proof {
        if sized() {
            let z = byteq::capvec::slot_bytes::<crate::sent::RecFrame>();
            assert(frames@.len() * z <= 16 * 32) by (nonlinear_arith)
                requires
                    frames@.len() <= 16,
                    z <= 32,
            ;
        }
    }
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
        crate::rec_frames::lemma_descs_done(p@.frames);
    }
    rs.on_sent_b(k, rec, !pd && owed, Tracked(bud));
    proof {
        rs.lemma_did_facts(r0, LdAct::Sent { k, r: crate::sent_store::rec_view(SentRecord { acked_before: r0.store(k).mark_next_spec(), ..rec }), probe: !pd && owed });
        assert(rs.store(k).ents().len() > 0);
        assert(sents(rs.ld().steps) =~= sents(r0.ld().steps).push((k, crate::sent_store::rec_view(rs.store(k).ents().last().1))));
        assert(rs.view().cc.dom() =~= r0.view().cc.dom());
        lemma_same_sp();
        assert(rec_after(r0, *rs, k, p@.pn, frame_pieces(p@.frames))) by { reveal(rec_after); }
    }
    t
}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
impl Connection {
    /// What `commit_record_b` leaves alone: it moves only `rs`, `pend` and `idle` (split from it for the rlimit).
    proof fn lemma_commit_kept(c0: Connection, c1: Connection)
        requires
            c1 == (Connection { rs: c1.rs, pend: c1.pend, idle: c1.idle, ..c0 }),
            crate::api_spec::ld_run::ld_dry(c0.rs.ld(), c1.rs.ld()),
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
        lemma_crypt_ran(c0.ctx_i, c0.ctx_h, c0.rs.ld(), c1.rs.ld());
    }

    /// What `commit_record_b` leaves: the invariant, and all but the record, the pieces and the idle timer.
    proof fn lemma_commit_ends(c0: Connection, c1: Connection, k: PacketKind, n: u64)
        requires
            c0.wf(),
            c0.tx_live(k),
            c1 == (Connection { rs: c1.rs, pend: c1.pend, idle: c1.idle, ..c0 }),
            c1.pend@ == pend_with(c0.pend@, k, Multiset::empty()),
            crate::conn::sizes::log_below(c0.out_log@, k, n),
            rec_after(c0.rs, c1.rs, k, n, pend_of(c0.pend@, k)),
            rec_left(c1.rs.view()) <= rec_left(c0.rs.view()),
        ensures
            c1.wf(),
            Connection::tx_frame(c0, c1),
            c1.sends_kept(c0),
            c1.seen_kept(c0),
            forall|j: PacketKind| #[trigger] c1.recv(j) == c0.recv(j),
            Connection::streams_cut(c0, c1),
            crypt(c0.ctx_i, c0.ctx_h, c0.rs.ld()) ==> crypt(c0.ctx_i, c0.ctx_h, c1.rs.ld()),
            Connection::pns_kept(c1, c0),
    {
        reveal(rec_after);
        lemma_crypt_ran(c0.ctx_i, c0.ctx_h, c0.rs.ld(), c1.rs.ld());
        Connection::lemma_commit_kept(c0, c1);
        assert(parts::sizes_ok(c0.out_log@, c0.rs)) by {
            reveal(parts::wf_pn);
            reveal(parts::wf_parts);
        }
        super::sizes::lemma_sizes_ok_rec(c0.out_log@, c0.rs, c1.rs, k, n);
        Connection::lemma_sent_conn(c0, c1, k);
    }

    /// What `commit_record_b` hands `rs_record_b` and `lemma_commit_ends` (split for the rlimit).
    proof fn lemma_record_ready(self, p: SpecOutPacket, q: PathId, pd: bool)
        requires
            self.wf(),
            self.unrec_fits(p, q, pd),
        ensures
            self.rs.wf(),
            self.rs.view().cc.contains_key(path_slot(q)),
            self.rs.view().probes_owed.len() == 3,
            elic(p),
            out_packet_sized(p),
            out_packet_len(p) <= MAX_DATAGRAM,
            p.frames.len() <= MAX_REC_FRAMES,
            p.pn + 1 == self.rs.store(p.kind).next_pn_spec(),
            numbered(self.rs.ld().steps, p.kind),
            forall|i: int| 0 <= i < self.rs.store(p.kind).ents().len() ==> (#[trigger] self.rs.store(p.kind).ents()[i]).0 < p.pn,
            self.rs.view().records_total < crate::api::recovery::MAX_RECORDS,
            self.rs.view().space_gen[crate::api::recovery::sp(p.kind)] == 0,
            !pd && self.rs.view().probes_owed[crate::api::recovery::sp(p.kind)] > 0 || out_packet_len(p)
                <= crate::api::recovery::gate_room(self.rs.view(), path_slot(q), pd || p.frames.contains(SpecFrame::HandshakeDone)),
            pd || self.rs.view().probes_owed[crate::api::recovery::sp(p.kind)] > 0 || !crate::api_spec::ld_run::probe_owed(self.rs.view()),
            self.tx_live(p.kind),
            crate::conn::sizes::log_below(self.out_log@, p.kind, p.pn),
            frame_pieces(p.frames) == pend_of(self.pend@, p.kind),
    {
        let k = p.kind;
        reveal(parts::wf_pn);
        reveal(parts::wf_parts);
        self.paths.lemma_wf();
        self.rs.lemma_wf();
        assert(self.paths.ids().contains(q));
        crate::api_spec::evict::lemma_slots(self.paths.ids());
        assert(self.rs.store(k).next_pn_spec() == self.sent(k).next_pn_spec()) by {
            reveal(Connection::sent);
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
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
            sized() ==> final(bud).asked() <= old(bud).asked() + m_record(),
            final(self).hs_done == old(self).hs_done,
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            // COORD-CT121: the record carries `p`'s length.
            rec_pushed(old(self).rs, final(self).rs, p@.kind, p@),
            final(self).rs.store(p@.kind).ents().last().1.path == path_slot(q),
            final(self).rs.store(p@.kind).ents().last().1.path_datagram == pd,
            final(self).rs.store(p@.kind).ents().last().1.time == clamped(now, old(self).rs.clock()),
            final(self).rs.clock() == clamped(now, old(self).rs.clock()),
            final(self).pend@ == pend_with(old(self).pend@, p@.kind, Multiset::empty()),
            final(self).sends_kept(*old(self)),
            final(self).peer_cids == old(self).peer_cids,
            final(self).dues() == old(self).dues(),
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
            final(self).ctx_h == old(self).ctx_h,
    {
        let ghost c0 = *self;
        let k = p.kind;
        let ghost r0 = self.rs;
        proof { self.lemma_record_ready(p@, q, pd); }
        let t = rs_record_b(&mut self.rs, k, p, now, slot_of(q), pd, Tracked(bud));
        proof {
            lemma_min_packet(p@);
            lemma_rec_left_sent(r0.view(), self.rs.view(), k, p@.pn, t, path_slot(q), out_packet_len(p@) as u64,
                !pd && r0.view().probes_owed[crate::api::recovery::sp(k)] > 0);
        }
        self.pend = Ghost(pend_with(self.pend@, k, Multiset::empty()));
        self.idle.on_eliciting_sent(now);
        proof {
            Connection::lemma_commit_ends(c0, *self, k, p@.pn);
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
            old(self).tx_live(k),
            p@.kind == k,
            p@.pn == old(self).sent(k).next_pn_spec(),
            p@.pn < pn_end(k),
            p@.frames.len() >= 1,
            ack_ok(p@.frames, old(self).recv(k)),
            ack_only ==> old(self).recv(k).ack_only_allowed_spec() && p@.frames[0] is Ack,
            !ack_only ==> !only_acks(p@),
        ensures
            final(self).peer_cids == old(self).peer_cids,
            final(self).dues() == old(self).dues(),
            final(self).hs_done == old(self).hs_done,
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
            forall|j: PacketKind| #[trigger] acks_told(old(self).recv(j), final(self).recv(j), j, seq![p@]),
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
                lemma_ack_reports(p@.frames[0]->Ack_0, s0.recv(k));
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
                assert(s1.recv(j) == s0.recv(j));
                lemma_told_one(s0.recv(j), self.recv(j), j, p@);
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
        &&& if eliciting { o.room_after_for(k, n, p.frames.contains(SpecFrame::HandshakeDone)) } else { lone_ack(p) }
        &&& !eliciting ==> c.acks_due() < o.acks_due()
        &&& polled_in_packet(c.polled@, p)
        &&& k is Initial && eliciting ==> can_pad
        &&& k is Initial && eliciting ==> length_field(p) >= 64
        &&& eliciting == exists|i: int|
            0 <= i < p.frames.len() && ack_eliciting(spec_frame_type(#[trigger] p.frames[i]))
        &&& c.sent(k).next_pn_spec() == p.pn + 1
        &&& c.paths == o.paths
        &&& c.ids == o.ids
        &&& c.spin == o.spin
        &&& c.issued_g == o.issued_g
        &&& c.lc == o.lc
        &&& c.now == o.now
        &&& c.local_tp == o.local_tp
        &&& told_same(c.peer_cids, o.peer_cids)
        &&& c.complete == o.complete
        &&& c.live_i == o.live_i
        &&& c.live_h == o.live_h
        &&& c.tx_open() == o.tx_open()
        &&& c.written_same(o)
        &&& c.tls_out == o.tls_out
        &&& c.issued_g == o.issued_g
        &&& forall|j: PacketKind| j != k ==> #[trigger] c.sent(j).next_pn_spec()
            == o.sent(j).next_pn_spec()
        &&& forall|j: PacketKind| #[trigger] c.sent(j).largest_acked_spec()
            == o.sent(j).largest_acked_spec()
        &&& forall|j: PacketKind| #[trigger] c.recv(j).heard() == o.recv(j).heard()
        &&& forall|j: PacketKind| #[trigger] acks_told(o.recv(j), c.recv(j), j, seq![p])
    }

    /// `build_space_packet_b`'s outcome from its two steps', the frames collected (`o` to `m`) and the packet number
    /// committed (`m` to `c`) (split for the rlimit).
    proof fn lemma_space_added(o: Connection, m: Connection, c: Connection, k: PacketKind, room: nat, can_pad: bool, n: nat,
        p: SpecOutPacket, eliciting: bool)
        requires
            Connection::tx_frame(o, m),
            m.tx_kept(o),
            m.rs == o.rs,
            m.paths == o.paths,
            o.packet_ok(p, k, room),
            eliciting == exists|i: int| 0 <= i < p.frames.len() && ack_eliciting(spec_frame_type(#[trigger] p.frames[i])),
            if eliciting { o.room_after_for(k, n, p.frames.contains(SpecFrame::HandshakeDone)) } else { lone_ack(p) },
            p.frames.len() <= crate::sent::MAX_REC_FRAMES,
            polled_in_packet(m.polled@, p),
            k is Initial && eliciting ==> can_pad && length_field(p) >= 64,
            pend_of(m.pend@, k) == frame_pieces(p.frames),
            pend_kept_but(o.pend@, m.pend@, k),
            Connection::tx_frame(m, c),
            c.pend == m.pend,
            rs_pn(m.rs, c.rs, k),
            c.sent_kept(m, k),
            c.sent(k).next_pn_spec() == p.pn + 1,
            c.seen_kept(m),
            !eliciting ==> c.acks_due() < m.acks_due(),
            forall|j: PacketKind| #[trigger] acks_told(m.recv(j), c.recv(j), j, seq![p]),
        ensures
            Connection::packet_added(o, c, k, room, can_pad, n, p, eliciting),
    {
        reveal(Connection::tx_frame);
        reveal(Connection::packet_added);
        c.lemma_sent_kept(m, k);
        assert(c.seen_kept(o));
        c.lemma_seen_kept(o);
        Connection::lemma_pns_sent(m, o);
        m.lemma_tx_kept(o);
        assert forall|j: PacketKind| #[trigger] acks_told(o.recv(j), c.recv(j), j, seq![p]) by {
            assert(m.recv(j) == o.recv(j));
        }
        assert forall|j: PacketKind| #[trigger] m.sent(j) == o.sent(j) by {
            match j {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    /// Ruling P6F3-R1: a 2-byte Length on an eliciting Initial `p`, so `pad_first` can fill any gap to 1200 exactly (split
    /// from `build_space_packet_b` for the rlimit).
    fn pad_initial(p: &mut OutPacket, k: PacketKind, eliciting: bool, Ghost(s0): Ghost<Connection>, Ghost(room): Ghost<nat>, Tracked(bud): Tracked<&mut Budget>)
        requires
            s0.packet_ok(old(p)@, k, room),
            k is Initial && eliciting ==> room + s0.header_bytes_spec(k) + 1 + AEAD_TAG_LEN + 3 >= 114,
        ensures
            final(bud).asked() <= old(bud).asked() + measure(),
            final(bud).n() == old(bud).n(),
            s0.packet_ok(final(p)@, k, room),
            !(k is Initial && eliciting) ==> final(p)@ == old(p)@,
            k is Initial && eliciting ==> length_field(final(p)@) >= 64,
            final(p)@.frames == old(p)@.frames && final(p)@.pn == old(p)@.pn && final(p)@.pn_len == old(p)@.pn_len && final(p)@.kind == old(p)@.kind,
    {
        if matches!(k, PacketKind::Initial) && eliciting {
            proof { Budget::ask(bud, measure()); }
            add_len_padding(p);
            proof { assert(out_packet_wf(p@, s0.sent(k).largest_acked_spec())); }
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
            now == old(self).now,
            // The datagram so far holds nothing of space `k` and `n` ack-eliciting packets, not recorded yet.
            pend_of(old(self).pend@, k) == Multiset::<PieceKey>::empty(),
            n <= 3,
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(self).tx_live(k),
            old(self).polled@.len() == 0,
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
            sized() ==> final(bud).asked() <= old(bud).asked() + m_frames(k) + 0x2A00,
            r matches Some((p, _, _)) ==> p@.kind == k,
            Connection::tx_frame(*old(self), *final(self)),
            final(self).wf(),
            final(self).out_log() == old(self).out_log(),
            final(self).paths == old(self).paths,
            r is None ==> final(self).pend@ == old(self).pend@ && final(self).rs == old(self).rs,
            r is None ==> final(self).polled@.len() == 0,
            r is None && final(self).phase_spec() is Open ==> final(self).tx_kept(*old(self)),
            !(final(self).phase_spec() is Open) ==> final(self).phase_spec() is Closed && r is None && old(self).no_pn(k),
            r is None ==> final(self).now == old(self).now,
            final(self).tx_timers(*old(self), now),
            !(k is OneRtt) ==> final(self).polled == old(self).polled,
            ids_added(k, old(self).local_cids.sent_spec(), match r { Some((p, _, _)) => Some(p@), None => None }, final(self).local_cids.sent_spec()),
            final(self).phase_spec() is Open ==> dues_out(old(self).dues(), Seq::empty(), final(self).dues(), match r {
                Some((p, _, _)) => p@.frames,
                None => Seq::empty(),
            }),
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
            final(self).phase_spec() is Open && old(self).live(k) && old(self).probe_owed_spec(k) && old(self).rs_view()->0.records_total
                + n < crate::api::recovery::MAX_RECORDS && room >= 1 && (k is Initial ==> can_pad) ==> r is Some,
            // ruling POLLC-R1: a 1-RTT packet with room for the ACK, a PING and `POLL_MIN` bytes is built unless the
            // streams owe nothing.
            final(self).phase_spec() is Open && k is OneRtt && old(self).room_after(k, n as nat) && room >= FULL_ACK_LEN + 1
                + crate::streams::POLL_MIN && r is None ==> final(self).owed_clear(),
            // The same of CRYPTO bytes, below 1-RTT (`crypto_out`).
            final(self).phase_spec() is Open && r is None ==> final(self).ctxs_same(*old(self)),
            final(self).phase_spec() is Open && !(k is OneRtt) && old(self).room_after(k, n as nat) && (k is Initial ==> can_pad)
                && room >= FULL_ACK_LEN + 1 + crate::streams::POLL_MIN && r is None ==> !final(self).crypto_due(k),
            r matches Some((p, eliciting, _)) ==> Connection::packet_added(*old(self), *final(self), k, room as nat, can_pad, n as nat, p@, eliciting),
            old(bud).n() - final(bud).n() <= c_tx_col(k),
            Connection::streams_tx(*old(self), *final(self)),
    {
        proof { reveal(ids_added); }
        let ghost s0 = *self;
        let (mut p, eliciting, ack_only) = match self.collect_frames_b(k, room, can_pad, n, now, Tracked(bud)) {
            Some(x) => x,
            None => {
                proof {
                    if self.phase_spec() is Open {
                        self.lemma_tx_kept_timers(s0, now);
                    } else {
                        assert(self.rx_log == s0.rx_log) by { reveal(Connection::tx_frame); }
                        self.lemma_tx_closed(s0, now);
                    }
                }
                return None;
            },
        };
        Connection::pad_initial(&mut p, k, eliciting, Ghost(s0), Ghost(room as nat), Tracked(bud));
        proof {
            self.lemma_tx_kept_timers(s0, now);
            assert(self.recv(k) == s0.recv(k));
            Connection::lemma_pns_sent(*self, s0);
            assert(self.sent(k) == s0.sent(k));
        }
        let ghost s1 = *self;
        let ghost c1 = *self;
        assert(min_pn_len(s0.sent(k).next_pn_spec(), s0.sent(k).largest_acked_spec(), p@.pn_len as nat));
        proof {
            if eliciting {
                let i = choose|i: int| 0 <= i < p@.frames.len() && ack_eliciting(spec_frame_type(#[trigger] p@.frames[i]));
                assert(!(p@.frames[i] is Ack) && !(p@.frames[i] is Padding));
            }
        }
        self.commit_space_packet_b(k, &p, ack_only, Ghost(now));
        proof {
            assert(self.rx_log == c1.rx_log && self.now == c1.now && self.tls_out == c1.tls_out && self.events == c1.events
                && self.peer_tp == c1.peer_tp && self.local_tp == c1.local_tp) by { reveal(Connection::tx_frame); }
            assert(Connection::shut_on(c1, *self)) by { reveal(Connection::tx_frame); }
            Connection::lemma_stx_cut(c1, *self);
            Connection::lemma_tx_frame_trans(s0, s1, *self);
            Connection::lemma_stx_trans(s0, c1, *self);
            self.lemma_tx_trans(s1, s0, now);
            Connection::lemma_space_added(s0, s1, *self, k, room as nat, can_pad, n as nat, p@, eliciting);
        }
        Some((p, eliciting, ack_only))
    }
}

} // verus!
