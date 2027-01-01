//! The TLS boundary.

use super::*;
#[cfg(verus_keep_ghost)]
use super::mem::td_units_max;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::conn::frame_crypto_drop;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_step::{frame_backlog_step, frame_crypto_read, frame_crypto_write, frame_discard_closed, frame_on_handshake_complete, frame_on_peer_params, frame_on_tls_alert};

verus! {

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed, crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

impl Connection {

    /// What `CryptoStream::read` on level `level` needs, from `crx_ok`.
    pub(super) proof fn lemma_read_pre(a: Connection, level: PacketKind, max: u64)
        requires
            a.wf(),
        ensures
            a.crx_spec(level).wf(),
            crypto_take(a.crx_spec(level), max) == crypto_read_len(a, level, max),
            match level {
                PacketKind::Initial => a.crx_i.wf(),
                PacketKind::Handshake => a.crx_h.wf(),
                PacketKind::OneRtt => a.crx_1.wf(),
            },
    {
        reveal(parts::wf_parts);
        reveal(crate::crx::crx_ok);
    }

    /// `lemma_read_done`'s invariant (split from it for the rlimit).
    #[verifier::spinoff_prover]
    proof fn lemma_read_done_wf(a: Connection, b: Connection, level: PacketKind, max: u64, n: nat)
        requires
            a.wf(),
            a.phase_spec() is Open,
            b == (match level {
                PacketKind::Initial => Connection { crx_i: b.crx_i, ..a },
                PacketKind::Handshake => Connection { crx_h: b.crx_h, ..a },
                PacketKind::OneRtt => Connection { crx_1: b.crx_1, ..a },
            }),
            b.crx_spec(level).wf(),
            n == crypto_take(a.crx_spec(level), max),
            forall|p: nat| a.crx_spec(level).base_spec() <= p < a.crx_spec(level).base_spec() + n ==> #[trigger] a.crx_spec(level).received(p),
            b.crx_spec(level).base_spec() == a.crx_spec(level).base_spec() + n,
            b.crx_spec(level).end_spec() == a.crx_spec(level).end_spec(),
            b.crx_spec(level).inserted_frames() == a.crx_spec(level).inserted_frames(),
            b.crx_spec(level).history() == a.crx_spec(level).history(),
            b.crx_spec(level).arrived() == a.crx_spec(level).arrived(),
            forall|p: nat| #[trigger] b.crx_spec(level).received(p) == a.crx_spec(level).received(p),
            b.crx_spec(level).held_spec() + n == a.crx_spec(level).held_spec(),
            b.crx_spec(level).td_nodes() == a.crx_spec(level).td_nodes(),
            b.crx_spec(level).load() + n == a.crx_spec(level).load(),
        ensures
            b.wf(),
    {
        hide(crate::reassembly::rfc_contiguous);
        reveal(parts::wf_parts);
        reveal(crate::crx::crx_ok);
        a.crx_spec(level).lemma_wf();
        if a.live(level) || level is OneRtt {
            assert(a.crx_spec(level).reads_got());
            CryptoStream::lemma_reads_step(a.crx_spec(level), b.crx_spec(level), n);
        }
    }

    /// `crypto_read`'s connection-level facts from `CryptoStream::read`'s on level `level` (split from it for the
    /// rlimit): `b` is `a` with that stream read `n` bytes further.
    #[verifier::spinoff_prover]
    pub(super) proof fn lemma_read_done(a: Connection, b: Connection, level: PacketKind, max: u64, n: nat)
        requires
            a.wf(),
            a.phase_spec() is Open,
            b == (match level {
                PacketKind::Initial => Connection { crx_i: b.crx_i, ..a },
                PacketKind::Handshake => Connection { crx_h: b.crx_h, ..a },
                PacketKind::OneRtt => Connection { crx_1: b.crx_1, ..a },
            }),
            b.crx_spec(level).wf(),
            n == crypto_take(a.crx_spec(level), max),
            forall|p: nat| a.crx_spec(level).base_spec() <= p < a.crx_spec(level).base_spec() + n ==> #[trigger] a.crx_spec(level).received(p),
            b.crx_spec(level).base_spec() == a.crx_spec(level).base_spec() + n,
            b.crx_spec(level).end_spec() == a.crx_spec(level).end_spec(),
            b.crx_spec(level).inserted_frames() == a.crx_spec(level).inserted_frames(),
            b.crx_spec(level).history() == a.crx_spec(level).history(),
            b.crx_spec(level).arrived() == a.crx_spec(level).arrived(),
            forall|p: nat| #[trigger] b.crx_spec(level).received(p) == a.crx_spec(level).received(p),
            b.crx_spec(level).held_spec() + n == a.crx_spec(level).held_spec(),
            b.crx_spec(level).td_nodes() == a.crx_spec(level).td_nodes(),
            b.crx_spec(level).load() + n == a.crx_spec(level).load(),
        ensures
            b.wf(),
            n == crypto_read_len(a, level, max),
            n <= a.crypto_end_spec(level) - a.crypto_base_spec(level),
            b.crypto_base_spec(level) == a.crypto_base_spec(level) + n,
            max >= a.crypto_contiguous_spec(level) - a.crypto_base_spec(level) ==> b.crypto_base_spec(level)
                == a.crypto_contiguous_spec(level) && crypto_drained(b, level),
            b.crypto_kept_but(a, Some(level)),
            drained_kept(b, a),
            b.crypto_held(level) + n == a.crypto_held(level),
            b.crypto_backlog() + n == a.crypto_backlog(),
            b.pend == a.pend,
    {
        hide(crate::reassembly::rfc_contiguous);
        Connection::lemma_read_done_wf(a, b, level, max, n);
        reveal(parts::wf_parts);
        reveal(crate::crx::crx_ok);
        a.crx_spec(level).lemma_wf();
        lemma_backlog3(a.crx_i, a.crx_h, a.crx_1);
        lemma_backlog3(b.crx_i, b.crx_h, b.crx_1);
    }

    /// `lemma_read_done` and `read_same`, apart for the rlimit (`lemma_read_done`'s reveals stay out of the latter).
    pub(super) proof fn lemma_read_done_same(a: Connection, b: Connection, level: PacketKind, max: u64, n: nat, out: Seq<u8>)
        requires
            out.len() == n,
            out == crate::reassembly::rfc_prefix(
                crate::reassembly::rfc_received(a.crx_spec(level).history()),
                a.crx_spec(level).base_spec() + n,
            ).subrange(a.crx_spec(level).base_spec() as int, (a.crx_spec(level).base_spec() + n) as int),
            a.wf(),
            a.phase_spec() is Open,
            b == (match level {
                PacketKind::Initial => Connection { crx_i: b.crx_i, ..a },
                PacketKind::Handshake => Connection { crx_h: b.crx_h, ..a },
                PacketKind::OneRtt => Connection { crx_1: b.crx_1, ..a },
            }),
            b.crx_spec(level).wf(),
            n == crypto_take(a.crx_spec(level), max),
            forall|p: nat| a.crx_spec(level).base_spec() <= p < a.crx_spec(level).base_spec() + n ==> #[trigger] a.crx_spec(level).received(p),
            b.crx_spec(level).base_spec() == a.crx_spec(level).base_spec() + n,
            b.crx_spec(level).end_spec() == a.crx_spec(level).end_spec(),
            b.crx_spec(level).inserted_frames() == a.crx_spec(level).inserted_frames(),
            b.crx_spec(level).history() == a.crx_spec(level).history(),
            b.crx_spec(level).arrived() == a.crx_spec(level).arrived(),
            forall|p: nat| #[trigger] b.crx_spec(level).received(p) == a.crx_spec(level).received(p),
            b.crx_spec(level).held_spec() + n == a.crx_spec(level).held_spec(),
            b.crx_spec(level).td_nodes() == a.crx_spec(level).td_nodes(),
            b.crx_spec(level).load() + n == a.crx_spec(level).load(),
        ensures
            b.wf(),
            n == crypto_read_len(a, level, max),
            n <= a.crypto_end_spec(level) - a.crypto_base_spec(level),
            b.crypto_base_spec(level) == a.crypto_base_spec(level) + n,
            max >= a.crypto_contiguous_spec(level) - a.crypto_base_spec(level) ==> b.crypto_base_spec(level)
                == a.crypto_contiguous_spec(level) && crypto_drained(b, level),
            b.crypto_kept_but(a, Some(level)),
            drained_kept(b, a),
            b.crypto_held(level) + n == a.crypto_held(level),
            b.crypto_backlog() + n == a.crypto_backlog(),
            b.pend == a.pend,
            b.read_same(a),
            out == crypto_read_bytes(a, level, out.len()),
    {
        Connection::lemma_read_done(a, b, level, max, n);
        Connection::lemma_read_same_one(a, b, level);
    }

    /// A read at `level` changes only that level's stream, and not its received positions: `read_same`.
    pub(super) proof fn lemma_read_same_one(a: Connection, b: Connection, level: PacketKind)
        requires
            b == (match level {
                PacketKind::Initial => Connection { crx_i: b.crx_i, ..a },
                PacketKind::Handshake => Connection { crx_h: b.crx_h, ..a },
                PacketKind::OneRtt => Connection { crx_1: b.crx_1, ..a },
            }),
            forall|p: nat| #[trigger] b.crx_spec(level).received(p) == a.crx_spec(level).received(p),
        ensures
            b.read_same(a),
    {
        reveal(Connection::read_same);
        assert forall|k: PacketKind, p: nat| #[trigger] b.crypto_received(k, p) == a.crypto_received(k, p) by {
            if k == level {
                assert(b.crx_spec(level).received(p) == a.crx_spec(level).received(p));
            }
        }
    }

    /// The unread in-order CRYPTO bytes of `level`.
    pub fn crypto_unread(&self, level: PacketKind) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == self.crypto_contiguous_spec(level) - self.crypto_base_spec(level),
    {
        proof { reveal(parts::wf_parts); }
        proof {
            reveal(crate::crx::crx_ok);
        }
        match level {
            PacketKind::Initial => self.crx_i.unread(),
            PacketKind::Handshake => self.crx_h.unread(),
            PacketKind::OneRtt => self.crx_1.unread(),
        }
    }

    /// Some teardown slot holds something (`td_pending`). O(1).
    pub fn teardown_pending(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.td_pending(),
    {
        proof { reveal(parts::wf_parts); }
        self.crx_i.has_td() || self.crx_h.has_td() || self.crx_1.has_td() || self.ctx_i.has_td() || self.ctx_h.has_td()
            || self.dead.is_some()
    }

    /// `deliver_streams` changes only the streams and the events: every CRYPTO, phase and level fact holds.
    pub(super) proof fn lemma_pump_frame(c0: Connection, c1: Connection)
        requires
            c1 == (Connection { streams: c1.streams, events: c1.events, ..c0 }),
        ensures
            c1.crypto_kept(c0),
            drained_kept(c1, c0),
            c1.crypto_backlog() == c0.crypto_backlog(),
            c1.crypto_td_total() == c0.crypto_td_total(),
            c1.out_log() == c0.out_log(),
            c1.phase_spec() == c0.phase_spec(),
            c1.close_spec() == c0.close_spec() && c1.closes() == c0.closes(),
            forall|k: PacketKind| #[trigger] c1.crypto_end_spec(k) == c0.crypto_end_spec(k),
            forall|k: PacketKind| #[trigger] c1.crypto_held(k) == c0.crypto_held(k),
            forall|k: PacketKind| #[trigger] c1.crypto_contiguous_spec(k) == c0.crypto_contiguous_spec(k),
            forall|k: PacketKind| #[trigger] c1.crypto_base_spec(k) == c0.crypto_base_spec(k),
            forall|k: PacketKind, p: nat| #[trigger] c1.crypto_received(k, p) == c0.crypto_received(k, p),
            forall|k: PacketKind| #[trigger] c1.live(k) == c0.live(k),
            c1.peer_tp_known_spec() == c0.peer_tp_known_spec(),
    {
        Connection::lemma_crypto_kept_refl(c0);
    }

    /// The recovery pump's step (`pump_rec_b`) changes the streams, the CRYPTO send contexts, `hs_done`, the
    /// connection-ID tables and `rs`: every CRYPTO receive, phase and level fact holds.
    pub(super) proof fn lemma_rec_pump_frame(c0: Connection, c1: Connection)
        requires
            c1 == (Connection {
                streams: c1.streams,
                ctx_i: c1.ctx_i,
                ctx_h: c1.ctx_h,
                hs_done: c1.hs_done,
                peer_cids: c1.peer_cids,
                local_cids: c1.local_cids,
                rs: c1.rs,
                ..c0
            }),
            c1.written_same(c0),
        ensures
            c1.crypto_kept(c0),
            drained_kept(c1, c0),
            c1.crypto_backlog() == c0.crypto_backlog(),
            c1.crypto_td_total() == c0.crypto_td_total(),
            c1.out_log() == c0.out_log(),
            c1.phase_spec() == c0.phase_spec(),
            c1.close_spec() == c0.close_spec() && c1.closes() == c0.closes(),
            forall|k: PacketKind| #[trigger] c1.crypto_end_spec(k) == c0.crypto_end_spec(k),
            forall|k: PacketKind| #[trigger] c1.crypto_held(k) == c0.crypto_held(k),
            forall|k: PacketKind| #[trigger] c1.crypto_contiguous_spec(k) == c0.crypto_contiguous_spec(k),
            forall|k: PacketKind| #[trigger] c1.crypto_base_spec(k) == c0.crypto_base_spec(k),
            forall|k: PacketKind, p: nat| #[trigger] c1.crypto_received(k, p) == c0.crypto_received(k, p),
            forall|k: PacketKind| #[trigger] c1.live(k) == c0.live(k),
            c1.peer_tp_known_spec() == c0.peer_tp_known_spec(),
    {
        Connection::lemma_crypto_kept_refl(c0);
    }

    /// `c_bstep()`: the streams' delivery and teardown, then the recovery pump's step.
    pub(super) proof fn lemma_bstep_split()
        ensures
            c_bstep() == B_PUMP + c_dsome() + c_pump_rec() + crate::api::cost::x_rec(0),
    {
    }

    /// `free_send_td`'s frame: only the send contexts' slots and the dead streams changed, each still well formed;
    /// the flights and everything else as before keep `wf` and `settled`.
    pub(super) proof fn lemma_ctx_frame(c0: Connection, c1: Connection)
        requires
            c0.wf(),
            c0.settled(),
            c1.ctx_i.state() == c0.ctx_i.state() && c1.ctx_i.ranges_held() == c0.ctx_i.ranges_held(),
            c1.ctx_h.state() == c0.ctx_h.state() && c1.ctx_h.ranges_held() == c0.ctx_h.ranges_held(),
            c1 == (Connection { ctx_i: c1.ctx_i, ctx_h: c1.ctx_h, dead: c1.dead, ..c0 }),
            c1.ctx_i.wf(),
            c1.ctx_h.wf(),
            c1.ctx_i.flight_spec() == c0.ctx_i.flight_spec(),
            c1.ctx_h.flight_spec() == c0.ctx_h.flight_spec(),
            c1.ctx_h.sent_end_spec() == c0.ctx_h.sent_end_spec(),
            c1.ctx_i.cap_spec() == c0.ctx_i.cap_spec(),
            c1.ctx_h.cap_spec() == c0.ctx_h.cap_spec(),
            c1.ctx_i.all_written() == c0.ctx_i.all_written(),
            c1.ctx_h.all_written() == c0.ctx_h.all_written(),
            c1.ctx_i.reset_spec() == c0.ctx_i.reset_spec() && c1.ctx_i.fin_written_spec() == c0.ctx_i.fin_written_spec(),
            c1.ctx_h.reset_spec() == c0.ctx_h.reset_spec() && c1.ctx_h.fin_written_spec() == c0.ctx_h.fin_written_spec(),
            c1.ctx_i.flush_point() == c0.ctx_i.flush_point() && c1.ctx_i.max_spec() == c0.ctx_i.max_spec(),
            c1.ctx_h.flush_point() == c0.ctx_h.flush_point() && c1.ctx_h.max_spec() == c0.ctx_h.max_spec(),
            c1.dead matches Some(d) ==> d.wf(),
            c1.dead is Some ==> c0.dead is Some,
            Connection::dead_kept(c0, c1),
        ensures
            c1.wf(),
            c1.settled(),
    {
        reveal(parts::wf_ev); reveal(parts::wf_pieces); reveal(parts::wf_streams); reveal(parts::wf_parts);
        lemma_ctx_both(c0);
        lemma_ctx_both(c1);
        assert(c0.wf_pieces());
        assert(c1.wf_pieces());
    }

    /// The measure across `free_send_td`'s frame: the parts that changed, the rest as before.
    pub(super) proof fn lemma_ctx_measure(c0: Connection, c1: Connection)
        requires
            c1 == (Connection { ctx_i: c1.ctx_i, ctx_h: c1.ctx_h, dead: c1.dead, ..c0 }),
        ensures
            c1.rx_measure() + c0.ctx_weight() + c0.dead_measure() == c0.rx_measure() + c1.ctx_weight() + c1.dead_measure(),
            c1.td_pending() == (c1.crypto_td_total() > 0 || c1.ctx_i.td_nodes() > 0 || c1.ctx_h.td_nodes() > 0
                || c1.dead is Some),
            c1.crypto_td_total() == c0.crypto_td_total(),
    {
    }

    /// `free_send_td` changes only the send side's teardown: every CRYPTO receive, phase and level fact holds.
    pub(super) proof fn lemma_td_frame(c0: Connection, c1: Connection)
        requires
            c1 == (Connection { ctx_i: c1.ctx_i, ctx_h: c1.ctx_h, dead: c1.dead, ..c0 }),
            c1.written_same(c0),
        ensures
            c1.crypto_kept(c0),
            drained_kept(c1, c0),
            c1.crypto_backlog() == c0.crypto_backlog(),
            c1.crypto_td_total() == c0.crypto_td_total(),
            c1.out_log() == c0.out_log(),
            c1.phase_spec() == c0.phase_spec(),
            c1.close_spec() == c0.close_spec() && c1.closes() == c0.closes(),
            forall|k: PacketKind| #[trigger] c1.crypto_end_spec(k) == c0.crypto_end_spec(k),
            forall|k: PacketKind| #[trigger] c1.crypto_held(k) == c0.crypto_held(k),
            forall|k: PacketKind| #[trigger] c1.crypto_contiguous_spec(k) == c0.crypto_contiguous_spec(k),
            forall|k: PacketKind| #[trigger] c1.crypto_base_spec(k) == c0.crypto_base_spec(k),
            forall|k: PacketKind, p: nat| #[trigger] c1.crypto_received(k, p) == c0.crypto_received(k, p),
            forall|k: PacketKind| #[trigger] c1.live(k) == c0.live(k),
            c1.peer_tp_known_spec() == c0.peer_tp_known_spec(),
    {
        Connection::lemma_crypto_kept_refl(c0);
    }

    /// Level `k`'s CRYPTO context is flushed: every byte written may go as a short piece (D10 (c)).
    pub open(super) spec fn crypto_flushed(&self, k: PacketKind) -> bool {
        match k {
            PacketKind::Initial => self.ctx_i.flush_point() == self.ctx_i.all_written().len(),
            PacketKind::Handshake => self.ctx_h.flush_point() == self.ctx_h.all_written().len(),
            PacketKind::OneRtt => true,
        }
    }

    /// TLS delivered the client's transport parameters.
    pub fn on_peer_params(&mut self, tp: &TransportParams, now: u64)
        requires
            old(self).wf(),
            old(self).settled(),
            peer_tp_wf(tp@),
        ensures
            Connection::on_peer_params_ensures(*old(self), *final(self), tp, None, now),
    {
        self.on_peer_params_first(tp, None, now);
    }

    /// ... and `first` is an error the caller found earlier in the same flight (RFC 9001 §4.1.3's unread bytes): it is the one sent, and the
    /// parameters are kept all the same, for the closing period's PTO.
    pub fn on_peer_params_first(&mut self, tp: &TransportParams, first: Option<u64>, now: u64)
        requires
            first matches Some(c) ==> c <= VARINT_MAX,
            old(self).wf(),
            old(self).settled(),
            peer_tp_wf(tp@),
        ensures
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            conn_rec_same(old(self).view_spec(), final(self).view_spec()),
            conn_rx_ended(old(self).view_spec(), final(self).view_spec()),
            conn_owed_kept(old(self).view_spec(), final(self).view_spec()),
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_on_peer_params(old(self).view_spec(), final(self).view_spec()),
            Self::on_peer_params_ensures(*old(self), *final(self), tp, first, now),
            // QS-4b (G1): the streams start fresh, close, or stay (`conn_peer_step`), with no event.
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            conn_hist_step(old(self).view_spec(), final(self).view_spec(), ISet::empty(), None),
            conn_turn(old(self).view_spec(), final(self).view_spec()),
            conn_judges_kept(old(self).view_spec(), final(self).view_spec()),
            peer_tp_stands(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            self.on_peer_params_body(tp, first, now);
            proof {
                Connection::lemma_conn_opened(o, *self);
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); Connection::lemma_retired_same(o_rk, *self); Connection::lemma_rx_ended_kept(o_rk, *self); }
        r_rk
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
    //# An endpoint MUST treat the following as a connection error of type
    //# TRANSPORT_PARAMETER_ERROR or PROTOCOL_VIOLATION:
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
    //# a mismatch between values received from a peer in these transport
    //# parameters and the value sent in the corresponding Destination or
    //# Source Connection ID fields of Initial packets.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
    //# An endpoint MUST treat the absence of the
    //# initial_source_connection_id transport parameter from either endpoint
    //# or the absence of the original_destination_connection_id transport
    //# parameter from the server as a connection error of type
    //# TRANSPORT_PARAMETER_ERROR.
    #[verifier::spinoff_prover]
    pub(super) fn on_peer_params_body(&mut self, tp: &TransportParams, first: Option<u64>, now: u64)
        requires
            first matches Some(c) ==> c <= VARINT_MAX,
            old(self).wf(),
            old(self).settled(),
            peer_tp_wf(tp@),
        ensures
            // The PTO is of the client's max_ack_delay, parameters refused too: the closing period is three PTOs (RFC 9000 §10.2).
            old(self).phase_spec() is Open && !old(self).peer_tp_known_spec() ==> final(self).peer_tp_known_spec()
                && final(self).peer_mad_spec() == spec_ms_to_us(tp@.max_ack_delay),
            final(self).phase_spec() is Open ==> final(self).now == old(self).now,
            old(self).now <= final(self).now <= crate::api_spec::ld_run::clamped(now, old(self).now),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
            Connection::shut_on(*old(self), *final(self)),
            final(self).closes() == old(self).closes(),
            // The frame (G2): no other field moves.
            *final(self) == (Connection { now: final(self).now, lc: final(self).lc, streams: final(self).streams, dead: final(self).dead, peer_tp: final(self).peer_tp, ..*old(self) }),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            old(self).phase_spec() is Open && !(final(self).phase_spec() is Open) ==> {
                &&& final(self).phase_spec() is Closing
                &&& final(self).close_spec() == Some((false, match first { Some(c) => c, None => TRANSPORT_PARAMETER_ERROR }, Seq::<u8>::empty()))
                &&& first is Some || tp@.initial_source_connection_id != Some(old(self).client_scid_spec())
            },
            old(self).phase_spec() is Open && !old(self).peer_tp_known_spec() ==> (!(final(self).phase_spec() is Open)
                <==> first is Some || tp@.initial_source_connection_id != Some(old(self).client_scid_spec())),
            old(self).phase_spec() is Open && !old(self).peer_tp_known_spec() && tp@.initial_source_connection_id is None && first is None
                ==> final(self).phase_spec() is Closing
                && final(self).close_spec() == Some((false, TRANSPORT_PARAMETER_ERROR, Seq::<u8>::empty())),
            old(self).phase_spec() is Open && !old(self).peer_tp_known_spec() && final(self).phase_spec() is Open
                ==> final(self).peer_tp_known_spec() && final(self).streams_known_spec(),
            !(old(self).phase_spec() is Open) ==> final(self).phase_spec() == old(self).phase_spec()
                && final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes() && final(self).owed_kept(*old(self)),
            final(self).tp_by(*old(self), tp@),
            final(self).crypto_kept_base(*old(self)),
            final(self).crypto_end_spec(PacketKind::Initial) == old(self).crypto_end_spec(PacketKind::Initial),
            drained_kept(*final(self), *old(self)),
            Connection::streams_opened(*old(self), *final(self)),
            !(old(self).phase_spec() is Open) ==> final(self).peer_tp == old(self).peer_tp,
            old(self).peer_tp is Some ==> final(self).peer_tp == old(self).peer_tp,
            !(old(self).phase_spec() is Open) ==> final(self).streams == old(self).streams,
    {
        if !matches!(self.lc.phase(), Phase::Open) || self.peer_tp.is_some() {
            return;
        }
        let checked = self.ids.check_peer_tp(tp);
        proof {
            // only the install path needs the parts unfolded (rlimit: 7.76M with them at the top)
            reveal(parts::wf_streams);
            reveal(parts::wf_parts);
            lemma_local_tp_streams(self.local_tp@);
            lemma_peer_tp_stream_ok(tp@);
        }
        let ghost c0 = *self;
        self.streams = Some(Streams::new(&self.local_tp, tp));
        self.peer_tp = Some(copy_tp(tp));
        proof {
            crate::streams::lemma_wf_tops(self.streams->0);
            crate::streams::lemma_wf_recv(self.streams->0);
            reveal(parts::wf_pn);
            Connection::lemma_new_conn(*old(self), *self);
            Connection::lemma_ev_fresh(c0, *self);
            crate::rfc_close::lemma_tied_new(self.local_tp@, self.streams->0);
            crate::api_spec::ids_held::lemma_allowed_tp(self.local_cids, self.peer_tp);
        }
        // Refused parameters are kept too: the closing period is three PTOs (RFC 9000 §10.2), of the client's max_ack_delay.
        match (first, checked) {
            (Some(c), _) | (None, Err(c)) => self.close_at(c, now),
            (None, Ok(())) => {},
        }
    }

    /// TLS failed with this alert (RFC 9001 §4.8).
    pub fn on_tls_alert(&mut self, alert: u8, now: u64)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            conn_rec_same(old(self).view_spec(), final(self).view_spec()),
            conn_rx_ended(old(self).view_spec(), final(self).view_spec()),
            conn_owed_kept(old(self).view_spec(), final(self).view_spec()),
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_on_tls_alert(old(self).view_spec(), final(self).view_spec()),
            Self::on_tls_alert_ensures(*old(self), *final(self), alert, now),
            // CONN-IF (G1): the streams close with no event (RFC 9000 §10; `conn_peer_step`'s `Some` to `None` arm).
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            conn_hist_step(old(self).view_spec(), final(self).view_spec(), ISet::empty(), None),
            conn_turn(old(self).view_spec(), final(self).view_spec()),
            conn_judges_kept(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            self.on_tls_alert_body(alert, now);
            proof {
                Connection::lemma_conn_opened(o, *self);
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); Connection::lemma_retired_same(o_rk, *self); Connection::lemma_rx_ended_kept(o_rk, *self); }
        r_rk
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.8
    //# A TLS alert is converted into a QUIC connection error.  The
    //# AlertDescription value is added to 0x0100 to produce a QUIC error
    //# code from the range reserved for CRYPTO_ERROR; see Section 20.1 of
    //# [QUIC-TRANSPORT].  The resulting value is sent in a QUIC
    //# CONNECTION_CLOSE frame of type 0x1c.
    pub(super) fn on_tls_alert_body(&mut self, alert: u8, now: u64)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).now == crate::api_spec::ld_run::clamped(now, old(self).now),
            Connection::shut_on(*old(self), *final(self)),
            final(self).closes() == old(self).closes(),
            // The frame (G2): no other field moves.
            *final(self) == (Connection { now: final(self).now, lc: final(self).lc, streams: final(self).streams, dead: final(self).dead, ..*old(self) }),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            old(self).phase_spec() is Open ==> final(self).phase_spec() is Closing
                && final(self).close_spec() == Some((false, (CRYPTO_ERROR_BASE + alert as u64) as u64, Seq::<u8>::empty())),
            !(old(self).phase_spec() is Open) ==> final(self).phase_spec() == old(self).phase_spec()
                && final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes() && final(self).owed_kept(*old(self)),
            final(self).crypto_kept(*old(self)),
            final(self).streams is None,
    {
        self.close_at(CRYPTO_ERROR_BASE + alert as u64, now);
    }

    /// Issues CIDs up to the peer's limit, trying each CID slice of `rand` once. Not `ids`: it issues none, and what is
    /// short stays owed to a later draw (RFC 9000 §5.1.1).
    #[verifier::spinoff_prover]
    pub(super) fn issue_cids(&mut self, rand: &[u8; RAND_LEN], ids: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= c_issue_cids(),
        ensures
            final(bud).asked() <= old(bud).asked() + 32,
            old(bud).n() - final(bud).n() <= c_issue_cids(),
            // The frame (G2).
            Connection::moved_cids(*old(self), *final(self)),
            // RFC 9000 §5.1.1: an ID still short is drawn again after a wait, so draws that keep repeating cost one call a wait.
            crate::api_spec::conn_paths::v_armed(final(self).view_spec()),
            final(self).redraw_at == u64::MAX || final(self).redraw_at > final(self).now,
            // RFC 9000 §5.1.1: an ID still short after a draw was refused as a repeat.
            ids ==> crate::api_spec::conn_paths::v_short_refused(old(self).view_spec(), final(self).view_spec(), rand@),
            final(self).now == old(self).now,
            // CONN-IF (G1): no stream state moves.
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).out_log() == old(self).out_log(),
            final(self).frames_kept(*old(self)),
            final(self).paths == old(self).paths,
            final(self).lc == old(self).lc,
            final(self).clocks_kept(*old(self)),
            final(self).crypto_same(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
            final(self).crx_i == old(self).crx_i && final(self).crx_h == old(self).crx_h && final(self).crx_1 == old(self).crx_1,
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_drawn(*old(self), *final(self), rand@),
            peer_ids_held(old(self).peer_cids, final(self).peer_cids),
            local_adds(old(self).local_cids, final(self).local_cids),
            !ids ==> final(self).issued_g@ == old(self).issued_g@,
    {
        proof { reveal(parts::wf_parts); reveal(Connection::moved_cids); crate::cid::lemma_stay_same(self.local_cids, self.local_cids); }
        // Only a draw that is due is made (or one with none armed, where nothing is short): every other call arms the redraw,
        // so that all of a turn's draws for a connection are of one pool.
        if self.redraw_at > self.now && self.redraw_at < u64::MAX {
            proof { reveal(crate::api_spec::conn_paths::v_armed); }
            return;
        }
        // This is the draw an armed redraw waited for.
        self.redraw_at = u64::MAX;
        if !self.complete {
            proof { reveal(crate::api_spec::conn_paths::v_armed); }
            return;
        }
        let limit = match &self.peer_tp {
            Some(t) => t.active_connection_id_limit,
            None => {
                proof { reveal(crate::api_spec::conn_paths::v_armed); }
                return;
            },
        };
        // The shell draws these CID ranges fresh against the route table before the call (SCT-R10, shell's
        // units_g::draw), so the table never refuses one (shell's theorem::route_chain).
        let mut i: usize = 0;
        let n: usize = if ids { 4 } else { 0 };
        while i < n
            invariant
                n <= 4,
                i <= n,
                !ids ==> n == 0 && self.issued_g@ == old(self).issued_g@,
                bud.asked() <= old(bud).asked() + 8 * i,
                *self == (Connection { local_cids: self.local_cids, cid_updates: self.cid_updates, issued_g: self.issued_g, redraw_at: u64::MAX, ..*old(self) }),
                i <= 4,
                old(self).local_cids.ever_spec().len() <= self.local_cids.ever_spec().len(),
                forall|k: int| old(self).local_cids.ever_spec().len() <= k < self.local_cids.ever_spec().len() ==> exists|c: int|
                    0 <= c < i && (#[trigger] self.local_cids.ever_spec()[k]).0@ == #[trigger] rand@.subrange(24 * c, 24 * c + 8),
                old(self).peer_tp matches Some(p) && limit == p@.active_connection_id_limit,
                issued_from(old(self).issued_g@, self.issued_g@, rand_cids(rand@)),
                self.local_cids.reset_key_spec() == old(self).local_cids.reset_key_spec(),
                self.wf(),
                self.out_log() == old(self).out_log(),
                self.frames_kept(*old(self)),
                self.paths == old(self).paths,
                self.lc == old(self).lc,
                self.clocks_kept(*old(self)),
                self.local_cids.sent_spec() == old(self).local_cids.sent_spec(),
                local_adds(old(self).local_cids, self.local_cids),
                old(bud).n() >= c_issue_cids(),
                old(bud).n() - bud.n() <= i * (1 + crate::cid::c_lc_issue()),
                self.complete,
                self.peer_tp matches Some(t) && t.active_connection_id_limit == limit,
                // Each draw so far was issued, or was a repeat, or there was no room.
                !crate::cid::room_for_id(self.local_cids, limit) || self.local_cids.active_spec().len() >= old(self).local_cids.active_spec().len() + i
                    || crate::cid::draw_repeated(self.local_cids, old(self).local_cids.ever_spec().len() as int, rand@),
            decreases n - i,
        {
            proof { lemma_walk_step(i as nat, 4, 1 + crate::cid::c_lc_issue()); }
            tick(Tracked(bud), 1);
            proof { reveal(parts::wf_parts); reveal(parts::wf_cidq); }
            let s = slice_subrange(rand.as_slice(), 24 * i, 24 * i + 24);
            let ghost l0 = self.cid_updates@;
            let ghost g0 = self.issued_g@;
            let ghost lc0 = self.local_cids;
            proof { self.local_cids.lemma_wf(); }
            assert(s@.subrange(0, 8) =~= rand@.subrange(24 * i as int, 24 * i as int + 8));
            if self.local_cids.issue(s, limit, Tracked(bud)) {
                proof {
                    let m0 = old(self).local_cids.ever_spec().len() as int;
                    if crate::cid::draw_repeated(lc0, m0, rand@) {
                        crate::cid::lemma_repeated_on(lc0, self.local_cids, m0, rand@);
                    }
                    assert forall|k: int| m0 <= k < self.local_cids.ever_spec().len() implies exists|c: int|
                        0 <= c < i + 1 && (#[trigger] self.local_cids.ever_spec()[k]).0@ == #[trigger] rand@.subrange(24 * c, 24 * c + 8) by {
                        if k < lc0.ever_spec().len() {
                            assert(self.local_cids.ever_spec()[k] == self.local_cids.ever_spec().drop_last()[k]);
                        } else {
                            self.local_cids.lemma_wf();
                            assert(self.local_cids.ever_spec()[k].0@ == rand@.subrange(24 * i as int, 24 * i as int + 8));
                        }
                    }
                }
                self.cid_updates.push(CidUpdate::Add(crate::mem::exact_copy_in(slice_subrange(s, 0, 8), Tracked(byteq::budget::Budget::room(bud, 8)))));
                let ghost x = rand@.subrange(24 * i as int, 24 * i as int + 8);
                self.issued_g = Ghost(self.issued_g@.push(x));
                proof {
                    crate::api_spec::ids_held::lemma_allowed_issue(self.local_cids, self.peer_tp->0);
                    lemma_local_adds(old(self).local_cids, lc0, self.local_cids);
                    assert(cids_only(self.cid_updates@));
                    assert(self.issued_g@[0] == g0[0]);
                    assert(self.cid_updates@.last()->Add_0@.len() == 8);
                    assert(s@.subrange(0, 8) =~= x);
                    assert(rand_cids(rand@).contains(x)) by {
                        assert(rand_cids(rand@)[i as int] == x);
                    }
                    lemma_adds_push(l0, self.cid_updates@.last());
                    assert(l0.push(self.cid_updates@.last()) =~= self.cid_updates@);
                    assert(self.issued_g@.subrange(self.add_mark@ as int, self.issued_g@.len() as int)
                        =~= g0.subrange(self.add_mark@ as int, g0.len() as int).push(x));
                    // N11: the new CID put in use.
                    super::cid_route::lemma_route_issue(self.routed_g@, self.dirty_g@ == 0, l0, self.od_used(),
                        self.ids@.odcid, g0, self.issued_g@, self.cid_updates@.last());
                }
            }
            proof {
                // nothing issued, though there is room: the draw held an ID issued before, or its token
                let m0 = old(self).local_cids.ever_spec().len() as int;
                if self.local_cids == lc0 && crate::cid::room_for_id(self.local_cids, limit) {
                    let ev = self.local_cids.ever_spec();
                    let cd = rand@.subrange(24 * i as int, 24 * i as int + 8);
                    assert(s@.subrange(0, 8) =~= cd);
                    let e = if crate::cid::ever_has_cid(ev, cd) {
                        choose|e: int| 0 <= e < ev.len() && (#[trigger] ev[e]).0@ == cd
                    } else {
                        choose|e: int| 0 <= e < ev.len() && (#[trigger] ev[e]).1@ == crate::stateless::rfc_reset_token(self.local_cids.reset_key_spec(), cd)
                    };
                    assert(crate::cid::draw_clashes(self.local_cids, rand@, i as int, e));
                    assert(crate::cid::draw_repeated(self.local_cids, m0, rand@));
                }
            }
            i += 1;
        }
        proof { lemma_walk_end(i as nat, 4, 1 + crate::cid::c_lc_issue()); }
        let at = if self.now < u64::MAX - crate::cid::REDRAW_WAIT {
            self.now + crate::cid::REDRAW_WAIT
        } else {
            u64::MAX
        };
        self.arm_redraw(at);
        proof {
            reveal(crate::api_spec::conn_paths::v_armed);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(self.view_spec());
        }
    }
}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
impl Connection {
    pub fn discard_closed_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= 2 * c_disc(),
        ensures
            final(bud).asked() <= old(bud).asked() + 3 * crate::conn::m_pns(),
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_discard_closed(old(self).view_spec(), final(self).view_spec()),
            Self::discard_closed_ensures_b(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= 2 * c_disc(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            conn_ld_closed(old(self).view_spec(), final(self).view_spec()),
            conn_rx_ended(old(self).view_spec(), final(self).view_spec()),
            conn_owed_kept(old(self).view_spec(), final(self).view_spec()),
            // N9: no CID issued.
            conn_issued_by(old(self).view_spec(), final(self).view_spec(), Seq::empty()),
            conn_ids_kept(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            self.discard_closed_body_b(Tracked(bud))
        };
        proof { lemma_rs_kept_view(o_rk, *self); super::bridge::lemma_bridge_phase_spec(); Connection::lemma_retired_same(o_rk, *self); Connection::lemma_rx_ended_kept(o_rk, *self); o_rk.lemma_cids_inv(); self.lemma_cids_inv(); super::bridge::lemma_bridge_out_log(); Connection::lemma_crypto_step(o_rk, *self); crate::cid::lemma_stay_same(o_rk.local_cids, self.local_cids); Connection::lemma_ids_fields(o_rk, *self, Seq::empty()); }
        r_rk
    }

    pub fn crypto_read_b(&mut self, level: PacketKind, max: u64, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(out).wf(),
            old(out)@.len() == 0,
            old(out).cap() >= crypto_read_len(*old(self), level, max),
            old(bud).n() >= 18 * crypto_read_len(*old(self), level, max) + 5608,
        ensures
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + 320,
            conn_ins_kept(old(self).view_spec(), final(self).view_spec()),
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_crypto_read(old(self).view_spec(), final(self).view_spec()),
            conn_close_kept(old(self).view_spec(), final(self).view_spec()),
            Self::crypto_read_ensures_b(*old(self), *final(self), level, max, *old(out), *final(out)),
            old(bud).n() - final(bud).n() <= 18 * crypto_read_len(*old(self), level, max) + 5608,
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            conn_rec_same(old(self).view_spec(), final(self).view_spec()),
            conn_rx_ended(old(self).view_spec(), final(self).view_spec()),
            conn_owed_kept(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            self.crypto_read_body_b(level, max, out, Tracked(bud))
        };
        proof {
            lemma_rs_kept_view(o_rk, *self); Connection::lemma_retired_same(o_rk, *self); Connection::lemma_rx_ended_kept(o_rk, *self);
            super::bridge::lemma_bridge_phase_spec();
            super::bridge::lemma_bridge_close_spec();
            super::bridge::lemma_bridge_closes();
        }
        r_rk
    }

    pub fn backlog_step_b(&mut self, now: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_bstep(),
        ensures
            final(bud).asked() <= old(bud).asked() + 6 * crate::avl::node_bytes::<()>() + B_PUMP + crate::conn::rec_ask(),
            conn_ins_kept(old(self).view_spec(), final(self).view_spec()),
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_backlog_step(old(self).view_spec(), final(self).view_spec()),
            Self::backlog_step_ensures_b(*old(self), *final(self)),
            final(self).view_spec().now == crate::api_spec::ld_run::clamped(now, old(self).view_spec().now),
            old(bud).n() - final(bud).n() <= c_bstep(),
            // QS-4b (G1): the head stream's delivery is a step (`conn_peer_step`), the peer limits kept.
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            conn_hist_step(old(self).view_spec(), final(self).view_spec(), ISet::empty(), None),
            conn_turn_served(old(self).view_spec(), final(self).view_spec()),
            conn_judged(old(self).view_spec(), final(self).view_spec()),
            super::conn_told_report(old(self).view_spec(), final(self).view_spec()),
            // QS-G (G9): the events queued weigh at most the pump's budget plus one (one `Data` event of at most
            // `B_PUMP` bytes, `Streams::deliver_some_b`).
            h3s_events_load(ev_pushed(old(self).view_spec().streams.events, final(self).view_spec().streams.events))
                <= B_PUMP as nat + 1,
            // CONN-IF (QC6A2-R10): the recovery pump's progress, strict while it has a backlog.
            conn_rec_step(old(self).view_spec(), final(self).view_spec()),
            final(self).rec_measure_spec() <= old(self).rec_measure_spec(),
            old(self).rec_backlog_spec() ==> final(self).rec_measure_spec() < old(self).rec_measure_spec(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_ld_pumped(old(self).view_spec(), final(self).view_spec()),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            conn_ids_left(old(self).view_spec(), final(self).view_spec()), crate::api_spec::conn_paths::ids_stand(final(self).peer_ids(), old(self).peer_ids()),
            conn_rx_ended(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            self.backlog_step_body_b(now, Tracked(bud));
            proof {
                Connection::lemma_conn_delivered(o, *self);
                Connection::lemma_rec_step_w(o, *self);
            }
        };
        proof {
            lemma_rs_kept_view(o_rk, *self);
            super::rec_view::lemma_ld_pumped(o_rk, *self);
            self.lemma_pumped_pto_spec(o_rk);
            Connection::lemma_retired_same(o_rk, *self);
            Connection::lemma_rx_ended_kept(o_rk, *self);
            self.lemma_rx_ok();
            o_rk.lemma_rx_ok();
            crate::cid::lemma_stay_same(o_rk.local_cids, self.local_cids);
        }
        r_rk
    }

    /// A record counted issues no ID and drops no redraw.
    pub(super) proof fn lemma_count_armed(o: Connection, n: Connection)
        requires
            n.phase_spec() == o.phase_spec(),
            n.view_spec().now == o.view_spec().now,
            n.redraw_at == o.redraw_at,
            n.view_spec().live == o.view_spec().live,
            n.view_spec().hs.peer_tp == o.view_spec().hs.peer_tp,
            n.local_cids.active_spec() == o.local_cids.active_spec(),
            n.local_cids.ever_spec() == o.local_cids.ever_spec(),
            n.view_spec().cids.issued_g == o.view_spec().cids.issued_g,
            n.view_spec().rx_log == o.view_spec().rx_log,
        ensures
            crate::api_spec::conn_paths::v_armed_kept(o.view_spec(), n.view_spec()),
            crate::api_spec::conn_paths::v_due_kept(o.view_spec(), n.view_spec()),
    {
        reveal(crate::api_spec::conn_paths::v_armed);
        reveal(crate::api_spec::conn_paths::v_due);
        super::bridge::lemma_bridge_phase_spec();
    }

    /// One record of loss recovery's queue (`pump_rec_b`), for a caller that empties the queue before it sends.
    #[verifier::spinoff_prover]
    pub(super) fn count_record_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= crate::conn::c_pump_rec(),
        ensures
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() + crate::api_spec::mem_ask::m_c_weight() * final(self).rec_measure_spec()
                <= old(bud).asked() + crate::api_spec::mem_ask::m_c_weight() * old(self).rec_measure_spec(),
            final(self).wf(),
            final(self).settled(),
            old(self).rec_measure_spec() <= 2 * crate::api::recovery::MAX_RECORDS,
            final(self).rec_measure_spec() <= old(self).rec_measure_spec(),
            old(self).rec_pump_spec() ==> final(self).rec_measure_spec() < old(self).rec_measure_spec(),
            (final(self).view_spec().streams.streams is Some) == (old(self).view_spec().streams.streams is Some),
            // RFC 9002 §6.2: a record processed arms no timer
            forall|t: u64| #[trigger] old(self).view_spec().v_timers_later(t) ==> final(self).view_spec().v_timers_later(t),
            final(self).view_spec().v_pto_spec() == old(self).view_spec().v_pto_spec(),
            frame_backlog_step(old(self).view_spec(), final(self).view_spec()),
            final(self).view_spec().now == old(self).view_spec().now,
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            conn_hist_step(old(self).view_spec(), final(self).view_spec(), ISet::empty(), None),
            conn_turn(old(self).view_spec(), final(self).view_spec()),
            conn_judged(old(self).view_spec(), final(self).view_spec()),
            super::conn_told_report(old(self).view_spec(), final(self).view_spec()),
            Connection::rs_kept(*old(self), *final(self)),
            conn_ld_pumped(old(self).view_spec(), final(self).view_spec()),
            conn_ids_left(old(self).view_spec(), final(self).view_spec()),
            conn_rx_ended(old(self).view_spec(), final(self).view_spec()),
            *final(self) == (Connection {
                streams: final(self).streams,
                ctx_i: final(self).ctx_i,
                ctx_h: final(self).ctx_h,
                hs_done: final(self).hs_done,
                peer_cids: final(self).peer_cids,
                local_cids: final(self).local_cids,
                rs: final(self).rs,
                ..*old(self)
            }),
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
            final(self).crypto_backlog() == old(self).crypto_backlog(),
            final(self).crypto_td_total() == old(self).crypto_td_total(),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes(),
            forall|k: PacketKind| #[trigger] final(self).crypto_end_spec(k) == old(self).crypto_end_spec(k),
            forall|k: PacketKind| #[trigger] final(self).crypto_held(k) == old(self).crypto_held(k),
            forall|k: PacketKind| #[trigger] final(self).crypto_contiguous_spec(k) == old(self).crypto_contiguous_spec(k),
            forall|k: PacketKind| #[trigger] final(self).crypto_base_spec(k) == old(self).crypto_base_spec(k),
            forall|k: PacketKind, p: nat| #[trigger] final(self).crypto_received(k, p) == old(self).crypto_received(k, p),
            forall|k: PacketKind| #[trigger] final(self).live(k) == old(self).live(k),
            final(self).peer_tp_known_spec() == old(self).peer_tp_known_spec(),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).local_cids.reset_key_spec() == old(self).local_cids.reset_key_spec(),
            final(self).local_cids.ever_spec() == old(self).local_cids.ever_spec(),
            final(self).local_cids.active_spec() == old(self).local_cids.active_spec(),
            done_kept(old(self).hs_done, final(self).hs_done),
            final(self).peer_cids.entries() == old(self).peer_cids.entries(),
            final(self).hs_done == done_report(old(self).hs_done, crate::api::recovery::pump_report(old(self).rs.view())),
            ids_report(old(self).peer_cids, old(self).local_cids, crate::api::recovery::pump_report(old(self).rs.view()), final(self).peer_cids, final(self).local_cids),
            final(self).events == old(self).events,
            old(bud).n() - final(bud).n() <= crate::conn::c_pump_rec(),
    {
        let ghost o = *self;
        proof {
            assert(o.rs.wf()) by { reveal(parts::wf_pn); }
            o.rs.lemma_wf();
            crate::api::recovery_inv::lemma_weight_cap(o.rs.view());
            o.lemma_rec_view();
        }
        self.pump_rec_b(Tracked(bud));
        proof {
            self.lemma_rec_view();
            assert(crate::api_spec::ld_heard::pumped(o.rs.ld(), self.rs.ld(), o.peer_mad_spec(), o.phase_spec() is Closed));
            super::rec_view::lemma_ld_pumped(o, *self);
            self.lemma_pumped_pto_spec(o);
            lemma_rs_kept_view(o, *self);
            Connection::lemma_rec_pump_frame(o, *self);
            Connection::lemma_freed_timers(o, *self);
            super::bridge::lemma_bridge_pto_spec();
            super::bridge::lemma_bridge_timers_later();
            Connection::lemma_crypto_step(o, *self);
            Connection::lemma_conn_quiet(o, *self);
            Connection::lemma_retired_same(o, *self);
            Connection::lemma_rx_ended_kept(o, *self);
            self.lemma_rx_ok();
            o.lemma_rx_ok();
            crate::cid::lemma_stay_same(o.local_cids, self.local_cids);
            if crate::api_spec::mem_ask::sized() {
                crate::api_spec::mem_ask::lemma_weight_ask();
                if crate::api::recovery::pump_report(o.rs.view()) is Some {
                    assert(crate::api_spec::mem_ask::m_c_weight() * (self.rec_w() + 2) <= crate::api_spec::mem_ask::m_c_weight() * o.rec_w()) by (nonlinear_arith)
                        requires
                            self.rec_w() + 2 <= o.rec_w(),
                    ;
                } else {
                    assert(crate::api_spec::mem_ask::m_c_weight() * self.rec_w() <= crate::api_spec::mem_ask::m_c_weight() * o.rec_w()) by (nonlinear_arith)
                        requires
                            self.rec_w() <= o.rec_w(),
                    ;
                }
            }
        }
    }

    pub fn free_teardown_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= B_PUMP,
        ensures
            final(bud).asked() <= old(bud).asked(),
            Self::free_teardown_ensures_b(*old(self), *final(self)),
            crate::api_spec::conn_step::conn_step_free_teardown(old(self).view_spec(), final(self).view_spec()),
            old(bud).n() - final(bud).n() <= B_PUMP,
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            conn_rec_same(old(self).view_spec(), final(self).view_spec()),
            conn_rx_ended(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            self.free_teardown_body_b(Tracked(bud))
        };
        proof {
            lemma_rs_kept_view(o_rk, *self); Connection::lemma_retired_same(o_rk, *self); Connection::lemma_rx_ended_kept(o_rk, *self);
            Connection::lemma_crypto_step(o_rk, *self);
            super::bridge::lemma_step_free_teardown(o_rk, *self, Ghost(0));
        }
        r_rk
    }

    /// The requires is the input-only bound (T17-template (b)): the ensures' output-reading bound is at most it.
    pub fn on_handshake_complete_b(&mut self, alpn: &[u8], now: u64, rand: &[u8; RAND_LEN], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= (if !old(self).live(PacketKind::OneRtt) {
                c_complete()
            } else {
                0
            }),
        ensures
            final(bud).asked() <= old(bud).asked() + 2 * crate::conn::m_pns() + 32,
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_on_handshake_complete(old(self).view_spec(), final(self).view_spec()),
            Self::on_handshake_complete_ensures_b(*old(self), *final(self), alpn, now, rand),
            !(old(self).phase_spec() is Open) ==> final(self).view_spec().live.complete == old(self).view_spec().live.complete,
            !old(self).view_spec().live.complete ==> crate::api_spec::conn_paths::v_armed(final(self).view_spec()),
            !old(self).view_spec().live.complete && final(self).phase_spec() is Open && crate::api_spec::conn_paths::v_wants_id(final(self).view_spec())
                ==> final(self).view_spec().redraw_at == crate::api_spec::conn_paths::v_at_once(final(self).view_spec().now),
            crate::api_spec::conn_paths::v_armed_kept(old(self).view_spec(), final(self).view_spec()),
            crate::api_spec::conn_paths::v_due_kept(old(self).view_spec(), final(self).view_spec()),
            old(bud).n() - final(bud).n() <= (if !old(self).live(PacketKind::OneRtt) && final(self).live(PacketKind::OneRtt) {
                c_complete()
            } else {
                0
            }),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            conn_ld_completed(old(self).view_spec(), final(self).view_spec()),
            conn_rx_ended(old(self).view_spec(), final(self).view_spec()),
            conn_owed_kept(old(self).view_spec(), final(self).view_spec()),
            // CONN-IF (G1): the streams kept, or closed with no event (`conn_peer_step`'s `Some` to `None` arm).
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            conn_hist_step(old(self).view_spec(), final(self).view_spec(), ISet::empty(), None),
            conn_turn(old(self).view_spec(), final(self).view_spec()),
            conn_judges_kept(old(self).view_spec(), final(self).view_spec()),
            // N9: the CIDs issued are `rand`'s.
            conn_issued_by(old(self).view_spec(), final(self).view_spec(), rand_cids(rand@)),
            // §17.4: the spin bit is kept.
            conn_spin_kept(old(self).view_spec(), final(self).view_spec()),
            conn_ids_kept(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            self.on_handshake_complete_body_b(alpn, now, rand, Tracked(bud));
            proof {
                Connection::lemma_conn_opened(o, *self);
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); Connection::lemma_retired_same(o_rk, *self); Connection::lemma_rx_ended_kept(o_rk, *self); Connection::lemma_op_fields(o_rk, *self, rand@, true); Connection::lemma_ids_fields(o_rk, *self, rand_cids(rand@)); }
        r_rk
    }

    #[verifier::spinoff_prover]
    pub(super) fn discard_closed_body_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= 2 * c_disc(),
        ensures
            final(bud).asked() <= old(bud).asked() + 3 * crate::conn::m_pns(),
            // The frame (G2): `discard_b`'s, twice.
            *final(self) == (Connection {
                live_i: final(self).live_i,
                live_h: final(self).live_h,
                crx_i: final(self).crx_i,
                crx_h: final(self).crx_h,
                ctx_i: final(self).ctx_i,
                ctx_h: final(self).ctx_h,
                recv_i: final(self).recv_i,
                recv_h: final(self).recv_h,
                recv_1: final(self).recv_1,
                events: final(self).events,
                cid_updates: final(self).cid_updates,
                rs: final(self).rs,
                ..*old(self)
            }),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes() && final(self).owed_kept(*old(self)),
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
            final(self).live(PacketKind::OneRtt) == old(self).live(PacketKind::OneRtt),
            !(old(self).phase_spec() is Closed) ==> *final(self) == *old(self),
            old(self).phase_spec() is Closed ==> !final(self).live(PacketKind::Initial) && !final(self).live(
                PacketKind::Handshake,
            ),
            old(self).phase_spec() is Closed && (forall|k: PacketKind| #[trigger] old(self).crypto_held(k) == 0)
                ==> final(self).closed_retired(),
            // N8 (RFC 9000 §10.2): a Closed connection's 1-RTT receive ranges and undelivered events are dropped, its
            // received history kept (`retire_one_rtt`).
            old(self).phase_spec() is Closed ==> final(self).streams_view() is None && final(self).events_spec().len() == 0
                && final(self).recv(PacketKind::OneRtt).range_count() == 0,
            old(self).phase_spec() is Closed && old(self).closed_retired() ==> final(self).cid_updates == old(self).cid_updates,
            old(bud).n() - final(bud).n() <= 2 * c_disc(),
            Connection::rs_kept(*old(self), *final(self)),
            if old(self).phase_spec() is Closed { ld_emptied(old(self).rs.ld(), final(self).rs.ld(), old(self).live_i, old(self).live_h) } else { final(self).rs == old(self).rs },
            Connection::pns_kept(*final(self), *old(self)),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        if !matches!(self.lc.phase(), Phase::Closed) {
            return;
        }
        let ghost s0 = *self;
        self.discard_b(PacketKind::Initial, Tracked(bud));
        let ghost s1 = *self;
        self.discard_b(PacketKind::Handshake, Tracked(bud));
        let ghost s2 = *self;
        proof { assert(ld_drops(s0.rs.ld(), s1.rs.ld(), PacketKind::Initial, s0.live_i) && ld_drops(s1.rs.ld(), s2.rs.ld(), PacketKind::Handshake, s0.live_h)); }
        tick(Tracked(bud), (crate::streams::EV_CAP + 1) as u64);
        proof { Budget::ask(bud, crate::conn::m_pns()); }
        self.retire_one_rtt();
        proof {
            Connection::lemma_pns_trans(s0, s1, s2);
            assert(self.rs == s2.rs);
            assert(Connection::pns_kept(*self, s2));
            Connection::lemma_pns_trans(s0, s2, *self);
            Connection::lemma_one_rtt_retired(s2, *self);
            Connection::lemma_crypto_kept_trans(s0, s1, s2);
            Connection::lemma_crypto_kept_trans(s0, s2, *self);
            assert forall|k: PacketKind| #[trigger] crypto_drained(s0, k) implies crypto_drained(*self, k) by {
                assert(crypto_drained(s1, k));
                assert(crypto_drained(s2, k));
            }
            Connection::lemma_crypto_kept_elim(*self, s0);
            lemma_ctx_both(*self);
            reveal(Connection::moved_discard);
        }
    }

    #[verifier::spinoff_prover]
    pub fn crypto_drop_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            !(old(self).phase_spec() is Open),
            old(bud).n() >= 3 * (crate::avl::c_join2() * 127 + 1),
        ensures
            final(bud).asked() <= old(bud).asked(),
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_crypto_drop(old(self).view_spec(), final(self).view_spec()),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).view_spec().redraw_at == old(self).view_spec().redraw_at,
            final(self).view_spec().hs.peer_tp == old(self).view_spec().hs.peer_tp,
            final(self).view_spec().live.complete == old(self).view_spec().live.complete,
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes(),
            forall|k: PacketKind| #[trigger] final(self).live(k) == old(self).live(k),
            forall|k: PacketKind| #[trigger] final(self).crypto_end_spec(k) == old(self).crypto_end_spec(k),
            forall|k: PacketKind, p: nat| #[trigger] final(self).crypto_received(k, p) == old(self).crypto_received(k, p),
            final(self).crypto_kept(*old(self)),
            crypto_all_drained(*final(self)),
            forall|k: PacketKind| #[trigger] final(self).crypto_held(k) == 0,
            // Three retires.
            old(bud).n() - final(bud).n() <= 3 * (crate::avl::c_join2() * 127 + 1),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            conn_rec_same(old(self).view_spec(), final(self).view_spec()),
            conn_rx_ended(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            proof { reveal(parts::wf_parts); }
            proof {
                reveal(crate::crx::crx_ok);
                self.crx_i.lemma_wf();
                self.crx_h.lemma_wf();
                self.crx_1.lemma_wf();
            }
            // Each store moves to its teardown slot, no byte copied or freed here (`free_teardown`).
            self.crx_i.retire_b(Tracked(bud));
            self.crx_h.retire_b(Tracked(bud));
            self.crx_1.retire_b(Tracked(bud));
            proof {
                lemma_backlog3(old(self).crx_i, old(self).crx_h, old(self).crx_1);
                lemma_backlog3(self.crx_i, self.crx_h, self.crx_1);
                assert forall|k: PacketKind| #[trigger] crypto_drained(*self, k) by {
                    match k {
                        PacketKind::Initial => {},
                        PacketKind::Handshake => {},
                        PacketKind::OneRtt => {},
                    }
                }
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); Connection::lemma_retired_same(o_rk, *self); Connection::lemma_rx_ended_kept(o_rk, *self); }
        r_rk
    }

    #[verifier::spinoff_prover]
    pub(super) fn crypto_read_body_b(&mut self, level: PacketKind, max: u64, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(out).wf(),
            old(out)@.len() == 0,
            old(out).cap() >= crypto_read_len(*old(self), level, max),
            old(bud).n() >= 18 * crypto_read_len(*old(self), level, max) + 5608,
        ensures
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + 320,
            Connection::ins_kept(*old(self), *final(self)),
            final(out)@ == crypto_read_bytes(*old(self), level, final(out)@.len()),
            forall|p: nat| old(self).crypto_base_spec(level) <= p < old(self).crypto_base_spec(level) + final(out)@.len()
                ==> #[trigger] old(self).crypto_received(level, p),
            // The frame (G2): no other field moves.
            *final(self) == (Connection { crx_i: final(self).crx_i, crx_h: final(self).crx_h, crx_1: final(self).crx_1, ..*old(self) }),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).wf(),
            final(self).settled(),
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(self).out_log() == old(self).out_log(),
            final(out)@.len() <= old(self).crypto_end_spec(level) - old(self).crypto_base_spec(level),
            old(self).phase_spec() is Open ==> final(out)@.len() == crypto_read_len(*old(self), level, max),
            old(self).phase_spec() is Open ==> final(self).crypto_base_spec(level) == old(self).crypto_base_spec(level)
                + final(out)@.len(),
            // A read of at least the unread bytes drains the level.
            old(self).phase_spec() is Open && max >= old(self).crypto_contiguous_spec(level) - old(self).crypto_base_spec(
                level,
            ) ==> final(self).crypto_base_spec(level) == old(self).crypto_contiguous_spec(level),
            old(self).phase_spec() is Open && max >= old(self).crypto_contiguous_spec(level) - old(self).crypto_base_spec(
                level,
            ) ==> crypto_drained(*final(self), level),
            old(self).crypto_end_spec(level) <= old(self).crypto_base_spec(level) ==> final(out)@.len() == 0,
            // The read hands over exactly the bytes its offset passes; no other level's moves.
            final(self).crypto_kept_but(*old(self), Some(level)),
            final(self).peer_tp_known_spec() == old(self).peer_tp_known_spec(),
            final(self).read_same(*old(self)),
            !(old(self).phase_spec() is Open) ==> final(out)@.len() == 0,
            final(self).phase_spec() == old(self).phase_spec(),
            drained_kept(*final(self), *old(self)),
            final(self).crypto_held(level) + final(out)@.len() == old(self).crypto_held(level),
            final(self).crypto_backlog() + final(out)@.len() == old(self).crypto_backlog(),
            // The cost: linear in the bytes it may take (`CryptoStream::read`).
            old(bud).n() - final(bud).n() <= 18 * crypto_read_len(*old(self), level, max) + 5608,
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
    {
        if !matches!(self.lc.phase(), Phase::Open) {
            proof {
                reveal(Connection::read_same);
                assert(out@ =~= crypto_read_bytes(*self, level, 0));
            }
            return;
        }
        let ghost c0 = *self;
        self.read_open_b(level, max, out, Tracked(bud));
        proof {
            reveal(Connection::same_streams);
        }
    }

    /// `read_open_b`'s read of level `level`'s stream (split from it for the rlimit): the stream's `read_b`, in
    /// `lemma_read_done_same`'s terms.
    pub(super) fn read_crx_b(&mut self, level: PacketKind, max: u64, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).crx_spec(level).wf(),
            old(out).wf(),
            old(out)@.len() == 0,
            old(out).cap() >= crypto_take(old(self).crx_spec(level), max),
            old(bud).n() >= 18 * crypto_take(old(self).crx_spec(level), max) + 5608,
        ensures
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + 320,
            *final(self) == (match level {
                PacketKind::Initial => Connection { crx_i: final(self).crx_i, ..*old(self) },
                PacketKind::Handshake => Connection { crx_h: final(self).crx_h, ..*old(self) },
                PacketKind::OneRtt => Connection { crx_1: final(self).crx_1, ..*old(self) },
            }),
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(out)@.len() == crypto_take(old(self).crx_spec(level), max),
            final(out)@ == crate::reassembly::rfc_prefix(
                crate::reassembly::rfc_received(old(self).crx_spec(level).history()),
                old(self).crx_spec(level).base_spec() + final(out)@.len(),
            ).subrange(
                old(self).crx_spec(level).base_spec() as int,
                (old(self).crx_spec(level).base_spec() + final(out)@.len()) as int,
            ),
            forall|p: nat| old(self).crx_spec(level).base_spec() <= p < old(self).crx_spec(level).base_spec() + final(out)@.len()
                ==> #[trigger] old(self).crx_spec(level).received(p),
            final(self).crx_spec(level).wf(),
            final(self).crx_spec(level).base_spec() == old(self).crx_spec(level).base_spec() + final(out)@.len(),
            final(self).crx_spec(level).end_spec() == old(self).crx_spec(level).end_spec(),
            final(self).crx_spec(level).inserted_frames() == old(self).crx_spec(level).inserted_frames(),
            final(self).crx_spec(level).history() == old(self).crx_spec(level).history(),
            final(self).crx_spec(level).arrived() == old(self).crx_spec(level).arrived(),
            forall|p: nat| #[trigger] final(self).crx_spec(level).received(p) == old(self).crx_spec(level).received(p),
            final(self).crx_spec(level).held_spec() + final(out)@.len() == old(self).crx_spec(level).held_spec(),
            final(self).crx_spec(level).td_nodes() == old(self).crx_spec(level).td_nodes(),
            final(self).crx_spec(level).load() + final(out)@.len() == old(self).crx_spec(level).load(),
            old(bud).n() - final(bud).n() <= 18 * crypto_take(old(self).crx_spec(level), max) + 5608,
    {
        match level {
            PacketKind::Initial => self.crx_i.read_b(max, out, Tracked(bud)),
            PacketKind::Handshake => self.crx_h.read_b(max, out, Tracked(bud)),
            PacketKind::OneRtt => self.crx_1.read_b(max, out, Tracked(bud)),
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn read_open_b(&mut self, level: PacketKind, max: u64, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(out).wf(),
            old(out)@.len() == 0,
            old(out).cap() >= crypto_read_len(*old(self), level, max),
            old(bud).n() >= 18 * crypto_read_len(*old(self), level, max) + 5608,
        ensures
            crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + 320,
            Connection::ins_kept(*old(self), *final(self)),
            final(out)@ == crypto_read_bytes(*old(self), level, final(out)@.len()),
            forall|p: nat| old(self).crypto_base_spec(level) <= p < old(self).crypto_base_spec(level) + final(out)@.len()
                ==> #[trigger] old(self).crypto_received(level, p),
            // The frame (G2): no other field moves.
            *final(self) == (Connection { crx_i: final(self).crx_i, crx_h: final(self).crx_h, crx_1: final(self).crx_1, ..*old(self) }),
            final(self).wf(),
            final(self).pend == old(self).pend,
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(self).out_log() == old(self).out_log(),
            final(out)@.len() == crypto_read_len(*old(self), level, max),
            final(out)@.len() <= old(self).crypto_end_spec(level) - old(self).crypto_base_spec(level),
            final(self).crypto_base_spec(level) == old(self).crypto_base_spec(level) + final(out)@.len(),
            max >= old(self).crypto_contiguous_spec(level) - old(self).crypto_base_spec(level)
                ==> final(self).crypto_base_spec(level) == old(self).crypto_contiguous_spec(level),
            max >= old(self).crypto_contiguous_spec(level) - old(self).crypto_base_spec(level)
                ==> crypto_drained(*final(self), level),
            final(self).crypto_kept_but(*old(self), Some(level)),
            final(self).peer_tp_known_spec() == old(self).peer_tp_known_spec(),
            final(self).read_same(*old(self)),
            final(self).phase_spec() == old(self).phase_spec(),
            drained_kept(*final(self), *old(self)),
            final(self).crypto_held(level) + final(out)@.len() == old(self).crypto_held(level),
            final(self).crypto_backlog() + final(out)@.len() == old(self).crypto_backlog(),
            old(bud).n() - final(bud).n() <= 18 * crypto_read_len(*old(self), level, max) + 5608,
            final(self).same_streams(*old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
    {
        hide(crypto_read_bytes);
        proof {
            Connection::lemma_read_pre(*self, level, max);
        }
        self.read_crx_b(level, max, out, Tracked(bud));
        proof {
            Connection::lemma_read_done_same(*old(self), *self, level, max, out@.len(), out@);
            reveal(Connection::same_streams);
        }
    }

    /// The connection's clock is the turn's.
    fn turn_to(&mut self, now: u64)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            *final(self) == (Connection { now: crate::api_spec::ld_run::clamped(now, old(self).now), ..*old(self) }),
            forall|k: PacketKind| #[trigger] final(self).crypto_end_spec(k) == old(self).crypto_end_spec(k),
            forall|k: PacketKind| #[trigger] final(self).crypto_held(k) == old(self).crypto_held(k),
            forall|k: PacketKind| #[trigger] final(self).crypto_base_spec(k) == old(self).crypto_base_spec(k),
            forall|k: PacketKind, p: nat| #[trigger] final(self).crypto_received(k, p) == old(self).crypto_received(k, p),
            final(self).wf(),
            final(self).settled(),
    {
        proof { reveal(parts::wf_parts); }
        if now > self.now {
            self.now = now;
        }
    }

    /// `backlog_step_body_b`'s progress: the pump frees a record when it has work, else leaves the recovery as it was, so the 1-RTT
    /// records left are still there for the move, which lowers the weight (split for the rlimit).
    proof fn lemma_bstep_weighs(c0: Connection, c2: Connection, c3: Connection, c4: Connection)
        requires
            c2.rs == c0.rs,
            c2.phase_spec() == c0.phase_spec(),
            c3.phase_spec() == c2.phase_spec(),
            c3.rec_w() <= c2.rec_w(),
            c2.rec_pump_spec() ==> c3.rec_w() < c2.rec_w(),
            super::rec_room::pump_round(c2.rs, c3.rs),
            c4.rec_w() <= c3.rec_w(),
            c3.rec_left_spec() ==> c4.rec_w() < c3.rec_w(),
        ensures
            c4.rec_w() <= c0.rec_w(),
            c0.rec_backlog_spec() ==> c4.rec_w() < c0.rec_w(),
    {
        Connection::lemma_rec_same(c0, c2);
        c0.lemma_rec_parts();
        c2.lemma_rec_parts();
        c3.lemma_rec_parts();
        if !c2.rec_pump_spec() {
            assert(c3.rs.view() == c2.rs.view());
            assert(c3.rec_left_spec() == c2.rec_left_spec());
        }
    }

    /// `backlog_step_body_b`'s recovery pump keeps the CRYPTO streams (split for the rlimit).
    proof fn lemma_bstep_kept(c0: Connection, c2: Connection, c3: Connection, c4: Connection)
        requires
            c2.crypto_kept(c0),
            c3 == (Connection {
                streams: c3.streams,
                ctx_i: c3.ctx_i,
                ctx_h: c3.ctx_h,
                hs_done: c3.hs_done,
                peer_cids: c3.peer_cids,
                local_cids: c3.local_cids,
                rs: c3.rs,
                ..c2
            }),
            c3.written_same(c2),
            c4 == (Connection { rs: c4.rs, ..c3 }),
            c4.rs.ld() == c3.rs.ld() || crate::api_spec::ld_heard::did_one(c3.rs.ld(), c4.rs.ld(), crate::api_spec::ld_run::LdAct::Discard {
                k: PacketKind::OneRtt,
            }),
        ensures
            c4.crypto_kept(c0),
            drained_kept(c4, c2),
            c4.crypto_backlog() == c2.crypto_backlog(),
            c4.crypto_td_total() == c2.crypto_td_total(),
            c4.out_log() == c2.out_log(),
            c4.phase_spec() == c2.phase_spec(),
            c4.close_spec() == c2.close_spec() && c4.closes() == c2.closes(),
            forall|k: PacketKind| #[trigger] c4.crypto_end_spec(k) == c2.crypto_end_spec(k),
            forall|k: PacketKind| #[trigger] c4.crypto_held(k) == c2.crypto_held(k),
            forall|k: PacketKind| #[trigger] c4.crypto_contiguous_spec(k) == c2.crypto_contiguous_spec(k),
            forall|k: PacketKind| #[trigger] c4.crypto_base_spec(k) == c2.crypto_base_spec(k),
            forall|k: PacketKind, p: nat| #[trigger] c4.crypto_received(k, p) == c2.crypto_received(k, p),
            forall|k: PacketKind| #[trigger] c4.live(k) == c2.live(k),
            c4.peer_tp_known_spec() == c2.peer_tp_known_spec(),
    {
        if c4.rs.ld() != c3.rs.ld() {
            lemma_crypt_did(c3.ctx_i, c3.ctx_h, c3.rs.ld(), c4.rs.ld(), crate::api_spec::ld_run::LdAct::Discard { k: PacketKind::OneRtt });
        }
        Connection::lemma_rec_pump_frame(c2, c4);
        Connection::lemma_crypto_kept_trans(c0, c2, c4);
    }

    #[verifier::spinoff_prover]
    pub(super) fn backlog_step_body_b(&mut self, now: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_bstep(),
        ensures
            final(bud).asked() <= old(bud).asked() + 6 * crate::avl::node_bytes::<()>() + B_PUMP + crate::conn::rec_ask(),
            Connection::ins_kept(*old(self), *final(self)),
            // The frame (G2): the delivery, the teardown and the recovery pump's fields only.
            *final(self) == (Connection {
                streams: final(self).streams,
                events: final(self).events,
                dead: final(self).dead,
                crx_i: final(self).crx_i,
                crx_h: final(self).crx_h,
                crx_1: final(self).crx_1,
                ctx_i: final(self).ctx_i,
                ctx_h: final(self).ctx_h,
                hs_done: final(self).hs_done,
                peer_cids: final(self).peer_cids,
                local_cids: final(self).local_cids,
                rs: final(self).rs,
                now: crate::api_spec::ld_run::clamped(now, old(self).now),
                ..*old(self)
            }),
            final(self).local_cids.reset_key_spec() == old(self).local_cids.reset_key_spec(),
            final(self).local_cids.ever_spec() == old(self).local_cids.ever_spec(),
            done_kept(old(self).hs_done, final(self).hs_done),
            final(self).peer_cids.entries() == old(self).peer_cids.entries(),
            final(self).hs_done == done_report(old(self).hs_done, crate::api::recovery::pump_report(old(self).rs.view())),
            ids_report(old(self).peer_cids, old(self).local_cids, crate::api::recovery::pump_report(old(self).rs.view()), final(self).peer_cids, final(self).local_cids),
            super::told_report(old(self).streams, crate::api::recovery::pump_report(old(self).rs.view()), final(self).streams),
            final(self).wf(),
            final(self).settled(),
            old(self).crypto_td_total() > 0 ==> final(self).crypto_backlog() < old(self).crypto_backlog(),
            old(self).crypto_td_total() > 0 ==> final(self).crypto_td_total() < old(self).crypto_td_total(),
            final(self).crypto_td_total() <= old(self).crypto_td_total(),
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes(),
            forall|k: PacketKind| #[trigger] final(self).crypto_end_spec(k) == old(self).crypto_end_spec(k),
            forall|k: PacketKind| #[trigger] final(self).crypto_held(k) == old(self).crypto_held(k),
            forall|k: PacketKind| #[trigger] final(self).crypto_contiguous_spec(k) == old(self).crypto_contiguous_spec(k),
            forall|k: PacketKind| #[trigger] final(self).crypto_base_spec(k) == old(self).crypto_base_spec(k),
            forall|k: PacketKind, p: nat| #[trigger] final(self).crypto_received(k, p) == old(self).crypto_received(k, p),
            forall|k: PacketKind| #[trigger] final(self).live(k) == old(self).live(k),
            final(self).peer_tp_known_spec() == old(self).peer_tp_known_spec(),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(self).stream_backlog() ==> final(self).rx_measure() < old(self).rx_measure(),
            // The send side's teardown (D10 (e)): a CRYPTO send context's slot or a closed connection's streams.
            old(self).crypto_td_total() == 0 && old(self).td_pending() ==> final(self).rx_measure() < old(
                self,
            ).rx_measure(),
            old(bud).n() - final(bud).n() <= c_bstep(),
            Connection::streams_delivered(*old(self), *final(self)),
            old(self).streams is None ==> final(self).streams is None && final(self).events == old(self).events,
            Connection::ev_load(*old(self), *final(self)) <= B_PUMP as nat + 1,
            crate::api_spec::ld_heard::pumped(old(self).rs.ld(), final(self).rs.ld(), old(self).peer_mad_spec(), old(self).phase_spec() is Closed),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rec_w() <= old(self).rec_w(),
            old(self).rec_backlog_spec() ==> final(self).rec_w() < old(self).rec_w(),
            Connection::pns_kept(*final(self), *old(self)),
            Connection::ids_left(*old(self), *final(self)),
            // Closed teardown: a Closed connection's 1-RTT records are all moved.
            !final(self).rec_left_spec(),
    {
        let ghost c0 = *self;
        self.deliver_streams_b(Tracked(bud));
        let ghost c1 = *self;
        self.free_teardown_body_b(Tracked(bud));
        let ghost c2 = *self;
        proof {
            Connection::lemma_pump_frame(c0, c1);
            Connection::lemma_bstep_split();
        }
        self.pump_rec_b(Tracked(bud));
        let ghost c3 = *self;
        proof {
            assert(c2.rs == c0.rs && c2.peer_mad_spec() == c0.peer_mad_spec());
        }
        // N8: a Closed connection's 1-RTT records move to the teardown (`retire_rs_one_rtt_b`).
        self.retire_rs_one_rtt_b(Tracked(bud));
        proof {
            Connection::lemma_pns_trans(c0, c1, c2);
            Connection::lemma_pns_trans(c0, c2, c3);
            Connection::lemma_pns_trans(c0, c3, *self);
            Connection::lemma_bstep_kept(c0, c2, c3, *self);
            Connection::lemma_bstep_weighs(c0, c2, c3, *self);
            Connection::lemma_delivered_quiet(c0, c1, *self);
            super::lemma_told_report_same(c0.streams, c2.streams, crate::api::recovery::pump_report(c0.rs.view()), c3.streams);
        }
        self.turn_to(now);
    }

    #[verifier::spinoff_prover]
    pub(super) fn deliver_streams_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_dsome(),
        ensures
            final(bud).asked() <= old(bud).asked() + 6 * crate::avl::node_bytes::<()>() + B_PUMP,
            final(self).wf(),
            final(self).settled(),
            *final(self) == (Connection { streams: final(self).streams, events: final(self).events, ..*old(self) }),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(self).stream_backlog() ==> final(self).rx_measure() < old(self).rx_measure(),
            old(bud).n() - final(bud).n() <= c_dsome(),
            Connection::streams_delivered(*old(self), *final(self)),
            super::streams_told(old(self).streams, final(self).streams),
            old(self).streams is None ==> final(self).streams is None && final(self).events == old(self).events,
            // QS-G (G9): the events queued weigh at most the pump's budget plus one.
            Connection::ev_load(*old(self), *final(self)) <= B_PUMP as nat + 1,
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost o = *self;
        // No streams: nothing is delivered or reaped, so nothing is ticked.
        match &mut self.streams {
            Some(s) => s.deliver_some_b(B_PUMP, &mut self.events, Tracked(bud)),
            None => {},
        }
        proof {
            Connection::lemma_streams_conn(o, *self);
            Connection::lemma_ev_plain(o, *self);
            if o.streams is None {
                crate::streams::lemma_ev_load_none(o.events@);
            }
        }
    }

    pub(super) fn free_teardown_body_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= B_PUMP,
        ensures
            final(bud).asked() <= old(bud).asked(),
            Connection::ins_kept(*old(self), *final(self)),
            // The frame (G2): only the CRYPTO teardown slots and `dead` move.
            *final(self) == (Connection {
                crx_i: final(self).crx_i,
                crx_h: final(self).crx_h,
                crx_1: final(self).crx_1,
                ctx_i: final(self).ctx_i,
                ctx_h: final(self).ctx_h,
                dead: final(self).dead,
                ..*old(self)
            }),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(self).crypto_td_total() == 0 && old(self).td_pending() ==> final(self).rx_measure() < old(
                self,
            ).rx_measure(),
            final(self).wf(),
            final(self).settled(),
            old(bud).n() - final(bud).n() <= B_PUMP,
            old(self).crypto_td_total() > 0 ==> final(self).crypto_backlog() < old(self).crypto_backlog(),
            old(self).crypto_td_total() > 0 ==> final(self).crypto_td_total() < old(self).crypto_td_total(),
            final(self).crypto_td_total() <= old(self).crypto_td_total(),
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes(),
            forall|k: PacketKind| #[trigger] final(self).crypto_end_spec(k) == old(self).crypto_end_spec(k),
            forall|k: PacketKind| #[trigger] final(self).crypto_held(k) == old(self).crypto_held(k),
            forall|k: PacketKind| #[trigger] final(self).crypto_contiguous_spec(k) == old(self).crypto_contiguous_spec(k),
            forall|k: PacketKind| #[trigger] final(self).crypto_base_spec(k) == old(self).crypto_base_spec(k),
            forall|k: PacketKind, p: nat| #[trigger] final(self).crypto_received(k, p) == old(self).crypto_received(k, p),
            forall|k: PacketKind| #[trigger] final(self).live(k) == old(self).live(k),
            final(self).peer_tp_known_spec() == old(self).peer_tp_known_spec(),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            final(self).rs == old(self).rs,
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
            old(self).td_pending() ==> final(self).td_units() < old(self).td_units(),
    {
        let ghost c0 = *self;
        if self.crx_i.has_td() || self.crx_h.has_td() || self.crx_1.has_td() {
            self.free_crx_b(Tracked(bud))
        } else {
            proof {
                reveal(parts::wf_parts);
                reveal(crate::crx::crx_ok);
                lemma_backlog3(old(self).crx_i, old(self).crx_h, old(self).crx_1);
            }
            self.free_send_td_b(Tracked(bud));
            proof {
                Connection::lemma_td_frame(c0, *self);
            }
        }
    }

    /// Every teardown slot freed (docs/rca/2026-12-29-closed-drained-one-entry-a-pump.md): `free_teardown_body_b` until none is pending, at most
    /// `td_units_max` steps of `B_PUMP` each.
    #[verifier::spinoff_prover]
    pub(super) fn free_closed_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_free_closed(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            Connection::ins_kept(*old(self), *final(self)),
            *final(self) == (Connection {
                crx_i: final(self).crx_i,
                crx_h: final(self).crx_h,
                crx_1: final(self).crx_1,
                ctx_i: final(self).ctx_i,
                ctx_h: final(self).ctx_h,
                dead: final(self).dead,
                ..*old(self)
            }),
            final(self).wf(),
            final(self).settled(),
            !final(self).td_pending(),
            Self::free_teardown_ensures_b(*old(self), *final(self)),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            old(self).closed_retired() ==> final(self).closed_retired(),
            old(bud).n() - final(bud).n() <= c_free_closed(),
    {
        let ghost c0 = *self;
        let ghost b0 = *bud;
        proof {
            c0.lemma_td_units();
            reveal(parts::wf_parts);
        }
        while self.crx_i.has_td() || self.crx_h.has_td() || self.crx_1.has_td() || self.ctx_i.has_td()
            || self.ctx_h.has_td() || self.dead.is_some()
            invariant
                self.wf(),
                self.settled(),
                bud.asked() <= b0.asked(),
                c0.td_units() <= td_units_max(),
                self.td_units() <= c0.td_units(),
                b0.n() >= c_free_closed(),
                bud.n() >= b0.n() - (c0.td_units() - self.td_units()) * B_PUMP,
                Connection::ins_kept(c0, *self),
                *self == (Connection {
                    crx_i: self.crx_i,
                    crx_h: self.crx_h,
                    crx_1: self.crx_1,
                    ctx_i: self.ctx_i,
                    ctx_h: self.ctx_h,
                    dead: self.dead,
                    ..c0
                }),
                *self == c0 || Self::free_teardown_ensures_b(c0, *self),
                Connection::rs_kept(c0, *self),
                self.ctx_i.wf(),
                self.ctx_h.wf(),
                self.rs == c0.rs,
                c0.closed_retired() ==> self.closed_retired(),
            decreases self.td_units(),
        {
            let ghost s = *self;
            proof {
                s.lemma_td_units();
                assert(s.td_pending());
                lemma_free_room(c0.td_units(), s.td_units(), td_units_max(), B_PUMP as nat);
            }
            self.free_teardown_body_b(Tracked(bud));
            proof {
                lemma_free_spent(c0.td_units(), s.td_units(), self.td_units(), B_PUMP as nat);
                Self::lemma_free_trans(c0, s, *self);
                Connection::lemma_rs_kept_trans(c0, s, *self);
                reveal(parts::wf_parts);
                Connection::lemma_retired_same(s, *self);
            }
        }
        proof {
            lemma_free_spent(c0.td_units(), self.td_units(), 0, B_PUMP as nat);
            lemma_free_all(c0.td_units(), self.td_units(), td_units_max(), B_PUMP as nat);
            lemma_rs_kept_view(c0, *self);
            if *self == c0 {
                assert(!c0.td_pending());
                c0.lemma_free_refl();
            }
        }
    }

    /// `free_teardown_body_b` on a CRYPTO receive level's teardown slot (split for the rlimit).
    #[verifier::spinoff_prover]
        /// A connection with nothing pending is as `free_teardown` leaves it.
    proof fn lemma_free_refl(&self)
        requires
            self.wf(),
            self.settled(),
            !self.td_pending(),
        ensures
            Self::free_teardown_ensures_b(*self, *self),
    {
    }

    /// Teardown steps compose: from `a`, none or some of them to `b`, then one.
    #[verifier::spinoff_prover]
    proof fn lemma_free_trans(a: Connection, b: Connection, c: Connection)
        requires
            a == b || Self::free_teardown_ensures_b(a, b),
            Self::free_teardown_ensures_b(b, c),
        ensures
            Self::free_teardown_ensures_b(a, c),
    {
        if a != b {
            Connection::lemma_crypto_kept_trans(a, b, c);
            assert(forall|k: PacketKind| #[trigger] crypto_drained(a, k) ==> crypto_drained(c, k)) by {
                assert forall|k: PacketKind| #[trigger] crypto_drained(a, k) implies crypto_drained(c, k) by {
                    assert(crypto_drained(b, k));
                }
            }
            lemma_backlog3(b.crx_i, b.crx_h, b.crx_1);
            lemma_backlog3(c.crx_i, c.crx_h, c.crx_1);
        }
    }

fn free_crx_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= B_PUMP,
            old(self).crx_i.td_nodes() > 0 || old(self).crx_h.td_nodes() > 0 || old(self).crx_1.td_nodes() > 0,
        ensures
            final(bud).asked() <= old(bud).asked(),
            Connection::ins_kept(*old(self), *final(self)),
            *final(self) == (Connection { crx_i: final(self).crx_i, crx_h: final(self).crx_h, crx_1: final(self).crx_1, ..*old(self) }),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(self).crypto_td_total() == 0 && old(self).td_pending() ==> final(self).rx_measure() < old(
                self,
            ).rx_measure(),
            final(self).wf(),
            final(self).settled(),
            old(bud).n() - final(bud).n() <= B_PUMP,
            old(self).crypto_td_total() > 0 ==> final(self).crypto_backlog() < old(self).crypto_backlog(),
            old(self).crypto_td_total() > 0 ==> final(self).crypto_td_total() < old(self).crypto_td_total(),
            final(self).crypto_td_total() <= old(self).crypto_td_total(),
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes(),
            forall|k: PacketKind| #[trigger] final(self).crypto_end_spec(k) == old(self).crypto_end_spec(k),
            forall|k: PacketKind| #[trigger] final(self).crypto_held(k) == old(self).crypto_held(k),
            forall|k: PacketKind| #[trigger] final(self).crypto_contiguous_spec(k) == old(self).crypto_contiguous_spec(k),
            forall|k: PacketKind| #[trigger] final(self).crypto_base_spec(k) == old(self).crypto_base_spec(k),
            forall|k: PacketKind, p: nat| #[trigger] final(self).crypto_received(k, p) == old(self).crypto_received(k, p),
            forall|k: PacketKind| #[trigger] final(self).live(k) == old(self).live(k),
            final(self).peer_tp_known_spec() == old(self).peer_tp_known_spec(),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            final(self).rs == old(self).rs,
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
            final(self).td_units() < old(self).td_units(),
    {
        proof { reveal(parts::wf_parts); }
        proof {
            reveal(crate::crx::crx_ok);
        }
        if self.crx_i.has_td() {
            self.crx_i.free_some_b(Tracked(bud))
        } else if self.crx_h.has_td() {
            self.crx_h.free_some_b(Tracked(bud))
        } else {
            self.crx_1.free_some_b(Tracked(bud))
        }
        proof {
            lemma_backlog3(old(self).crx_i, old(self).crx_h, old(self).crx_1);
            lemma_backlog3(self.crx_i, self.crx_h, self.crx_1);
        }
    }

    pub(super) fn free_send_td_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= B_PUMP,
        ensures
            final(bud).asked() <= old(bud).asked(),
            final(self).written_same(*old(self)),
            final(self).wf(),
            final(self).settled(),
            *final(self) == (Connection { ctx_i: final(self).ctx_i, ctx_h: final(self).ctx_h, dead: final(self).dead, ..*old(self) }),
            final(self).ctx_i.flight_spec() == old(self).ctx_i.flight_spec(),
            final(self).ctx_h.flight_spec() == old(self).ctx_h.flight_spec(),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(self).td_pending() && old(self).crypto_td_total() == 0 ==> final(self).rx_measure() < old(
                self,
            ).rx_measure(),
            old(bud).n() - final(bud).n() <= B_PUMP,
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
            old(self).td_pending() && old(self).crypto_td_total() == 0 ==> final(self).td_units() < old(self).td_units(),
    {
        proof { reveal(parts::wf_parts); }
        if self.ctx_i.has_td() {
            self.reap_ctx_i_b(Tracked(bud))
        } else if self.ctx_h.has_td() {
            self.reap_ctx_h_b(Tracked(bud))
        } else {
            self.reap_dead_b(Tracked(bud))
        }
    }

    pub(super) fn reap_ctx_i_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).ctx_i.td_nodes() > 0,
            old(bud).n() >= B_PUMP,
        ensures
            final(bud).asked() <= old(bud).asked(),
            final(self).written_same(*old(self)),
            final(self).wf(),
            final(self).settled(),
            *final(self) == (Connection { ctx_i: final(self).ctx_i, ctx_h: final(self).ctx_h, dead: final(self).dead, ..*old(self) }),
            final(self).ctx_i.flight_spec() == old(self).ctx_i.flight_spec(),
            final(self).ctx_h.flight_spec() == old(self).ctx_h.flight_spec(),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(self).td_pending() && old(self).crypto_td_total() == 0 ==> final(self).rx_measure() < old(
                self,
            ).rx_measure(),
            old(bud).n() - final(bud).n() <= B_PUMP,
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
            final(self).td_units() < old(self).td_units(),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            assert(crate::avl::c_pop() * 127 + 2 <= B_PUMP);
        }
        let ghost c0 = *self;
        self.ctx_i.reap_b(B_PUMP, Tracked(bud));
        proof {
            self.ctx_i.lemma_same_but_td(c0.ctx_i);
            lemma_grew_refl(c0.rs.ld());
            lemma_crypt_step(c0.ctx_i, c0.ctx_h, c0.rs.ld(), self.ctx_i, self.ctx_h, c0.rs.ld());
            Connection::lemma_ctx_frame(c0, *self);
            Connection::lemma_ctx_measure(c0, *self);
        }
    }

    pub(super) fn reap_ctx_h_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).ctx_h.td_nodes() > 0,
            old(bud).n() >= B_PUMP,
        ensures
            final(bud).asked() <= old(bud).asked(),
            final(self).written_same(*old(self)),
            final(self).wf(),
            final(self).settled(),
            *final(self) == (Connection { ctx_i: final(self).ctx_i, ctx_h: final(self).ctx_h, dead: final(self).dead, ..*old(self) }),
            final(self).ctx_i.flight_spec() == old(self).ctx_i.flight_spec(),
            final(self).ctx_h.flight_spec() == old(self).ctx_h.flight_spec(),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(self).td_pending() && old(self).crypto_td_total() == 0 ==> final(self).rx_measure() < old(
                self,
            ).rx_measure(),
            old(bud).n() - final(bud).n() <= B_PUMP,
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
            final(self).td_units() < old(self).td_units(),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            assert(crate::avl::c_pop() * 127 + 2 <= B_PUMP);
        }
        let ghost c0 = *self;
        self.ctx_h.reap_b(B_PUMP, Tracked(bud));
        proof {
            self.ctx_h.lemma_same_but_td(c0.ctx_h);
            lemma_grew_refl(c0.rs.ld());
            lemma_crypt_step(c0.ctx_i, c0.ctx_h, c0.rs.ld(), self.ctx_i, self.ctx_h, c0.rs.ld());
            Connection::lemma_ctx_frame(c0, *self);
            Connection::lemma_ctx_measure(c0, *self);
        }
    }

    pub(super) fn reap_dead_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).ctx_i.td_nodes() == 0,
            old(self).ctx_h.td_nodes() == 0,
            old(bud).n() >= B_PUMP,
        ensures
            final(bud).asked() <= old(bud).asked(),
            final(self).written_same(*old(self)),
            final(self).wf(),
            final(self).settled(),
            *final(self) == (Connection { ctx_i: final(self).ctx_i, ctx_h: final(self).ctx_h, dead: final(self).dead, ..*old(self) }),
            final(self).ctx_i.flight_spec() == old(self).ctx_i.flight_spec(),
            final(self).ctx_h.flight_spec() == old(self).ctx_h.flight_spec(),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(self).td_pending() && old(self).crypto_td_total() == 0 ==> final(self).rx_measure() < old(
                self,
            ).rx_measure(),
            old(bud).n() - final(bud).n() <= B_PUMP,
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
            old(self).td_pending() && old(self).crypto_td_total() == 0 ==> final(self).td_units() < old(self).td_units(),
    {
        let empty = match &self.dead {
            Some(d) => d.is_empty(),
            None => false,
        };
        if empty {
            self.drop_dead_b(Tracked(bud))
        } else {
            self.step_dead_b(Tracked(bud))
        }
    }

    pub(super) fn drop_dead_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).dead matches Some(d) && d.len_spec() == 0,
            old(bud).n() >= B_PUMP,
        ensures
            final(bud).asked() <= old(bud).asked(),
            final(self).written_same(*old(self)),
            final(self).wf(),
            final(self).settled(),
            *final(self) == (Connection { ctx_i: final(self).ctx_i, ctx_h: final(self).ctx_h, dead: final(self).dead, ..*old(self) }),
            final(self).ctx_i.flight_spec() == old(self).ctx_i.flight_spec(),
            final(self).ctx_h.flight_spec() == old(self).ctx_h.flight_spec(),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(self).td_pending() && old(self).crypto_td_total() == 0 ==> final(self).rx_measure() < old(
                self,
            ).rx_measure(),
            old(bud).n() - final(bud).n() <= B_PUMP,
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
            final(self).td_units() < old(self).td_units(),
    {
        proof { reveal(parts::wf_ev); reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost c0 = *self;
        proof {
            self.dead->0.lemma_measure();
            self.dead->0.lemma_units();
        }
        // The emptied entry vector's free (`c_dfree() == 1`).
        tick(Tracked(bud), 1);
        self.dead = None;
        proof {
            Connection::lemma_ctx_frame(c0, *self);
            Connection::lemma_ctx_measure(c0, *self);
        }
    }

    pub(super) fn step_dead_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).ctx_i.td_nodes() == 0,
            old(self).ctx_h.td_nodes() == 0,
            !(old(self).dead matches Some(d) && d.len_spec() == 0),
            old(bud).n() >= B_PUMP,
        ensures
            final(bud).asked() <= old(bud).asked(),
            final(self).written_same(*old(self)),
            final(self).wf(),
            final(self).settled(),
            *final(self) == (Connection { ctx_i: final(self).ctx_i, ctx_h: final(self).ctx_h, dead: final(self).dead, ..*old(self) }),
            final(self).ctx_i.flight_spec() == old(self).ctx_i.flight_spec(),
            final(self).ctx_h.flight_spec() == old(self).ctx_h.flight_spec(),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(self).td_pending() && old(self).crypto_td_total() == 0 ==> final(self).rx_measure() < old(
                self,
            ).rx_measure(),
            old(bud).n() - final(bud).n() <= B_PUMP,
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
            old(self).dead is Some ==> final(self).td_units() < old(self).td_units(),
    {
        proof { reveal(parts::wf_ev); reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            assert(C_DSTEP == c_dstep()) by (compute_only);
            assert(crate::avl::c_pop() * 127 + 2 + c_dstep() <= B_PUMP);
        }
        let ghost c0 = *self;
        if let Some(d) = &mut self.dead {
            // The reaping within `B_PUMP - C_DSTEP` and the step's frees (`DeadStreams::reap`'s cost).
            d.reap_b(B_PUMP - C_DSTEP, Tracked(bud));
        }
        proof {
            Connection::lemma_ctx_frame(c0, *self);
            Connection::lemma_ctx_measure(c0, *self);
        }
    }

    /// `on_handshake_complete_body` on the Budget API.
    //= https://www.rfc-editor.org/rfc/rfc9001#section-8.1
    //# When using ALPN, endpoints MUST immediately close a connection (see
    //# Section 10.2 of [QUIC-TRANSPORT]) with a no_application_protocol TLS
    //# alert (QUIC error code 0x0178; see Section 4.8) if an application
    //# protocol is not negotiated.
    #[verifier::spinoff_prover]
    pub(super) fn on_handshake_complete_body_b(&mut self, alpn: &[u8], now: u64, rand: &[u8; RAND_LEN], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= (if !old(self).live(PacketKind::OneRtt) {
                c_complete()
            } else {
                0
            }),
        ensures
            final(bud).asked() <= old(bud).asked() + 2 * crate::conn::m_pns() + 32,
            final(self).phase_spec() is Open ==> final(self).now == old(self).now,
            old(self).now <= final(self).now <= crate::api_spec::ld_run::clamped(now, old(self).now),
            !(old(self).phase_spec() is Open) ==> final(self).complete == old(self).complete,
            // The frame (G2): `complete_checked_b`'s.
            *final(self) == (Connection {
                now: final(self).now,
                chal_used: final(self).chal_used,
                lc: final(self).lc,
                streams: final(self).streams,
                dead: final(self).dead,
                live_i: final(self).live_i,
                live_h: final(self).live_h,
                crx_i: final(self).crx_i,
                crx_h: final(self).crx_h,
                ctx_i: final(self).ctx_i,
                ctx_h: final(self).ctx_h,
                recv_i: final(self).recv_i,
                recv_h: final(self).recv_h,
                cid_updates: final(self).cid_updates,
                issued_g: final(self).issued_g,
                rs: final(self).rs,
                complete: final(self).complete,
                hs_done: final(self).hs_done,
                spin: final(self).spin,
                local_cids: final(self).local_cids,
                redraw_at: final(self).redraw_at,
                ..*old(self)
            }),
            !old(self).live(PacketKind::OneRtt) && final(self).live(PacketKind::OneRtt) ==> crate::api::recovery::rec_completed(
                old(self).rs_view()->0, final(self).rs_view()->0, old(self).live(PacketKind::Initial), old(self).live(PacketKind::Handshake)),
            final(self).hs_done == if !old(self).live(PacketKind::OneRtt) && final(self).live(PacketKind::OneRtt) { HsDone::Pending } else { old(self).hs_done },
            // CONN-IF (G1): the streams kept, or closed with no event (a close).
            Connection::streams_opened(*old(self), *final(self)),
            final(self).rx_measure() <= old(self).rx_measure(),
            Connection::ended_less(*old(self), *final(self)),
            // §8.1: an open, not yet complete connection whose ALPN is not `h3` closes with 0x0178.
            old(self).phase_spec() is Open && !old(self).live(PacketKind::OneRtt) && alpn@ != seq![0x68u8, 0x33u8]
                ==> final(self).phase_spec() is Closing
                && final(self).close_spec() == Some((false, (CRYPTO_ERROR_BASE + 0x78) as u64, Seq::<u8>::empty())),
            complete_close_ok(*old(self), *final(self), alpn@),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).closes() == old(self).closes() && final(self).owed_kept(*old(self)),
            final(self).crypto_kept(*old(self)),
            final(self).crypto_end_spec(PacketKind::Initial) == old(self).crypto_end_spec(PacketKind::Initial),
            final(self).phase_spec() is Open ==> old(self).phase_spec() is Open,
            final(self).phase_spec() is Closed ==> old(self).phase_spec() is Closed,
            final(self).phase_spec() is Draining ==> old(self).phase_spec() is Draining || old(self).phase_spec() is Open,
            drained_kept(*final(self), *old(self)),
            final(self).phase_spec() is Open ==> final(self).live(PacketKind::OneRtt),
            final(self).live(PacketKind::OneRtt) ==> crypto_drained(*final(self), PacketKind::Initial)
                && crypto_drained(*final(self), PacketKind::Handshake),
            // Initial's and Handshake's retires and the CIDs issued, only in the call that completes. Excluded: a close
            // (`close_internal`), one of the cost sweep's other sites (9b4).
            old(bud).n() - final(bud).n() <= (if !old(self).live(PacketKind::OneRtt) && final(self).live(PacketKind::OneRtt) {
                c_complete()
            } else {
                0
            }),
            Connection::rs_kept(*old(self), *final(self)),
            if final(self).complete && !old(self).complete { ld_emptied(old(self).rs.ld(), final(self).rs.ld(), old(self).live_i, old(self).live_h) } else { final(self).rs == old(self).rs },
            !old(self).complete ==> crate::api_spec::conn_paths::v_armed(final(self).view_spec()),
            !old(self).complete && final(self).phase_spec() is Open && crate::api_spec::conn_paths::v_wants_id(final(self).view_spec())
                ==> final(self).view_spec().redraw_at == crate::api_spec::conn_paths::v_at_once(final(self).view_spec().now),
            crate::api_spec::conn_paths::v_armed_kept(old(self).view_spec(), final(self).view_spec()),
            crate::api_spec::conn_paths::v_due_kept(old(self).view_spec(), final(self).view_spec()),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_op(*old(self), *final(self), rand@),
            crate::cid::ids_stay(old(self).local_cids, final(self).local_cids),
            crate::api_spec::conn_marks::local_marks(old(self).local_cids, final(self).local_cids),
            peer_ids_held(old(self).peer_cids, final(self).peer_cids),
            Connection::pns_kept(*final(self), *old(self)),
    {
        proof { reveal(parts::wf_parts); crate::cid::lemma_stay_same(self.local_cids, self.local_cids); }
        self.chal_used = 0;
        if !matches!(self.lc.phase(), Phase::Open) || self.complete {
            proof {
                reveal(crate::crx::crx_ok);
                Connection::lemma_retired_same(*old(self), *self);
            }
            proof {
                reveal(crate::api_spec::conn_paths::v_armed);
                reveal(crate::api_spec::conn_paths::v_due);
                let (a, b) = (old(self).view_spec(), self.view_spec());
                assert(b.redraw_at == a.redraw_at && b.now == a.now && b.lc == a.lc && b.live.complete == a.live.complete);
                assert(b.hs.peer_tp == a.hs.peer_tp && b.cids.local_cids == a.cids.local_cids);
                crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(a);
                crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(b);
            }
            return;
        }
        let ghost m = *self;
        self.complete_checked_b(alpn, now, rand, Ghost(*old(self)), Tracked(bud));
        let ghost k = *self;
        // an ID still short is drawn again at once, as after a datagram
        let now = self.now;
        self.arm_due();
        proof {
            reveal(crate::api_spec::conn_paths::v_armed);
            reveal(crate::api_spec::conn_paths::v_due);
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(self.view_spec());
            assert(self.view_spec().now == self.now && self.view_spec().redraw_at == self.redraw_at);
            Connection::lemma_pns_trans(*old(self), m, k);
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-8.1
    //# When using ALPN, endpoints MUST immediately close a connection (see
    //# Section 10.2 of [QUIC-TRANSPORT]) with a no_application_protocol TLS
    //# alert (QUIC error code 0x0178; see Section 4.8) if an application
    //# protocol is not negotiated.
    /// `on_handshake_complete_body_b` past its phase check (split as `complete_checked`).
    #[verifier::spinoff_prover]
    fn complete_checked_b(&mut self, alpn: &[u8], now: u64, rand: &[u8; RAND_LEN], Ghost(o): Ghost<Connection>, Tracked(bud): Tracked<&mut Budget>)
        requires
            o.wf(),
            o.settled(),
            *old(self) == (Connection { now: o.now, chal_used: old(self).chal_used, ..o }),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            !old(self).complete,
            old(bud).n() >= (if !o.live(PacketKind::OneRtt) {
                c_complete()
            } else {
                0
            }),
        ensures
            final(bud).asked() <= old(bud).asked() + 2 * crate::conn::m_pns() + 32,
            final(self).phase_spec() is Open ==> final(self).now == old(self).now,
            old(self).now <= final(self).now <= crate::api_spec::ld_run::clamped(now, old(self).now),
            // The frame (G2): `complete_open_b`'s or a close's fields, and the stamp.
            *final(self) == (Connection {
                now: final(self).now,
                chal_used: final(self).chal_used,
                lc: final(self).lc,
                streams: final(self).streams,
                dead: final(self).dead,
                live_i: final(self).live_i,
                live_h: final(self).live_h,
                crx_i: final(self).crx_i,
                crx_h: final(self).crx_h,
                ctx_i: final(self).ctx_i,
                ctx_h: final(self).ctx_h,
                recv_i: final(self).recv_i,
                recv_h: final(self).recv_h,
                cid_updates: final(self).cid_updates,
                issued_g: final(self).issued_g,
                rs: final(self).rs,
                complete: final(self).complete,
                hs_done: final(self).hs_done,
                spin: final(self).spin,
                local_cids: final(self).local_cids,
                redraw_at: final(self).redraw_at,
                ..o
            }),
            !o.live(PacketKind::OneRtt) && final(self).live(PacketKind::OneRtt) ==> crate::api::recovery::rec_completed(
                o.rs_view()->0, final(self).rs_view()->0, o.live(PacketKind::Initial), o.live(PacketKind::Handshake)),
            final(self).hs_done == if !o.live(PacketKind::OneRtt) && final(self).live(PacketKind::OneRtt) { HsDone::Pending } else { o.hs_done },
            // CONN-IF (G1): the streams kept, or closed with no event (a close).
            Connection::streams_opened(o, *final(self)),
            final(self).rx_measure() <= o.rx_measure(),
            // §8.1: an open, not yet complete connection whose ALPN is not `h3` closes with 0x0178.
            o.phase_spec() is Open && !o.live(PacketKind::OneRtt) && alpn@ != seq![0x68u8, 0x33u8]
                ==> final(self).phase_spec() is Closing
                && final(self).close_spec() == Some((false, (CRYPTO_ERROR_BASE + 0x78) as u64, Seq::<u8>::empty())),
            complete_close_ok(o, *final(self), alpn@),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == o.out_log(),
            Connection::shut_on(o, *final(self)),
            final(self).closes() == o.closes() && final(self).owed_kept(o),
            final(self).crypto_kept(o),
            final(self).crypto_end_spec(PacketKind::Initial) == o.crypto_end_spec(PacketKind::Initial),
            final(self).phase_spec() is Open ==> o.phase_spec() is Open,
            drained_kept(*final(self), o),
            final(self).phase_spec() is Open ==> final(self).live(PacketKind::OneRtt),
            final(self).live(PacketKind::OneRtt) ==> crypto_drained(*final(self), PacketKind::Initial)
                && crypto_drained(*final(self), PacketKind::Handshake),
            // Initial's and Handshake's retires and the CIDs issued, only in the call that completes. Excluded: a close
            // (`close_internal`), one of the cost sweep's other sites (9b4).
            old(bud).n() - final(bud).n() <= (if !o.live(PacketKind::OneRtt) && final(self).live(PacketKind::OneRtt) {
                c_complete()
            } else {
                0
            }),
            Connection::rs_kept(o, *final(self)),
            if final(self).complete && !o.complete { ld_emptied(o.rs.ld(), final(self).rs.ld(), o.live_i, o.live_h) } else { final(self).rs == o.rs },
            Connection::pns_kept(*final(self), *old(self)),
            // N9: the CIDs issued are `rand`'s.
            crate::api_spec::conn_paths::v_armed(final(self).view_spec()),
            Connection::n9_from(*old(self), *final(self), rand@),
            crate::cid::ids_stay(old(self).local_cids, final(self).local_cids),
            crate::api_spec::conn_marks::local_marks(old(self).local_cids, final(self).local_cids),
            peer_ids_held(old(self).peer_cids, final(self).peer_cids),
    {
        proof { reveal(parts::wf_parts); crate::cid::lemma_stay_same(self.local_cids, self.local_cids); reveal(crate::api_spec::conn_paths::v_armed); }
        // ALPN first: §8.1's close is owed whatever else is wrong.
        if let Err(c) = check_alpn(alpn) {
            proof { Budget::ask(bud, 0); }
            self.close_at(c, now);
            return;
        }
        // `streams.is_none()` is unreachable (`on_peer_params` sets both); `wf`'s `complete` clause
        // needs it, and it costs less than one more conjunct.
        if self.peer_tp.is_none() || self.streams.is_none() {
            proof { Budget::ask(bud, 0); }
            self.close_at(INTERNAL_ERROR, now);
            return;
        }
        let ghost sm = *self;
        self.complete_open_b(rand, Tracked(bud));
        proof {
            reveal(crate::crx::crx_ok);
            assert forall|k: PacketKind| #[trigger] crypto_drained(o, k) implies crypto_drained(*self, k) by {
                assert(crypto_drained(sm, k));
            }
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn complete_open_b(&mut self, rand: &[u8; RAND_LEN], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            !old(self).live(PacketKind::OneRtt),
            old(self).peer_tp is Some,
            old(self).streams is Some,
            old(bud).n() >= c_complete(),
        ensures
            final(bud).asked() <= old(bud).asked() + 2 * crate::conn::m_pns() + 32,
            // The frame (G2): the two discards, the completion flags and the issued CIDs.
            *final(self) == (Connection {
                live_i: final(self).live_i,
                live_h: final(self).live_h,
                crx_i: final(self).crx_i,
                crx_h: final(self).crx_h,
                ctx_i: final(self).ctx_i,
                ctx_h: final(self).ctx_h,
                recv_i: final(self).recv_i,
                recv_h: final(self).recv_h,
                cid_updates: final(self).cid_updates,
                issued_g: final(self).issued_g,
                rs: final(self).rs,
                complete: final(self).complete,
                hs_done: final(self).hs_done,
                spin: final(self).spin,
                local_cids: final(self).local_cids,
                redraw_at: final(self).redraw_at,
                ..*old(self)
            }),
            // CONN-IF (G1): no stream state moves.
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).crypto_kept(*old(self)),
            final(self).crypto_end_spec(PacketKind::Initial) == old(self).crypto_end_spec(PacketKind::Initial),
            final(self).phase_spec() == old(self).phase_spec(),
            drained_kept(*final(self), *old(self)),
            final(self).live(PacketKind::OneRtt),
            final(self).hs_done is Pending,
            crate::api::recovery::rec_completed(old(self).rs_view()->0, final(self).rs_view()->0,
                old(self).live(PacketKind::Initial), old(self).live(PacketKind::Handshake)),
            crypto_drained(*final(self), PacketKind::Initial) && crypto_drained(*final(self), PacketKind::Handshake),
            old(bud).n() - final(bud).n() <= c_complete(),
            Connection::rs_kept(*old(self), *final(self)),
            ld_emptied(old(self).rs.ld(), final(self).rs.ld(), old(self).live_i, old(self).live_h),
            // N9: the CIDs issued are `rand`'s.
            crate::api_spec::conn_paths::v_armed(final(self).view_spec()),
            Connection::n9_from(*old(self), *final(self), rand@),
            crate::cid::ids_stay(old(self).local_cids, final(self).local_cids),
            crate::api_spec::conn_marks::local_marks(old(self).local_cids, final(self).local_cids),
            peer_ids_held(old(self).peer_cids, final(self).peer_cids),
            Connection::pns_kept(*final(self), *old(self)),
    {
        proof { reveal(parts::wf_parts); }
        let ghost s0 = *self;
        self.discard_b(PacketKind::Initial, Tracked(bud));
        let ghost s1 = *self;
        self.discard_b(PacketKind::Handshake, Tracked(bud));
        let ghost s2 = *self;
        proof { assert(ld_drops(s0.rs.ld(), s1.rs.ld(), PacketKind::Initial, s0.live_i) && ld_drops(s1.rs.ld(), s2.rs.ld(), PacketKind::Handshake, s0.live_h)); }
        proof {
            reveal(crate::crx::crx_ok);
        }
        self.complete = true;
        proof { reveal(parts::wf_solo); reveal(parts::wf_pn); }
        proof { reveal(parts::wf_written); assert(crate::api_spec::crypto_log::log_done(self.out_log@, true)) by { reveal(crate::api_spec::crypto_log::log_done); } }
        self.hs_done = HsDone::Pending;
        // the IDs are drawn by the timer alone (`issue_cids`), due at once
        self.arm_due();
        proof {
            reveal(crate::api_spec::conn_paths::v_armed);
            reveal(Connection::moved_discard);
            reveal(Connection::moved_cids);
            reveal(crate::crx::crx_ok);
            crate::cid::lemma_stay_same(s0.local_cids, self.local_cids);
            assert forall|k: PacketKind| #[trigger] crypto_drained(*old(self), k) implies crypto_drained(*self, k) by {
                assert(crypto_drained(s0, k));
                assert(crypto_drained(s1, k));
                assert(crypto_drained(s2, k));
            }
            Connection::lemma_pns_trans(s0, s1, s2);
            assert(self.rs == s2.rs);
            if s0.burst_live() {
                assert(s2.burst_live());
                crate::api::recovery::lemma_burst_full(s2.rs.view(), s2.complete);
            }
            assert(crate::api::recovery::rec_completed(s0.rs_view()->0, s2.rs_view()->0, s0.live(PacketKind::Initial),
                s0.live(PacketKind::Handshake))) by {
                reveal(crate::api::recovery::rec_completed);
                let a = s0.rs.store(PacketKind::Initial).ents().len();
                let b = s1.rs.store(PacketKind::Handshake).ents().len();
                assert(crate::api::recovery::rec_discard_if(s0.rs_view()->0, s1.rs_view()->0, PacketKind::Initial, a,
                    s0.live(PacketKind::Initial)));
                assert(crate::api::recovery::rec_discard_if(s1.rs_view()->0, s2.rs_view()->0, PacketKind::Handshake, b,
                    s0.live(PacketKind::Handshake)));
            }
        }
    }
}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
impl Connection {
    /// Level `level`'s CRYPTO send queue capacity (0 for 1-RTT, which has none).
    pub closed spec fn crypto_cap_spec(&self, level: PacketKind) -> nat {
        match level {
            PacketKind::Initial => self.ctx_i.cap_spec(),
            PacketKind::Handshake => self.ctx_h.cap_spec(),
            PacketKind::OneRtt => 0,
        }
    }

    /// A level's CRYPTO send queue capacity is at most `CRYPTO_SEND_CAP` (`wf_parts`'s `ctxs_done` keeps both
    /// contexts' at it).
    pub proof fn lemma_crypto_cap_le(&self, level: PacketKind)
        requires
            self.wf(),
        ensures
            self.crypto_cap_spec(level) <= crate::send_stream::CRYPTO_SEND_CAP,
    {
        reveal(parts::wf_parts);
        lemma_ctx_both(*self);
    }

    /// `crypto_write` on the budget: the bytes' copy and the queue's allocation on the first write (`write_b`, R8;
    /// L-QA-1's entry-twin precedent).
    pub fn crypto_write_b(&mut self, level: PacketKind, data: &[u8], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            !(level is OneRtt),
            data@.len() <= old(self).tls_left_spec(),
            old(bud).n() >= (if data@.len() == 0 { 0 } else { 2 * data@.len() + 2 * old(self).crypto_cap_spec(level) + 1 }),
        ensures
            final(bud).asked() <= old(bud).asked() + 2 * CRYPTO_SEND_CAP,
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_crypto_write(old(self).view_spec(), final(self).view_spec()),
            conn_close_kept(old(self).view_spec(), final(self).view_spec()),
            Self::crypto_write_ensures(*old(self), *final(self), level, data),
            old(bud).n() - final(bud).n() <= (if data@.len() == 0 { 0 } else { 2 * data@.len() + 2 * old(self).crypto_cap_spec(level) + 1 }),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            conn_rec_same(old(self).view_spec(), final(self).view_spec()),
            conn_rx_ended(old(self).view_spec(), final(self).view_spec()),
            conn_owed_kept(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            self.crypto_write_body_b(level, data, Tracked(bud))
        };
        proof {
            lemma_rs_kept_view(o_rk, *self); Connection::lemma_retired_same(o_rk, *self); Connection::lemma_rx_ended_kept(o_rk, *self);
            super::bridge::lemma_bridge_phase_spec();
            super::bridge::lemma_bridge_close_spec();
            super::bridge::lemma_bridge_closes();
        }
        r_rk
    }

    pub(super) fn crypto_write_body_b(&mut self, level: PacketKind, data: &[u8], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            !(level is OneRtt),
            data@.len() <= old(self).tls_left_spec(),
            old(bud).n() >= (if data@.len() == 0 { 0 } else { 2 * data@.len() + 2 * old(self).crypto_cap_spec(level) + 1 }),
        ensures
            final(bud).asked() <= old(bud).asked() + 2 * CRYPTO_SEND_CAP,
            // The frame (G2): no other field moves.
            *final(self) == (Connection {
                ctx_i: final(self).ctx_i,
                ctx_h: final(self).ctx_h,
                tls_left: final(self).tls_left,
                tls_out: final(self).tls_out,
                ..*old(self)
            }),
            final(self).tls_left_spec() == old(self).tls_left_spec() - data@.len(),
            // The bytes are queued, all or (closed, or the level discarded) none; the other level's stay.
            final(self).crypto_written_spec(level) == if old(self).phase_spec() is Open && old(self).live(level) {
                old(self).crypto_written_spec(level) + data@
            } else {
                old(self).crypto_written_spec(level)
            },
            forall|k: PacketKind| k != level ==> #[trigger] final(self).crypto_written_spec(k) == old(self).crypto_written_spec(k),
            // RFC 9001 §4.9: so do the level's bytes, in the same case; no other level's move.
            final(self).tls_out@ == if old(self).phase_spec() is Open && old(self).live(level) {
                old(self).tls_out@.wrote(level, data@)
            } else {
                old(self).tls_out@
            },
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).crypto_kept_sent(*old(self)),
            final(self).crypto_end_spec(PacketKind::Initial) == old(self).crypto_end_spec(PacketKind::Initial),
            final(self).phase_spec() == old(self).phase_spec(),
            drained_kept(*final(self), *old(self)),
            final(self).crypto_flushed(level),
            final(self).hs_known_same(*old(self)),
            old(bud).n() - final(bud).n() <= (if data@.len() == 0 { 0 } else { 2 * data@.len() + 2 * old(self).crypto_cap_spec(level) + 1 }),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
    {
        proof {
            reveal(parts::wf_pieces);
            reveal(parts::wf_parts);
            // The bytes ever written and those TLS may still write are within `CRYPTO_SEND_CAP`, so the write fits.
            lemma_ctx_both(*self);
        }
        self.crypto_write_ctx_b(level, data, Tracked(bud));
        proof {
            reveal(parts::wf_written);
            assert(old(self).wf_written());
            lemma_log_wrote(old(self).out_log@, old(self).tls_out@, level, data@);
            lemma_grew_refl(self.rs.ld());
            lemma_crypt_step(old(self).ctx_i, old(self).ctx_h, self.rs.ld(), self.ctx_i, self.ctx_h, self.rs.ld());
            // Writes only reach a live space's context; a flush keeps the state and the sets.
            lemma_ctx_both(*old(self));
            lemma_ctx_both(*self);
        }
    }

    /// `crypto_write_body_b`'s mutation alone (split for the rlimit): the write to a live, open level's send context
    /// (it fits: `tls_left`), then the flush; only the two send contexts move, each keeping what `wf` reads of it.
    #[verifier::spinoff_prover]
    fn crypto_write_ctx_b(&mut self, level: PacketKind, data: &[u8], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).ctx_i.wf(),
            old(self).ctx_h.wf(),
            old(self).ctx_i.cap_spec() == CRYPTO_SEND_CAP,
            old(self).ctx_h.cap_spec() == CRYPTO_SEND_CAP,
            old(self).ctx_i.all_written().len() + old(self).ctx_h.all_written().len() + old(self).tls_left_spec()
                <= CRYPTO_SEND_CAP,
            !(level is OneRtt),
            data@.len() <= old(self).tls_left_spec(),
            old(bud).n() >= (if data@.len() == 0 { 0 } else { 2 * data@.len() + 2 * old(self).crypto_cap_spec(level) + 1 }),
            // A live level's context takes the write (`ctx_done`).
            old(self).live_i ==> old(self).ctx_i.reset_spec() is None && !old(self).ctx_i.fin_written_spec(),
            old(self).live_h ==> old(self).ctx_h.reset_spec() is None && !old(self).ctx_h.fin_written_spec(),
        ensures
            final(self).ctx_h.sent_end_spec() == old(self).ctx_h.sent_end_spec(),
            final(bud).asked() <= old(bud).asked() + 2 * CRYPTO_SEND_CAP,
            // The frame (G2): no other field moves.
            *final(self) == (Connection {
                ctx_i: final(self).ctx_i,
                ctx_h: final(self).ctx_h,
                tls_left: final(self).tls_left,
                tls_out: final(self).tls_out,
                ..*old(self)
            }),
            final(self).tls_left_spec() == old(self).tls_left_spec() - data@.len(),
            // The bytes are queued, all or (closed, or the level discarded) none; the other level's stay.
            final(self).crypto_written_spec(level) == if old(self).phase_spec() is Open && old(self).live(level) {
                old(self).crypto_written_spec(level) + data@
            } else {
                old(self).crypto_written_spec(level)
            },
            forall|k: PacketKind| k != level ==> #[trigger] final(self).crypto_written_spec(k) == old(self).crypto_written_spec(k),
            // RFC 9001 §4.9: so do the level's bytes, in the same case; no other level's move.
            final(self).tls_out@ == if old(self).phase_spec() is Open && old(self).live(level) {
                old(self).tls_out@.wrote(level, data@)
            } else {
                old(self).tls_out@
            },
            forall|o: nat| #[trigger] final(self).ctx_i.ackd(o) ==> old(self).ctx_i.ackd(o),
            final(self).ctx_i.wf(),
            final(self).ctx_i.cap_spec() == old(self).ctx_i.cap_spec(),
            final(self).ctx_i.ranges_held() == old(self).ctx_i.ranges_held(),
            final(self).ctx_i.td_nodes() == old(self).ctx_i.td_nodes(),
            final(self).ctx_i.td_window() == old(self).ctx_i.td_window(),
            final(self).ctx_i.state() == old(self).ctx_i.state(),
            final(self).ctx_i.flight_spec() == old(self).ctx_i.flight_spec(),
            final(self).ctx_i.reset_spec() == old(self).ctx_i.reset_spec(),
            final(self).ctx_i.fin_written_spec() == old(self).ctx_i.fin_written_spec(),
            forall|o: nat| #[trigger] final(self).ctx_h.ackd(o) ==> old(self).ctx_h.ackd(o),
            final(self).ctx_h.wf(),
            final(self).ctx_h.cap_spec() == old(self).ctx_h.cap_spec(),
            final(self).ctx_h.ranges_held() == old(self).ctx_h.ranges_held(),
            final(self).ctx_h.td_nodes() == old(self).ctx_h.td_nodes(),
            final(self).ctx_h.td_window() == old(self).ctx_h.td_window(),
            final(self).ctx_h.state() == old(self).ctx_h.state(),
            final(self).ctx_h.flight_spec() == old(self).ctx_h.flight_spec(),
            final(self).ctx_h.reset_spec() == old(self).ctx_h.reset_spec(),
            final(self).ctx_h.fin_written_spec() == old(self).ctx_h.fin_written_spec(),
            final(self).crypto_flushed(level),
            final(self).ctx_i.max_spec() == old(self).ctx_i.max_spec() && final(self).ctx_h.max_spec() == old(self).ctx_h.max_spec(),
            ctx_free(old(self).ctx_i) ==> ctx_free(final(self).ctx_i),
            ctx_free(old(self).ctx_h) ==> ctx_free(final(self).ctx_h),
            old(self).tls_out@.i == old(self).ctx_i.all_written() && old(self).tls_out@.h == old(self).ctx_h.all_written()
                ==> final(self).tls_out@ == (SpecTlsOut { i: final(self).ctx_i.all_written(), h: final(self).ctx_h.all_written(),
                    ..old(self).tls_out@ }),
            final(self).ctx_i.all_written().len() + final(self).ctx_h.all_written().len()
                <= old(self).ctx_i.all_written().len() + old(self).ctx_h.all_written().len() + data@.len(),
            old(bud).n() - final(bud).n() <= (if data@.len() == 0 { 0 } else { 2 * data@.len() + 2 * old(self).crypto_cap_spec(level) + 1 }),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
    {
        proof {
            self.ctx_i.lemma_wf();
            self.ctx_h.lemma_wf();
        }
        // An empty write queues nothing: skipped, so it takes no unit (ConnApi's `x_conn(0)`).
        if matches!(self.lc.phase(), Phase::Open) && data.len() > 0 {
            match level {
                PacketKind::Initial => if self.live_i {
                    let _ = self.ctx_i.write_b(data, false, Tracked(bud));
                    self.tls_out = Ghost(self.tls_out@.wrote(level, data@));
                },
                PacketKind::Handshake => if self.live_h {
                    let _ = self.ctx_h.write_b(data, false, Tracked(bud));
                    self.tls_out = Ghost(self.tls_out@.wrote(level, data@));
                },
                PacketKind::OneRtt => {},
            }
        }
        proof {
            if data@.len() == 0 {
                assert(self.crypto_written_spec(level) + data@ =~= self.crypto_written_spec(level));
            }
        }
        self.tls_left = Ghost((self.tls_left@ - data@.len()) as nat);
        self.crypto_flush_ctx(level);
    }

    /// `crypto_write_ctx_b`'s flush (split for the rlimit): level `level`'s send context flushed, nothing else moved.
    fn crypto_flush_ctx(&mut self, level: PacketKind)
        requires
            old(self).ctx_i.wf(),
            old(self).ctx_h.wf(),
        ensures
            *final(self) == (Connection { ctx_i: final(self).ctx_i, ctx_h: final(self).ctx_h, ..*old(self) }),
            forall|o: nat| #[trigger] final(self).ctx_i.ackd(o) ==> old(self).ctx_i.ackd(o),
            final(self).ctx_i.wf(),
            final(self).ctx_i.all_written() == old(self).ctx_i.all_written(),
            final(self).ctx_h.all_written() == old(self).ctx_h.all_written(),
            final(self).ctx_i.cap_spec() == old(self).ctx_i.cap_spec(),
            final(self).ctx_i.ranges_held() == old(self).ctx_i.ranges_held(),
            final(self).ctx_i.td_nodes() == old(self).ctx_i.td_nodes(),
            final(self).ctx_i.td_window() == old(self).ctx_i.td_window(),
            final(self).ctx_i.state() == old(self).ctx_i.state(),
            final(self).ctx_i.flight_spec() == old(self).ctx_i.flight_spec(),
            final(self).ctx_i.reset_spec() == old(self).ctx_i.reset_spec(),
            final(self).ctx_i.fin_written_spec() == old(self).ctx_i.fin_written_spec(),
            forall|o: nat| #[trigger] final(self).ctx_h.ackd(o) ==> old(self).ctx_h.ackd(o),
            final(self).ctx_h.wf(),
            final(self).ctx_h.cap_spec() == old(self).ctx_h.cap_spec(),
            final(self).ctx_h.ranges_held() == old(self).ctx_h.ranges_held(),
            final(self).ctx_h.td_nodes() == old(self).ctx_h.td_nodes(),
            final(self).ctx_h.td_window() == old(self).ctx_h.td_window(),
            final(self).ctx_h.state() == old(self).ctx_h.state(),
            final(self).ctx_h.flight_spec() == old(self).ctx_h.flight_spec(),
            final(self).ctx_h.reset_spec() == old(self).ctx_h.reset_spec(),
            final(self).ctx_h.fin_written_spec() == old(self).ctx_h.fin_written_spec(),
            final(self).crypto_flushed(level),
            final(self).ctx_i.max_spec() == old(self).ctx_i.max_spec() && final(self).ctx_h.max_spec() == old(self).ctx_h.max_spec(),
            !(level is Initial) ==> final(self).ctx_i == old(self).ctx_i,
            !(level is Handshake) ==> final(self).ctx_h == old(self).ctx_h,
            final(self).ctx_i.all_written() == old(self).ctx_i.all_written(),
            final(self).ctx_h.all_written() == old(self).ctx_h.all_written(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
            final(self).ctx_h.sent_end_spec() == old(self).ctx_h.sent_end_spec(),
    {
        // Every write is a flush point: a TLS message goes at the next transmission (D10 (c)).
        match level {
            PacketKind::Initial => self.ctx_i.flush(),
            PacketKind::Handshake => self.ctx_h.flush(),
            PacketKind::OneRtt => {},
        }
    }
}

/// The teardown's charge: a step of `B_PUMP` for each of `td_units_max`.
pub open spec fn c_free_closed() -> nat {
    td_units_max() * B_PUMP as nat
}

proof fn lemma_free_room(u0: nat, u: nat, most: nat, per: nat)
    requires
        1 <= u <= u0 <= most,
    ensures
        (u0 - u) * per + per <= most * per,
{
    assert((u0 - u) * per + per <= most * per) by (nonlinear_arith)
        requires
            1 <= u <= u0 <= most,
    ;
}

proof fn lemma_free_spent(u0: nat, u: nat, u2: nat, per: nat)
    requires
        u2 <= u <= u0,
    ensures
        u2 < u ==> (u0 - u) * per + per <= (u0 - u2) * per,
        (u0 - u) * per <= (u0 - u2) * per,
{
    assert(u2 < u ==> (u0 - u) * per + per <= (u0 - u2) * per) by (nonlinear_arith)
        requires
            u2 <= u <= u0,
    ;
    assert((u0 - u) * per <= (u0 - u2) * per) by (nonlinear_arith)
        requires
            u2 <= u <= u0,
    ;
}

proof fn lemma_free_all(u0: nat, u: nat, most: nat, per: nat)
    requires
        u <= u0 <= most,
    ensures
        (u0 - u) * per <= most * per,
{
    assert((u0 - u) * per <= most * per) by (nonlinear_arith)
        requires
            u <= u0 <= most,
    ;
}

} // verus!
