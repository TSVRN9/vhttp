//! The TLS boundary.

use super::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::conn::frame_crypto_drop;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_step::{frame_backlog_step, frame_crypto_read, frame_crypto_write, frame_discard_closed, frame_on_handshake_complete, frame_on_peer_params, frame_on_tls_alert};

verus! {

broadcast use crate::crx::lemma_crx_ok_closed;

impl Connection {
    /// A Closed connection's Initial and Handshake spaces are discarded (RFC 9000 §10.2: nothing is sent or
    /// processed after the closing or draining period): their send contexts' sets move to their teardown slots
    /// (`SendStream::retire`) and their stores to theirs, so the shell frees them through `backlog_step` before it
    /// drops the connection, not in its destructor. A no-op on a connection not Closed. Its cost: at most two discards'
    /// retires. Excluded, as `discard` names them: each space's in-flight drain (`drain_inflight`, at most
    /// `MAX_INFLIGHT` records moved) and recovery reset (`on_space_discarded`), the old receive state's drop
    /// (`RecvPns::new` replacing `recv_i`/`recv_h`) and the CID update's push (Q27): the cost sweep's other sites
    /// (docs/rca/2026-11-12-cost-sweep.md, owner 9b4).
    pub fn discard_closed(&mut self) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            Self::discard_closed_ensures(*old(self), *final(self), r),
            final(self).budgeted() == old(self).budgeted(),
    {
        self.discard_closed_body()
    }

    #[verifier::spinoff_prover]
    pub(super) fn discard_closed_body(&mut self) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).close_spec() == old(self).close_spec(),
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
            r@ <= 2 * (crate::avl::c_join2() * 127 + 1 + c_sfree()) + c_one_rtt_retire(),
            final(self).budgeted() == old(self).budgeted(),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        if !matches!(self.lc.phase(), Phase::Closed) {
            return Ghost(0);
        }
        let ghost s0 = *self;
        let Ghost(c1) = self.discard(PacketKind::Initial);
        let ghost s1 = *self;
        let Ghost(c2) = self.discard(PacketKind::Handshake);
        let ghost s2 = *self;
        self.retire_one_rtt();
        let ghost mut work: nat = 0;
        proof {
            work = work + c1 + c2 + c_one_rtt_retire();
            Connection::lemma_one_rtt_retired(s2, *self);
            Connection::lemma_crypto_kept_trans(s0, s1, s2);
            Connection::lemma_crypto_kept_trans(s0, s2, *self);
            assert forall|k: PacketKind| #[trigger] crypto_drained(s0, k) implies crypto_drained(*self, k) by {
                assert(crypto_drained(s1, k));
                assert(crypto_drained(s2, k));
            }
            Connection::lemma_crypto_kept_elim(*self, s0);
            lemma_ctx_both(*self);
        }
        Ghost(work)
    }

    /// A connection no longer open: every level's unread in-order CRYPTO bytes are dropped, since
    /// TLS is fed nothing more after a close (RFC 8446 §6.2). The ends and the received history
    /// stay, for RFC 9001 §4.1.3.
    #[verifier::spinoff_prover]
    pub fn crypto_drop(&mut self) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).settled(),
            !(old(self).phase_spec() is Open),
        ensures
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).close_spec() == old(self).close_spec(),
            forall|k: PacketKind| #[trigger] final(self).live(k) == old(self).live(k),
            forall|k: PacketKind| #[trigger] final(self).crypto_end_spec(k) == old(self).crypto_end_spec(k),
            forall|k: PacketKind, p: nat| #[trigger] final(self).crypto_received(k, p) == old(self).crypto_received(k, p),
            final(self).crypto_kept(*old(self)),
            crypto_all_drained(*final(self)),
            forall|k: PacketKind| #[trigger] final(self).crypto_held(k) == 0,
            // Three retires.
            r@ <= 3 * (crate::avl::c_join2() * 127 + 1),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        hide(crate::reassembly::rfc_received);
        hide(crate::reassembly::rfc_contiguous);
        proof { reveal(parts::wf_parts); }
        proof {
            reveal(crate::crx::crx_ok);
            self.crx_i.lemma_wf();
            self.crx_h.lemma_wf();
            self.crx_1.lemma_wf();
        }
        // Each store moves to its teardown slot, no byte copied or freed here (`free_teardown`).
        let Ghost(c1) = self.crx_i.retire();
        let Ghost(c2) = self.crx_h.retire();
        let Ghost(c3) = self.crx_1.retire();
        let ghost mut work: nat = 0;
        proof {
            work = work + c1 + c2 + c3;
        }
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
        Ghost(work)
    }

    /// Moves `min(max, unread)` of `level`'s in-order CRYPTO bytes into the empty `out`, an exact buffer for them
    /// (`crypto_read_len`); nothing once the connection is no longer open.
    pub fn crypto_read(&mut self, level: PacketKind, max: u64, out: &mut CapVec<u8>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(out).wf(),
            old(out)@.len() == 0,
            old(out).cap() >= crypto_read_len(*old(self), level, max),
        ensures
            Self::crypto_read_ensures(*old(self), *final(self), level, max, *old(out), *final(out), r),
            final(self).budgeted() == old(self).budgeted(),
    {
        self.crypto_read_body(level, max, out)
    }

    #[verifier::spinoff_prover]
    pub(super) fn crypto_read_body(&mut self, level: PacketKind, max: u64, out: &mut CapVec<u8>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(out).wf(),
            old(out)@.len() == 0,
            old(out).cap() >= crypto_read_len(*old(self), level, max),
        ensures
            final(out)@ == crypto_read_bytes(*old(self), level, final(out)@.len()),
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
            r@ <= 18 * crypto_read_len(*old(self), level, max) + 5608,
            final(self).budgeted() == old(self).budgeted(),
    {
        // The bound needs only `lemma_wf`; unfolded, these make a missing fact an rlimit failure.
        hide(crate::reassembly::rfc_received);
        hide(crate::reassembly::rfc_contiguous);
        if !matches!(self.lc.phase(), Phase::Open) {
            proof {
                reveal(Connection::read_same);
                assert(out@ =~= crypto_read_bytes(*self, level, 0));
            }
            return Ghost(0);
        }
        let ghost c0 = *self;
        let Ghost(c) = self.read_open(level, max, out);
        proof {
            reveal(Connection::same_streams);
        }
        Ghost(c)
    }

    /// `crypto_read` on an open connection (split from it for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn read_open(&mut self, level: PacketKind, max: u64, out: &mut CapVec<u8>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).phase_spec() is Open,
            old(out).wf(),
            old(out)@.len() == 0,
            old(out).cap() >= crypto_read_len(*old(self), level, max),
        ensures
            final(out)@ == crypto_read_bytes(*old(self), level, final(out)@.len()),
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
            r@ <= 18 * crypto_read_len(*old(self), level, max) + 5608,
            final(self).same_streams(*old(self)),
            final(self).budgeted() == old(self).budgeted(),
    {
        hide(crypto_read_bytes);
        proof {
            Connection::lemma_read_pre(*self, level, max);
        }
        let Ghost(c) = match level {
            PacketKind::Initial => self.crx_i.read(max, out),
            PacketKind::Handshake => self.crx_h.read(max, out),
            PacketKind::OneRtt => self.crx_1.read(max, out),
        };
        proof {
            Connection::lemma_read_done_same(*old(self), *self, level, max, out@.len(), out@);
            reveal(Connection::same_streams);
        }
        Ghost(c)
    }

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
            b.crx_spec(level).base_spec() == a.crx_spec(level).base_spec() + n,
            b.crx_spec(level).end_spec() == a.crx_spec(level).end_spec(),
            b.crx_spec(level).inserted_frames() == a.crx_spec(level).inserted_frames(),
            b.crx_spec(level).history() == a.crx_spec(level).history(),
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
        hide(crate::reassembly::rfc_received);
        hide(crate::reassembly::rfc_contiguous);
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
                crate::reassembly::rfc_received(a.crx_spec(level).inserted_frames()),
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
            b.crx_spec(level).base_spec() == a.crx_spec(level).base_spec() + n,
            b.crx_spec(level).end_spec() == a.crx_spec(level).end_spec(),
            b.crx_spec(level).inserted_frames() == a.crx_spec(level).inserted_frames(),
            b.crx_spec(level).history() == a.crx_spec(level).history(),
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

    /// D13's STREAM half and teardown: the stream queue's head delivers at most `B_PUMP` bytes (its
    /// events to `poll_stream_events`) and reaps at most `B_PUMP` units of its sending part's teardown
    /// slot (`c_dsome()`), then `free_teardown` with its own `B_PUMP`. While a stream is queued, or a
    /// send-side slot or dead stream is left, the measure falls; nothing received, so it never grows.
    pub fn backlog_step(&mut self) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            Self::backlog_step_ensures(*old(self), *final(self), r),
            final(self).budgeted() == old(self).budgeted(),
    {
        self.backlog_step_body()
    }

    pub(super) fn backlog_step_body(&mut self) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).wf(),
            final(self).settled(),
            old(self).crypto_td_total() > 0 ==> final(self).crypto_backlog() < old(self).crypto_backlog(),
            old(self).crypto_td_total() > 0 ==> final(self).crypto_td_total() < old(self).crypto_td_total(),
            final(self).crypto_td_total() <= old(self).crypto_td_total(),
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).close_spec() == old(self).close_spec(),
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
            r@ <= B_PUMP + c_dsome(),
            final(self).budgeted() == old(self).budgeted(),
    {
        let ghost c0 = *self;
        let Ghost(cs) = self.deliver_streams();
        let ghost c1 = *self;
        let Ghost(ct) = self.free_teardown_body();
        proof {
            Connection::lemma_pump_frame(c0, c1);
        }
        Ghost(cs + ct)
    }

    /// `pump_backlog`'s STREAM half: `Streams::deliver_some` with `B_PUMP`. Only the streams and the
    /// events change.
    #[verifier::spinoff_prover]
    pub(super) fn deliver_streams(&mut self) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).wf(),
            final(self).settled(),
            *final(self) == (Connection { streams: final(self).streams, events: final(self).events, ..*old(self) }),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(self).stream_backlog() ==> final(self).rx_measure() < old(self).rx_measure(),
            r@ <= c_dsome(),
            final(self).budgeted() == old(self).budgeted(),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost o = *self;
        let ghost mut work: nat = 0;
        // No streams: nothing is delivered or reaped, so the cost is the 0 `work` starts at.
        let Ghost(c) = match &mut self.streams {
            Some(s) => s.deliver_some(B_PUMP, &mut self.events),
            None => Ghost(work),
        };
        proof {
            Connection::lemma_streams_conn(o, *self);
            Connection::lemma_ev_plain(o, *self);
            work = work + c;
        }
        Ghost(work)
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
            c1.close_spec() == c0.close_spec(),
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
        ensures
            c1.crypto_kept(c0),
            drained_kept(c1, c0),
            c1.crypto_backlog() == c0.crypto_backlog(),
            c1.crypto_td_total() == c0.crypto_td_total(),
            c1.out_log() == c0.out_log(),
            c1.phase_spec() == c0.phase_spec(),
            c1.close_spec() == c0.close_spec(),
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

    /// Frees part of the first non-empty teardown slot (a CRYPTO level's, a CRYPTO send context's, a closed
    /// connection's streams): at least one node or entry while any remain, at most `B_PUMP` units of work. Nothing
    /// else changes.
    pub fn free_teardown(&mut self) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            Self::free_teardown_ensures(*old(self), *final(self), r),
            final(self).budgeted() == old(self).budgeted(),
    {
        self.free_teardown_body()
    }

    #[verifier::spinoff_prover]
    pub(super) fn free_teardown_body(&mut self) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).rx_measure() <= old(self).rx_measure(),
            old(self).crypto_td_total() == 0 && old(self).td_pending() ==> final(self).rx_measure() < old(
                self,
            ).rx_measure(),
            final(self).wf(),
            final(self).settled(),
            r@ <= B_PUMP,
            old(self).crypto_td_total() > 0 ==> final(self).crypto_backlog() < old(self).crypto_backlog(),
            old(self).crypto_td_total() > 0 ==> final(self).crypto_td_total() < old(self).crypto_td_total(),
            final(self).crypto_td_total() <= old(self).crypto_td_total(),
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).close_spec() == old(self).close_spec(),
            forall|k: PacketKind| #[trigger] final(self).crypto_end_spec(k) == old(self).crypto_end_spec(k),
            forall|k: PacketKind| #[trigger] final(self).crypto_held(k) == old(self).crypto_held(k),
            forall|k: PacketKind| #[trigger] final(self).crypto_contiguous_spec(k) == old(self).crypto_contiguous_spec(k),
            forall|k: PacketKind| #[trigger] final(self).crypto_base_spec(k) == old(self).crypto_base_spec(k),
            forall|k: PacketKind, p: nat| #[trigger] final(self).crypto_received(k, p) == old(self).crypto_received(k, p),
            forall|k: PacketKind| #[trigger] final(self).live(k) == old(self).live(k),
            final(self).peer_tp_known_spec() == old(self).peer_tp_known_spec(),
            final(self).budgeted() == old(self).budgeted(),
    {
        proof { reveal(parts::wf_parts); }
        proof {
            reveal(crate::crx::crx_ok);
        }
        let ghost c0 = *self;
        let Ghost(c) = if self.crx_i.has_td() {
            self.crx_i.free_some()
        } else if self.crx_h.has_td() {
            self.crx_h.free_some()
        } else if self.crx_1.has_td() {
            self.crx_1.free_some()
        } else {
            let Ghost(c1) = self.free_send_td();
            proof {
                Connection::lemma_td_frame(c0, *self);
            }
            Ghost(c1)
        };
        proof {
            lemma_backlog3(old(self).crx_i, old(self).crx_h, old(self).crx_1);
            lemma_backlog3(self.crx_i, self.crx_h, self.crx_1);
        }
        Ghost(c)
    }

    /// The send side's teardown, once the CRYPTO levels' slots are empty: a CRYPTO send context's slot (key discard),
    /// else a closed connection's streams (`DeadStreams::reap`, the emptied vectors dropped last); at most `B_PUMP`.
    pub(super) fn free_send_td(&mut self) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).wf(),
            final(self).settled(),
            *final(self) == (Connection { ctx_i: final(self).ctx_i, ctx_h: final(self).ctx_h, dead: final(self).dead, ..*old(self) }),
            final(self).ctx_i.flight_spec() == old(self).ctx_i.flight_spec(),
            final(self).ctx_h.flight_spec() == old(self).ctx_h.flight_spec(),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(self).td_pending() && old(self).crypto_td_total() == 0 ==> final(self).rx_measure() < old(
                self,
            ).rx_measure(),
            r@ <= B_PUMP,
    {
        proof { reveal(parts::wf_parts); }
        if self.ctx_i.has_td() {
            self.reap_ctx_i()
        } else if self.ctx_h.has_td() {
            self.reap_ctx_h()
        } else {
            self.reap_dead()
        }
    }

    /// `free_send_td` on ctx_i's slot (split for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn reap_ctx_i(&mut self) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).ctx_i.td_nodes() > 0,
        ensures
            final(self).wf(),
            final(self).settled(),
            *final(self) == (Connection { ctx_i: final(self).ctx_i, ctx_h: final(self).ctx_h, dead: final(self).dead, ..*old(self) }),
            final(self).ctx_i.flight_spec() == old(self).ctx_i.flight_spec(),
            final(self).ctx_h.flight_spec() == old(self).ctx_h.flight_spec(),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(self).td_pending() && old(self).crypto_td_total() == 0 ==> final(self).rx_measure() < old(
                self,
            ).rx_measure(),
            r@ <= B_PUMP,
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            assert(crate::avl::c_pop() * 127 + 2 <= B_PUMP);
        }
        let ghost c0 = *self;
        let Ghost(c) = self.ctx_i.reap(B_PUMP);
        proof {
            self.ctx_i.lemma_same_but_td(c0.ctx_i);
            Connection::lemma_ctx_frame(c0, *self);
            Connection::lemma_ctx_measure(c0, *self);
        }
        Ghost(c)
    }

    /// `free_send_td` on ctx_h's slot (split for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn reap_ctx_h(&mut self) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).ctx_h.td_nodes() > 0,
        ensures
            final(self).wf(),
            final(self).settled(),
            *final(self) == (Connection { ctx_i: final(self).ctx_i, ctx_h: final(self).ctx_h, dead: final(self).dead, ..*old(self) }),
            final(self).ctx_i.flight_spec() == old(self).ctx_i.flight_spec(),
            final(self).ctx_h.flight_spec() == old(self).ctx_h.flight_spec(),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(self).td_pending() && old(self).crypto_td_total() == 0 ==> final(self).rx_measure() < old(
                self,
            ).rx_measure(),
            r@ <= B_PUMP,
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            assert(crate::avl::c_pop() * 127 + 2 <= B_PUMP);
        }
        let ghost c0 = *self;
        let Ghost(c) = self.ctx_h.reap(B_PUMP);
        proof {
            self.ctx_h.lemma_same_but_td(c0.ctx_h);
            Connection::lemma_ctx_frame(c0, *self);
            Connection::lemma_ctx_measure(c0, *self);
        }
        Ghost(c)
    }

    /// `free_send_td` on a closed connection's streams: one bounded step, or the emptied vectors dropped.
    pub(super) fn reap_dead(&mut self) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).ctx_i.td_nodes() == 0,
            old(self).ctx_h.td_nodes() == 0,
        ensures
            final(self).wf(),
            final(self).settled(),
            *final(self) == (Connection { ctx_i: final(self).ctx_i, ctx_h: final(self).ctx_h, dead: final(self).dead, ..*old(self) }),
            final(self).ctx_i.flight_spec() == old(self).ctx_i.flight_spec(),
            final(self).ctx_h.flight_spec() == old(self).ctx_h.flight_spec(),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(self).td_pending() && old(self).crypto_td_total() == 0 ==> final(self).rx_measure() < old(
                self,
            ).rx_measure(),
            r@ <= B_PUMP,
    {
        let empty = match &self.dead {
            Some(d) => d.is_empty(),
            None => false,
        };
        if empty {
            self.drop_dead()
        } else {
            self.step_dead()
        }
    }

    /// `reap_dead` on dead streams with no entry left: the emptied entry vector goes (`c_dfree`).
    #[verifier::spinoff_prover]
    pub(super) fn drop_dead(&mut self) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).dead matches Some(d) && d.len_spec() == 0,
        ensures
            final(self).wf(),
            final(self).settled(),
            *final(self) == (Connection { ctx_i: final(self).ctx_i, ctx_h: final(self).ctx_h, dead: final(self).dead, ..*old(self) }),
            final(self).ctx_i.flight_spec() == old(self).ctx_i.flight_spec(),
            final(self).ctx_h.flight_spec() == old(self).ctx_h.flight_spec(),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(self).td_pending() && old(self).crypto_td_total() == 0 ==> final(self).rx_measure() < old(
                self,
            ).rx_measure(),
            r@ <= B_PUMP,
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost c0 = *self;
        proof {
            self.dead->0.lemma_measure();
        }
        self.dead = None;
        proof {
            Connection::lemma_ctx_frame(c0, *self);
            Connection::lemma_ctx_measure(c0, *self);
        }
        Ghost(c_dfree())
    }

    /// `reap_dead`'s step on dead streams with entries left (`DeadStreams::reap`), within `B_PUMP`.
    #[verifier::spinoff_prover]
    pub(super) fn step_dead(&mut self) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).ctx_i.td_nodes() == 0,
            old(self).ctx_h.td_nodes() == 0,
            !(old(self).dead matches Some(d) && d.len_spec() == 0),
        ensures
            final(self).wf(),
            final(self).settled(),
            *final(self) == (Connection { ctx_i: final(self).ctx_i, ctx_h: final(self).ctx_h, dead: final(self).dead, ..*old(self) }),
            final(self).ctx_i.flight_spec() == old(self).ctx_i.flight_spec(),
            final(self).ctx_h.flight_spec() == old(self).ctx_h.flight_spec(),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(self).td_pending() && old(self).crypto_td_total() == 0 ==> final(self).rx_measure() < old(
                self,
            ).rx_measure(),
            r@ <= B_PUMP,
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            assert(C_DSTEP == c_dstep()) by (compute_only);
            assert(crate::avl::c_pop() * 127 + 2 + c_dstep() <= B_PUMP);
        }
        let ghost c0 = *self;
        let ghost mut work: nat = 0;
        if let Some(d) = &mut self.dead {
            // The reaping within `B_PUMP - C_DSTEP` and the step's frees (`DeadStreams::reap`'s cost).
            let Ghost(c) = d.reap(B_PUMP - C_DSTEP);
            proof {
                work = work + c;
            }
        }
        proof {
            Connection::lemma_ctx_frame(c0, *self);
            Connection::lemma_ctx_measure(c0, *self);
        }
        Ghost(work)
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
            c1.ctx_i.cap_spec() == c0.ctx_i.cap_spec(),
            c1.ctx_h.cap_spec() == c0.ctx_h.cap_spec(),
            c1.dead matches Some(d) ==> d.wf(),
            c1.dead is Some ==> c0.dead is Some,
        ensures
            c1.wf(),
            c1.settled(),
    {
        reveal(parts::wf_pieces); reveal(parts::wf_streams); reveal(parts::wf_parts);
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
        ensures
            c1.crypto_kept(c0),
            drained_kept(c1, c0),
            c1.crypto_backlog() == c0.crypto_backlog(),
            c1.crypto_td_total() == c0.crypto_td_total(),
            c1.out_log() == c0.out_log(),
            c1.phase_spec() == c0.phase_spec(),
            c1.close_spec() == c0.close_spec(),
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

    /// Queues CRYPTO data for `level`; ignored once its space is discarded.
    pub fn crypto_write(&mut self, level: PacketKind, data: &[u8])
        requires
            old(self).wf(),
            old(self).settled(),
            !(level is OneRtt),
        ensures
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            Self::crypto_write_ensures(*old(self), *final(self), level, data),
    {
        let ghost o_rk = *self;
        let r_rk = {
            self.crypto_write_body(level, data)
        };
        proof { lemma_rs_kept_view(o_rk, *self); }
        r_rk
    }

    #[verifier::spinoff_prover]
    pub(super) fn crypto_write_body(&mut self, level: PacketKind, data: &[u8])
        requires
            old(self).wf(),
            old(self).settled(),
            !(level is OneRtt),
        ensures
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).crypto_kept(*old(self)),
            final(self).crypto_end_spec(PacketKind::Initial) == old(self).crypto_end_spec(PacketKind::Initial),
            final(self).phase_spec() == old(self).phase_spec(),
            drained_kept(*final(self), *old(self)),
            final(self).crypto_flushed(level),
            final(self).hs_known_same(*old(self)),
    {
        // The queue holds at most `CRYPTO_SEND_CAP` bytes (`SendStream::write`'s requires, checked by `fits`); nothing
        // proves a bound on the bytes TLS writes per level yet, so a write past it is dropped, as one past `VARINT_MAX`
        // is (carryover cat-C15-crypto-write).
        proof { reveal(parts::wf_pieces); reveal(parts::wf_parts); }
        if matches!(self.lc.phase(), Phase::Open) && data.len() <= MAX_QUEUE {
            match level {
                PacketKind::Initial => if self.live_i && self.ctx_i.fits(data.len()) {
                    let _ = self.ctx_i.write(data, false);
                },
                PacketKind::Handshake => if self.live_h && self.ctx_h.fits(data.len()) {
                    let _ = self.ctx_h.write(data, false);
                },
                PacketKind::OneRtt => {},
            }
        }
        // Every write is a flush point: a TLS message goes at the next transmission (D10 (c)).
        match level {
            PacketKind::Initial => self.ctx_i.flush(),
            PacketKind::Handshake => self.ctx_h.flush(),
            PacketKind::OneRtt => {},
        }
        proof {
            // Writes only reach a live space's context; a flush keeps the state and the sets.
            lemma_ctx_both(*old(self));
            lemma_ctx_both(*self);
        }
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
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_on_peer_params(old(self).view_spec(), final(self).view_spec()),
            Self::on_peer_params_ensures(*old(self), *final(self), tp, now),
            // QS-4b (G1): the streams start fresh, close, or stay (`conn_peer_step`), with no event.
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            conn_limits_kept(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            self.on_peer_params_body(tp, now);
            proof {
                Connection::lemma_conn_opened(o, *self);
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); }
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
    pub(super) fn on_peer_params_body(&mut self, tp: &TransportParams, now: u64)
        requires
            old(self).wf(),
            old(self).settled(),
            peer_tp_wf(tp@),
        ensures
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            // The frame (G2): no other field moves.
            *final(self) == (Connection { now: final(self).now, lc: final(self).lc, streams: final(self).streams, dead: final(self).dead, peer_tp: final(self).peer_tp, ..*old(self) }),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            old(self).phase_spec() is Open && !(final(self).phase_spec() is Open) ==> {
                &&& final(self).phase_spec() is Closing
                &&& final(self).close_spec() == Some((false, TRANSPORT_PARAMETER_ERROR, Seq::<u8>::empty()))
                &&& tp@.initial_source_connection_id != Some(old(self).client_scid_spec())
            },
            old(self).phase_spec() is Open && !old(self).peer_tp_known_spec() ==> (!(final(self).phase_spec() is Open)
                <==> tp@.initial_source_connection_id != Some(old(self).client_scid_spec())),
            old(self).phase_spec() is Open && !old(self).peer_tp_known_spec() && tp@.initial_source_connection_id is None
                ==> final(self).phase_spec() is Closing
                && final(self).close_spec() == Some((false, TRANSPORT_PARAMETER_ERROR, Seq::<u8>::empty())),
            old(self).phase_spec() is Open && !old(self).peer_tp_known_spec() && final(self).phase_spec() is Open
                ==> final(self).peer_tp_known_spec() && final(self).streams_known_spec(),
            !(old(self).phase_spec() is Open) ==> final(self).phase_spec() == old(self).phase_spec()
                && final(self).close_spec() == old(self).close_spec(),
            final(self).crypto_kept_base(*old(self)),
            final(self).crypto_end_spec(PacketKind::Initial) == old(self).crypto_end_spec(PacketKind::Initial),
            drained_kept(*final(self), *old(self)),
            Connection::streams_opened(*old(self), *final(self)),
    {
        if now > self.now {
            proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
            self.now = now;
        }
        if !matches!(self.lc.phase(), Phase::Open) || self.peer_tp.is_some() {
            return;
        }
        if let Err(c) = self.ids.check_peer_tp(tp) {
            self.close_internal(c);
            return;
        }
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
            Connection::lemma_new_conn(*old(self), *self);
            Connection::lemma_ev_fresh(c0, *self);
        }
    }

    /// TLS finished, with this ALPN. After this no long-header packet is built.
    pub fn on_handshake_complete(&mut self, alpn: &[u8], now: u64, rand: &[u8; RAND_LEN]) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            Self::on_handshake_complete_ensures(*old(self), *final(self), alpn, now, rand, r),
            // CONN-IF (G1): the streams kept, or closed with no event (`conn_peer_step`'s `Some` to `None` arm).
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            conn_limits_kept(old(self).view_spec(), final(self).view_spec()),
            final(self).budgeted() == old(self).budgeted(),
    {
        let ghost o = *self;
        let Ghost(c) = self.on_handshake_complete_body(alpn, now, rand);
        proof {
            Connection::lemma_conn_opened(o, *self);
        }
        Ghost(c)
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-8.1
    //# When using ALPN, endpoints MUST immediately close a connection (see
    //# Section 10.2 of [QUIC-TRANSPORT]) with a no_application_protocol TLS
    //# alert (QUIC error code 0x0178; see Section 4.8) if an application
    //# protocol is not negotiated.
    #[verifier::spinoff_prover]
    pub(super) fn on_handshake_complete_body(&mut self, alpn: &[u8], now: u64, rand: &[u8; RAND_LEN]) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            // CONN-IF (G1): the streams kept, or closed with no event (a close).
            Connection::streams_opened(*old(self), *final(self)),
            final(self).rx_measure() <= old(self).rx_measure(),
            // §8.1: an open, not yet complete connection whose ALPN is not `h3` closes with 0x0178.
            old(self).phase_spec() is Open && !old(self).live(PacketKind::OneRtt) && alpn@ != seq![0x68u8, 0x33u8]
                ==> final(self).phase_spec() is Closing
                && final(self).close_spec() == Some((false, (CRYPTO_ERROR_BASE + 0x78) as u64, Seq::<u8>::empty())),
            complete_close_ok(*old(self), *final(self), alpn@),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).crypto_kept(*old(self)),
            final(self).crypto_end_spec(PacketKind::Initial) == old(self).crypto_end_spec(PacketKind::Initial),
            final(self).phase_spec() is Open ==> old(self).phase_spec() is Open,
            drained_kept(*final(self), *old(self)),
            final(self).phase_spec() is Open ==> final(self).live(PacketKind::OneRtt),
            final(self).live(PacketKind::OneRtt) ==> crypto_drained(*final(self), PacketKind::Initial)
                && crypto_drained(*final(self), PacketKind::Handshake),
            // Initial's and Handshake's retires, only in the call that completes. Excluded: `discard`'s own (above),
            // `issue_cids` and a close (`close_internal`): the cost sweep's other sites (9b4).
            r@ <= (if !old(self).live(PacketKind::OneRtt) && final(self).live(PacketKind::OneRtt) {
                2 * (crate::avl::c_join2() * 127 + 1 + c_sfree())
            } else {
                0
            }),
            final(self).budgeted() == old(self).budgeted(),
    {
        proof { reveal(parts::wf_parts); }
        if now > self.now {
            self.now = now;
        }
        self.chal_used = 0;
        if !matches!(self.lc.phase(), Phase::Open) || self.complete {
            proof {
                reveal(crate::crx::crx_ok);
            }
            return Ghost(0);
        }
        self.complete_checked(alpn, rand, Ghost(*old(self)))
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-8.1
    //# When using ALPN, endpoints MUST immediately close a connection (see
    //# Section 10.2 of [QUIC-TRANSPORT]) with a no_application_protocol TLS
    //# alert (QUIC error code 0x0178; see Section 4.8) if an application
    //# protocol is not negotiated.
    /// `on_handshake_complete_body` on an open connection not yet complete: the ALPN and transport-parameter checks,
    /// then `complete_open` (split from it for the rlimit). `o` is the connection the call began on; only `now` and
    /// `chal_used` have moved since.
    #[verifier::spinoff_prover]
    fn complete_checked(&mut self, alpn: &[u8], rand: &[u8; RAND_LEN], Ghost(o): Ghost<Connection>) -> (r: Ghost<nat>)
        requires
            o.wf(),
            o.settled(),
            *old(self) == (Connection { now: old(self).now, chal_used: old(self).chal_used, ..o }),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            !old(self).complete,
        ensures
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
            final(self).crypto_kept(o),
            final(self).crypto_end_spec(PacketKind::Initial) == o.crypto_end_spec(PacketKind::Initial),
            final(self).phase_spec() is Open ==> o.phase_spec() is Open,
            drained_kept(*final(self), o),
            final(self).phase_spec() is Open ==> final(self).live(PacketKind::OneRtt),
            final(self).live(PacketKind::OneRtt) ==> crypto_drained(*final(self), PacketKind::Initial)
                && crypto_drained(*final(self), PacketKind::Handshake),
            // Initial's and Handshake's retires, only in the call that completes. Excluded: `discard`'s own (above),
            // `issue_cids` and a close (`close_internal`): the cost sweep's other sites (9b4).
            r@ <= (if !o.live(PacketKind::OneRtt) && final(self).live(PacketKind::OneRtt) {
                2 * (crate::avl::c_join2() * 127 + 1 + c_sfree())
            } else {
                0
            }),
            final(self).budgeted() == o.budgeted(),
    {
        proof { reveal(parts::wf_parts); }
        // ALPN first: §8.1's close is owed whatever else is wrong.
        if let Err(c) = check_alpn(alpn) {
            self.close_internal(c);
            return Ghost(0);
        }
        // `streams.is_none()` is unreachable (`on_peer_params` sets both); `wf`'s `complete` clause
        // needs it, and it costs less than one more conjunct.
        if self.peer_tp.is_none() || self.streams.is_none() {
            self.close_internal(INTERNAL_ERROR);
            return Ghost(0);
        }
        let ghost sm = *self;
        let Ghost(c) = self.complete_open(rand);
        proof {
            reveal(crate::crx::crx_ok);
            assert forall|k: PacketKind| #[trigger] crypto_drained(o, k) implies crypto_drained(*self, k) by {
                assert(crypto_drained(sm, k));
            }
        }
        Ghost(c)
    }

    /// `on_handshake_complete` past its checks: both spaces discarded (their retires), 1-RTT live, CIDs issued (split
    /// for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) fn complete_open(&mut self, rand: &[u8; RAND_LEN]) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            !old(self).live(PacketKind::OneRtt),
            old(self).peer_tp is Some,
            old(self).streams is Some,
        ensures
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
            crypto_drained(*final(self), PacketKind::Initial) && crypto_drained(*final(self), PacketKind::Handshake),
            r@ <= 2 * (crate::avl::c_join2() * 127 + 1 + c_sfree()),
            final(self).budgeted() == old(self).budgeted(),
    {
        proof { reveal(parts::wf_parts); }
        let ghost s0 = *self;
        let Ghost(c1) = self.discard(PacketKind::Initial);
        let ghost s1 = *self;
        let Ghost(c2) = self.discard(PacketKind::Handshake);
        let ghost mut work: nat = 0;
        proof {
            work = work + c1 + c2;
        }
        let ghost s2 = *self;
        proof {
            reveal(crate::crx::crx_ok);
        }
        self.complete = true;
        self.hs_done = HsDone::Pending;
        self.spin = rand[128] & 1 == 1;
        self.issue_cids(rand);
        proof {
            reveal(crate::crx::crx_ok);
            assert forall|k: PacketKind| #[trigger] crypto_drained(*old(self), k) implies crypto_drained(*self, k) by {
                assert(crypto_drained(s0, k));
                assert(crypto_drained(s1, k));
                assert(crypto_drained(s2, k));
            }
        }
        Ghost(work)
    }

    /// TLS failed with this alert (RFC 9001 §4.8).
    pub fn on_tls_alert(&mut self, alert: u8, now: u64)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_on_tls_alert(old(self).view_spec(), final(self).view_spec()),
            Self::on_tls_alert_ensures(*old(self), *final(self), alert, now),
            // CONN-IF (G1): the streams close with no event (RFC 9000 §10; `conn_peer_step`'s `Some` to `None` arm).
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            conn_limits_kept(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            self.on_tls_alert_body(alert, now);
            proof {
                Connection::lemma_conn_opened(o, *self);
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); }
        r_rk
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.8
    //# A TLS alert is converted into a QUIC connection error.  The
    //# AlertDescription value is added to 0x0100 to produce a QUIC error
    //# code from the range reserved for CRYPTO_ERROR; see Section 20.1 of
    //# [QUIC-TRANSPORT].  The resulting value is sent in a QUIC
    //# CONNECTION_CLOSE frame of type 0x1c.
    #[verifier::spinoff_prover]
    pub(super) fn on_tls_alert_body(&mut self, alert: u8, now: u64)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            // The frame (G2): no other field moves.
            *final(self) == (Connection { now: final(self).now, lc: final(self).lc, streams: final(self).streams, dead: final(self).dead, ..*old(self) }),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            old(self).phase_spec() is Open ==> final(self).phase_spec() is Closing
                && final(self).close_spec() == Some((false, (CRYPTO_ERROR_BASE + alert as u64) as u64, Seq::<u8>::empty())),
            !(old(self).phase_spec() is Open) ==> final(self).phase_spec() == old(self).phase_spec()
                && final(self).close_spec() == old(self).close_spec(),
            final(self).crypto_kept(*old(self)),
            final(self).streams is None,
    {
        if now > self.now {
            self.now = now;
        }
        self.close_internal(CRYPTO_ERROR_BASE + alert as u64);
    }

    /// Issues CIDs up to the peer's limit, trying each CID slice of `rand` once.
    #[verifier::spinoff_prover]
    pub(super) fn issue_cids(&mut self, rand: &[u8; RAND_LEN])
        requires
            old(self).wf(),
        ensures
            // The frame (G2).
            Connection::moved_cids(*old(self), *final(self)),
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
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).streams == old(self).streams,
            final(self).events == old(self).events,
            // QC6-LIFT (CONN-ACK).
            Connection::rx_quiet(*old(self), *final(self)),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@)),
    {
        proof { reveal(parts::wf_parts); reveal(Connection::moved_cids); }
        if !self.complete {
            return;
        }
        let limit = match &self.peer_tp {
            Some(t) => t.active_connection_id_limit,
            None => return,
        };
        // The shell draws these CID ranges fresh against the route table before the call (SCT-R10, shell's
        // units_g::draw), so the table never refuses one (shell's theorem::route_chain).
        let mut i: usize = 0;
        while i < 4
            invariant
                *self == (Connection { local_cids: self.local_cids, cid_updates: self.cid_updates, issued_g: self.issued_g, ..*old(self) }),
                i <= 4,
                issued_from(old(self).issued_g@, self.issued_g@, rand_cids(rand@)),
                self.wf(),
                self.out_log() == old(self).out_log(),
                self.frames_kept(*old(self)),
                self.paths == old(self).paths,
                self.lc == old(self).lc,
                self.clocks_kept(*old(self)),
            decreases 4 - i,
        {
            proof { reveal(parts::wf_parts); reveal(parts::wf_cidq); }
            let s = slice_subrange(rand.as_slice(), 24 * i, 24 * i + 24);
            let ghost l0 = self.cid_updates@;
            let ghost g0 = self.issued_g@;
            let ghost a0 = self.local_cids.active_spec();
            if self.local_cids.issue(s, limit) {
                self.cid_updates.push(CidUpdate::Add(slice_to_vec(slice_subrange(s, 0, 8))));
                let ghost x = rand@.subrange(24 * i as int, 24 * i as int + 8);
                self.issued_g = Ghost(self.issued_g@.push(x));
                proof {
                    assert(cids_only(self.cid_updates@));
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
                    super::cid_route::lemma_route_issue(self.routed_g@, self.dirty_g@ == 0, l0, self.live_i,
                        self.ids@.odcid, a0, self.local_cids.active_spec(), self.cid_updates@.last());
                }
            }
            i += 1;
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
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_discard_closed(old(self).view_spec(), final(self).view_spec()),
            Self::discard_closed_ensures_b(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= 2 * c_disc(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            // N9: no CID issued.
            conn_issued_by(old(self).view_spec(), final(self).view_spec(), Seq::empty()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            self.discard_closed_body_b(Tracked(bud))
        };
        proof { lemma_rs_kept_view(o_rk, *self); Connection::lemma_issued_by_fields(o_rk, *self, Seq::empty()); }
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
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_crypto_read(old(self).view_spec(), final(self).view_spec()),
            Self::crypto_read_ensures_b(*old(self), *final(self), level, max, *old(out), *final(out)),
            old(bud).n() - final(bud).n() <= 18 * crypto_read_len(*old(self), level, max) + 5608,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            self.crypto_read_body_b(level, max, out, Tracked(bud))
        };
        proof { lemma_rs_kept_view(o_rk, *self); }
        r_rk
    }

    pub fn backlog_step_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_bstep(),
        ensures
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_backlog_step(old(self).view_spec(), final(self).view_spec()),
            Self::backlog_step_ensures_b(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= c_bstep(),
            // QS-4b (G1): the head stream's delivery is a step (`conn_peer_step`), the peer limits kept.
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            conn_limits_kept(old(self).view_spec(), final(self).view_spec()),
            // QS-G (G9): the events queued weigh at most the pump's budget plus one (one `Data` event of at most
            // `B_PUMP` bytes, `Streams::deliver_some_b`).
            h3s_events_load(ev_pushed(old(self).view_spec().streams.events, final(self).view_spec().streams.events))
                <= B_PUMP as nat + 1,
            // CONN-IF (QC6A2-R10): the recovery pump's progress, strict while it has a backlog.
            conn_rec_step(old(self).view_spec(), final(self).view_spec()),
            final(self).rec_measure_spec() <= old(self).rec_measure_spec(),
            old(self).rec_backlog_spec() ==> final(self).rec_measure_spec() < old(self).rec_measure_spec(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            self.backlog_step_body_b(Tracked(bud));
            proof {
                Connection::lemma_conn_delivered(o, *self);
                Connection::lemma_rec_step_w(o, *self);
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); }
        r_rk
    }

    pub fn free_teardown_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= B_PUMP,
        ensures
            Self::free_teardown_ensures_b(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= B_PUMP,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            self.free_teardown_body_b(Tracked(bud))
        };
        proof { lemma_rs_kept_view(o_rk, *self); }
        r_rk
    }

    /// The requires is the input-only bound (T17-template (b)): the ensures' output-reading bound is at most it.
    pub fn on_handshake_complete_b(&mut self, alpn: &[u8], now: u64, rand: &[u8; RAND_LEN], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= (if !old(self).live(PacketKind::OneRtt) {
                2 * c_disc()
            } else {
                0
            }),
        ensures
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_on_handshake_complete(old(self).view_spec(), final(self).view_spec()),
            Self::on_handshake_complete_ensures_b(*old(self), *final(self), alpn, now, rand),
            old(bud).n() - final(bud).n() <= (if !old(self).live(PacketKind::OneRtt) && final(self).live(PacketKind::OneRtt) {
                2 * c_disc()
            } else {
                0
            }),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            // CONN-IF (G1): the streams kept, or closed with no event (`conn_peer_step`'s `Some` to `None` arm).
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            conn_limits_kept(old(self).view_spec(), final(self).view_spec()),
            // N9: the CIDs issued are `rand`'s.
            conn_issued_by(old(self).view_spec(), final(self).view_spec(), rand_cids(rand@)),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            self.on_handshake_complete_body_b(alpn, now, rand, Tracked(bud));
            proof {
                Connection::lemma_conn_opened(o, *self);
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); Connection::lemma_issued_by_fields(o_rk, *self, rand_cids(rand@)); }
        r_rk
    }

    #[verifier::spinoff_prover]
    pub(super) fn discard_closed_body_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= 2 * c_disc(),
        ensures
            // The frame (G2): `discard_b`'s, twice.
            *final(self) == (Connection {
                live_i: final(self).live_i,
                live_h: final(self).live_h,
                sent_i: final(self).sent_i,
                sent_h: final(self).sent_h,
                crx_i: final(self).crx_i,
                crx_h: final(self).crx_h,
                ctx_i: final(self).ctx_i,
                ctx_h: final(self).ctx_h,
                recv_i: final(self).recv_i,
                recv_h: final(self).recv_h,
                recv_1: final(self).recv_1,
                events: final(self).events,
                cid_updates: final(self).cid_updates,
                recovery: final(self).recovery,
                rs: final(self).rs,
                ..*old(self)
            }),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).close_spec() == old(self).close_spec(),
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
            old(bud).n() - final(bud).n() <= 2 * c_disc(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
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
        tick(Tracked(bud), (crate::streams::EV_CAP + 1) as u64);
        self.retire_one_rtt();
        proof {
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
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_crypto_drop(old(self).view_spec(), final(self).view_spec()),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).close_spec() == old(self).close_spec(),
            forall|k: PacketKind| #[trigger] final(self).live(k) == old(self).live(k),
            forall|k: PacketKind| #[trigger] final(self).crypto_end_spec(k) == old(self).crypto_end_spec(k),
            forall|k: PacketKind, p: nat| #[trigger] final(self).crypto_received(k, p) == old(self).crypto_received(k, p),
            final(self).crypto_kept(*old(self)),
            crypto_all_drained(*final(self)),
            forall|k: PacketKind| #[trigger] final(self).crypto_held(k) == 0,
            // Three retires.
            old(bud).n() - final(bud).n() <= 3 * (crate::avl::c_join2() * 127 + 1),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
    {
        hide(crate::reassembly::rfc_received);
        hide(crate::reassembly::rfc_contiguous);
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
        proof { lemma_rs_kept_view(o_rk, *self); }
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
            final(out)@ == crypto_read_bytes(*old(self), level, final(out)@.len()),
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
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        // The bound needs only `lemma_wf`; unfolded, these make a missing fact an rlimit failure.
        hide(crate::reassembly::rfc_received);
        hide(crate::reassembly::rfc_contiguous);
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
    #[verifier::spinoff_prover]
    pub(super) fn read_crx_b(&mut self, level: PacketKind, max: u64, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).crx_spec(level).wf(),
            old(out).wf(),
            old(out)@.len() == 0,
            old(out).cap() >= crypto_take(old(self).crx_spec(level), max),
            old(bud).n() >= 18 * crypto_take(old(self).crx_spec(level), max) + 5608,
        ensures
            *final(self) == (match level {
                PacketKind::Initial => Connection { crx_i: final(self).crx_i, ..*old(self) },
                PacketKind::Handshake => Connection { crx_h: final(self).crx_h, ..*old(self) },
                PacketKind::OneRtt => Connection { crx_1: final(self).crx_1, ..*old(self) },
            }),
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(out)@.len() == crypto_take(old(self).crx_spec(level), max),
            final(out)@ == crate::reassembly::rfc_prefix(
                crate::reassembly::rfc_received(old(self).crx_spec(level).inserted_frames()),
                old(self).crx_spec(level).base_spec() + final(out)@.len(),
            ).subrange(
                old(self).crx_spec(level).base_spec() as int,
                (old(self).crx_spec(level).base_spec() + final(out)@.len()) as int,
            ),
            final(self).crx_spec(level).wf(),
            final(self).crx_spec(level).base_spec() == old(self).crx_spec(level).base_spec() + final(out)@.len(),
            final(self).crx_spec(level).end_spec() == old(self).crx_spec(level).end_spec(),
            final(self).crx_spec(level).inserted_frames() == old(self).crx_spec(level).inserted_frames(),
            final(self).crx_spec(level).history() == old(self).crx_spec(level).history(),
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
            final(out)@ == crypto_read_bytes(*old(self), level, final(out)@.len()),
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
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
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

    pub(super) fn backlog_step_body_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_bstep(),
        ensures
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
                ..*old(self)
            }),
            final(self).wf(),
            final(self).settled(),
            old(self).crypto_td_total() > 0 ==> final(self).crypto_backlog() < old(self).crypto_backlog(),
            old(self).crypto_td_total() > 0 ==> final(self).crypto_td_total() < old(self).crypto_td_total(),
            final(self).crypto_td_total() <= old(self).crypto_td_total(),
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
            final(self).out_log() == old(self).out_log(),
            final(self).phase_spec() == old(self).phase_spec(),
            final(self).close_spec() == old(self).close_spec(),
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
            Connection::ev_load(*old(self), *final(self)) <= B_PUMP as nat + 1,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rec_w() <= old(self).rec_w(),
            old(self).rec_backlog_spec() ==> final(self).rec_w() < old(self).rec_w(),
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
        // N8: a Closed connection's 1-RTT records move to the teardown (`retire_rs_one_rtt_b`).
        self.retire_rs_one_rtt_b(Tracked(bud));
        proof {
            Connection::lemma_rec_pump_frame(c2, *self);
            Connection::lemma_crypto_kept_trans(c0, c2, *self);
            Connection::lemma_rec_same(c0, c2);
            Connection::lemma_delivered_quiet(c0, c1, *self);
            // The step's progress: the pump frees a record when it has work, else leaves the recovery as it was, so
            // the 1-RTT records left are still there for the move, which lowers the weight.
            c0.lemma_rec_parts();
            c2.lemma_rec_parts();
            c3.lemma_rec_parts();
            if c2.rs is Some && !c2.rec_pump_spec() {
                assert(c3.rs->0.view() == c2.rs->0.view());
                assert(c3.rec_left_spec() == c2.rec_left_spec());
            }
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn deliver_streams_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_dsome(),
        ensures
            final(self).wf(),
            final(self).settled(),
            *final(self) == (Connection { streams: final(self).streams, events: final(self).events, ..*old(self) }),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(self).stream_backlog() ==> final(self).rx_measure() < old(self).rx_measure(),
            old(bud).n() - final(bud).n() <= c_dsome(),
            Connection::streams_delivered(*old(self), *final(self)),
            // QS-G (G9): the events queued weigh at most the pump's budget plus one.
            Connection::ev_load(*old(self), *final(self)) <= B_PUMP as nat + 1,
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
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

    #[verifier::spinoff_prover]
    pub(super) fn free_teardown_body_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= B_PUMP,
        ensures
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
            final(self).close_spec() == old(self).close_spec(),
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
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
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

    /// `free_teardown_body_b` on a CRYPTO receive level's teardown slot (split for the rlimit).
    #[verifier::spinoff_prover]
    fn free_crx_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= B_PUMP,
            old(self).crx_i.td_nodes() > 0 || old(self).crx_h.td_nodes() > 0 || old(self).crx_1.td_nodes() > 0,
        ensures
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
            final(self).close_spec() == old(self).close_spec(),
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
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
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
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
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

    #[verifier::spinoff_prover]
    pub(super) fn reap_ctx_i_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).ctx_i.td_nodes() > 0,
            old(bud).n() >= B_PUMP,
        ensures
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
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            assert(crate::avl::c_pop() * 127 + 2 <= B_PUMP);
        }
        let ghost c0 = *self;
        self.ctx_i.reap_b(B_PUMP, Tracked(bud));
        proof {
            self.ctx_i.lemma_same_but_td(c0.ctx_i);
            Connection::lemma_ctx_frame(c0, *self);
            Connection::lemma_ctx_measure(c0, *self);
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn reap_ctx_h_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).ctx_h.td_nodes() > 0,
            old(bud).n() >= B_PUMP,
        ensures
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
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            assert(crate::avl::c_pop() * 127 + 2 <= B_PUMP);
        }
        let ghost c0 = *self;
        self.ctx_h.reap_b(B_PUMP, Tracked(bud));
        proof {
            self.ctx_h.lemma_same_but_td(c0.ctx_h);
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
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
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

    #[verifier::spinoff_prover]
    pub(super) fn drop_dead_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).dead matches Some(d) && d.len_spec() == 0,
            old(bud).n() >= B_PUMP,
        ensures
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
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost c0 = *self;
        proof {
            self.dead->0.lemma_measure();
        }
        // The emptied entry vector's free (`c_dfree() == 1`).
        tick(Tracked(bud), 1);
        self.dead = None;
        proof {
            Connection::lemma_ctx_frame(c0, *self);
            Connection::lemma_ctx_measure(c0, *self);
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn step_dead_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).ctx_i.td_nodes() == 0,
            old(self).ctx_h.td_nodes() == 0,
            !(old(self).dead matches Some(d) && d.len_spec() == 0),
            old(bud).n() >= B_PUMP,
        ensures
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
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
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
                2 * c_disc()
            } else {
                0
            }),
        ensures
            // The frame (G2): `complete_checked_b`'s.
            *final(self) == (Connection {
                now: final(self).now,
                chal_used: final(self).chal_used,
                lc: final(self).lc,
                streams: final(self).streams,
                dead: final(self).dead,
                live_i: final(self).live_i,
                live_h: final(self).live_h,
                sent_i: final(self).sent_i,
                sent_h: final(self).sent_h,
                crx_i: final(self).crx_i,
                crx_h: final(self).crx_h,
                ctx_i: final(self).ctx_i,
                ctx_h: final(self).ctx_h,
                recv_i: final(self).recv_i,
                recv_h: final(self).recv_h,
                cid_updates: final(self).cid_updates,
                issued_g: final(self).issued_g,
                recovery: final(self).recovery,
                rs: final(self).rs,
                complete: final(self).complete,
                hs_done: final(self).hs_done,
                spin: final(self).spin,
                local_cids: final(self).local_cids,
                ..*old(self)
            }),
            // CONN-IF (G1): the streams kept, or closed with no event (a close).
            Connection::streams_opened(*old(self), *final(self)),
            final(self).rx_measure() <= old(self).rx_measure(),
            // §8.1: an open, not yet complete connection whose ALPN is not `h3` closes with 0x0178.
            old(self).phase_spec() is Open && !old(self).live(PacketKind::OneRtt) && alpn@ != seq![0x68u8, 0x33u8]
                ==> final(self).phase_spec() is Closing
                && final(self).close_spec() == Some((false, (CRYPTO_ERROR_BASE + 0x78) as u64, Seq::<u8>::empty())),
            complete_close_ok(*old(self), *final(self), alpn@),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).crypto_kept(*old(self)),
            final(self).crypto_end_spec(PacketKind::Initial) == old(self).crypto_end_spec(PacketKind::Initial),
            final(self).phase_spec() is Open ==> old(self).phase_spec() is Open,
            drained_kept(*final(self), *old(self)),
            final(self).phase_spec() is Open ==> final(self).live(PacketKind::OneRtt),
            final(self).live(PacketKind::OneRtt) ==> crypto_drained(*final(self), PacketKind::Initial)
                && crypto_drained(*final(self), PacketKind::Handshake),
            // Initial's and Handshake's retires, only in the call that completes. Excluded: `discard`'s own (above),
            // `issue_cids` and a close (`close_internal`): the cost sweep's other sites (9b4).
            old(bud).n() - final(bud).n() <= (if !old(self).live(PacketKind::OneRtt) && final(self).live(PacketKind::OneRtt) {
                2 * c_disc()
            } else {
                0
            }),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@)),
    {
        proof { reveal(parts::wf_parts); }
        if now > self.now {
            self.now = now;
        }
        self.chal_used = 0;
        if !matches!(self.lc.phase(), Phase::Open) || self.complete {
            proof {
                reveal(crate::crx::crx_ok);
            }
            return;
        }
        self.complete_checked_b(alpn, rand, Ghost(*old(self)), Tracked(bud));
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-8.1
    //# When using ALPN, endpoints MUST immediately close a connection (see
    //# Section 10.2 of [QUIC-TRANSPORT]) with a no_application_protocol TLS
    //# alert (QUIC error code 0x0178; see Section 4.8) if an application
    //# protocol is not negotiated.
    /// `on_handshake_complete_body_b` past its phase check (split as `complete_checked`).
    #[verifier::spinoff_prover]
    fn complete_checked_b(&mut self, alpn: &[u8], rand: &[u8; RAND_LEN], Ghost(o): Ghost<Connection>, Tracked(bud): Tracked<&mut Budget>)
        requires
            o.wf(),
            o.settled(),
            *old(self) == (Connection { now: old(self).now, chal_used: old(self).chal_used, ..o }),
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            !old(self).complete,
            old(bud).n() >= (if !o.live(PacketKind::OneRtt) {
                2 * c_disc()
            } else {
                0
            }),
        ensures
            // The frame (G2): `complete_open_b`'s or a close's fields, and the stamp.
            *final(self) == (Connection {
                now: final(self).now,
                chal_used: final(self).chal_used,
                lc: final(self).lc,
                streams: final(self).streams,
                dead: final(self).dead,
                live_i: final(self).live_i,
                live_h: final(self).live_h,
                sent_i: final(self).sent_i,
                sent_h: final(self).sent_h,
                crx_i: final(self).crx_i,
                crx_h: final(self).crx_h,
                ctx_i: final(self).ctx_i,
                ctx_h: final(self).ctx_h,
                recv_i: final(self).recv_i,
                recv_h: final(self).recv_h,
                cid_updates: final(self).cid_updates,
                issued_g: final(self).issued_g,
                recovery: final(self).recovery,
                rs: final(self).rs,
                complete: final(self).complete,
                hs_done: final(self).hs_done,
                spin: final(self).spin,
                local_cids: final(self).local_cids,
                ..o
            }),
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
            final(self).crypto_kept(o),
            final(self).crypto_end_spec(PacketKind::Initial) == o.crypto_end_spec(PacketKind::Initial),
            final(self).phase_spec() is Open ==> o.phase_spec() is Open,
            drained_kept(*final(self), o),
            final(self).phase_spec() is Open ==> final(self).live(PacketKind::OneRtt),
            final(self).live(PacketKind::OneRtt) ==> crypto_drained(*final(self), PacketKind::Initial)
                && crypto_drained(*final(self), PacketKind::Handshake),
            // Initial's and Handshake's retires, only in the call that completes. Excluded: `discard`'s own (above),
            // `issue_cids` and a close (`close_internal`): the cost sweep's other sites (9b4).
            old(bud).n() - final(bud).n() <= (if !o.live(PacketKind::OneRtt) && final(self).live(PacketKind::OneRtt) {
                2 * c_disc()
            } else {
                0
            }),
            final(self).budgeted() == o.budgeted(),
            Connection::rs_kept(o, *final(self)),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@)),
    {
        proof { reveal(parts::wf_parts); }
        // ALPN first: §8.1's close is owed whatever else is wrong.
        if let Err(c) = check_alpn(alpn) {
            self.close_internal(c);
            return;
        }
        // `streams.is_none()` is unreachable (`on_peer_params` sets both); `wf`'s `complete` clause
        // needs it, and it costs less than one more conjunct.
        if self.peer_tp.is_none() || self.streams.is_none() {
            self.close_internal(INTERNAL_ERROR);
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
            old(bud).n() >= 2 * c_disc(),
        ensures
            // The frame (G2): the two discards, the completion flags and the issued CIDs.
            *final(self) == (Connection {
                live_i: final(self).live_i,
                live_h: final(self).live_h,
                sent_i: final(self).sent_i,
                sent_h: final(self).sent_h,
                crx_i: final(self).crx_i,
                crx_h: final(self).crx_h,
                ctx_i: final(self).ctx_i,
                ctx_h: final(self).ctx_h,
                recv_i: final(self).recv_i,
                recv_h: final(self).recv_h,
                cid_updates: final(self).cid_updates,
                issued_g: final(self).issued_g,
                recovery: final(self).recovery,
                rs: final(self).rs,
                complete: final(self).complete,
                hs_done: final(self).hs_done,
                spin: final(self).spin,
                local_cids: final(self).local_cids,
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
            crypto_drained(*final(self), PacketKind::Initial) && crypto_drained(*final(self), PacketKind::Handshake),
            old(bud).n() - final(bud).n() <= 2 * c_disc(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            // N9: the CIDs issued are `rand`'s.
            Connection::n9_from(*old(self), *final(self), rand_cids(rand@)),
    {
        proof { reveal(parts::wf_parts); }
        let ghost s0 = *self;
        self.discard_b(PacketKind::Initial, Tracked(bud));
        let ghost s1 = *self;
        self.discard_b(PacketKind::Handshake, Tracked(bud));
        let ghost s2 = *self;
        proof {
            reveal(crate::crx::crx_ok);
        }
        self.complete = true;
        self.hs_done = HsDone::Pending;
        self.spin = rand[128] & 1 == 1;
        self.issue_cids(rand);
        proof {
            reveal(Connection::moved_discard);
            reveal(Connection::moved_cids);
            reveal(crate::crx::crx_ok);
            assert forall|k: PacketKind| #[trigger] crypto_drained(*old(self), k) implies crypto_drained(*self, k) by {
                assert(crypto_drained(s0, k));
                assert(crypto_drained(s1, k));
                assert(crypto_drained(s2, k));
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
            old(bud).n() >= (if data@.len() == 0 { 0 } else { 2 * data@.len() + 2 * old(self).crypto_cap_spec(level) + 1 }),
        ensures
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_crypto_write(old(self).view_spec(), final(self).view_spec()),
            Self::crypto_write_ensures(*old(self), *final(self), level, data),
            old(bud).n() - final(bud).n() <= (if data@.len() == 0 { 0 } else { 2 * data@.len() + 2 * old(self).crypto_cap_spec(level) + 1 }),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            self.crypto_write_body_b(level, data, Tracked(bud))
        };
        proof { lemma_rs_kept_view(o_rk, *self); }
        r_rk
    }

    #[verifier::spinoff_prover]
    pub(super) fn crypto_write_body_b(&mut self, level: PacketKind, data: &[u8], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            !(level is OneRtt),
            old(bud).n() >= (if data@.len() == 0 { 0 } else { 2 * data@.len() + 2 * old(self).crypto_cap_spec(level) + 1 }),
        ensures
            // The frame (G2): no other field moves.
            *final(self) == (Connection { ctx_i: final(self).ctx_i, ctx_h: final(self).ctx_h, ..*old(self) }),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).crypto_kept(*old(self)),
            final(self).crypto_end_spec(PacketKind::Initial) == old(self).crypto_end_spec(PacketKind::Initial),
            final(self).phase_spec() == old(self).phase_spec(),
            drained_kept(*final(self), *old(self)),
            final(self).crypto_flushed(level),
            final(self).hs_known_same(*old(self)),
            old(bud).n() - final(bud).n() <= (if data@.len() == 0 { 0 } else { 2 * data@.len() + 2 * old(self).crypto_cap_spec(level) + 1 }),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        // The queue holds at most `CRYPTO_SEND_CAP` bytes (`SendStream::write`'s requires, checked by `fits`); nothing
        // proves a bound on the bytes TLS writes per level yet, so a write past it is dropped, as one past `VARINT_MAX`
        // is (carryover cat-C15-crypto-write).
        proof { reveal(parts::wf_pieces); reveal(parts::wf_parts); }
        self.crypto_write_ctx_b(level, data, Tracked(bud));
        proof {
            // Writes only reach a live space's context; a flush keeps the state and the sets.
            lemma_ctx_both(*old(self));
            lemma_ctx_both(*self);
        }
    }

    /// `crypto_write_body_b`'s mutation alone (split for the rlimit): the write to a live, open level's send context
    /// when it fits, then the flush; only the two send contexts move, each keeping what `wf` reads of it.
    #[verifier::spinoff_prover]
    fn crypto_write_ctx_b(&mut self, level: PacketKind, data: &[u8], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).ctx_i.wf(),
            old(self).ctx_h.wf(),
            !(level is OneRtt),
            old(bud).n() >= (if data@.len() == 0 { 0 } else { 2 * data@.len() + 2 * old(self).crypto_cap_spec(level) + 1 }),
        ensures
            // The frame (G2): no other field moves.
            *final(self) == (Connection { ctx_i: final(self).ctx_i, ctx_h: final(self).ctx_h, ..*old(self) }),
            final(self).ctx_i.wf(),
            final(self).ctx_i.cap_spec() == old(self).ctx_i.cap_spec(),
            final(self).ctx_i.ranges_held() == old(self).ctx_i.ranges_held(),
            final(self).ctx_i.td_nodes() == old(self).ctx_i.td_nodes(),
            final(self).ctx_i.td_window() == old(self).ctx_i.td_window(),
            final(self).ctx_i.state() == old(self).ctx_i.state(),
            final(self).ctx_i.flight_spec() == old(self).ctx_i.flight_spec(),
            final(self).ctx_h.wf(),
            final(self).ctx_h.cap_spec() == old(self).ctx_h.cap_spec(),
            final(self).ctx_h.ranges_held() == old(self).ctx_h.ranges_held(),
            final(self).ctx_h.td_nodes() == old(self).ctx_h.td_nodes(),
            final(self).ctx_h.td_window() == old(self).ctx_h.td_window(),
            final(self).ctx_h.state() == old(self).ctx_h.state(),
            final(self).ctx_h.flight_spec() == old(self).ctx_h.flight_spec(),
            final(self).crypto_flushed(level),
            old(bud).n() - final(bud).n() <= (if data@.len() == 0 { 0 } else { 2 * data@.len() + 2 * old(self).crypto_cap_spec(level) + 1 }),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        // An empty write queues nothing: skipped, so it takes no unit (ConnApi's `x_conn(0)`).
        if matches!(self.lc.phase(), Phase::Open) && data.len() > 0 && data.len() <= MAX_QUEUE {
            match level {
                PacketKind::Initial => if self.live_i && self.ctx_i.fits(data.len()) {
                    let _ = self.ctx_i.write_b(data, false, Tracked(bud));
                },
                PacketKind::Handshake => if self.live_h && self.ctx_h.fits(data.len()) {
                    let _ = self.ctx_h.write_b(data, false, Tracked(bud));
                },
                PacketKind::OneRtt => {},
            }
        }
        self.crypto_flush_ctx(level);
    }

    /// `crypto_write_ctx_b`'s flush (split for the rlimit): level `level`'s send context flushed, nothing else moved.
    #[verifier::spinoff_prover]
    fn crypto_flush_ctx(&mut self, level: PacketKind)
        requires
            old(self).ctx_i.wf(),
            old(self).ctx_h.wf(),
        ensures
            *final(self) == (Connection { ctx_i: final(self).ctx_i, ctx_h: final(self).ctx_h, ..*old(self) }),
            final(self).ctx_i.wf(),
            final(self).ctx_i.cap_spec() == old(self).ctx_i.cap_spec(),
            final(self).ctx_i.ranges_held() == old(self).ctx_i.ranges_held(),
            final(self).ctx_i.td_nodes() == old(self).ctx_i.td_nodes(),
            final(self).ctx_i.td_window() == old(self).ctx_i.td_window(),
            final(self).ctx_i.state() == old(self).ctx_i.state(),
            final(self).ctx_i.flight_spec() == old(self).ctx_i.flight_spec(),
            final(self).ctx_h.wf(),
            final(self).ctx_h.cap_spec() == old(self).ctx_h.cap_spec(),
            final(self).ctx_h.ranges_held() == old(self).ctx_h.ranges_held(),
            final(self).ctx_h.td_nodes() == old(self).ctx_h.td_nodes(),
            final(self).ctx_h.td_window() == old(self).ctx_h.td_window(),
            final(self).ctx_h.state() == old(self).ctx_h.state(),
            final(self).ctx_h.flight_spec() == old(self).ctx_h.flight_spec(),
            final(self).crypto_flushed(level),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        // Every write is a flush point: a TLS message goes at the next transmission (D10 (c)).
        match level {
            PacketKind::Initial => self.ctx_i.flush(),
            PacketKind::Handshake => self.ctx_h.flush(),
            PacketKind::OneRtt => {},
        }
    }
}

} // verus!
