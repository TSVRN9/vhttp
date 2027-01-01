//! Application side.

use super::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::conn::{allowed_stream_write_err, stream_writable, stream_write_len};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_step::{frame_on_reset_candidate, frame_stream_release, frame_stream_reset, frame_stream_stop_sending, frame_stream_write};

verus! {

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed, crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

impl Connection {
    /// How many more bytes `stream_write` accepts on stream `id` (`Streams::send_room_spec`).
    pub open(super) spec fn send_room_spec(&self, id: u64) -> int {
        match self.streams {
            Some(s) => s.send_room_spec(id),
            None => 0,
        }
    }

    /// Whether `id`'s sending part has its FIN written.
    pub open(super) spec fn fin_written(&self, id: u64) -> bool {
        self.streams matches Some(s) && s.tx_part(id) matches Some(p) && p.fin_written_spec()
    }

    /// Stream `id`'s sending part, if any, is flushed.
    pub open(super) spec fn flushed(&self, id: u64) -> bool {
        self.streams matches Some(s) ==> (s.tx_part(id) matches Some(p) ==> p.flush_point() == p.all_written().len())
    }

    /// `send_room_spec`: the room `stream_write` has for stream `id`.
    pub(super) fn stream_room_b(&self, id: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf(),
            old(bud).n() >= c_find() + c_swap(),
        ensures
            r as int == self.send_room_spec(id),
            old(bud).n() - final(bud).n() <= c_find() + c_swap(),
            final(bud).asked() <= old(bud).asked(),
    {
        proof { reveal(parts::wf_streams); }
        match &self.streams {
            Some(s) => s.send_room_b(id, Tracked(bud)),
            None => 0,
        }
    }

    /// The application stops reading `id` (STOP_SENDING).
    pub fn stream_stop_sending(&mut self, id: u64, code: u64)
        requires
            old(self).wf(),
            old(self).settled(),
            code <= VARINT_MAX,
        ensures
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            conn_rec_same(old(self).view_spec(), final(self).view_spec()),
            conn_rx_ended(old(self).view_spec(), final(self).view_spec()),
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_stream_stop_sending(old(self).view_spec(), final(self).view_spec()),
            Self::stream_stop_sending_ensures(*old(self), *final(self), id, code),
            // ruling RSF-R1: STOP_SENDING with `code` pending (RFC 9000 §19.5).
            conn_stop_queued(old(self).view_spec(), final(self).view_spec(), id, code),
            conn_stop_kept(old(self).view_spec(), final(self).view_spec(), id),
            // QS-4b (G1): the streams take a step (`conn_peer_step`), the peer limits kept.
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            conn_hist_by(old(self).view_spec(), final(self).view_spec(), ISet::empty(), None, ISet::empty(), Some(id)),
            conn_turn(old(self).view_spec(), final(self).view_spec()),
            conn_stop_recorded(old(self).view_spec(), final(self).view_spec(), id, code),
            conn_judges_kept(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            self.stream_stop_sending_body(id, code);
            proof {
                Connection::lemma_conn_stopped(o, *self, id);
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); Connection::lemma_rx_ended_kept(o_rk, *self); }
        r_rk
    }

    pub(super) fn stream_stop_sending_body(&mut self, id: u64, code: u64)
        requires
            old(self).wf(),
            old(self).settled(),
            code <= VARINT_MAX,
        ensures
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
            // The frame (G2): no other field moves.
            *final(self) == (Connection { streams: final(self).streams, ..*old(self) }),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).events_spec() == old(self).events_spec(),
            final(self).keeps_later(*old(self)),
            Connection::streams_stopped(*old(self), *final(self), id),
            conn_stop_recorded(old(self).view_spec(), final(self).view_spec(), id, code),
            conn_stop_queued(old(self).view_spec(), final(self).view_spec(), id, code),
            conn_stop_kept(old(self).view_spec(), final(self).view_spec(), id),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost o = *self;
        if let Some(s) = &mut self.streams {
            s.stop_sending(id, code);
        }
        proof {
            Connection::lemma_streams_conn(o, *self);
            Connection::lemma_ev_stopped(o, *self, id);
            self.lemma_keeps_streams(o);
        }
    }

    /// `tail` is the reset token of an active CID we have used.
    pub open(super) spec fn reset_matches(&self, tail: Seq<u8>) -> bool {
        reset_match(self.peer_cids.entries(), tail)
    }

    /// ... and has sent with on path `path`'s slot (§10.3.1: the token counts for that path's address).
    pub open(super) spec fn reset_matches_on(&self, tail: Seq<u8>, path: PathId) -> bool {
        reset_match_on(self.peer_cids.entries(), tail, path)
    }

    /// The tokens `takes_reset` compares, with the paths they count on.
    pub fn token_marks(&self) -> (r: crate::cid::TokenMarks)
        requires
            self.wf(),
        ensures
            forall|t: Seq<u8>, p: PathId| #[trigger] self.reset_matches_on(t, p) <==> exists|i: int|
                0 <= i < 8 && #[trigger] crate::cid::marked_at(r@, i, t, p),
    {
        proof { reveal(parts::wf_parts); }
        self.peer_cids.token_marks()
    }

    /// `reset_matches_on`, asked: whether `tail` is the reset token of a CID sent with on path `path`.
    pub fn takes_reset(&self, tail: &[u8; 16], path: PathId) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.reset_matches_on(tail@, path),
    {
        proof { reveal(parts::wf_parts); }
        self.peer_cids.takes_reset(tail, path)
    }

    /// A datagram's last 16 bytes, when its first packet will not decrypt or the shell routed it as
    /// a reset: a match with the token of a CID sent with on the datagram's path ends the connection (§10.3.1).
    pub fn on_reset_candidate(&mut self, tail: &[u8; 16], path: PathId, now: u64)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_on_reset_candidate(old(self).view_spec(), final(self).view_spec()),
            Self::on_reset_candidate_ensures(*old(self), *final(self), tail, path, now),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            conn_rec_same(old(self).view_spec(), final(self).view_spec()),
            conn_tail_ended(old(self).view_spec(), final(self).view_spec()),
            conn_owed_kept(old(self).view_spec(), final(self).view_spec()),
            conn_shut_now(old(self).view_spec(), final(self).view_spec()),
            // CONN-IF (G1): a matching token closes the streams with no event (RFC 9000 §10.3.1; `conn_peer_step`'s
            // `Some` to `None` arm); otherwise they are kept.
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            conn_hist_step(old(self).view_spec(), final(self).view_spec(), ISet::empty(), None),
            conn_turn(old(self).view_spec(), final(self).view_spec()),
            conn_judges_kept(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            self.on_reset_candidate_body(tail, path, now);
            proof {
                Connection::lemma_conn_opened(o, *self);
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); Connection::lemma_rx_ended_kept(o_rk, *self); Connection::lemma_shut_view(o_rk, *self); }
        r_rk
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
    //# However, the comparison MUST be performed
    //# when the first packet in an incoming datagram either cannot be
    //# associated with a connection or cannot be decrypted.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
    //# If the last 16 bytes of the datagram are identical in value to a
    //# stateless reset token, the endpoint MUST enter the draining period
    //# and not send any further packets on this connection.
    #[verifier::spinoff_prover]
    pub(super) fn on_reset_candidate_body(&mut self, tail: &[u8; 16], path: PathId, now: u64)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).now == crate::api_spec::ld_run::clamped(now, old(self).now),
            // The frame (G2): no other field moves.
            *final(self) == (Connection { now: final(self).now, lc: final(self).lc, streams: final(self).streams, dead: final(self).dead, ..*old(self) }),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            old(self).reset_matches_on(tail@, path) && old(self).phase_spec() is Open ==> final(self).phase_spec() is Draining,
            old(self).reset_matches_on(tail@, path) && old(self).phase_spec() is Closing ==> final(self).phase_spec() is Draining,
            old(self).reset_matches_on(tail@, path) ==> !(final(self).phase_spec() is Open),
            !old(self).reset_matches_on(tail@, path) ==> final(self).phase_spec() == old(self).phase_spec(),
            final(self).phase_spec() is Closed ==> old(self).phase_spec() is Closed,
            final(self).phase_spec() is Closing ==> old(self).phase_spec() is Closing,
            !old(self).reset_matches(tail@) ==> final(self).phase_spec() == old(self).phase_spec(),
            final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes() && final(self).owed_kept(*old(self)),
            final(self).phase_spec() is Closing ==> old(self).phase_spec() is Closing,
            forall|q: PathId| #[trigger] final(self).amp_trace(q) == old(self).amp_trace(q),
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
            // H34F-R7: the streams go only with a matching token, which leaves Open.
            final(self).streams is None && old(self).reset_matches_on(tail@, path) || final(self).streams == old(self).streams,
            Connection::ended_less(*old(self), *final(self)),
            Connection::shut_after(*old(self), *final(self)),
            old(self).phase_spec() is Open && now < u64::MAX && old(self).timers_later(now) ==> final(self).timers_later(now),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        proof {
            if reset_match_on(self.peer_cids.entries(), tail@, path) {
                crate::cid::lemma_match_on_any(self.peer_cids.entries(), tail@, path);
            }
        }
        if self.peer_cids.matches_reset(tail, path) {
            self.drain_on_reset(now);
        } else {
            if now > self.now {
                self.now = now;
            }
            proof {
                Connection::lemma_retired_same(*old(self), *self);
                // a match of nothing moves the clock alone, which no timer's term reads
                let o = *old(self);
                if o.phase_spec() is Open && o.timers_later(now) {
                    assert(self.pto_spec() == o.pto_spec());
                    assert(later(self.idle_term(), now));
                    assert(later(self.hs_term(), now));
                    assert(later(self.redraw_term(), now));
                    assert forall|k: PacketKind| later(#[trigger] self.rs_term(k), now) by {
                        assert(later(o.rs_term(k), now));
                    }
                    assert forall|q: PathId| #[trigger] self.paths.has(q) && timed(self.paths.path(q)) implies now < expiry(self.paths.path(q)) by {
                        assert(o.paths.has(q) && timed(o.paths.path(q)));
                    }
                    assert(self.timers_later(now));
                }
            }
        }
    }

    /// `on_reset_candidate_body` once the token matched (split from it for the rlimit): §10.2.2's draining period, from
    /// `now` or, of a closing connection, to the end it had, and the streams buried.
    #[verifier::spinoff_prover]
    fn drain_on_reset(&mut self, now: u64)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).now == crate::api_spec::ld_run::clamped(now, old(self).now),
            *final(self) == (Connection { now: final(self).now, lc: final(self).lc, streams: final(self).streams, dead: final(self).dead, ..*old(self) }),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            old(self).phase_spec() is Open || old(self).phase_spec() is Closing ==> final(self).phase_spec() is Draining,
            !(final(self).phase_spec() is Open),
            final(self).phase_spec() is Closed ==> old(self).phase_spec() is Closed,
            final(self).close_spec() == old(self).close_spec() && final(self).closes() == old(self).closes() && final(self).owed_kept(*old(self)),
            final(self).phase_spec() is Closing ==> old(self).phase_spec() is Closing,
            forall|q: PathId| #[trigger] final(self).amp_trace(q) == old(self).amp_trace(q),
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
            final(self).streams is None || final(self).streams == old(self).streams,
            Connection::ended_less(*old(self), *final(self)),
            Connection::shut_after(*old(self), *final(self)),
            old(self).phase_spec() is Open && now < u64::MAX && old(self).timers_later(now) ==> final(self).timers_later(now),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        if now > self.now {
            self.now = now;
        }
        let pto = self.pto();
        proof {
            self.lemma_pto_spec_pos();
        }
        self.lc.enter_draining(self.now, pto);
        let ghost cs = *self;
        self.bury_streams();
        proof {
            Connection::lemma_streams_conn(cs, *self);
            Connection::lemma_retired_same(*old(self), *self);
        }
    }
}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
/// `stream_write_b`'s map work: its room lookup (`send_room_b`), `Streams::write_b`'s (two lookups, an insert and
/// a descent; the insert's pending-set updates, or the found entry's swaps, are three swaps more) and the flush's (`flush_b`: a lookup and two
/// swaps).
pub open spec fn c_wmap() -> nat {
    4 * c_find() + 7 * c_swap() + c_ins()
}

/// `Connection::write_refused` on the streams: stream `id` takes no write of the bytes its room allows.
pub(crate) open spec fn streams_write_refused(s: Streams, id: u64, len: nat) -> bool {
    let room = s.send_room_spec(id);
    let n: nat = if len > room {
        if room >= 0 {
            room as nat
        } else {
            0
        }
    } else {
        len
    };
    !(match s.tx_part(id) {
        Some(p) => write_ok(p, n),
        None => s.uni_openable(id) && n <= VARINT_MAX,
    })
}

impl Connection {
    /// Stream `id`'s send-queue capacity (`streams::write_cap`), 0 without streams.
    pub closed spec fn write_cap_spec(&self, id: u64) -> nat {
        match self.streams {
            Some(s) => write_cap(s, id),
            None => 0,
        }
    }

    /// `stream_write_b`'s queue term is a constant: every sending part has the application streams' queue capacity
    /// (`streams::lemma_write_cap_le`), so `ConnApi::stream_write`'s cost fits `x_conn(data.len())`.
    pub proof fn lemma_write_cap_le(&self, id: u64)
        requires
            self.wf(),
        ensures
            self.write_cap_spec(id) <= STREAM_SEND_CAP,
    {
        reveal(parts::wf_streams);
        if let Some(s) = self.streams {
            crate::streams::lemma_write_cap_le(s, id);
        }
    }

    /// `stream_write` may refuse: no streams, or stream `id` takes no write of the bytes its room allows
    /// (`Streams::write_ensures`' `Ok <==>`, at `stream_write_len`'s count).
    pub open(super) spec fn write_refused(&self, id: u64, len: nat) -> bool {
        match self.streams {
            None => true,
            Some(s) => streams_write_refused(s, id, len),
        }
    }

    /// `write_refused` over the view is `ConnApi::stream_write`'s refusal clause.
    pub(super) proof fn lemma_write_refused(o: Connection, id: u64, len: nat)
        requires
            o.write_refused(id, len),
        ensures
            allowed_stream_write_err(
                o.view_spec().streams.streams is Some,
                stream_writable(o.view_spec(), id, stream_write_len(o.view_spec(), id, len)),
            ),
    {
        super::bridge::lemma_bridge_send_room_spec();
        assert(o.view_spec().v_send_room_spec(id) == o.send_room_spec(id));
    }

    /// `stream_write_core_b` with its refusal and frame stated over the view (ConnApi's clauses; split for the rlimit).
    #[verifier::spinoff_prover]
    pub fn stream_write_b(&mut self, id: u64, data: &[u8], fin: bool, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<usize, ()>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= 2 * data@.len() + 2 * old(self).write_cap_spec(id) + 1 + c_wmap(),
        ensures
            final(bud).asked() <= old(bud).asked() + 2 * old(self).write_cap_spec(id) + crate::streams::entry_node() + 12 * node_bytes::<()>(),
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_stream_write(old(self).view_spec(), final(self).view_spec()),
            Self::stream_write_ensures(*old(self), *final(self), id, data, fin, r),
            // RFC 9000 §4.5, §19.11 (api/conn.rs `allowed_stream_write_err`): a refusal only without streams or for a
            // stream that takes no write of the bytes the room allows (`Streams::write_ensures`' `Ok <==>`).
            r is Err ==> allowed_stream_write_err(
                old(self).view_spec().streams.streams is Some,
                stream_writable(old(self).view_spec(), id, stream_write_len(old(self).view_spec(), id, data@.len())),
            ),
            old(bud).n() - final(bud).n() <= 2 * data@.len() + 2 * old(self).write_cap_spec(id) + 1 + c_wmap(),
            // QS-4b (G1): the streams take a step that may end `id`'s sending part by our FIN (`conn_peer_step_by`),
            // the peer limits kept.
            conn_peer_step_by(old(self).view_spec(), final(self).view_spec(), write_fin(id, data@.len(), fin, r), None),
            conn_hist_step(old(self).view_spec(), final(self).view_spec(), ISet::empty(), write_of(id, data@, r)),
            conn_turn(old(self).view_spec(), final(self).view_spec()),
            write_open(old(self).view_spec().streams.streams, id, data@.len(), fin, r),
            conn_judges_kept(old(self).view_spec(), final(self).view_spec()),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            conn_rec_same(old(self).view_spec(), final(self).view_spec()),
            conn_rx_ended(old(self).view_spec(), final(self).view_spec()),
            (r matches Ok(n) && n == 0 && data@.len() > 0) ==> *final(self) == *old(self),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            let r = self.stream_write_core_b(id, data, fin, Tracked(bud));
            proof {
                if r is Err {
                    Connection::lemma_write_refused(o, id, data@.len());
                }
                Connection::lemma_conn_app(o, *self, write_fin(id, data@.len(), fin, r), None, write_of(id, data@, r));
            }
            r
        };
        proof { lemma_rs_kept_view(o_rk, *self); Connection::lemma_rx_ended_kept(o_rk, *self); }
        r_rk
    }

    #[verifier::spinoff_prover]
    pub(super) fn stream_write_core_b(&mut self, id: u64, data: &[u8], fin: bool, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<usize, ()>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= 2 * data@.len() + 2 * old(self).write_cap_spec(id) + 1 + c_wmap(),
        ensures
            final(bud).asked() <= old(bud).asked() + 2 * old(self).write_cap_spec(id) + crate::streams::entry_node() + 12 * node_bytes::<()>(),
            // The frame (G2): no other field moves.
            *final(self) == (Connection { streams: final(self).streams, ..*old(self) }),
            Self::stream_write_ensures(*old(self), *final(self), id, data, fin, r),
            r is Err ==> old(self).write_refused(id, data@.len()),
            // Rule 5 (RFC 9000 §4.5, §4.6): as `stream_write`, over the exec state.
            r is Err ==> allowed_stream_write_err(old(self).streams is Some, !old(self).write_refused(id, data@.len())),
            // The bytes' copy and the queue's allocation on the first write (`Streams::write_b`, R8; L-QS-2), and the
            // map work (`c_wmap`).
            old(bud).n() - final(bud).n() <= 2 * data@.len() + 2 * old(self).write_cap_spec(id) + 1 + c_wmap(),
            Connection::streams_app(*old(self), *final(self), write_fin(id, data@.len(), fin, r), None, write_of(id, data@, r)),
            write_open(old(self).streams, id, data@.len(), fin, r),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
            (r matches Ok(n) && n == 0 && data@.len() > 0) ==> *final(self) == *old(self),
    {
        let ghost o = *self;
        let r = self.stream_write_part_b(id, data, fin, Tracked(bud));
        let ghost cw = *self;
        // A write taken whole is a flush point (D10 (c)): each complete H3 output goes at the next transmission.
        if let Ok(n) = r {
            if n == data.len() {
                proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
                if let Some(s) = &mut self.streams {
                    s.flush_b(id, Tracked(bud));
                }
                proof {
                    Connection::lemma_streams_conn(cw, *self);
                    Connection::lemma_ev_quiet(cw, *self);
                }
            }
        }
        proof {
            if r matches Ok(n) && n == data@.len() {
                Connection::lemma_quiet_tidy(cw, *self);
            }
            Connection::lemma_write_core_post(o, cw, *self, id, data, fin, r);
        }
        r
    }

    /// `stream_write_core_b`'s postcondition from its write (`o` to `cw`) and its flush, if the write was taken whole
    /// (`cw` to `c`; split for the rlimit).
    #[verifier::spinoff_prover]
    proof fn lemma_write_core_post(o: Connection, cw: Connection, c: Connection, id: u64, data: &[u8], fin: bool, r: Result<usize, ()>)
        requires
            o.wf(),
            o.settled(),
            cw.wf(),
            cw == (Connection { streams: cw.streams, ..o }),
            cw.rx_measure() <= o.rx_measure(),
            r matches Ok(n) ==> n <= data@.len() && (n < data@.len() ==> n == o.send_room_spec(id)),
            r matches Ok(n) ==> (n > 0 || data@.len() == 0 && fin) ==> cw.fin_written(id) == (fin && n == data@.len()),
            Connection::streams_app(o, cw, write_fin(id, data@.len(), fin, r), None, write_of(id, data@, r)),
            !(r matches Ok(n) && n == data@.len()) ==> c == cw,
            r matches Ok(n) && n == data@.len() ==> {
                &&& c == (Connection { streams: c.streams, ..cw })
                &&& c.wf()
                &&& c.flushed(id)
                &&& forall|j: u64| #[trigger] c.fin_written(j) == cw.fin_written(j)
                &&& c.rx_measure() <= cw.rx_measure()
                &&& Connection::streams_quiet(cw, c)
                &&& super::streams_told(cw.streams, c.streams)
            },
        ensures
            c == (Connection { streams: c.streams, ..o }),
            Self::stream_write_ensures(o, c, id, data, fin, r),
            Connection::streams_app(o, c, write_fin(id, data@.len(), fin, r), None, write_of(id, data@, r)),
    {
        c.lemma_keeps_streams(o);
        assert(c.settled());
        assert(c.out_log() == o.out_log());
        assert(c.events_spec() == o.events_spec());
        if let Some(s) = cw.streams {
            crate::streams::lemma_tidy_refl(s);
        }
        Connection::lemma_app_then_quiet(o, cw, c, write_fin(id, data@.len(), fin, r), None, write_of(id, data@, r));
    }

    /// `stream_write_core_b` up to its flush (split for the rlimit): the bytes the room takes (`send_room_b`), written.
    pub(super) fn stream_write_part_b(&mut self, id: u64, data: &[u8], fin: bool, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<usize, ()>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= 2 * data@.len() + 2 * old(self).write_cap_spec(id) + 1 + 3 * c_find() + 5 * c_swap() + c_ins(),
        ensures
            final(bud).asked() <= old(bud).asked() + 2 * old(self).write_cap_spec(id) + crate::streams::entry_node() + 6 * node_bytes::<()>(),
            final(self).wf(),
            *final(self) == (Connection { streams: final(self).streams, ..*old(self) }),
            final(self).rx_measure() <= old(self).rx_measure(),
            // A refusal only without streams or for a stream that takes no write of the bytes the room allows.
            r is Err ==> old(self).write_refused(id, data@.len()),
            // Rule 5 (RFC 9000 §4.5, §4.6): as `stream_write`, over the exec state.
            r is Err ==> allowed_stream_write_err(old(self).streams is Some, !old(self).write_refused(id, data@.len())),
            r matches Ok(n) ==> n <= data@.len() && (n < data@.len() ==> n == old(self).send_room_spec(id)),
            r matches Ok(n) ==> (n > 0 || data@.len() == 0 && fin) ==> final(self).fin_written(id) == (fin && n
                == data@.len()),
            old(bud).n() - final(bud).n() <= 2 * data@.len() + 2 * old(self).write_cap_spec(id) + 1 + 3 * c_find() + 5
                * c_swap() + c_ins(),
            Connection::streams_app(*old(self), *final(self), write_fin(id, data@.len(), fin, r), None, write_of(id, data@, r)),
            write_open(old(self).streams, id, data@.len(), fin, r),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
            (r matches Ok(n) && n == 0 && data@.len() > 0) ==> *final(self) == *old(self),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost o = *self;
        let r = match &mut self.streams {
            Some(s) => Self::write_in_room_b(s, id, data, fin, Tracked(bud)),
            None => Err(()),
        };
        proof {
            Connection::lemma_streams_conn(o, *self);
            Connection::lemma_ev_app(o, *self, write_fin(id, data@.len(), fin, r), None, write_of(id, data@, r));
        }
        r
    }

    /// `stream_write_part_b`'s write on the streams (split for the rlimit, so no `Connection` invariant is in context
    /// here): the bytes the room takes (`send_room_b`), written.
    fn write_in_room_b(s: &mut Streams, id: u64, data: &[u8], fin: bool, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<usize, ()>)
        requires
            old(s).wf(),
            !old(s).failed_spec(),
            old(bud).n() >= 2 * data@.len() + 2 * write_cap(*old(s), id) + 1 + 3 * c_find() + 5 * c_swap() + c_ins(),
        ensures
            final(bud).asked() <= old(bud).asked() + 2 * write_cap(*old(s), id) + crate::streams::entry_node() + 6 * node_bytes::<()>(),
            final(s).wf(),
            !final(s).failed_spec(),
            tx_kept_but(*old(s), *final(s), None),
            final(s).measure() <= old(s).measure(),
            // §4.5, §19.11: with live streams, a refusal is only for a stream that takes no write of the room's bytes.
            r is Err ==> allowed_stream_write_err(true, !streams_write_refused(*old(s), id, data@.len())),
            r matches Ok(n) ==> n <= data@.len() && (n < data@.len() ==> n == old(s).send_room_spec(id)),
            r matches Ok(n) ==> (n > 0 || data@.len() == 0 && fin) ==> (final(s).tx_part(id) matches Some(p)
                && p.fin_written_spec()) == (fin && n == data@.len()),
            old(bud).n() - final(bud).n() <= 2 * data@.len() + 2 * write_cap(*old(s), id) + 1 + 3 * c_find() + 5
                * c_swap() + c_ins(),
            // QS-4b: nothing written, or a write that may end `id`'s sending part by our FIN.
            (*final(s) == *old(s) && (r matches Ok(n) ==> n == 0)) || peer_app(*old(s), *final(s), write_fin(id, data@.len(), fin, r), None, write_of(id, data@, r)),
            write_open(Some(*old(s)), id, data@.len(), fin, r),
            // A write that finds no room changes nothing.
            (r matches Ok(n) && n == 0 && data@.len() > 0) ==> *final(s) == *old(s),
            inits_kept(*old(s), *final(s)),
            crate::streams::grants_kept(*old(s), *final(s)),
    {
        let ghost w = write_cap(*s, id);
        let room = s.send_room_b(id, Tracked(bud));
        proof {
            // The map costs as atoms of a linear sum: the write's share is what the room's lookup left.
            assert(write_cap(*s, id) == w);
            assert(old(bud).n() - bud.n() <= c_find() + c_swap());
        }
        let n = if data.len() as u64 > room {
            room as usize
        } else {
            data.len()
        };
        if n == 0 && !(fin && data.len() == 0) {
            Ok(0)
        } else {
            let ghost s0 = *s;
            let w = s.write_b(id, slice_subrange(data, 0, n), fin && n == data.len(), Tracked(bud));
            proof {
                // The refusal is `write_ensures`' `Ok <==>` at the `n` bytes the room allows.
                assert(data@.subrange(0, n as int).len() == n);
                assert(n as int <= s0.send_room_spec(id));
                let r: Result<usize, ()> = match w { Ok(()) => Ok(n), Err(()) => Err(()) };
                if peer_app(s0, *s, write_fin(id, data@.len(), fin, r), None, write_of(id, data@, r)) {
                    crate::streams::lemma_peer_app(s0, *s, write_fin(id, data@.len(), fin, r), None, write_of(id, data@, r));
                }
                if w is Ok {
                    lemma_written_open(s0, id, n as nat);
                }
            }
            match w {
                Ok(()) => Ok(n),
                Err(()) => Err(()),
            }
        }
    }

    pub fn stream_reset_b(&mut self, id: u64, code: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            code <= VARINT_MAX,
            old(bud).n() >= c_sfree() + c_find() + 3 * c_swap(),
        ensures
            final(bud).asked() <= old(bud).asked() + 6 * node_bytes::<()>(),
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_stream_reset(old(self).view_spec(), final(self).view_spec()),
            Self::stream_reset_ensures(*old(self), *final(self), id, code),
            // ruling RSF-R1: RESET_STREAM with `code` pending (RFC 9000 §19.4).
            conn_reset_queued(old(self).view_spec(), final(self).view_spec(), id, code),
            conn_reset_recorded(old(self).view_spec(), final(self).view_spec(), id, code),
            old(bud).n() - final(bud).n() <= c_sfree() + c_find() + 3 * c_swap(),
            // QS-4b (G1): the streams take a step that may end `id`'s sending part by our reset (`conn_peer_step_by`),
            // the peer limits kept.
            conn_peer_step_by(old(self).view_spec(), final(self).view_spec(), None, Some(id)),
            conn_hist_step(old(self).view_spec(), final(self).view_spec(), ISet::empty(), None),
            conn_turn(old(self).view_spec(), final(self).view_spec()),
            conn_judges_kept(old(self).view_spec(), final(self).view_spec()),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            conn_rec_same(old(self).view_spec(), final(self).view_spec()),
            conn_rx_ended(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            self.stream_reset_body_b(id, code, Tracked(bud));
            proof {
                Connection::lemma_conn_app(o, *self, None, Some(id), None);
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); Connection::lemma_rx_ended_kept(o_rk, *self); }
        r_rk
    }

    pub(super) fn stream_reset_body_b(&mut self, id: u64, code: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            code <= VARINT_MAX,
            old(bud).n() >= c_sfree() + c_find() + 3 * c_swap(),
        ensures
            final(bud).asked() <= old(bud).asked() + 6 * node_bytes::<()>(),
            // The frame (G2): no other field moves.
            *final(self) == (Connection { streams: final(self).streams, ..*old(self) }),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).events_spec() == old(self).events_spec(),
            final(self).keeps_later(*old(self)),
            old(bud).n() - final(bud).n() <= c_sfree() + c_find() + 3 * c_swap(),
            Connection::streams_app(*old(self), *final(self), None, Some(id), None),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
            conn_reset_queued(old(self).view_spec(), final(self).view_spec(), id, code),
            conn_reset_recorded(old(self).view_spec(), final(self).view_spec(), id, code),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost o = *self;
        if let Some(s) = &mut self.streams {
            s.reset_b(id, code, Tracked(bud));
        }
        proof {
            Connection::lemma_streams_conn(o, *self);
            Connection::lemma_ev_app(o, *self, None, Some(id), None);
            self.lemma_keeps_streams(o);
        }
    }

    /// `stream_release` on the Budget API: within `c_release()`.
    pub fn stream_release_b(&mut self, id: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_release(),
        ensures
            final(bud).asked() <= old(bud).asked() + 6 * node_bytes::<()>(),
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_stream_release(old(self).view_spec(), final(self).view_spec()),
            Self::stream_release_ensures(*old(self), *final(self), id),
            old(bud).n() - final(bud).n() <= c_release(),
            conn_release_step(old(self).view_spec(), final(self).view_spec(), id),
            conn_judges_kept(old(self).view_spec(), final(self).view_spec()),
            final(self).rx_measure() <= old(self).rx_measure(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            conn_rec_same(old(self).view_spec(), final(self).view_spec()),
            conn_rx_ended(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            self.stream_release_body_b(id, Tracked(bud));
            proof {
                Connection::lemma_conn_released(o, *self, id);
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); Connection::lemma_rx_ended_kept(o_rk, *self); }
        r_rk
    }

    #[verifier::spinoff_prover]
    pub(super) fn stream_release_body_b(&mut self, id: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_release(),
        ensures
            final(bud).asked() <= old(bud).asked() + 6 * node_bytes::<()>(),
            *final(self) == (Connection { streams: final(self).streams, ..*old(self) }),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).events_spec() == old(self).events_spec(),
            final(self).keeps_later(*old(self)),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(bud).n() - final(bud).n() <= c_release(),
            Connection::streams_released(*old(self), *final(self), id),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).rs == old(self).rs,
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost o = *self;
        if let Some(s) = &mut self.streams {
            s.release_b(id, Tracked(bud));
        }
        proof {
            Connection::lemma_streams_conn(o, *self);
            Connection::lemma_ev_released(o, *self, id);
            self.lemma_keeps_streams(o);
        }
    }
}

} // verus!
