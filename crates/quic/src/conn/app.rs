//! Application side.

use super::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::conn::{allowed_stream_write_err, stream_writable, stream_write_len};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_step::{frame_on_reset_candidate, frame_stream_release, frame_stream_reset, frame_stream_stop_sending, frame_stream_write};

verus! {

broadcast use crate::crx::lemma_crx_ok_closed;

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

    /// Queues as much of `data` as the send buffer takes, with the FIN only if all of it fits;
    /// `Ok(0)` with nothing changed when none of it does. `Err` unless Open with streams, or for a
    /// stream that cannot be written.
    #[verifier::spinoff_prover]
    pub(super) fn stream_write_body(&mut self, id: u64, data: &[u8], fin: bool) -> (r: Result<usize, ()>)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Self::stream_write_ensures(*old(self), *final(self), id, data, fin, r),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost o = *self;
        let r = match &mut self.streams {
            Some(s) => {
                let room = s.send_room(id);
                let n = if data.len() as u64 > room {
                    room as usize
                } else {
                    data.len()
                };
                if n == 0 && !(fin && data.len() == 0) {
                    Ok(0)
                } else {
                    match s.write(id, slice_subrange(data, 0, n), fin && n == data.len()) {
                        Ok(()) => Ok(n),
                        Err(()) => Err(()),
                    }
                }
            },
            None => Err(()),
        };
        let ghost cw = *self;
        proof {
            Connection::lemma_streams_conn(o, cw);
            Connection::lemma_ev_app(o, cw, write_fin(id, data@.len(), fin, r), None);
        }
        // A write taken whole is a flush point (D10 (c)): each complete H3 output goes at the next transmission.
        if let Ok(n) = r {
            if n == data.len() {
                if let Some(s) = &mut self.streams {
                    s.flush(id);
                }
            }
        }
        proof {
            Connection::lemma_streams_conn(cw, *self);
            Connection::lemma_ev_quiet(cw, *self);
            self.lemma_keeps_streams(o);
            // The relation's clauses one at a time (the folded goal alone costs half again; acceptance's ratchet
            // keeps this op unsplit).
            assert(self.wf());
            assert(self.settled());
            assert(self.out_log() == o.out_log());
            assert(self.events_spec() == o.events_spec());
        }
        r
    }

    pub fn stream_write(&mut self, id: u64, data: &[u8], fin: bool) -> (r: Result<usize, ()>)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            Self::stream_write_ensures(*old(self), *final(self), id, data, fin, r),
    {
        let ghost o = *self;
        let r = self.stream_write_body(id, data, fin);
        proof {
            lemma_rs_kept_view(o, *self);
        }
        r
    }

    /// Stream `id`'s sending part, if any, is flushed.
    pub open(super) spec fn flushed(&self, id: u64) -> bool {
        self.streams matches Some(s) ==> (s.tx_part(id) matches Some(p) ==> p.flush_point() == p.all_written().len())
    }

    /// The application abandons sending on `id` (RESET_STREAM).
    pub fn stream_reset(&mut self, id: u64, code: u64)
        requires
            old(self).wf(),
            old(self).settled(),
            code <= VARINT_MAX,
        ensures
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            Self::stream_reset_ensures(*old(self), *final(self), id, code),
    {
        let ghost o_rk = *self;
        let r_rk = {
            self.stream_reset_body(id, code)
        };
        proof { lemma_rs_kept_view(o_rk, *self); }
        r_rk
    }

    #[verifier::spinoff_prover]
    pub(super) fn stream_reset_body(&mut self, id: u64, code: u64)
        requires
            old(self).wf(),
            old(self).settled(),
            code <= VARINT_MAX,
        ensures
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).events_spec() == old(self).events_spec(),
            final(self).keeps_later(*old(self)),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost o = *self;
        if let Some(s) = &mut self.streams {
            s.reset(id, code);
        }
        proof {
            Connection::lemma_streams_conn(o, *self);
            Connection::lemma_ev_app(o, *self, None, Some(id));
            self.lemma_keeps_streams(o);
        }
    }

    /// The application stops reading `id` (STOP_SENDING).
    pub fn stream_stop_sending(&mut self, id: u64, code: u64)
        requires
            old(self).wf(),
            old(self).settled(),
            code <= VARINT_MAX,
        ensures
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_stream_stop_sending(old(self).view_spec(), final(self).view_spec()),
            Self::stream_stop_sending_ensures(*old(self), *final(self), id, code),
            // QS-4b (G1): the streams take a step (`conn_peer_step`), the peer limits kept.
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            conn_limits_kept(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            self.stream_stop_sending_body(id, code);
            proof {
                Connection::lemma_conn_quiet(o, *self);
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); }
        r_rk
    }

    #[verifier::spinoff_prover]
    pub(super) fn stream_stop_sending_body(&mut self, id: u64, code: u64)
        requires
            old(self).wf(),
            old(self).settled(),
            code <= VARINT_MAX,
        ensures
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            // The frame (G2): no other field moves.
            *final(self) == (Connection { streams: final(self).streams, ..*old(self) }),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).events_spec() == old(self).events_spec(),
            final(self).keeps_later(*old(self)),
            Connection::streams_quiet(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost o = *self;
        if let Some(s) = &mut self.streams {
            s.stop_sending(id, code);
        }
        proof {
            Connection::lemma_streams_conn(o, *self);
            Connection::lemma_ev_quiet(o, *self);
            self.lemma_keeps_streams(o);
        }
    }

    /// The application let go of peer stream `id` (H34-R1): its stream credit returns once both its parts are terminal.
    pub fn stream_release(&mut self, id: u64)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            Self::stream_release_ensures(*old(self), *final(self), id),
            // H34-R1: the streams take a `release_step`; the peer limits and the measures do not move.
            conn_release_step(old(self).view_spec(), final(self).view_spec(), id),
            conn_limits_kept(old(self).view_spec(), final(self).view_spec()),
            final(self).rx_measure() <= old(self).rx_measure(),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            self.stream_release_body(id);
            proof {
                Connection::lemma_conn_released(o, *self, id);
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); }
        r_rk
    }

    #[verifier::spinoff_prover]
    pub(super) fn stream_release_body(&mut self, id: u64)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            // The frame (G2): no other field moves.
            *final(self) == (Connection { streams: final(self).streams, ..*old(self) }),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).events_spec() == old(self).events_spec(),
            final(self).keeps_later(*old(self)),
            final(self).rx_measure() <= old(self).rx_measure(),
            Connection::streams_released(*old(self), *final(self), id),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost o = *self;
        if let Some(s) = &mut self.streams {
            s.release(id);
        }
        proof {
            Connection::lemma_streams_conn(o, *self);
            Connection::lemma_ev_released(o, *self, id);
            self.lemma_keeps_streams(o);
        }
    }

    /// `tail` is the reset token of an active CID we have used.
    pub open(super) spec fn reset_matches(&self, tail: Seq<u8>) -> bool {
        reset_match(self.peer_cids.entries(), tail)
    }

    /// A datagram's last 16 bytes, when its first packet will not decrypt or the shell routed it as
    /// a reset: a match with a used, active CID's token ends the connection (§10.3.1).
    pub fn on_reset_candidate(&mut self, tail: &[u8; 16], now: u64)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_on_reset_candidate(old(self).view_spec(), final(self).view_spec()),
            Self::on_reset_candidate_ensures(*old(self), *final(self), tail, now),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
            // CONN-IF (G1): a matching token closes the streams with no event (RFC 9000 §10.3.1; `conn_peer_step`'s
            // `Some` to `None` arm); otherwise they are kept.
            conn_peer_step(old(self).view_spec(), final(self).view_spec()),
            conn_limits_kept(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            self.on_reset_candidate_body(tail, now);
            proof {
                Connection::lemma_conn_opened(o, *self);
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); }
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
    pub(super) fn on_reset_candidate_body(&mut self, tail: &[u8; 16], now: u64)
        requires
            old(self).wf(),
            old(self).settled(),
        ensures
            // The frame (G2): no other field moves.
            *final(self) == (Connection { now: final(self).now, lc: final(self).lc, streams: final(self).streams, dead: final(self).dead, ..*old(self) }),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            old(self).reset_matches(tail@) && old(self).phase_spec() is Open ==> final(self).phase_spec() is Draining,
            old(self).reset_matches(tail@) ==> !(final(self).phase_spec() is Open),
            !old(self).reset_matches(tail@) ==> final(self).phase_spec() == old(self).phase_spec(),
            forall|q: PathId| #[trigger] final(self).amp_trace(q) == old(self).amp_trace(q),
            final(self).crypto_kept(*old(self)),
            drained_kept(*final(self), *old(self)),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            // H34F-R7: the streams go only with a matching token, which leaves Open.
            final(self).streams is None && old(self).reset_matches(tail@) || final(self).streams == old(self).streams,
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        if now > self.now {
            self.now = now;
        }
        if self.peer_cids.matches_reset(tail) {
            let pto = self.pto();
            self.lc.enter_draining(self.now, pto);
            let ghost cs = *self;
            self.bury_streams();
            proof {
                Connection::lemma_streams_conn(cs, *self);
            }
        }
    }
}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
/// `stream_write_b`'s map work: its room lookup (`send_room_b`), `Streams::write_b`'s (two lookups, an insert and
/// a descent) and the flush's (`flush_b`: a lookup and two swaps).
pub open spec fn c_wmap() -> nat {
    4 * c_find() + 4 * c_swap() + c_ins()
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
    #[verifier::spinoff_prover]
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
            conn_limits_kept(old(self).view_spec(), final(self).view_spec()),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            let r = self.stream_write_core_b(id, data, fin, Tracked(bud));
            proof {
                if r is Err {
                    Connection::lemma_write_refused(o, id, data@.len());
                }
                Connection::lemma_conn_app(o, *self, write_fin(id, data@.len(), fin, r), None);
            }
            r
        };
        proof { lemma_rs_kept_view(o_rk, *self); }
        r_rk
    }

    #[verifier::spinoff_prover]
    pub(super) fn stream_write_core_b(&mut self, id: u64, data: &[u8], fin: bool, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<usize, ()>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= 2 * data@.len() + 2 * old(self).write_cap_spec(id) + 1 + c_wmap(),
        ensures
            // The frame (G2): no other field moves.
            *final(self) == (Connection { streams: final(self).streams, ..*old(self) }),
            Self::stream_write_ensures(*old(self), *final(self), id, data, fin, r),
            r is Err ==> old(self).write_refused(id, data@.len()),
            // The bytes' copy and the queue's allocation on the first write (`Streams::write_b`, R8; L-QS-2), and the
            // map work (`c_wmap`).
            old(bud).n() - final(bud).n() <= 2 * data@.len() + 2 * old(self).write_cap_spec(id) + 1 + c_wmap(),
            Connection::streams_app(*old(self), *final(self), write_fin(id, data@.len(), fin, r), None),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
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
            Connection::streams_app(o, cw, write_fin(id, data@.len(), fin, r), None),
            !(r matches Ok(n) && n == data@.len()) ==> c == cw,
            r matches Ok(n) && n == data@.len() ==> {
                &&& c == (Connection { streams: c.streams, ..cw })
                &&& c.wf()
                &&& c.flushed(id)
                &&& forall|j: u64| #[trigger] c.fin_written(j) == cw.fin_written(j)
                &&& c.rx_measure() <= cw.rx_measure()
                &&& Connection::streams_quiet(cw, c)
            },
        ensures
            c == (Connection { streams: c.streams, ..o }),
            Self::stream_write_ensures(o, c, id, data, fin, r),
            Connection::streams_app(o, c, write_fin(id, data@.len(), fin, r), None),
    {
        c.lemma_keeps_streams(o);
        assert(c.settled());
        assert(c.out_log() == o.out_log());
        assert(c.events_spec() == o.events_spec());
        Connection::lemma_app_then_quiet(o, cw, c, write_fin(id, data@.len(), fin, r), None);
    }

    /// `stream_write_core_b` up to its flush (split for the rlimit): the bytes the room takes (`send_room_b`), written.
    #[verifier::spinoff_prover]
    pub(super) fn stream_write_part_b(&mut self, id: u64, data: &[u8], fin: bool, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<usize, ()>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= 2 * data@.len() + 2 * old(self).write_cap_spec(id) + 1 + 3 * c_find() + 2 * c_swap() + c_ins(),
        ensures
            final(self).wf(),
            *final(self) == (Connection { streams: final(self).streams, ..*old(self) }),
            final(self).rx_measure() <= old(self).rx_measure(),
            // A refusal only without streams or for a stream that takes no write of the bytes the room allows.
            r is Err ==> old(self).write_refused(id, data@.len()),
            r matches Ok(n) ==> n <= data@.len() && (n < data@.len() ==> n == old(self).send_room_spec(id)),
            r matches Ok(n) ==> (n > 0 || data@.len() == 0 && fin) ==> final(self).fin_written(id) == (fin && n
                == data@.len()),
            old(bud).n() - final(bud).n() <= 2 * data@.len() + 2 * old(self).write_cap_spec(id) + 1 + 3 * c_find() + 2
                * c_swap() + c_ins(),
            Connection::streams_app(*old(self), *final(self), write_fin(id, data@.len(), fin, r), None),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost o = *self;
        let r = match &mut self.streams {
            Some(s) => Self::write_in_room_b(s, id, data, fin, Tracked(bud)),
            None => Err(()),
        };
        proof {
            Connection::lemma_streams_conn(o, *self);
            Connection::lemma_ev_app(o, *self, write_fin(id, data@.len(), fin, r), None);
        }
        r
    }

    /// `stream_write_part_b`'s write on the streams (split for the rlimit, so no `Connection` invariant is in context
    /// here): the bytes the room takes (`send_room_b`), written.
    #[verifier::spinoff_prover]
    fn write_in_room_b(s: &mut Streams, id: u64, data: &[u8], fin: bool, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<usize, ()>)
        requires
            old(s).wf(),
            !old(s).failed_spec(),
            old(bud).n() >= 2 * data@.len() + 2 * write_cap(*old(s), id) + 1 + 3 * c_find() + 2 * c_swap() + c_ins(),
        ensures
            final(s).wf(),
            !final(s).failed_spec(),
            tx_kept_but(*old(s), *final(s), None),
            final(s).measure() <= old(s).measure(),
            // §4.5, §19.11: with live streams, a refusal is only for a stream that takes no write of the room's bytes.
            r is Err ==> allowed_stream_write_err(true, !streams_write_refused(*old(s), id, data@.len())),
            r matches Ok(n) ==> n <= data@.len() && (n < data@.len() ==> n == old(s).send_room_spec(id)),
            r matches Ok(n) ==> (n > 0 || data@.len() == 0 && fin) ==> (final(s).tx_part(id) matches Some(p)
                && p.fin_written_spec()) == (fin && n == data@.len()),
            old(bud).n() - final(bud).n() <= 2 * data@.len() + 2 * write_cap(*old(s), id) + 1 + 3 * c_find() + 2
                * c_swap() + c_ins(),
            // QS-4b: nothing written, or a write that may end `id`'s sending part by our FIN.
            *final(s) == *old(s) || peer_app(*old(s), *final(s), write_fin(id, data@.len(), fin, r), None),
            inits_kept(*old(s), *final(s)),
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
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_stream_reset(old(self).view_spec(), final(self).view_spec()),
            Self::stream_reset_ensures(*old(self), *final(self), id, code),
            old(bud).n() - final(bud).n() <= c_sfree() + c_find() + 3 * c_swap(),
            // QS-4b (G1): the streams take a step that may end `id`'s sending part by our reset (`conn_peer_step_by`),
            // the peer limits kept.
            conn_peer_step_by(old(self).view_spec(), final(self).view_spec(), None, Some(id)),
            conn_limits_kept(old(self).view_spec(), final(self).view_spec()),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            self.stream_reset_body_b(id, code, Tracked(bud));
            proof {
                Connection::lemma_conn_app(o, *self, None, Some(id));
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); }
        r_rk
    }

    #[verifier::spinoff_prover]
    pub(super) fn stream_reset_body_b(&mut self, id: u64, code: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            code <= VARINT_MAX,
            old(bud).n() >= c_sfree() + c_find() + 3 * c_swap(),
        ensures
            // The frame (G2): no other field moves.
            *final(self) == (Connection { streams: final(self).streams, ..*old(self) }),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).events_spec() == old(self).events_spec(),
            final(self).keeps_later(*old(self)),
            old(bud).n() - final(bud).n() <= c_sfree() + c_find() + 3 * c_swap(),
            Connection::streams_app(*old(self), *final(self), None, Some(id)),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
    {
        proof { reveal(parts::wf_streams); reveal(parts::wf_parts); }
        let ghost o = *self;
        if let Some(s) = &mut self.streams {
            s.reset_b(id, code, Tracked(bud));
        }
        proof {
            Connection::lemma_streams_conn(o, *self);
            Connection::lemma_ev_app(o, *self, None, Some(id));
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
            // The frame (G2): every field ConnApi's frame names is unchanged.
            frame_stream_release(old(self).view_spec(), final(self).view_spec()),
            Self::stream_release_ensures(*old(self), *final(self), id),
            old(bud).n() - final(bud).n() <= c_release(),
            conn_release_step(old(self).view_spec(), final(self).view_spec(), id),
            conn_limits_kept(old(self).view_spec(), final(self).view_spec()),
            final(self).rx_measure() <= old(self).rx_measure(),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            conn_rec_kept(old(self).view_spec(), final(self).view_spec()),
    {
        let ghost o_rk = *self;
        let r_rk = {
            let ghost o = *self;
            self.stream_release_body_b(id, Tracked(bud));
            proof {
                Connection::lemma_conn_released(o, *self, id);
            }
        };
        proof { lemma_rs_kept_view(o_rk, *self); }
        r_rk
    }

    #[verifier::spinoff_prover]
    pub(super) fn stream_release_body_b(&mut self, id: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_release(),
        ensures
            *final(self) == (Connection { streams: final(self).streams, ..*old(self) }),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).events_spec() == old(self).events_spec(),
            final(self).keeps_later(*old(self)),
            final(self).rx_measure() <= old(self).rx_measure(),
            old(bud).n() - final(bud).n() <= c_release(),
            Connection::streams_released(*old(self), *final(self), id),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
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
